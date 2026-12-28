// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! [H.264](https://www.itu.int/rec/T-REC-H.264-201906-I/en)-encoded video,
//! with RTP encoding as in [RFC 6184](https://tools.ietf.org/html/rfc6184).

use std::convert::TryFrom;

use base64::Engine as _;
use bytes::{BufMut, Bytes, BytesMut};
use h264_reader::nal::sps::{SeqParameterSet, SpsError};
use h264_reader::nal::{NalHeader, UnitType};
use tracing::debug;

use crate::buf::{BufRange, MarkBuf};
use crate::codec::h26x::{
    KeyedSet, NalAnalyzer as _, RbspEnd, SetKey, SetKind, SetTable, TolerantBitReader,
};
use crate::codec::{AllPixelDimensions, LossReason, VideoHandler};
use crate::inputs::Input as _;
use crate::rtp::ReceivedPacketRef;

use super::{FmtpParser, VideoParameters};

mod analyzer;
#[cfg(not(feature = "unstable-codec-analyzer"))]
pub(crate) use analyzer::Analyzer;
#[cfg(feature = "unstable-codec-analyzer")]
#[cfg_attr(docsrs, doc(cfg(feature = "unstable-codec-analyzer")))]
pub use analyzer::Analyzer;

/// Returns parameters for the given SPS and PPS, in that order.
pub(super) fn parameters_from_sets(sets: &[&[u8]]) -> Result<VideoParameters, super::Error> {
    InternalParameters::from_sets(sets.iter().copied(), true).map(|p| p.generic_parameters)
}

/// A [super::Depacketizer] implementation which finds access unit boundaries
/// and produces unfragmented NAL units as specified in [RFC
/// 6184](https://tools.ietf.org/html/rfc6184).
///
/// This inspects the contents of the NAL units only minimally, and largely for
/// logging. In particular, it doesn't completely enforce/verify compliance with
/// H.264 section 7.4.1.2.3 "Order of NAL units and coded pictures and
/// association to access units". For compatibility with some broken cameras
/// that change timestamps or set the mark bit mid-AU, it does extend AUs if
/// they end with parameter sets or SEI. See `can_end_au`.
///
/// Currently expects that the stream starts at an access unit boundary unless
/// packet loss is indicated.
///
/// # Annex B handling
///
/// Some senders erroneously include Annex B byte streams where a single NAL
/// unit is expected. This means they use Annex B "start codes" (`00 00 01`
/// sequences, which are not allowed within a NAL) to separate NALs. This
/// depacketizer allows Annex B byte streams in the following places
/// where a single NAL would otherwise be expected:
///
/// *  "Single NAL Packet Units"
/// *  a single NAL unit within a "STAP-A" aggregation packet
/// *  the entirety of a FU-A fragmented NAL unit. (This permissively allows
///    the Annex B separator to be split between fragments.)
///
/// Annex B byte streams also allow additional `00` bytes before and after a
/// NAL unit, referred to as `zero_byte` and `trailing_zero_8bits`
/// respectively; this code discards those. Notably, H.264 section 7.4.1 says
/// "The last byte of the NAL unit shall not be equal to 0x00."
///
/// Currently, `00 00 01` is not understood as the very start of payload; the
/// first byte is expected to be a NAL header.
///
/// Finally, it errors on the sequence `00 00 02`, which is not allowed in
/// a single NAL or on an Annex B byte stream.
#[derive(Debug)]
pub(crate) struct Depacketizer<Ctx> {
    input_state: DepacketizerInputState,

    /// Completed items ready to be pulled via the test-only `push_collect`/`pull` interface.
    #[cfg(test)]
    pending: super::testutil::Pending,

    /// The transport-independent layer, which holds the current access unit's
    /// NALs (in state `PreMark`) and the stream's parameters.
    analyzer: Analyzer<Ctx>,

    /// True if we've seen a FU-A sequence where the NAL headers differ between
    /// fragments.
    seen_inconsistent_fu_a_nal_hdr: bool,

    /// True if we've seen a FU-A with both S and E bits set (a single-fragment
    /// FU-A, forbidden by RFC 6184 section 5.8).
    seen_single_fragment_fu_a: bool,

    /// See [`super::VideoDepacketizer::set_max_frame_bytes`].
    max_frame_bytes: usize,

    /// The format used by the test-only `push_collect`/`pull` interface.
    #[cfg(test)]
    test_format: super::FrameFormat,
}

type Nal = super::h26x::Nal<NalHeader>;

/// RTP-level state of an access unit being accumulated during `PreMark` state.
/// The rest of its state is in the [`Analyzer`].
#[derive(Debug)]
struct AccessUnit {
    /// FU-A fragmentation unit state, if any.
    fu_a: Option<FuA>,

    /// Payload bytes retained since the access unit started or the analyzer
    /// last released its data, for [`Depacketizer::max_frame_bytes`].
    retained: usize,
}

#[derive(Debug)]
struct FuA {
    initial_nal_header: h264_reader::nal::NalHeader,
    scanner: super::h26x::AnnexBScanner<[u8; 1]>,
}

#[derive(Debug)]
#[allow(clippy::large_enum_variant)]
enum DepacketizerInputState {
    /// Not processing an access unit; the next packet starts one.
    New,

    /// Ignoring the remainder of an access unit with the given timestamp,
    /// because of interior packet loss or another problem already reported.
    Loss { timestamp: crate::Timestamp },

    /// Currently processing an access unit.
    /// This will be flushed after a marked packet or when receiving a later timestamp.
    PreMark(AccessUnit),
}

/// Scans an Annex B byte stream in a plain byte vector.
///
/// Calls `nal_fn` with a `Bytes` for each NAL found (stripping Annex B
/// separators and trailing zeros). Used for parsing sprop-parameter-sets
/// which are not in the ring buffer.
fn process_annex_b(
    data: Vec<u8>,
    mut nal_fn: impl FnMut(Bytes) -> Result<(), String>,
) -> Result<(), String> {
    if data.is_empty() {
        return Ok(());
    }
    let data = Bytes::from(data);
    let mut trailing_zeros: usize = 0;
    let mut nal_start: usize = 0;
    let mut i: usize = 0;
    while i < data.len() {
        if trailing_zeros == 0 {
            match memchr::memchr(0, &data[i..]) {
                Some(p) => {
                    i += p + 1;
                    trailing_zeros = 1;
                }
                None => break,
            }
        } else if trailing_zeros >= 2 && data[i] == 2 {
            return Err("forbidden sequence 00 00 02 in NAL".into());
        } else if trailing_zeros >= 2 && data[i] == 1 {
            let nal_end = i - trailing_zeros;
            if nal_end > nal_start {
                nal_fn(data.slice(nal_start..nal_end))?;
            }
            i += 1;
            nal_start = i;
            trailing_zeros = 0;
        } else if data[i] == 0 {
            trailing_zeros += 1;
            i += 1;
        } else if trailing_zeros >= 3 {
            return Err("forbidden sequence 00 00 00 in NAL".into());
        } else {
            trailing_zeros = 0;
            i += 1;
        }
    }
    let nal_end = data.len() - trailing_zeros;
    if nal_end > nal_start {
        nal_fn(data.slice(nal_start..nal_end))?;
    }
    Ok(())
}

impl<Ctx: Clone> Depacketizer<Ctx> {
    pub(super) fn new(
        clock_rate: u32,
        format_specific_params: Option<&str>,
    ) -> Result<Self, super::Error> {
        if clock_rate != 90_000 {
            return Err(super::Error::invalid(format!(
                "invalid H.264 clock rate {clock_rate}; must always be 90000"
            )));
        }

        let parameters = match format_specific_params {
            None => None,
            // The sprop parameters are optional (RFC 6184 section 8.1); without them
            // the parameter sets come in-band.
            Some(fp) if !FmtpParser::new(fp).any(|(k, _)| matches!(k, "sprop-parameter-sets")) => {
                tracing::debug!(
                    fmtp = ?fp,
                    "No parameter sets in H.264 format-specific-params; expecting them in-band"
                );
                None
            }
            Some(fp) => match InternalParameters::parse_format_specific_params(fp) {
                Ok(p) => Some(p),
                Err(e) => {
                    tracing::warn!(
                        fmtp = ?fp,
                        error = %e,
                        "Ignoring bad H.264 format-specific-params"
                    );
                    None
                }
            },
        };
        Ok(Depacketizer {
            input_state: DepacketizerInputState::New,
            #[cfg(test)]
            pending: Default::default(),
            analyzer: Analyzer::with_internal_parameters(parameters),
            seen_inconsistent_fu_a_nal_hdr: false,
            seen_single_fragment_fu_a: false,
            max_frame_bytes: usize::MAX,
            #[cfg(test)]
            test_format: super::FrameFormat::TEST,
        })
    }

    pub(super) fn set_max_frame_bytes(&mut self, max_frame_bytes: usize) {
        self.max_frame_bytes = max_frame_bytes;
    }

    /// Sets the format used by the test-only `push_collect`/`pull` interface.
    #[cfg(test)]
    fn set_frame_format(&mut self, format: super::FrameFormat) {
        self.test_format = format;
    }

    /// See [`super::VideoDepacketizer::with_first_seq`].
    pub(super) fn set_first_seq(&mut self, first_seq: u64) {
        self.analyzer.set_first_seq(first_seq);
    }

    pub(super) fn check_invariants(&self) {
        if !matches!(self.input_state, DepacketizerInputState::PreMark(_)) {
            assert!(self.analyzer.is_idle());
        }
    }

    pub(super) fn parameters(&self) -> Option<&VideoParameters> {
        self.analyzer.parameters()
    }

    /// Starts an access unit with the given packet.
    fn start_au(&mut self, meta: &crate::rtp::ReceivedPacketMeta<Ctx>) -> AccessUnit {
        self.analyzer.start_au(meta.timestamp, meta.ctx.clone());
        AccessUnit {
            fu_a: None,
            retained: 0,
        }
    }

    /// Supplies a new packet, delivering any resulting events to `handler`.
    pub(super) fn push(
        &mut self,
        pkt: &ReceivedPacketRef<'_, Ctx>,
        handler: &mut impl VideoHandler<Ctx>,
    ) {
        if let Err(description) = self.push_inner(pkt, handler) {
            // Several error paths within `push_inner` just use the `?`
            // operator to bail out with `input_state` at `New` when they
            // encounter a problem mid-access unit. Discard it and report.
            self.input_state = DepacketizerInputState::New;
            self.analyzer.loss(
                &pkt.meta.ctx,
                LossReason::Corrupt(super::Corruption::new(description)),
                handler,
            );
        }
        debug_assert!(
            matches!(self.input_state, DepacketizerInputState::PreMark(_))
                || self.analyzer.is_idle()
        );
    }

    fn push_inner(
        &mut self,
        pkt: &ReceivedPacketRef<'_, Ctx>,
        handler: &mut impl VideoHandler<Ctx>,
    ) -> Result<(), String> {
        let meta = &pkt.meta;
        let payload_pos = pkt.payload_pos();
        let payload_len = pkt.payload_len();
        let buf = pkt.buf();

        // Reporting loss discards any access unit in progress, so first note
        // its timestamp and whether it was evicted.
        let au_timestamp = self.analyzer.au_timestamp();
        let evicted = self.analyzer.is_evicted()
            || matches!(&self.input_state, DepacketizerInputState::PreMark(AccessUnit {
                fu_a: Some(fu_a),
                ..
            }) if fu_a.scanner.is_evicted());
        let loss = meta.continuity.loss_count();
        if let Some(reason) = super::packet_loss_reason(meta.continuity) {
            self.analyzer.loss(&meta.ctx, reason, handler);
        }
        if evicted {
            self.analyzer.loss(&meta.ctx, LossReason::Evicted, handler);
        }

        // A stream joined mid-NAL has no earlier packet to count the loss from.
        let joining = matches!(self.input_state, DepacketizerInputState::New);
        let mut access_unit =
            match std::mem::replace(&mut self.input_state, DepacketizerInputState::New) {
                DepacketizerInputState::New => self.start_au(meta),
                DepacketizerInputState::PreMark(access_unit) => {
                    let au_timestamp = au_timestamp.expect("au in progress");
                    if loss > 0 || evicted {
                        if au_timestamp.timestamp == meta.timestamp.timestamp {
                            // Loss within this access unit. Ignore until mark or new timestamp.
                            if !meta.mark {
                                self.input_state = DepacketizerInputState::Loss {
                                    timestamp: meta.timestamp,
                                };
                            }
                            return Ok(());
                        }
                        // A suffix of a previous access unit was lost; it's been discarded.
                        // A prefix of the new one may have been lost; try parsing.
                        self.start_au(meta)
                    } else if au_timestamp.timestamp != meta.timestamp.timestamp {
                        if access_unit.fu_a.is_some() {
                            self.analyzer.loss(
                            &meta.ctx,
                            LossReason::Corrupt(super::Corruption::new(format!(
                                "timestamp changed from {} to {} in the middle of a fragmented NAL",
                                au_timestamp, meta.timestamp
                            ))),
                            handler,
                        );
                            self.start_au(meta)
                        } else {
                            match self.analyzer.last_nal_hdr() {
                                Some(hdr) if can_end_au(hdr.nal_unit_type()) => {
                                    self.analyzer.finish_au_with(buf, &meta.ctx, handler);
                                    self.start_au(meta)
                                }
                                Some(hdr) => {
                                    tracing::debug!(
                                        nal_header = ?hdr,
                                        "Bogus mid-access unit timestamp change"
                                    );
                                    self.analyzer.set_au_timestamp(meta.timestamp);
                                    access_unit
                                }
                                None => {
                                    self.analyzer.set_au_timestamp(meta.timestamp);
                                    access_unit
                                }
                            }
                        }
                    } else {
                        access_unit
                    }
                }
                DepacketizerInputState::Loss { timestamp } => {
                    debug_assert!(self.analyzer.is_idle());
                    if meta.timestamp.timestamp == timestamp.timestamp {
                        self.input_state = DepacketizerInputState::Loss { timestamp };
                        return Ok(());
                    }
                    self.start_au(meta)
                }
            };

        if !meta.extensions.is_empty() {
            self.analyzer.add_extensions(&meta.extensions);
        }
        let mark = meta.mark;
        let timestamp = meta.timestamp;

        if payload_len == 0 {
            return Err("Empty NAL".into());
        }

        access_unit.retained += usize::from(payload_len);
        if access_unit.retained > self.max_frame_bytes {
            self.analyzer.loss(
                &meta.ctx,
                LossReason::TooLarge {
                    limit: self.max_frame_bytes,
                },
                handler,
            );
            if !mark {
                self.input_state = DepacketizerInputState::Loss { timestamp };
            }
            return Ok(());
        }

        // Pin the payload data in the ring buffer, allowing for reordering.
        // Any zeros the FU-A scanner holds back are before this packet and
        // may be supplied to the analyzer with it, so pin from them.
        let pin_pos = access_unit
            .fu_a
            .as_ref()
            .and_then(|fu_a| fu_a.scanner.pinned_pos())
            .unwrap_or(pkt.pin_pos());
        self.analyzer.pin_at(buf, pin_pos);

        let payload = pkt.payload();

        // https://tools.ietf.org/html/rfc6184#section-5.2
        let nal_header = payload.byte_at(0);
        if (nal_header >> 7) != 0 {
            return Err(format!("NAL header {nal_header:02x} has F bit set"));
        }
        match nal_header & 0b11111 {
            1..=23 => {
                if access_unit.fu_a.is_some() {
                    return Err(format!(
                        "Non-fragmented NAL {nal_header:02x} while FU-A fragment in progress"
                    ));
                }
                self.scan_nals(payload_pos, payload_len, buf)?;
            }
            24 => {
                // STAP-A. https://tools.ietf.org/html/rfc6184#section-5.7.1
                if access_unit.fu_a.is_some() {
                    return Err("STAP-A NAL while FU-A fragment in progress".into());
                }
                let mut payload = payload;
                payload.advance(1);
                let mut pos = payload_pos + 1;
                while !payload.is_empty() {
                    if payload.len() < 3 {
                        return Err(format!(
                            "STAP-A has {} remaining bytes; expecting 2-byte length, non-empty NAL",
                            payload.len(),
                        ));
                    }
                    let nal_len = u16::from_be_bytes(payload.peek_array::<2>());
                    payload.advance(2);
                    pos += 2;
                    if nal_len == 0 {
                        return Err("zero length in STAP-A".into());
                    }
                    if usize::from(nal_len) > payload.len() {
                        return Err(format!(
                            "STAP-A too short: {} bytes remaining, expecting hdr + {nal_len}-byte NAL",
                            payload.len(),
                        ));
                    }
                    self.scan_nals(pos, nal_len, buf)?;
                    payload.advance(usize::from(nal_len));
                    pos += u64::from(nal_len);
                }
            }
            25..=27 | 29 => {
                return Err(format!(
                    "unimplemented/unexpected interleaved mode NAL ({nal_header:02x})",
                ));
            }
            28 => {
                // FU-A. https://tools.ietf.org/html/rfc6184#section-5.8
                if payload_len < 2 {
                    return Err(format!("FU-A len {payload_len} too short"));
                }
                let fu_header = payload.byte_at(1);
                let start = (fu_header & 0b10000000) != 0;
                let end = (fu_header & 0b01000000) != 0;
                let _reserved = (fu_header & 0b00100000) != 0;
                let nal_header =
                    NalHeader::new((nal_header & 0b011100000) | (fu_header & 0b00011111))
                        .expect("NalHeader is valid");
                let frag_pos = payload_pos + 2;
                let frag_len = payload_len - 2;
                if !end && mark {
                    return Err("FU-A pkt with MARK && !END".into());
                }
                match (start, access_unit.fu_a.take()) {
                    (true, Some(_)) => {
                        return Err("FU-A with start bit while frag in progress".into());
                    }
                    (true, None) => {
                        if end && !self.seen_single_fragment_fu_a {
                            // RFC 6184 section 5.8: "the Start bit and End bit MUST NOT both be
                            // set to one in the same FU header". Some cameras violate this by
                            // wrapping small NALs in a single-fragment FU-A.
                            // Tolerate by treating them as a complete NAL.
                            tracing::warn!(
                                fu_header = format_args!("{fu_header:02x}"),
                                "FU-A header has both start and end bits set; \
                                 treating as a complete NAL. \
                                 Will not log about this again for this stream."
                            );
                            self.seen_single_fragment_fu_a = true;
                        }
                        // Create scanner with the reconstructed header pre-filled.
                        let mut fu_a = FuA {
                            initial_nal_header: nal_header,
                            scanner: super::h26x::AnnexBScanner::Pre {
                                cur: [u8::from(nal_header)],
                                bytes_read: 1,
                            },
                        };
                        fu_a.scanner.scan(
                            buf,
                            frag_pos,
                            usize::from(frag_len),
                            end,
                            pkt.pin_pos(),
                            &mut self.analyzer,
                        )?;
                        if !end {
                            access_unit.fu_a = Some(fu_a);
                        }
                    }
                    (false, Some(mut fu_a)) => {
                        if nal_header != fu_a.initial_nal_header
                            && !self.seen_inconsistent_fu_a_nal_hdr
                        {
                            tracing::warn!(
                                initial_nal_header = ?fu_a.initial_nal_header,
                                nal_header = ?nal_header,
                                "FU-A has inconsistent NAL header; \
                                 will not log about this again for this stream",
                            );
                            self.seen_inconsistent_fu_a_nal_hdr = true;
                        }
                        fu_a.scanner.scan(
                            buf,
                            frag_pos,
                            usize::from(frag_len),
                            end,
                            pkt.pin_pos(),
                            &mut self.analyzer,
                        )?;
                        if !end {
                            access_unit.fu_a = Some(fu_a);
                        }
                    }
                    (false, None) => {
                        if loss > 0 || joining {
                            // The start of this NAL was lost (and reported),
                            // or the stream was joined mid-NAL. Discard the
                            // rest of the access unit.
                            self.analyzer.discard_lossy_au();
                            self.input_state = DepacketizerInputState::Loss { timestamp };
                            return Ok(());
                        }
                        return Err("FU-A has start bit unset while no frag in progress".into());
                    }
                }
            }
            _ => return Err(format!("bad nal header {nal_header:02x}")),
        }

        // Start the frame if possible and deliver its data so far.
        self.analyzer.stream_with(buf, handler);
        if !self.analyzer.has_mark() {
            access_unit.retained = 0;
        }
        self.input_state = if mark {
            match self.analyzer.last_nal_hdr() {
                Some(hdr) if can_end_au(hdr.nal_unit_type()) => {
                    self.analyzer.finish_au_with(buf, &meta.ctx, handler);
                    DepacketizerInputState::New
                }
                Some(hdr) => {
                    tracing::debug!(rtp_header = ?hdr, "Bogus mid-access unit mark");
                    self.analyzer.set_au_timestamp(timestamp);
                    DepacketizerInputState::PreMark(access_unit)
                }
                None => DepacketizerInputState::PreMark(access_unit),
            }
        } else {
            DepacketizerInputState::PreMark(access_unit)
        };
        Ok(())
    }

    /// Scans ring buffer data for NAL units using `AnnexBScanner`, splitting
    /// on Annex B separators. Used for single NAL and STAP-A payloads where
    /// the scanner is temporary.
    fn scan_nals(&mut self, frag_pos: u64, frag_len: u16, buf: &MarkBuf) -> Result<(), String> {
        let mut scanner = super::h26x::AnnexBScanner::<[u8; 1]>::Pre {
            cur: [0u8; 1],
            bytes_read: 0,
        };
        scanner.scan(
            buf,
            frag_pos,
            usize::from(frag_len),
            true,
            frag_pos, // unused, as it never defers data.
            &mut self.analyzer,
        )
    }
}

#[cfg(test)]
impl Depacketizer<crate::PacketContext> {
    /// Supplies a new packet via the test-only `push_collect`/`pull` interface.
    ///
    /// Between any two calls to `push_collect`, the caller must call `pull`
    /// until it returns `None`.
    fn push_collect(&mut self, pkt: &ReceivedPacketRef<'_, crate::PacketContext>) {
        let mut pending = std::mem::take(&mut self.pending);
        pending.push_reporting_loss(self.test_format, |c| self.push(pkt, c));
        self.pending = pending;
    }

    fn pull(&mut self) -> Option<Result<super::testutil::Item, String>> {
        self.pending.pull()
    }
}

/// Returns true if the given NAL is a VCL (slice) NAL.
fn is_vcl(hdr: NalHeader) -> bool {
    matches!(u8::from(hdr) & 0b11111, 1..=5)
}

/// Returns true if the given NAL is a VCL NAL which is not part of an IDR picture.
fn is_non_idr_slice(hdr: NalHeader) -> bool {
    matches!(u8::from(hdr) & 0b11111, 1..=4)
}

/// Access to a finished access unit, for [`VideoFrameEnd`].
pub(crate) struct FrameEndBody<'a> {
    /// The access unit's data, if accumulated and not yet taken.
    au: Option<AuData<'a>>,
    parameters: &'a Option<InternalParameters>,
    is_random_access_point: bool,
    has_new_parameters: bool,
}

struct AuData<'a> {
    nals: &'a [Nal],
    pieces: &'a [BufRange],
    buf: &'a MarkBuf,
}

impl FrameEndBody<'_> {
    pub(super) fn parameters(&self) -> Option<&VideoParameters> {
        self.parameters.as_ref().map(|p| &p.generic_parameters)
    }

    /// Returns the parameters to prepend to the frame in the given format, if any.
    fn prepend_params(&self, format: super::FrameFormat) -> Option<Vec<&[u8]>> {
        use super::ParameterSetInsertion;
        let prepend = match format.parameter_set_insertion {
            // `has_new_parameters` is only at a random access point, or at the
            // first frame with parameters.
            ParameterSetInsertion::EachKeyFrame => {
                self.is_random_access_point || self.has_new_parameters
            }
            ParameterSetInsertion::Never => false,
        };
        if prepend {
            self.parameters
                .as_ref()
                .map(|p| p.generic_parameters.parameter_sets().collect())
        } else {
            None
        }
    }

    pub(super) fn data_len(&self, format: super::FrameFormat) -> Option<usize> {
        let au = self.au.as_ref()?;
        let params_buf = self.prepend_params(format);
        let params: &[&[u8]] = params_buf.as_deref().unwrap_or(&[]);
        Some(super::h26x::frame_len(au.nals, params))
    }

    pub(super) fn visit(
        &self,
        format: super::FrameFormat,
        visitor: &mut impl FnMut(&[u8]),
    ) -> bool {
        let Some(au) = self.au.as_ref() else {
            return false;
        };
        let params_buf = self.prepend_params(format);
        let params: &[&[u8]] = params_buf.as_deref().unwrap_or(&[]);
        super::h26x::visit_frame(
            au.nals,
            au.pieces,
            au.buf,
            params,
            format.h26x_framing,
            visitor,
        );
        true
    }

    pub(super) fn build(&mut self, format: super::FrameFormat) -> Option<Vec<u8>> {
        let len = self.data_len(format)?;
        let mut data = Vec::with_capacity(len);
        self.visit(format, &mut |chunk| data.extend_from_slice(chunk));
        debug_assert_eq!(len, data.len());
        self.au = None;
        Some(data)
    }
}

/// Returns true if we allow the given NAL unit type to end an access unit.
///
/// We specifically prohibit this for the SPS, PPS, and SEI. Some cameras
/// incorrectly set the RTP marker bit and/or change the timestamp after these.
fn can_end_au(nal_unit_type: UnitType) -> bool {
    // H.264 section 7.4.1.2.3 specifies that SPS, PPS, and SEI NAL units
    // must precede the primary coded picture within an access unit. If any of
    // these appear after the last VCL NAL unit, they signal the start of a
    // new access unit rather than ending the current one. An access unit
    // containing only these non-VCL NAL types (with no VCL NAL) is not a
    // valid picture.
    !matches!(
        nal_unit_type,
        UnitType::SeqParameterSet | UnitType::PicParameterSet | UnitType::SEI
    )
}

#[derive(Clone, Debug)]
struct InternalParameters {
    /// The parameters presented: those of the active sets in `in_band`, or an
    /// override set via [`VideoFrameStart::set_parameters`].
    generic_parameters: VideoParameters,

    /// Every parameter set received in-band (or via `sprop-parameter-sets`,
    /// or out of band), by key: SPSs without trailing data, PPSs as
    /// received. A decoder keeps them all; each picture's PPS chooses among
    /// them.
    in_band: SetTable,

    /// The id of the active SPS within `in_band`.
    active_sps: u32,

    seen_extra_trailing_data: bool,

    /// Every SPS and PPS in `in_band` that parses, for parsing slice headers.
    /// See `Analyzer::slice_info`.
    slice_ctx: Option<std::sync::Arc<h264_reader::Context>>,

    /// If `generic_parameters` is an override, the in-band parameters it
    /// replaced. The override lasts until the in-band parameters change;
    /// repeats of those it replaced, or changes to inactive sets, don't undo
    /// it.
    in_band_parameters: Option<Box<VideoParameters>>,
}

/// Parameters set via [`VideoFrameStart::set_parameters`], not yet committed.
#[derive(Debug)]
struct ParametersOverride(Box<VideoParameters>);

impl super::events::ParametersOverrideSlot for Option<ParametersOverride> {
    fn parameters(&self) -> Option<&VideoParameters> {
        self.as_ref().map(|o| &*o.0)
    }

    fn set(&mut self, parameters: &VideoParameters) -> Result<(), super::Error> {
        if !parameters.is_for(super::VideoCodec::H264) {
            return Err(super::Error::invalid(
                "parameters aren't for an H.264 stream",
            ));
        }
        *self = Some(ParametersOverride(Box::new(parameters.clone())));
        Ok(())
    }
}

impl ParametersOverride {
    /// Returns the parameters to use in place of `old`, keeping the in-band
    /// parameter sets `old` represents so that repeats of them don't undo the
    /// override.
    fn commit(self, old: Option<&InternalParameters>) -> InternalParameters {
        let mut new = match old {
            Some(old) => old.clone(),
            None => InternalParameters::from_sets(self.0.parameter_sets(), false)
                .expect("VideoParameters' sets are valid"),
        };
        if new.in_band_parameters.is_none() {
            new.in_band_parameters = Some(Box::new(new.generic_parameters.clone()));
        }
        new.generic_parameters = *self.0;
        new
    }
}

/// Returns a parameter set's key and referent.
fn keyed_set(nal: &[u8]) -> Result<KeyedSet, String> {
    let (key, refers_to) = nal_set_key(nal)?;
    Ok(KeyedSet {
        key,
        refers_to,
        nal: Bytes::copy_from_slice(nal),
    })
}

/// Returns a parameter set NAL unit's key and the id of the set it refers
/// to, without copying it.
fn nal_set_key(nal: &[u8]) -> Result<(SetKey, u32), String> {
    let hex = crate::hex::LimitedHex::new(nal, 64);
    let (&hdr, body) = nal.split_first().ok_or("empty NAL unit")?;
    let kind = match hdr & 0b1_1111 {
        7 => SetKind::Sps,
        8 => SetKind::Pps,
        _ => return Err(format!("not a parameter set: {hex}")),
    };
    let r = h264_reader::rbsp::BitReader::new(h264_reader::rbsp::ByteReader::without_skip(body));
    set_key(kind, r).map_err(|e| format!("{e}: {hex}"))
}

/// Returns a parameter set's key and the id of the set it refers to (a
/// PPS's SPS; 0 for an SPS), from its RBSP.
fn set_key(kind: SetKind, mut r: impl h264_reader::rbsp::BitRead) -> Result<(SetKey, u32), String> {
    let bad = |e| format!("can't parse {kind:?} id: {e:?}");
    let (id, refers_to) = match kind {
        SetKind::Sps => {
            r.skip(24, "profile_idc, constraint flags, level_idc")
                .map_err(bad)?;
            (r.read_ue("seq_parameter_set_id").map_err(bad)?, 0)
        }
        _ => (
            r.read_ue("pic_parameter_set_id").map_err(bad)?,
            r.read_ue("seq_parameter_set_id").map_err(bad)?,
        ),
    };
    if (kind == SetKind::Sps && id > 31) || id > 255 || refers_to > 31 {
        return Err(format!("{kind:?} ids out of range"));
    }
    Ok((SetKey { kind, id }, refers_to))
}

/// A parsed SPS, with its RBSP and its canonical form; see
/// [`super::h26x::canonical_nal`].
struct ParsedSps {
    sps: SeqParameterSet,
    rbsp: Vec<u8>,
    canonical: Bytes,
    has_extra_trailing_data: bool,
}

fn parse_sps(nal: &[u8]) -> Result<ParsedSps, String> {
    let rbsp = h264_reader::rbsp::decode_nal(nal)
        .map_err(|_| "bad sps")?
        .into_owned();
    if rbsp.len() < 5 {
        return Err("bad sps".into());
    }
    let mut end = RbspEnd::default();
    let hex = crate::hex::LimitedHex::new(nal, 256);
    let sps = SeqParameterSet::from_bits(TolerantBitReader::new(
        h264_reader::rbsp::BitReader::new(&*rbsp),
        &mut end,
    ))
    .map_err(|e| format!("Bad SPS {hex}: {e:?}"))?;
    debug!(sps = %hex, "parsed SPS: {:#?}", sps);

    // Drop any trailing data, so that repetitions of the SPS which differ
    // only in trailing data are recognized as the same. The H.264 SPS
    // syntax has no `more_rbsp_data()`, so this doesn't change its
    // meaning. The PPS syntax does, so PPSs are left as is.
    let canonical = Bytes::copy_from_slice(&super::h26x::canonical_nal(nal, 1, &end));
    Ok(ParsedSps {
        sps,
        rbsp,
        canonical,
        has_extra_trailing_data: end.has_extra_trailing_data,
    })
}

impl InternalParameters {
    fn parse_format_specific_params(format_specific_params: &str) -> Result<Self, String> {
        let mut sprop_parameter_sets = None;
        for (attr, value) in FmtpParser::new(format_specific_params) {
            if attr == "sprop-parameter-sets" {
                sprop_parameter_sets = Some(value);
            }
        }
        let sprop_parameter_sets = sprop_parameter_sets
            .ok_or_else(|| "no sprop-parameter-sets in H.264 format-specific-params".to_string())?;

        let mut sets = Vec::new();
        let mut nal_fn = |nal: Bytes| -> Result<(), String> {
            if nal.is_empty() {
                return Ok(()); // shouldn't happen by `process_annex_b` guarantee but whatever.
            }
            sets.push(keyed_set(&nal).map_err(|e| format!("bad sprop-parameter-sets: {e}"))?);
            Ok(())
        };

        for part in sprop_parameter_sets.split(',') {
            // Each part is supposed to be a single NAL. But some cameras at least have an Annex B
            // start code as a prefix or suffix. It's not *vital* to support this given that such
            // cameras generally repeat the parameters in-band, but it's nice to
            // get the parameters as early as possible. And we already have the `process_annex_b`
            // logic sitting around to support cameras that use Annex B
            // sequences within RTP payloads.
            let part = base64::engine::general_purpose::STANDARD
                .decode(part)
                .map_err(|_| {
                    format!("bad sprop-parameter-sets: invalid base64 encoding in NAL: {part}")
                })?;
            process_annex_b(part, &mut nal_fn)?;
        }
        let table = SetTable::from_distinct(sets).map_err(|k| {
            format!(
                "bad sprop-parameter-sets: multiple {:?}s with id {}",
                k.kind, k.id
            )
        })?;
        Self::from_table(table, None, false)
    }

    /// Returns parameters for the given sets, which must be exactly one SPS
    /// and one or more PPSs referring to it, with distinct ids.
    fn from_sets<'a>(
        sets: impl IntoIterator<Item = &'a [u8]>,
        seen_extra_trailing_data: bool,
    ) -> Result<Self, super::Error> {
        let sets = sets
            .into_iter()
            .map(keyed_set)
            .collect::<Result<Vec<_>, _>>()
            .map_err(super::Error::invalid)?;
        let count = |kind| sets.iter().filter(|s| s.key.kind == kind).count();
        if count(SetKind::Sps) != 1 || count(SetKind::Pps) == 0 {
            return Err(super::Error::invalid(
                "expected an SPS and one or more PPSs",
            ));
        }
        let table = SetTable::from_distinct(sets)
            .map_err(|k| super::Error::invalid(format!("multiple PPSs with id {}", k.id)))?;
        let p = Self::from_table(table, None, seen_extra_trailing_data)
            .map_err(super::Error::invalid)?;
        if p.in_band.iter().count() != p.generic_parameters.parameter_sets().count() {
            return Err(super::Error::invalid("PPS refers to an SPS not supplied"));
        }
        Ok(p)
    }

    /// Returns parameters for `in_band`, with SPS `active_sps` (or else
    /// [`SetTable::default_sps`]) active.
    fn from_table(
        in_band: SetTable,
        active_sps: Option<u32>,
        mut seen_extra_trailing_data: bool,
    ) -> Result<Self, String> {
        // Store SPSs without trailing data; see `parse_sps`. Sets which don't
        // parse are kept as is; they're an error only if active.
        let mut canonical = SetTable::default();
        let mut parsed_spss = Vec::new();
        for set in in_band.iter() {
            let mut set = set.clone();
            if set.key.kind == SetKind::Sps
                && let Ok(p) = parse_sps(&set.nal)
            {
                if p.has_extra_trailing_data && !seen_extra_trailing_data {
                    tracing::warn!(
                        sps = %crate::hex::LimitedHex::new(&set.nal, 256),
                        "Ignoring trailing data in SPS; \
                         will not log about trailing data again for this stream."
                    );
                    seen_extra_trailing_data = true;
                }
                set.nal = p.canonical.clone();
                parsed_spss.push((set.key.id, p));
            }
            canonical.insert(set);
        }
        let in_band = canonical;
        let active_sps = active_sps
            .or_else(|| in_band.default_sps())
            .ok_or("no SPS")?;
        let sps_set = in_band
            .get(SetKey {
                kind: SetKind::Sps,
                id: active_sps,
            })
            .ok_or_else(|| format!("no SPS with id {active_sps}"))?;
        let sps = match parsed_spss.iter().find(|(id, _)| *id == active_sps) {
            Some((_, p)) => p,
            None => return Err(parse_sps(&sps_set.nal).err().unwrap_or_default()),
        };
        let sps_nal = &sps.canonical[..];
        let pps_nals: Vec<&[u8]> = in_band.ppss_of(active_sps).map(|s| &s.nal[..]).collect();
        if pps_nals.is_empty() {
            return Err(format!("no PPS refers to SPS {active_sps}"));
        }

        let rfc6381_codec = format!(
            "avc1.{:02X}{:02X}{:02X}",
            sps.rbsp[0], sps.rbsp[1], sps.rbsp[2]
        );
        let all_pixel_dimensions = Self::all_pixel_dimensions(&sps.sps)
            .map_err(|e| format!("SPS has invalid pixel dimensions: {e:?}"))?;

        // Create the AVCDecoderConfiguration, ISO/IEC 14496-15 section 5.2.4.1.
        // The beginning of the AVCDecoderConfiguration takes a few values from
        // the SPS (ISO/IEC 14496-10 section 7.3.2.1.1).
        let mut buf = BytesMut::new();
        buf.put_u8(1); // configurationVersion
        buf.extend(&sps.rbsp[0..=2]); // profile_idc . AVCProfileIndication
        // ...misc bits... . profile_compatibility
        // level_idc . AVCLevelIndication

        // Hardcode lengthSizeMinusOne to 3, matching 4-byte lengths.
        buf.put_u8(0xff);

        let mut ranges = Vec::with_capacity(1 + pps_nals.len());
        let mut put_nal = |buf: &mut BytesMut, nal: &[u8]| -> Result<(), String> {
            let len = u16::try_from(nal.len())
                .map_err(|_| format!("{}-byte NAL must fit in u16", nal.len()))?;
            buf.put_u16(len);
            let start = buf.len();
            buf.extend_from_slice(nal);
            ranges.push(start..buf.len());
            Ok(())
        };

        // A reserved 0b111 + a 5-bit # of SPSs: only the active one.
        buf.put_u8(0xe1);
        put_nal(&mut buf, sps_nal)?;
        buf.put_u8(u8::try_from(pps_nals.len()).map_err(|_| "more than 255 PPSs".to_owned())?);
        for nal in &pps_nals {
            put_nal(&mut buf, nal)?;
        }
        let decoder_config_record = buf.freeze();
        let sets: Box<[Bytes]> = ranges
            .into_iter()
            .map(|r| decoder_config_record.slice(r))
            .collect();

        let (pixel_aspect_ratio, frame_rate);
        match sps.sps.vui_parameters {
            Some(ref vui) => {
                pixel_aspect_ratio = vui
                    .aspect_ratio_info
                    .as_ref()
                    .and_then(|a| a.clone().get())
                    .map(|(h, v)| (u32::from(h), (u32::from(v))));

                // TODO: study H.264, (E-34). This quick'n'dirty calculation isn't always right.
                frame_rate = vui.timing_info.as_ref().and_then(|t| {
                    t.num_units_in_tick
                        .checked_mul(2)
                        .map(|doubled| (doubled, t.time_scale))
                });
            }
            None => {
                pixel_aspect_ratio = None;
                frame_rate = None;
            }
        }
        let set_refs: Vec<&[u8]> = sets.iter().map(|s| &s[..]).collect();
        let slice_ctx = Self::slice_ctx(&in_band, parsed_spss);
        Ok(InternalParameters {
            generic_parameters: VideoParameters::new(
                super::VideoCodec::H264,
                rfc6381_codec,
                all_pixel_dimensions,
                pixel_aspect_ratio,
                frame_rate,
                &decoder_config_record,
                &set_refs,
            ),
            in_band,
            active_sps,
            seen_extra_trailing_data,
            slice_ctx,
            in_band_parameters: None,
        })
    }

    /// Returns a context for parsing slice headers, with every SPS and PPS
    /// that parses, or `None` if none of the PPSs do. Failure is logged but
    /// otherwise tolerated, as slice headers are only needed to detect
    /// leading pictures; see [`VideoFrameStart::is_rasl`].
    fn slice_ctx(
        in_band: &SetTable,
        spss: Vec<(u32, ParsedSps)>,
    ) -> Option<std::sync::Arc<h264_reader::Context>> {
        let mut ctx = h264_reader::Context::new();
        for (_, p) in spss {
            ctx.put_seq_param_set(p.sps);
        }
        let mut any = false;
        for set in in_band.iter().filter(|s| s.key.kind == SetKind::Pps) {
            let pps_hex = crate::hex::LimitedHex::new(&set.nal, 256);
            let pps_rbsp = match h264_reader::rbsp::decode_nal(&set.nal) {
                Ok(r) => r,
                Err(e) => {
                    debug!(pps = %pps_hex, error = %e, "Can't decode PPS");
                    continue;
                }
            };
            let mut end = RbspEnd::default();
            match h264_reader::nal::pps::PicParameterSet::from_bits(
                &ctx,
                TolerantBitReader::new(h264_reader::rbsp::BitReader::new(&*pps_rbsp), &mut end),
            ) {
                Ok(pps) => {
                    ctx.put_pic_param_set(pps);
                    any = true;
                }
                Err(e) => debug!(
                    pps = %pps_hex,
                    error = ?e,
                    "Can't parse PPS; won't detect leading pictures"
                ),
            }
        }
        any.then(|| std::sync::Arc::new(ctx))
    }

    /// Keeps `old`'s override, if any, unless the in-band parameters it
    /// replaced have changed.
    fn carry_override(&mut self, old: Option<&InternalParameters>) {
        if let Some(in_band) = old.and_then(|o| o.in_band_parameters.as_ref())
            && **in_band == self.generic_parameters
        {
            self.generic_parameters = old.expect("in_band is from old").generic_parameters.clone();
            self.in_band_parameters = Some(in_band.clone());
        }
    }

    /// Returns the in-band parameter set with the given key, if any.
    fn in_band_set(&self, key: SetKey) -> Option<&[u8]> {
        self.in_band.get(key).map(|s| &s.nal[..])
    }

    /// Returns the SPS PPS `pps_id` refers to, if it's known.
    fn sps_of_pps(&self, pps_id: u32) -> Option<u32> {
        self.in_band
            .get(SetKey {
                kind: SetKind::Pps,
                id: pps_id,
            })
            .map(|s| s.refers_to)
    }

    /// Returns true if `in_band` has more than one SPS, so that each
    /// picture's PPS must be checked for which is active.
    fn has_several_spss(&self) -> bool {
        self.in_band
            .iter()
            .filter(|s| s.key.kind == SetKind::Sps)
            .nth(1)
            .is_some()
    }

    // XXX: copy'n'pasted'n'modified from `h264-reader`.
    fn all_pixel_dimensions(sps: &SeqParameterSet) -> Result<AllPixelDimensions, SpsError> {
        let coded_width: u16 = sps
            .pic_width_in_mbs_minus1
            .checked_add(1)
            .and_then(|w| w.checked_mul(16))
            .and_then(|w| w.try_into().ok())
            .ok_or(SpsError::FieldValueTooLarge {
                name: "pic_width_in_mbs_minus1",
                value: sps.pic_width_in_mbs_minus1,
            })?;
        use h264_reader::nal::sps::{ChromaFormat, FrameMbsFlags};
        let mul = match sps.frame_mbs_flags {
            FrameMbsFlags::Fields { .. } => 2,
            FrameMbsFlags::Frames => 1,
        };
        let vsub = if sps.chroma_info.chroma_format == ChromaFormat::YUV420 {
            1
        } else {
            0
        };
        let hsub = if sps.chroma_info.chroma_format == ChromaFormat::YUV420
            || sps.chroma_info.chroma_format == ChromaFormat::YUV422
        {
            1
        } else {
            0
        };

        let step_x = 1 << hsub;
        let step_y = mul << vsub;

        let coded_height: u16 = (sps.pic_height_in_map_units_minus1 + 1)
            .checked_mul(mul * 16)
            .and_then(|h| h.try_into().ok())
            .ok_or(SpsError::FieldValueTooLarge {
                name: "pic_height_in_map_units_minus1",
                value: sps.pic_height_in_map_units_minus1,
            })?;
        let coded = (coded_width, coded_height);
        if let Some(ref crop) = sps.frame_cropping {
            let left_offset = crop
                .left_offset
                .checked_mul(step_x)
                .and_then(|o| o.try_into().ok())
                .ok_or(SpsError::FieldValueTooLarge {
                    name: "left_offset",
                    value: crop.left_offset,
                })?;
            let right_offset = crop
                .right_offset
                .checked_mul(step_x)
                .and_then(|o| o.try_into().ok())
                .ok_or(SpsError::FieldValueTooLarge {
                    name: "right_offset",
                    value: crop.right_offset,
                })?;
            let top_offset = crop
                .top_offset
                .checked_mul(step_y)
                .and_then(|o| o.try_into().ok())
                .ok_or(SpsError::FieldValueTooLarge {
                    name: "top_offset",
                    value: crop.top_offset,
                })?;
            let bottom_offset = crop
                .bottom_offset
                .checked_mul(step_y)
                .and_then(|o| o.try_into().ok())
                .ok_or(SpsError::FieldValueTooLarge {
                    name: "bottom_offset",
                    value: crop.bottom_offset,
                })?;
            let display_width = coded_width
                .checked_sub(left_offset)
                .and_then(|w| w.checked_sub(right_offset));
            let display_height = coded_height
                .checked_sub(top_offset)
                .and_then(|w| w.checked_sub(bottom_offset));
            if let (Some(display_width), Some(display_height)) = (display_width, display_height) {
                Ok(AllPixelDimensions {
                    display: (display_width, display_height),
                    coded,
                })
            } else {
                Err(SpsError::CroppingError(crop.clone()))
            }
        } else {
            Ok(AllPixelDimensions {
                display: coded,
                coded,
            })
        }
    }
}

/// Packetizes H.264 NAL units per RFC 6184 packetization mode 1.
///
/// Emits single NAL unit packets, STAP-A aggregation packets (if enabled),
/// and FU-A fragments. See [`crate::codec::VideoPacketizer`].
#[cfg(feature = "unstable-send")]
pub(crate) type Packetizer = super::h26x::packetizer::Packetizer<PacketizeCodec>;

#[cfg(feature = "unstable-send")]
#[derive(Debug)]
pub(crate) enum PacketizeCodec {}

#[cfg(feature = "unstable-send")]
impl super::h26x::packetizer::Codec for PacketizeCodec {
    type Header = [u8; 1];
    type FuHeader = [u8; 2];
    fn tolerates_trailing_data(kind: SetKind) -> bool {
        kind == SetKind::Sps
    }

    fn accepts(parameters: &VideoParameters) -> bool {
        parameters.is_for(super::VideoCodec::H264)
    }

    fn parameters(sets: &[&[u8]]) -> Result<VideoParameters, super::Error> {
        parameters_from_sets(sets)
    }

    fn payload_format(parameters: &VideoParameters) -> super::PayloadFormat {
        let e = &base64::engine::general_purpose::STANDARD;
        let profile_level_id = parameters
            .rfc6381_codec()
            .strip_prefix("avc1.")
            .expect("H.264 codec string starts with avc1.");
        let sprop = parameters
            .parameter_sets()
            .map(|s| e.encode(s))
            .collect::<Vec<_>>()
            .join(",");
        super::PayloadFormat::new("video", "H264", 90_000).with_fmtp(format!(
            "packetization-mode=1;profile-level-id={profile_level_id};sprop-parameter-sets={sprop}",
        ))
    }

    fn set_key(nal: &[u8]) -> Result<(SetKey, u32), String> {
        nal_set_key(nal)
    }

    fn set_kind([hdr]: [u8; 1]) -> Option<SetKind> {
        match unit_type(hdr) {
            UnitType::SeqParameterSet => Some(SetKind::Sps),
            UnitType::PicParameterSet => Some(SetKind::Pps),
            _ => None,
        }
    }

    /// Type 0 is unspecified by H.264, and types 24–31 are unspecified by
    /// H.264 and used by RFC 6184 for aggregation and fragmentation packets.
    fn invalid_header([hdr]: [u8; 1]) -> Option<&'static str> {
        (!matches!(hdr & 0b1_1111, 1..=23)).then_some("invalid type")
    }

    /// Per RFC 6184 section 5.7.1, the F bit is the OR of the aggregated NALs'
    /// F bits, and the NRI is the maximum of their NRIs.
    fn aggregation_header([a]: [u8; 1], [b]: [u8; 1]) -> [u8; 1] {
        let f = (a | b) & 0b1000_0000;
        let nri = (a & 0b0110_0000).max(b & 0b0110_0000);
        [f | nri | 24]
    }

    fn fu_header([hdr]: [u8; 1], start: bool, end: bool) -> [u8; 2] {
        [
            (hdr & 0b1110_0000) | 28,
            u8::from(start) << 7 | u8::from(end) << 6 | (hdr & 0b1_1111),
        ]
    }

    fn is_vcl([hdr]: [u8; 1]) -> bool {
        matches!(
            unit_type(hdr),
            UnitType::SliceLayerWithoutPartitioningNonIdr
                | UnitType::SliceDataPartitionALayer
                | UnitType::SliceDataPartitionBLayer
                | UnitType::SliceDataPartitionCLayer
                | UnitType::SliceLayerWithoutPartitioningIdr
        )
    }

    fn is_access_unit_delimiter([hdr]: [u8; 1]) -> bool {
        unit_type(hdr) == UnitType::AccessUnitDelimiter
    }

    fn is_filler([hdr]: [u8; 1]) -> bool {
        unit_type(hdr) == UnitType::FillerData
    }

    fn ends_sequence([hdr]: [u8; 1]) -> bool {
        matches!(unit_type(hdr), UnitType::EndOfSeq | UnitType::EndOfStream)
    }

    /// With `nal_ref_idc` 0, as section 7.4.1 requires.
    fn filler_header(_vcl: Option<[u8; 1]>) -> [u8; 1] {
        [UnitType::FillerData.id()]
    }
}

/// Returns the type of a NAL with the given header.
///
/// Unlike [`NalHeader::new`], this tolerates the `forbidden_zero_bit`, which
/// the packetizer sets on NALs it truncates.
#[cfg(feature = "unstable-send")]
fn unit_type(hdr: u8) -> UnitType {
    UnitType::for_id(hdr & 0b1_1111).expect("5-bit type is in range")
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroU32;

    use bytes::Bytes;

    use crate::buf::MarkBuf;
    use crate::codec::testutil::Item;
    use crate::rtp::ReceivedPacketRef;
    use crate::testutil::TestPacket;
    use crate::testutil::{assert_eq_hex, assert_eq_hexes, init_logging};

    use super::*;

    #[test]
    fn depacketize() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = super::Depacketizer::new(90_000, Some("packetization-mode=1;profile-level-id=64001E;sprop-parameter-sets=Z2QAHqwsaoLA9puCgIKgAAADACAAAAMD0IAA,aO4xshsA")).unwrap();
        d.set_frame_format(crate::codec::FrameFormat {
            parameter_set_insertion: crate::codec::ParameterSetInsertion::Never,
            ..crate::codec::FrameFormat::TEST
        });
        let timestamp = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        {
            let pkt = TestPacket {
                // plain SEI packet.
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 0,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, b"\x06plain".iter().copied());
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // STAP-A packet.
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 1,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x18\x00\x09\x06stap-a 1\x00\x09\x06stap-a 2");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // FU-A packet (non-IDR slice, type 1), start.
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 2,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x7c\x81fu-a start, ");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // FU-A packet, middle.
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 3,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x7c\x01fu-a middle, ");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // FU-A packet, end.
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 4,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x7c\x41fu-a end");
            d.push_collect(&pkt);
        }
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            _ => panic!(),
        };
        assert_eq_hex!(
            frame.data(),
            b"\x00\x00\x00\x06\x06plain\
                     \x00\x00\x00\x09\x06stap-a 1\
                     \x00\x00\x00\x09\x06stap-a 2\
                     \x00\x00\x00\x22\x61fu-a start, fu-a middle, fu-a end"
        );
        assert!(!d.seen_inconsistent_fu_a_nal_hdr);
    }

    /// Test depacketizing when reserved bit is set on FU-A header.
    /// Longse CMSEKL800 on
    /// firmware KL8_1ND_BVD0L1A0T0Q0_A00038268_V2.0.10.241016_R2
    /// has been found to set this bit - however the resulting
    /// frame is fine.
    #[test]
    fn depacketize_reserved_bit_set() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = super::Depacketizer::new(90_000, Some("packetization-mode=1;profile-level-id=64001E;sprop-parameter-sets=Z2QAHqwsaoLA9puCgIKgAAADACAAAAMD0IAA,aO4xshsA")).unwrap();
        d.set_frame_format(crate::codec::FrameFormat {
            parameter_set_insertion: crate::codec::ParameterSetInsertion::Never,
            ..crate::codec::FrameFormat::TEST
        });
        let timestamp = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        {
            let pkt = TestPacket {
                // FU-A packet (non-IDR slice, type 1, reserved bit set), start.
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 2,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x7c\xa1fu-a start, ");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // FU-A packet, middle.
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 3,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x7c\x21fu-a middle, ");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // FU-A packet, end.
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 4,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x7c\x61fu-a end");
            d.push_collect(&pkt);
        }
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            _ => panic!(),
        };
        assert_eq_hex!(
            frame.data(),
            b"\x00\x00\x00\x22\x61fu-a start, fu-a middle, fu-a end"
        );
    }

    /// Test bad framing at the start of stream from a Reolink RLC-822A
    /// Reolink RLC-822A (IPC_523128M8MP) running firmware v3.0.0.177_21012101:
    /// suppress incorrect access unit changes after the SPS and PPS.
    #[test]
    fn depacketize_reolink_bad_framing_at_start() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = super::Depacketizer::new(90_000, Some("packetization-mode=1;profile-level-id=640033;sprop-parameter-sets=Z2QAM6wVFKCgL/lQ,aO48sA==")).unwrap();
        let ts1 = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        let ts2 = crate::Timestamp {
            timestamp: 1,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        {
            let pkt = TestPacket {
                // SPS with (incorrect) mark
                ctx: crate::PacketContext::dummy(),
                timestamp: ts1,
                ssrc: 0,
                sequence_number: 0,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(
                &mut buf,
                *b"\x67\x64\x00\x33\xac\x15\x14\xa0\xa0\x2f\xf9\x50",
            );
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // PPS
                ctx: crate::PacketContext::dummy(),
                timestamp: ts1,
                ssrc: 0,
                sequence_number: 1,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x68\xee\x3c\xb0");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // Slice layer without partitioning IDR.
                // This has a different timestamp than the SPS and PPS, even though
                // RFC 6184 section 5.1 says that "the timestamp must match that of
                // the primary coded picture of the access unit and that the marker
                // bit can only be set on the final packet of the access unit.""
                ctx: crate::PacketContext::dummy(),
                timestamp: ts2,
                ssrc: 0,
                sequence_number: 2,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x65slice");
            d.push_collect(&pkt);
        }
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            o => panic!("unexpected pull result {o:#?}"),
        };
        assert_eq_hex!(
            frame.data(),
            b"\x00\x00\x00\x0C\x67\x64\x00\x33\xac\x15\x14\xa0\xa0\x2f\xf9\x50\
              \x00\x00\x00\x04\x68\xee\x3c\xb0\
              \x00\x00\x00\x06\x65slice"
        );
        assert_eq!(frame.timestamp, ts2); // use the timestamp from the video frame.
    }

    /// Test bad framing at a GOP boundary in a stream from a Reolink RLC-822A
    /// Reolink RLC-822A (IPC_523128M8MP) running firmware v3.0.0.177_21012101:
    /// suppress incorrect access unit changes after the SPS and PPS.
    #[test]
    fn depacketize_reolink_gop_boundary() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = super::Depacketizer::new(90_000, Some("packetization-mode=1;profile-level-id=640033;sprop-parameter-sets=Z2QAM6wVFKCgL/lQ,aO48sA==")).unwrap();
        let ts1 = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        let ts2 = crate::Timestamp {
            timestamp: 1,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        {
            let pkt = TestPacket {
                // Slice layer without partitioning non-IDR, representing the
                // last frame of the previous GOP.
                ctx: crate::PacketContext::dummy(),
                timestamp: ts1,
                ssrc: 0,
                sequence_number: 0,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x01slice");
            d.push_collect(&pkt);
        }
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            o => panic!("unexpected pull result {o:#?}"),
        };
        assert_eq_hex!(frame.data(), b"\x00\x00\x00\x06\x01slice");
        assert_eq!(frame.timestamp, ts1);
        {
            let pkt = TestPacket {
                // SPS with (incorrect) timestamp matching last frame.
                ctx: crate::PacketContext::dummy(),
                timestamp: ts1,
                ssrc: 0,
                sequence_number: 1,
                loss: 0,
                mark: false, // correctly has no mark, unlike first SPS in stream.
                payload_type: 0,
            }
            .write(
                &mut buf,
                *b"\x67\x64\x00\x33\xac\x15\x14\xa0\xa0\x2f\xf9\x50",
            );
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // PPS, again with timestamp matching last frame.
                ctx: crate::PacketContext::dummy(),
                timestamp: ts1,
                ssrc: 0,
                sequence_number: 2,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x68\xee\x3c\xb0");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // Slice layer without partitioning IDR. Now correct timestamp.
                ctx: crate::PacketContext::dummy(),
                timestamp: ts2,
                ssrc: 0,
                sequence_number: 3,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x65slice");
            d.push_collect(&pkt);
        }
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            o => panic!("unexpected pull result {o:#?}"),
        };
        assert_eq_hex!(
            frame.data(),
            b"\x00\x00\x00\x0C\x67\x64\x00\x33\xac\x15\x14\xa0\xa0\x2f\xf9\x50\
              \x00\x00\x00\x04\x68\xee\x3c\xb0\
              \x00\x00\x00\x06\x65slice"
        );
        assert_eq!(frame.timestamp, ts2); // use the timestamp from the video frame.
    }

    #[test]
    fn depacketize_parameter_change() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = super::Depacketizer::new(90_000, Some("a=fmtp:96 packetization-mode=1;profile-level-id=4d002a;sprop-parameter-sets=Z00AKp2oHgCJ+WbgICAoAAADAAgAAAMAfCA=,aO48gA==")).unwrap();
        match d.parameters() {
            Some(v) => {
                assert_eq!(v.pixel_dimensions(), (1920, 1080));
            }
            o => panic!("{o:?}"),
        }
        let timestamp = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        {
            let pkt = TestPacket { // new SPS.
            ctx: crate::PacketContext::dummy(),
            timestamp,
            ssrc: 0,
            sequence_number: 0,
            loss: 0,
            mark: false,
            payload_type: 0,
        }
            .write(&mut buf, *b"\x67\x4d\x40\x1e\x9a\x64\x05\x01\xef\xf3\x50\x10\x10\x14\x00\x00\x0f\xa0\x00\x01\x38\x80\x10");
            d.push_collect(&pkt)
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // same PPS again.
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 1,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x68\xee\x3c\x80");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // dummy slice NAL to end the AU.
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 2,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x65slice");
            d.push_collect(&pkt);
        }

        // By codec::Depacketizer::parameters's contract, it's unspecified what the depacketizer
        // parameters are set to between push and pull.

        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            o => panic!("unexpected pull result {o:#?}"),
        };

        // After pull, new_parameters and parameters() both reflect the change.
        assert!(frame.has_new_parameters);
        match d.parameters() {
            Some(v) => {
                assert_eq!(v.pixel_dimensions(), (640, 480));
            }
            _ => unreachable!(),
        }
    }

    /// A parameter change on a non-IDR frame is reported as loss until the
    /// next IDR, which presents it (and, per `ParameterSetInsertion`, inserts
    /// it).
    #[test]
    fn parameter_change_on_non_idr_is_loss() {
        use crate::codec::{FrameFormat, ParameterSetInsertion};
        init_logging();
        let new_sps = b"\x67\x4d\x40\x1e\x9a\x64\x05\x01\xef\xf3\x50\x10\x10\x14\x00\x00\x0f\xa0\x00\x01\x38\x80\x10";
        let pps = b"\x68\xee\x3c\x80";
        let slice = b"\x41slice";
        let idr = b"\x65slice";
        for (insertion, expect_params) in [
            (ParameterSetInsertion::EachKeyFrame, true),
            (ParameterSetInsertion::Never, false),
        ] {
            let mut buf = MarkBuf::new(65536);
            let mut d = super::Depacketizer::new(90_000, Some("a=fmtp:96 packetization-mode=1;profile-level-id=4d002a;sprop-parameter-sets=Z00AKp2oHgCJ+WbgICAoAAADAAgAAAMAfCA=,aO48gA==")).unwrap();
            d.set_frame_format(FrameFormat {
                parameter_set_insertion: insertion,
                ..FrameFormat::MP4
            });
            let mut push_frame = |seq: u16, nals: &[&[u8]]| {
                for (i, nal) in nals.iter().enumerate() {
                    let pkt = TestPacket {
                        ctx: crate::PacketContext::dummy(),
                        timestamp: crate::Timestamp {
                            timestamp: i64::from(seq),
                            clock_rate: NonZeroU32::new(90_000).unwrap(),
                            start: 0,
                        },
                        ssrc: 0,
                        sequence_number: seq + i as u16,
                        loss: 0,
                        mark: i == nals.len() - 1,
                        payload_type: 0,
                    }
                    .write(&mut buf, nal.iter().copied());
                    d.push_collect(&pkt);
                }
                d.pull()
            };
            let lost = |r: Option<Result<Item, String>>| match r {
                Some(Err(e)) => assert_eq!(e, "ParametersChangedMidGop"),
                o => panic!("expected loss, got {o:#?}"),
            };
            lost(push_frame(0, &[&new_sps[..], &pps[..], &slice[..]]));
            lost(push_frame(3, &[&slice[..]]));
            let frame = match push_frame(4, &[&idr[..]]) {
                Some(Ok(Item::Video(f))) => f,
                o => panic!("unexpected pull result {o:#?}"),
            };
            assert!(frame.has_new_parameters);
            assert!(frame.is_random_access_point());
            let mut expected = Vec::new();
            let nals: &[&[u8]] = if expect_params {
                &[&new_sps[..], &pps[..], &idr[..]]
            } else {
                &[&idr[..]]
            };
            for nal in nals {
                expected.extend_from_slice(&u32::try_from(nal.len()).unwrap().to_be_bytes());
                expected.extend_from_slice(nal);
            }
            assert_eq_hex!(frame.data(), &expected);
        }
    }

    /// Tests parsing empty parameters, which can for example happen with
    /// v4l2-rtspserver if the hardware hasn't given it a frame with the required data yet.
    /// (Mostly that it should not panic.)
    #[test]
    fn depacketize_empty() {
        init_logging();
        assert!(super::InternalParameters::parse_format_specific_params("").is_err());
        assert!(super::InternalParameters::parse_format_specific_params(" ").is_err());
    }

    /// RFC 6184 section 8.1 makes `sprop-parameter-sets` optional.
    #[test]
    fn fmtp_without_sprop() {
        init_logging();
        let d = super::Depacketizer::<crate::PacketContext>::new(
            90_000,
            Some("packetization-mode=1;profile-level-id=42e01f"),
        )
        .unwrap();
        assert!(d.parameters().is_none());
    }

    /// Tests parsing parameters from GW Security camera, which erroneously puts
    /// an Annex B NAL separator at the end of each of the `sprop-parameter-sets` NALs.
    #[test]
    fn gw_security_params() {
        init_logging();
        let p = super::InternalParameters::parse_format_specific_params(
            "packetization-mode=1;\
             profile-level-id=5046302;\
             sprop-parameter-sets=Z00AHpWoLQ9puAgICBAAAAAB,aO48gAAAAAE=",
        )
        .unwrap();
        assert_eq!(p.generic_parameters.rfc6381_codec(), "avc1.4D001E");
    }

    #[test]
    fn bad_format_specific_params() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        // These bad parameters are taken from a VStarcam camera. The sprop-parameter-sets
        // don't start with proper NAL headers. (They look almost like the raw RBSP of each
        // NAL plus extra trailing NUL bytes?)
        // https://github.com/scottlamb/retina/issues/42
        const BAD_PARAMS: &str = "packetization-mode=1;\
                                  profile-level-id=00f004;\
                                  sprop-parameter-sets=6QDwBE/LCAAAH0gAB1TgIAAAAAA=,AAAAAA==";
        super::InternalParameters::parse_format_specific_params(BAD_PARAMS).unwrap_err();

        // Creating a depacketizer should ignore (and log) the bad parameters.
        let mut d = super::Depacketizer::new(90_000, Some(BAD_PARAMS)).unwrap();
        assert!(d.parameters().is_none());

        // The stream should honor in-band parameters.
        let timestamp = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        {
            let pkt = TestPacket {
            // SPS
            ctx: crate::PacketContext::dummy(),
            timestamp,
            ssrc: 0,
            sequence_number: 0,
            loss: 0,
            mark: false,
            payload_type: 0,
        }
            .write(&mut buf, *b"\x67\x4d\x00\x28\xe9\x00\xf0\x04\x4f\xcb\x08\x00\x00\x1f\x48\x00\x07\x54\xe0\x20");
            d.push_collect(&pkt)
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // PPS
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 1,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x68\xea\x8f\x20");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // IDR slice
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 2,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x65idr slice");
            d.push_collect(&pkt);
        }
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            _ => panic!(),
        };
        assert!(frame.has_new_parameters);
        assert!(d.parameters().is_some());
    }

    /// Tests a stream with several PPSs, and a switch to another SPS.
    #[test]
    fn several_parameter_sets() {
        init_logging();
        use base64::Engine as _;
        let b64 = base64::engine::general_purpose::STANDARD;
        let hex = |s: &str| -> Vec<u8> {
            (0..s.len())
                .step_by(2)
                .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
                .collect()
        };
        let sps0 = hex("674d002a95a81e0089f9610000030001000003003284");
        let pps0 = hex("68ee3c80");
        // The same, with ids changed: PPS 1 (SPS 0); SPS 1; PPS 2 (SPS 1).
        let pps1 = hex("685b8f20");
        let sps1 = hex("674d002a456a0780227e5840000003004000000ca1");
        let pps2 = hex("686ae3c8");

        let p = crate::codec::VideoParameters::from_h264_parameter_sets([&pps1[..], &sps0, &pps0])
            .unwrap();
        assert_eq!(
            p.parameter_sets().collect::<Vec<_>>(),
            [&sps0[..], &pps0, &pps1]
        );
        let record = p.extra_data(crate::codec::FrameFormat::MP4);
        assert!(
            record.ends_with(&[&[2, 0, 4][..], &pps0, &[0, 4], &pps1].concat()),
            "avcC holds both PPSs: {record:02x?}"
        );
        #[cfg(feature = "unstable-send")]
        assert!(
            p.payload_format()
                .unwrap()
                .fmtp()
                .unwrap()
                .contains(&format!(
                    "sprop-parameter-sets={},{},{}",
                    b64.encode(&sps0),
                    b64.encode(&pps0),
                    b64.encode(&pps1)
                ))
        );
        for bad in [
            &[&sps0[..], &pps0, &pps0][..],    // two PPSs with id 0.
            &[&sps0[..], &sps1, &pps0, &pps2], // two SPSs.
            &[&sps0[..], &pps0, &pps2],        // PPS 2 refers to SPS 1.
        ] {
            crate::codec::VideoParameters::from_h264_parameter_sets(bad.iter().copied())
                .unwrap_err();
        }

        let sprop = format!(
            "packetization-mode=1;profile-level-id=4d002a;sprop-parameter-sets={},{},{}",
            b64.encode(&sps0),
            b64.encode(&pps0),
            b64.encode(&pps1),
        );
        let mut d = super::Depacketizer::new(90_000, Some(&sprop)).unwrap();
        assert_eq!(d.parameters(), Some(&p));

        // A slice header begins with `first_mb_in_slice`, `slice_type`, and
        // `pic_parameter_set_id`: ue(0) is `1`, ue(1) is `010`, ue(2) is `011`.
        let slice = |nal_type: u8, pps_id: u8| -> Vec<u8> {
            vec![nal_type, [0xe0, 0xd0, 0xd8][usize::from(pps_id)]]
        };
        let (idr, p_slice) = (0x65, 0x41);
        let mut buf = MarkBuf::new(65536);
        let mut seq = 0;
        let mut push_frame = |nals: &[&[u8]]| {
            for (i, nal) in nals.iter().enumerate() {
                let pkt = TestPacket {
                    ctx: crate::PacketContext::dummy(),
                    timestamp: crate::Timestamp {
                        timestamp: i64::from(seq) * 3000,
                        clock_rate: NonZeroU32::new(90_000).unwrap(),
                        start: 0,
                    },
                    ssrc: 0,
                    sequence_number: seq,
                    loss: 0,
                    mark: i == nals.len() - 1,
                    payload_type: 0,
                }
                .write(&mut buf, nal.iter().copied());
                d.push_collect(&pkt);
            }
            seq += 1;
            let frame = match d.pull() {
                Some(Ok(Item::Video(frame))) => frame,
                o => panic!("unexpected pull result {o:#?}"),
            };
            let sets = d.parameters().unwrap().parameter_sets().map(<[u8]>::to_vec);
            (frame.has_new_parameters, sets.collect::<Vec<_>>())
        };

        let want = vec![sps0.clone(), pps0.clone(), pps1.clone()];
        for (i, nals) in [
            &[&sps0[..], &pps0, &pps1, &slice(idr, 0)][..],
            &[&slice(p_slice, 1)],
            &[&slice(p_slice, 0)],
            &[&pps1, &slice(p_slice, 1)],
            &[&sps1, &pps2, &slice(p_slice, 0)],
        ]
        .iter()
        .enumerate()
        {
            assert_eq!(push_frame(nals), (false, want.clone()), "frame {i}");
        }
        assert_eq!(
            push_frame(&[&slice(idr, 2)]),
            (true, vec![sps1.clone(), pps2.clone()])
        );

        // Back to SPS 0, with the switching slice in a FU-A whose first
        // fragment ends before `pic_parameter_set_id`. (Its
        // `first_mb_in_slice` is ue(127): seven zeros, a one, and seven
        // bits.)
        assert_eq!(
            push_frame(&[&sps0, &pps0, &[0x7c, 0x85, 0x01], &[0x7c, 0x45, 0x01, 0xc0]]),
            (true, want)
        );
    }

    #[test]
    fn sps_with_extra_trailing_bytes() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        // https://github.com/scottlamb/retina/issues/102
        const PARAMS: &str = "packetization-mode=1;profile-level-id=640033";
        let mut d = super::Depacketizer::new(90_000, Some(PARAMS)).unwrap();
        assert!(d.parameters().is_none());

        // The stream should honor in-band parameters, even with an extra byte.
        let timestamp = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        {
            let pkt = TestPacket {
            // SPS
            ctx: crate::PacketContext::dummy(),
            timestamp,
            ssrc: 0,
            sequence_number: 0,
            loss: 0,
            mark: false,
            payload_type: 0,
        }
            .write(&mut buf, *b"\x67\x64\x00\x33\xac\x15\x14\xa0\xa0\x3d\xa1\x00\x00\x04\xf6\x00\x00\x63\x38\x04\x04");
            d.push_collect(&pkt)
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // PPS
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 1,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x68\xee\x3c\xb0");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // IDR slice
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 2,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x65idr slice");
            d.push_collect(&pkt);
        }
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            _ => panic!(),
        };
        assert!(frame.has_new_parameters);
        assert!(d.parameters().is_some());
    }

    /// In-band SPSs which differ only in trailing data are the same
    /// parameters, and the parameters hold the SPS without trailing data.
    #[test]
    fn sps_trailing_data_not_a_change() {
        init_logging();
        // As in `sps_with_extra_trailing_bytes`, without its extra byte.
        let sps =
            b"\x67\x64\x00\x33\xac\x15\x14\xa0\xa0\x3d\xa1\x00\x00\x04\xf6\x00\x00\x63\x38\x04";
        let pps = b"\x68\xee\x3c\xb0";
        let mut buf = MarkBuf::new(65536);
        let mut d =
            super::Depacketizer::new(90_000, Some("packetization-mode=1;profile-level-id=640033"))
                .unwrap();
        d.set_frame_format(crate::codec::FrameFormat {
            parameter_set_insertion: crate::codec::ParameterSetInsertion::EachKeyFrame,
            ..crate::codec::FrameFormat::MP4
        });
        let mut seq = 0;
        let mut push_frame = |in_band_sps: &[u8]| {
            let nals: [&[u8]; 3] = [in_band_sps, pps, b"\x65idr slice"];
            for (i, nal) in nals.iter().enumerate() {
                let pkt = TestPacket {
                    ctx: crate::PacketContext::dummy(),
                    timestamp: crate::Timestamp {
                        timestamp: i64::from(seq),
                        clock_rate: NonZeroU32::new(90_000).unwrap(),
                        start: 0,
                    },
                    ssrc: 0,
                    sequence_number: seq,
                    loss: 0,
                    mark: i == nals.len() - 1,
                    payload_type: 0,
                }
                .write(&mut buf, nal.iter().copied());
                seq += 1;
                d.push_collect(&pkt);
            }
            let frame = match d.pull() {
                Some(Ok(Item::Video(frame))) => frame,
                o => panic!("unexpected pull result {o:#?}"),
            };
            let params = d.parameters().unwrap();
            assert_eq!(
                params.parameter_sets().collect::<Vec<_>>(),
                [&sps[..], &pps[..]]
            );
            (frame.has_new_parameters, frame.data().to_vec())
        };

        // The first frame's parameters are new, and the SPS inserted into the frame has no
        // trailing data.
        let with_trailing = |trailing: &[u8]| -> Vec<u8> { [&sps[..], trailing].concat() };
        let (new, data) = push_frame(&with_trailing(b"\x04"));
        assert!(new);
        let mut expected = Vec::new();
        for nal in [&sps[..], &pps[..], b"\x65idr slice"] {
            expected.extend_from_slice(&u32::try_from(nal.len()).unwrap().to_be_bytes());
            expected.extend_from_slice(nal);
        }
        assert_eq_hex!(data, expected);

        // Later frames' differing trailing data (garbage, zeros, garbage in
        // the stop bit's byte, or none) isn't a change.
        let mut garbage_in_stop_byte = sps.to_vec();
        *garbage_in_stop_byte.last_mut().unwrap() = 0x07;
        for in_band_sps in [
            with_trailing(b"\x05\x06"),
            with_trailing(b"\x00\x00"),
            with_trailing(b""),
            with_trailing(b"\x00\x01"),
            garbage_in_stop_byte,
        ] {
            let (new, _) = push_frame(&in_band_sps);
            assert!(!new, "SPS {in_band_sps:02x?}");
        }
    }

    #[rustfmt::skip]
    static ANNEX_B_NALS: [u8; 44] = [
        // SPS
        0x67, 0x64, 0x00, 0x33, 0xac, 0x15, 0x14, 0xa0, 0xa0, 0x3d, 0xa1, 0x00, 0x00, 0x04, 0xf6,
        0x00, 0x00, 0x63, 0x38, 0x04,
        0x00, 0x00, 0x00, 0x01,
        // PPS
        0x68, 0xee, 0x3c, 0xb0, 0x00, 0x00, 0x01,
        // IDR slice
        0x65, b'i', b'd', b'r', b' ', b's', b'l', b'i', 0x00, 0x00, b'c', b'e', 0x00,
    ];

    // Expected frame data with inline SPS/PPS retained (default behavior).
    #[rustfmt::skip]
    static PREFIXED_NALS: [u8; 48] = [
        // SPS
        0x00, 0x00, 0x00, 0x14,
        0x67, 0x64, 0x00, 0x33, 0xac, 0x15, 0x14, 0xa0, 0xa0, 0x3d, 0xa1,
        0x00, 0x00, 0x04, 0xf6, 0x00, 0x00, 0x63, 0x38, 0x04,
        // PPS
        0x00, 0x00, 0x00, 0x04,
        0x68, 0xee, 0x3c, 0xb0,
        // IDR slice
        0x00, 0x00, 0x00, 0x0c,
        0x65, b'i', b'd', b'r', b' ', b's', b'l', b'i', 0x00, 0x00, b'c', b'e',
    ];

    // Expected frame data with inline SPS/PPS stripped (MP4 mode).
    #[rustfmt::skip]
    static PREFIXED_NALS_STRIPPED: [u8; 16] = [
        // IDR slice
        0x00, 0x00, 0x00, 0x0c,
        0x65, b'i', b'd', b'r', b' ', b's', b'l', b'i', 0x00, 0x00, b'c', b'e',
    ];

    // Expected frame data in SIMPLE mode (Annex B framing, SPS/PPS prepended on key frame).
    #[rustfmt::skip]
    static ANNEX_B_NALS_SIMPLE: [u8; 48] = [
        // SPS
        0x00, 0x00, 0x00, 0x01,
        0x67, 0x64, 0x00, 0x33, 0xac, 0x15, 0x14, 0xa0, 0xa0, 0x3d, 0xa1,
        0x00, 0x00, 0x04, 0xf6, 0x00, 0x00, 0x63, 0x38, 0x04,
        // PPS
        0x00, 0x00, 0x00, 0x01,
        0x68, 0xee, 0x3c, 0xb0,
        // IDR slice
        0x00, 0x00, 0x00, 0x01,
        0x65, b'i', b'd', b'r', b' ', b's', b'l', b'i', 0x00, 0x00, b'c', b'e',
    ];

    /// Tests that the depacketizer can handle Annex B separators in a "single-NAL" unit type.
    ///
    /// One bit of nuance here is that the Annex B separation has to happen *before* the
    /// `can_end_au` logic, as the initial NAL unit type is one that can not end a NAL.
    #[test]
    fn parse_annex_b_single_nal() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d =
            super::Depacketizer::new(90_000, Some("packetization-mode=1;profile-level-id=640033"))
                .unwrap();
        let timestamp = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        {
            let pkt = TestPacket {
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 0,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, ANNEX_B_NALS);
            d.push_collect(&pkt);
        }
        let Some(Ok(Item::Video(frame))) = d.pull() else {
            panic!();
        };
        assert_eq_hex!(frame.data(), &PREFIXED_NALS);
    }

    /// Tests that the depacketizer can handle Annex B separators in a FU-A unit,
    /// split across multiple packets.
    #[test]
    fn parse_annex_b_fu_a() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        for first_pkt_len in 2..ANNEX_B_NALS.len() - 1 {
            for middle_pkt_len in [0, 1, 2, 3] {
                if first_pkt_len + middle_pkt_len >= ANNEX_B_NALS.len() {
                    continue;
                }
                println!(
                    "first_pkt_len={}, middle_pkt_len={}, last_pkt_len={}",
                    first_pkt_len,
                    middle_pkt_len,
                    ANNEX_B_NALS.len() - first_pkt_len - middle_pkt_len
                );
                let mut d = super::Depacketizer::new(
                    90_000,
                    Some("packetization-mode=1;profile-level-id=640033"),
                )
                .unwrap();
                let timestamp = crate::Timestamp {
                    timestamp: 0,
                    clock_rate: NonZeroU32::new(90_000).unwrap(),
                    start: 0,
                };
                let mut first_pkt = Vec::with_capacity(first_pkt_len + 1);
                first_pkt.push((ANNEX_B_NALS[0] & 0b1110_0000) | 28); // FU-A indicator
                first_pkt.push((ANNEX_B_NALS[0] & 0b0001_1111) | 0b1000_0000); // start
                first_pkt.extend_from_slice(&ANNEX_B_NALS[1..first_pkt_len]);
                println!("  pushing first pkt");
                {
                    let pkt = TestPacket {
                        ctx: crate::PacketContext::dummy(),
                        timestamp,
                        ssrc: 0,
                        sequence_number: 0,
                        loss: 0,
                        mark: false,
                        payload_type: 0,
                    }
                    .write(&mut buf, first_pkt);
                    d.push_collect(&pkt);
                }
                assert_eq!(d.pull(), None);
                if middle_pkt_len > 0 {
                    let mut middle_pkt = Vec::with_capacity(middle_pkt_len + 2);
                    middle_pkt.push((ANNEX_B_NALS[0] & 0b1110_0000) | 28); // FU-A indicator
                    middle_pkt.push(ANNEX_B_NALS[0] & 0b0001_1111); // middle
                    middle_pkt.extend_from_slice(
                        &ANNEX_B_NALS[first_pkt_len..first_pkt_len + middle_pkt_len],
                    );
                    println!("  pushing middle pkt");
                    {
                        let pkt = TestPacket {
                            ctx: crate::PacketContext::dummy(),
                            timestamp,
                            ssrc: 0,
                            sequence_number: 1,
                            loss: 0,
                            mark: false,
                            payload_type: 0,
                        }
                        .write(&mut buf, middle_pkt);
                        d.push_collect(&pkt);
                    }
                    assert_eq!(d.pull(), None);
                }
                let mut last_pkt =
                    Vec::with_capacity(ANNEX_B_NALS.len() - first_pkt_len - middle_pkt_len + 2);
                last_pkt.push((ANNEX_B_NALS[0] & 0b1110_0000) | 28); // FU-A indicator
                last_pkt.push((ANNEX_B_NALS[0] & 0b0001_1111) | 0b0100_0000); // end
                last_pkt.extend_from_slice(&ANNEX_B_NALS[first_pkt_len + middle_pkt_len..]);
                println!("  pushing last pkt");
                {
                    let pkt = TestPacket {
                        ctx: crate::PacketContext::dummy(),
                        timestamp,
                        ssrc: 0,
                        sequence_number: 2,
                        loss: 0,
                        mark: true,
                        payload_type: 0,
                    }
                    .write(&mut buf, last_pkt);
                    d.push_collect(&pkt);
                }
                println!("  pulling");
                let Some(Ok(Item::Video(frame))) = d.pull() else {
                    panic!();
                };
                assert_eq_hex!(frame.data(), &PREFIXED_NALS);
            }
        }
    }

    /// Like `parse_annex_b_fu_a` but with a small ring buffer that forces
    /// fragment data to wrap around the ring boundary. This exercises the
    /// two-slice path in `add_nals` (via `buf.slices` returning
    /// non-empty `s2`), including trailing zero handling across the wrap.
    #[test]
    fn parse_annex_b_fu_a_ring_wrap() {
        init_logging();
        // 64 is the smallest power-of-two that fits ANNEX_B_NALS (44 bytes)
        // plus FU-A overhead. We try all wrap offsets so that the ring
        // boundary falls at every possible position within the data.
        for wrap_offset in 1..ANNEX_B_NALS.len() {
            for first_pkt_len in 2..ANNEX_B_NALS.len() - 1 {
                let mut buf = MarkBuf::new(64);
                // Advance the write position so that FU-A data will wrap.
                // Write `wrap_offset` bytes of dummy data, then advance
                // unparsed past it so reclaim can free it.
                let fill = 64 - wrap_offset;
                buf.extend(&vec![0xAA; fill]);
                buf.advance_unparsed(buf.end());
                // Now the next write starts at position `fill` in the
                // 64-byte ring, so after `wrap_offset` bytes it wraps.

                let mut d = super::Depacketizer::new(
                    90_000,
                    Some("packetization-mode=1;profile-level-id=640033"),
                )
                .unwrap();
                let timestamp = crate::Timestamp {
                    timestamp: 0,
                    clock_rate: NonZeroU32::new(90_000).unwrap(),
                    start: 0,
                };
                let mut first_pkt = Vec::with_capacity(first_pkt_len + 2);
                first_pkt.push((ANNEX_B_NALS[0] & 0b1110_0000) | 28);
                first_pkt.push((ANNEX_B_NALS[0] & 0b0001_1111) | 0b1000_0000);
                first_pkt.extend_from_slice(&ANNEX_B_NALS[1..first_pkt_len]);
                {
                    let pkt = TestPacket {
                        ctx: crate::PacketContext::dummy(),
                        timestamp,
                        ssrc: 0,
                        sequence_number: 0,
                        loss: 0,
                        mark: false,
                        payload_type: 0,
                    }
                    .write(&mut buf, first_pkt);
                    d.push_collect(&pkt);
                }
                assert_eq!(d.pull(), None);
                let mut last_pkt = Vec::with_capacity(ANNEX_B_NALS.len() - first_pkt_len + 2);
                last_pkt.push((ANNEX_B_NALS[0] & 0b1110_0000) | 28);
                last_pkt.push((ANNEX_B_NALS[0] & 0b0001_1111) | 0b0100_0000);
                last_pkt.extend_from_slice(&ANNEX_B_NALS[first_pkt_len..]);
                {
                    let pkt = TestPacket {
                        ctx: crate::PacketContext::dummy(),
                        timestamp,
                        ssrc: 0,
                        sequence_number: 1,
                        loss: 0,
                        mark: true,
                        payload_type: 0,
                    }
                    .write(&mut buf, last_pkt);
                    d.push_collect(&pkt);
                }
                let Some(Ok(Item::Video(frame))) = d.pull() else {
                    panic!(
                        "wrap_offset={wrap_offset}, first_pkt_len={first_pkt_len}: \
                         expected VideoFrame"
                    );
                };
                assert_eq_hex!(frame.data(), &PREFIXED_NALS);
            }
        }
    }

    /// Like `parse_annex_b_single_nal` but with `strip_inline_parameters` enabled.
    #[test]
    fn parse_annex_b_single_nal_strip() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d =
            super::Depacketizer::new(90_000, Some("packetization-mode=1;profile-level-id=640033"))
                .unwrap();
        d.set_frame_format(crate::codec::FrameFormat::MP4);
        let timestamp = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        {
            let pkt = TestPacket {
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 0,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, ANNEX_B_NALS);
            d.push_collect(&pkt);
        }
        let Some(Ok(Item::Video(frame))) = d.pull() else {
            panic!();
        };
        assert_eq_hex!(frame.data(), &PREFIXED_NALS_STRIPPED);
    }

    /// Like `parse_annex_b_fu_a` but with `strip_inline_parameters` enabled.
    #[test]
    fn parse_annex_b_fu_a_strip() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        for first_pkt_len in 2..ANNEX_B_NALS.len() - 1 {
            for middle_pkt_len in [0, 1, 2, 3] {
                if first_pkt_len + middle_pkt_len >= ANNEX_B_NALS.len() {
                    continue;
                }
                let mut d = super::Depacketizer::new(
                    90_000,
                    Some("packetization-mode=1;profile-level-id=640033"),
                )
                .unwrap();
                d.set_frame_format(crate::codec::FrameFormat::MP4);
                let timestamp = crate::Timestamp {
                    timestamp: 0,
                    clock_rate: NonZeroU32::new(90_000).unwrap(),
                    start: 0,
                };
                let mut first_pkt = Vec::with_capacity(first_pkt_len + 1);
                first_pkt.push((ANNEX_B_NALS[0] & 0b1110_0000) | 28); // FU-A indicator
                first_pkt.push((ANNEX_B_NALS[0] & 0b0001_1111) | 0b1000_0000); // start
                first_pkt.extend_from_slice(&ANNEX_B_NALS[1..first_pkt_len]);
                {
                    let pkt = TestPacket {
                        ctx: crate::PacketContext::dummy(),
                        timestamp,
                        ssrc: 0,
                        sequence_number: 0,
                        loss: 0,
                        mark: false,
                        payload_type: 0,
                    }
                    .write(&mut buf, first_pkt);
                    d.push_collect(&pkt);
                }
                assert_eq!(d.pull(), None);
                if middle_pkt_len > 0 {
                    let mut middle_pkt = Vec::with_capacity(middle_pkt_len + 2);
                    middle_pkt.push((ANNEX_B_NALS[0] & 0b1110_0000) | 28); // FU-A indicator
                    middle_pkt.push(ANNEX_B_NALS[0] & 0b0001_1111); // continuation
                    middle_pkt.extend_from_slice(
                        &ANNEX_B_NALS[first_pkt_len..first_pkt_len + middle_pkt_len],
                    );
                    {
                        let pkt = TestPacket {
                            ctx: crate::PacketContext::dummy(),
                            timestamp,
                            ssrc: 0,
                            sequence_number: 1,
                            loss: 0,
                            mark: false,
                            payload_type: 0,
                        }
                        .write(&mut buf, middle_pkt);
                        d.push_collect(&pkt);
                    }
                    assert_eq!(d.pull(), None);
                }
                let mut last_pkt =
                    Vec::with_capacity(ANNEX_B_NALS.len() - first_pkt_len - middle_pkt_len + 2);
                last_pkt.push((ANNEX_B_NALS[0] & 0b1110_0000) | 28); // FU-A indicator
                last_pkt.push((ANNEX_B_NALS[0] & 0b0001_1111) | 0b0100_0000); // end
                last_pkt.extend_from_slice(&ANNEX_B_NALS[first_pkt_len + middle_pkt_len..]);
                {
                    let pkt = TestPacket {
                        ctx: crate::PacketContext::dummy(),
                        timestamp,
                        ssrc: 0,
                        sequence_number: 2,
                        loss: 0,
                        mark: true,
                        payload_type: 0,
                    }
                    .write(&mut buf, last_pkt);
                    d.push_collect(&pkt);
                }
                let Some(Ok(Item::Video(frame))) = d.pull() else {
                    panic!();
                };
                assert_eq_hex!(frame.data(), &PREFIXED_NALS_STRIPPED);
            }
        }
    }

    /// Like `parse_annex_b_single_nal` but with `FrameFormat::SIMPLE` (Annex B framing,
    /// parameter sets prepended on each key frame).
    #[test]
    fn parse_annex_b_single_nal_simple() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d =
            super::Depacketizer::new(90_000, Some("packetization-mode=1;profile-level-id=640033"))
                .unwrap();
        d.set_frame_format(crate::codec::FrameFormat::SIMPLE);
        let timestamp = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        {
            let pkt = TestPacket {
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 0,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, ANNEX_B_NALS);
            d.push_collect(&pkt);
        }
        let Some(Ok(Item::Video(frame))) = d.pull() else {
            panic!();
        };
        assert_eq_hex!(frame.data(), &ANNEX_B_NALS_SIMPLE);
    }

    #[test]
    fn allow_inconsistent_headers_between_fu_a() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = super::Depacketizer::new(90_000, Some("profile-level-id=TQAf;packetization-mode=1;sprop-parameter-sets=J00AH+dAKALdgKUFBQXwAAADABAAAAMCiwEAAtxoAAIlUX//AoA=,KO48gA==")).unwrap();
        let timestamp = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        {
            let pkt = TestPacket {
                // FU-A start fragment
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 0,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x3c\x81start of non-idr");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);

        {
            let pkt = TestPacket {
                // FU-A packet, end.
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 1,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x3c\x47a wild sps appeared");
            d.push_collect(&pkt);
        }
        // assert!(push_result.is_err());
        let Some(Ok(Item::Video(frame))) = d.pull() else {
            panic!();
        };
        assert_eq_hex!(
            frame.data(),
            &b"\x00\x00\x00\x24\x21start of non-idra wild sps appeared"
        );
        assert!(d.seen_inconsistent_fu_a_nal_hdr);
    }
    /// Tests that a stream joined mid-NAL drops the partial access unit.
    #[test]
    fn join_mid_fu_a() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = super::Depacketizer::new(90_000, Some("packetization-mode=1;profile-level-id=64001E;sprop-parameter-sets=Z2QAHqwsaoLA9puCgIKgAAADACAAAAMD0IAA,aO4xshsA")).unwrap();
        d.set_frame_format(crate::codec::FrameFormat {
            parameter_set_insertion: crate::codec::ParameterSetInsertion::Never,
            ..crate::codec::FrameFormat::TEST
        });
        let pkt = |timestamp, sequence_number| TestPacket {
            ctx: crate::PacketContext::dummy(),
            timestamp: crate::Timestamp {
                timestamp,
                clock_rate: NonZeroU32::new(90_000).unwrap(),
                start: 0,
            },
            ssrc: 0,
            sequence_number,
            loss: 0,
            mark: true,
            payload_type: 0,
        };
        // FU-A end fragment (S=0 E=1, non-IDR slice) as the first packet.
        d.push_collect(&pkt(0, 0).write(&mut buf, *b"\x7c\x41tail"));
        assert!(d.pull().is_none());
        // The next access unit comes through.
        d.push_collect(&pkt(3000, 1).write(&mut buf, *b"\x01next"));
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            o => panic!("unexpected pull result: {o:?}"),
        };
        assert_eq_hex!(frame.data(), b"\x00\x00\x00\x05\x01next");
    }

    /// Tests that a FU-A with both S and E bits set is treated as a complete NAL
    /// rather than rejected. RFC 6184 section 5.8 forbids this, but some cameras
    /// send it anyway for small NALs.
    #[test]
    fn single_fragment_fu_a() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = super::Depacketizer::new(90_000, Some("packetization-mode=1;profile-level-id=64001E;sprop-parameter-sets=Z2QAHqwsaoLA9puCgIKgAAADACAAAAMD0IAA,aO4xshsA")).unwrap();
        d.set_frame_format(crate::codec::FrameFormat {
            parameter_set_insertion: crate::codec::ParameterSetInsertion::Never,
            ..crate::codec::FrameFormat::TEST
        });
        let timestamp = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        assert!(!d.seen_single_fragment_fu_a);
        // FU-A with S=1 E=1 type=1 (non-IDR slice) — FU header 0xc1,
        // as observed in the wild.
        // FU indicator \x7c = F=0 NRI=3 type=28.
        let pkt = TestPacket {
            ctx: crate::PacketContext::dummy(),
            timestamp,
            ssrc: 0,
            sequence_number: 0,
            loss: 0,
            mark: true,
            payload_type: 0,
        }
        .write(&mut buf, *b"\x7c\xc1small nal");
        d.push_collect(&pkt);
        assert!(d.seen_single_fragment_fu_a);
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            o => panic!("unexpected pull result: {o:?}"),
        };
        // Reconstructed NAL: NRI=3 (from indicator) | type=1 (from FU hdr)
        // = 0x61, then payload. Length = 1 + 9 = 10 = 0x0a.
        assert_eq_hex!(frame.data(), b"\x00\x00\x00\x0a\x61small nal");
    }

    /// Tests that empty FU-A fragments (no payload bytes after the 2-byte header) are
    /// accepted and ignored, as some cameras send them.
    #[test]
    fn empty_fragment() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = super::Depacketizer::new(90_000, Some("packetization-mode=1;profile-level-id=64001E;sprop-parameter-sets=Z2QAHqwsaoLA9puCgIKgAAADACAAAAMD0IAA,aO4xshsA")).unwrap();
        d.set_frame_format(crate::codec::FrameFormat {
            parameter_set_insertion: crate::codec::ParameterSetInsertion::Never,
            ..crate::codec::FrameFormat::TEST
        });
        let timestamp = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        {
            let pkt = TestPacket {
                // FU-A packet (non-IDR slice, type 1), start (with data).
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 0,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x7c\x81start, ");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // FU-A packet, middle (empty payload after header).
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 1,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x7c\x01");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // FU-A packet, end (with data).
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 2,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x7c\x41end");
            d.push_collect(&pkt);
        }
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            _ => panic!(),
        };
        assert_eq_hex!(frame.data(), b"\x00\x00\x00\x0b\x61start, end");
    }

    /// Tests the `process_annex_b` function in isolation.
    #[test]
    fn annex_b_parsing() {
        init_logging();

        // Essentially empty inputs.
        process_annex_b(vec![], |_| panic!()).unwrap();
        process_annex_b(vec![0x00], |_| panic!()).unwrap();
        process_annex_b(vec![0x00, 0x00, 0x01], |_| panic!()).unwrap();
        process_annex_b(vec![0x00, 0x00, 0x00, 0x01], |_| panic!()).unwrap();

        // Single NAL unit.
        let mut nals: Vec<Bytes> = vec![];
        process_annex_b(vec![1, 2, 3, 4], |nal| {
            nals.push(nal);
            Ok(())
        })
        .unwrap();
        assert_eq_hexes!(nals, [Bytes::from_static(&[1, 2, 3, 4])]);
        nals.clear();
        process_annex_b(vec![0, 0, 1, 1, 2, 3, 4], |nal| {
            nals.push(nal);
            Ok(())
        })
        .unwrap();
        assert_eq_hexes!(nals, [Bytes::from_static(&[1, 2, 3, 4])]);
        nals.clear();
        process_annex_b(vec![1, 2, 3, 4, 0, 0, 1], |nal| {
            nals.push(nal);
            Ok(())
        })
        .unwrap();
        assert_eq_hexes!(nals, [Bytes::from_static(&[1, 2, 3, 4])]);

        // Error path.
        assert_eq!(
            process_annex_b(vec![1, 2, 3, 4, 0, 0, 1], |_| { Err("asdf".into()) }),
            Err("asdf".into()),
        );

        // Multiple NAL units.
        nals.clear();
        process_annex_b(vec![0, 0, 1, 1, 0, 0, 1, 2, 3, 4], |nal| {
            nals.push(nal);
            Ok(())
        })
        .unwrap();
        assert_eq_hexes!(
            nals,
            [Bytes::from_static(&[1]), Bytes::from_static(&[2, 3, 4])]
        );
    }

    #[test]
    fn skip_end_of_fragment() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = super::Depacketizer::new(
            90_000,
            Some("packetization-mode=1;sprop-parameter-sets=Z00AKpWoHgCJ+WEAAAMAAQAAAwAyhA==,aO48gA=="),
        )
        .unwrap();
        d.set_frame_format(crate::codec::FrameFormat {
            parameter_set_insertion: crate::codec::ParameterSetInsertion::Never,
            ..crate::codec::FrameFormat::TEST
        });
        let timestamp0 = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        {
            let pkt = TestPacket {
                // FU-A packet, start.
                ctx: crate::PacketContext::dummy(),
                timestamp: timestamp0,
                ssrc: 0,
                sequence_number: 0,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x7c\x86fu-a start, ");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        let timestamp1 = crate::Timestamp {
            timestamp: 1,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        {
            let pkt = TestPacket {
                // plain non-IDR slice packet.
                ctx: crate::PacketContext::dummy(),
                timestamp: timestamp1,
                ssrc: 0,
                sequence_number: 0,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x01plain");
            d.push_collect(&pkt);
        }
        match d.pull() {
            Some(Err(e)) => assert_eq!(
                e,
                "timestamp changed from 0 (mod-2^32: 0), npt 0.000 to 1 (mod-2^32: 1), npt 0.000 in the middle of a fragmented NAL"
            ),
            _ => panic!(),
        }
        let Some(Ok(Item::Video(f))) = d.pull() else {
            panic!()
        };
        assert_eq_hex!(f.data(), b"\x00\x00\x00\x06\x01plain");
        assert_eq!(d.pull(), None);
    }

    /// Test that a SEI NAL with the mark bit set doesn't end an access unit.
    ///
    /// The LV-IP22IR40DVBL camera (and others using the same firmware, which
    /// identifies itself as `H264DVR 1.0`) sends SPS, PPS, and SEI as
    /// individual RTP packets each with the mark bit set, all at the same
    /// timestamp as the following IDR slice. The SEI contains a single
    /// reserved message (payload type 229). Per H.264 section 7.4.1.2.3,
    /// SEI NAL units precede the primary coded picture, so they should not
    /// end an access unit.
    ///
    /// See <https://github.com/scottlamb/moonfire-nvr/issues/352>.
    #[test]
    fn depacketize_sei_with_mark() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = super::Depacketizer::new(
            90_000,
            Some(
                "packetization-mode=1;profile-level-id=4d002a;\
                  sprop-parameter-sets=Z00AKpWoHgCJ+WEAAAMAAQAAAwAyhA==,aO48gA==",
            ),
        )
        .unwrap();
        let timestamp = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };

        // SPS with (incorrect) mark.
        {
            let pkt = TestPacket {
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 0,
                loss: 0,
                mark: true,
                payload_type: 96,
            }
            .write(
                &mut buf,
                *b"\x67\x4d\x00\x2a\x95\xa8\x1e\x00\x89\xf9\x61\
                       \x00\x00\x03\x00\x01\x00\x00\x03\x00\x32\x84",
            );
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);

        // PPS with (incorrect) mark.
        {
            let pkt = TestPacket {
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 1,
                loss: 0,
                mark: true,
                payload_type: 96,
            }
            .write(&mut buf, *b"\x68\xee\x3c\x80");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);

        // SEI (reserved payload type 229) with (incorrect) mark.
        {
            let pkt = TestPacket {
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 2,
                loss: 0,
                mark: true,
                payload_type: 96,
            }
            .write(&mut buf, *b"\x06\xe5\x01\xa7\x80");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);

        // IDR slice with mark (correct this time).
        {
            let pkt = TestPacket {
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 3,
                loss: 0,
                mark: true,
                payload_type: 96,
            }
            .write(&mut buf, *b"\x65slice");
            d.push_collect(&pkt);
        }
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            o => panic!("unexpected pull result {o:#?}"),
        };
        assert_eq_hex!(
            frame.data(),
            b"\x00\x00\x00\x16\x67\x4d\x00\x2a\x95\xa8\x1e\x00\x89\xf9\x61\
              \x00\x00\x03\x00\x01\x00\x00\x03\x00\x32\x84\
              \x00\x00\x00\x04\x68\xee\x3c\x80\
              \x00\x00\x00\x05\x06\xe5\x01\xa7\x80\
              \x00\x00\x00\x06\x65slice"
        );
        assert!(frame.is_random_access_point());
        assert_eq!(d.pull(), None);
    }

    /// Tests that a non-IDR picture with a recovery point SEI message with
    /// `recovery_frame_cnt == 0` (as in `libx264`'s `open-gop=1` output) is a
    /// random access point, and so gets the parameter sets prepended in
    /// `SIMPLE` mode. This matches H.265 CRA pictures.
    #[test]
    fn recovery_point_random_access() {
        init_logging();
        let sps_nal = b"\x67\x4d\x00\x2a\x95\xa8\x1e\x00\x89\xf9\x61\
                        \x00\x00\x03\x00\x01\x00\x00\x03\x00\x32\x84";
        let pps_nal = b"\x68\xee\x3c\x80";

        // recovery_point: recovery_frame_cnt=0, exact_match_flag=1,
        // broken_link_flag=0, changing_slice_group_idc=0.
        let rp0_sei = &b"\x06\x06\x01\xc4\x80"[..];
        // As above but recovery_frame_cnt=2 (gradual decoding refresh).
        let rp2_sei = &b"\x06\x06\x01\x71\x80"[..];
        // Reserved payload type 229, as in `depacketize_sei_with_mark`.
        let other_sei = &b"\x06\xe5\x01\xa7\x80"[..];
        let idr = &b"\x65idr"[..];
        let non_idr = &b"\x41non_idr"[..];

        for (nals, want_rap) in [
            (&[idr][..], true),
            (&[non_idr][..], false),
            (&[rp0_sei, non_idr][..], true),
            (&[other_sei, rp0_sei, non_idr][..], true),
            (&[rp0_sei, other_sei, non_idr][..], true),
            (&[rp2_sei, non_idr][..], false),
            (&[other_sei, non_idr][..], false),
        ] {
            let mut buf = MarkBuf::new(65536);
            let mut d = super::Depacketizer::new(
                90_000,
                Some(
                    "packetization-mode=1;profile-level-id=4d002a;\
                      sprop-parameter-sets=Z00AKpWoHgCJ+WEAAAMAAQAAAwAyhA==,aO48gA==",
                ),
            )
            .unwrap();
            d.set_frame_format(crate::codec::FrameFormat::SIMPLE);
            for (i, nal) in nals.iter().enumerate() {
                let pkt = TestPacket {
                    ctx: crate::PacketContext::dummy(),
                    timestamp: crate::Timestamp {
                        timestamp: 0,
                        clock_rate: NonZeroU32::new(90_000).unwrap(),
                        start: 0,
                    },
                    ssrc: 0,
                    sequence_number: i as u16,
                    loss: 0,
                    mark: i == nals.len() - 1,
                    payload_type: 96,
                }
                .write(&mut buf, nal.iter().copied());
                d.push_collect(&pkt);
            }
            let frame = match d.pull() {
                Some(Ok(Item::Video(frame))) => frame,
                o => panic!("{o:#?}"),
            };
            assert_eq!(frame.is_random_access_point(), want_rap, "{nals:02x?}");
            let mut expected = Vec::new();
            let param_nals: &[&[u8]] = if want_rap { &[sps_nal, pps_nal] } else { &[] };
            for nal in param_nals.iter().chain(nals) {
                expected.extend_from_slice(&super::super::h26x::ANNEX_B_START_CODE);
                expected.extend_from_slice(nal);
            }
            assert_eq_hex!(frame.data(), &expected);
        }
    }

    /// Tests finding a recovery point SEI message in a NAL fragmented via
    /// FU-A, with an `emulation_prevention_three_byte` straddling the fragment
    /// boundary.
    #[test]
    fn recovery_point_fu_a() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = super::Depacketizer::new(
            90_000,
            Some(
                "packetization-mode=1;profile-level-id=4d002a;\
                  sprop-parameter-sets=Z00AKpWoHgCJ+WEAAAMAAQAAAwAyhA==,aO48gA==",
            ),
        )
        .unwrap();

        // SEI NAL: reserved payload type 229 with RBSP payload `00 00 01`
        // (escaped as `00 00 03 01`), then the recovery point message as in
        // `recovery_point_random_access`, then trailing bits. If the escape is
        // mishandled, the recovery point message isn't found.
        let sei_nal = b"\x06\xe5\x03\x00\x00\x03\x01\x06\x01\xc4\x80";
        let non_idr = b"\x41non_idr";
        for (i, payload) in [
            &b"\x1c\x86\xe5\x03\x00\x00"[..], // FU-A start: indicator, header, data.
            &b"\x1c\x46\x03\x01\x06\x01\xc4\x80"[..], // FU-A end.
            &non_idr[..],
        ]
        .into_iter()
        .enumerate()
        {
            let pkt = TestPacket {
                ctx: crate::PacketContext::dummy(),
                timestamp: crate::Timestamp {
                    timestamp: 0,
                    clock_rate: NonZeroU32::new(90_000).unwrap(),
                    start: 0,
                },
                ssrc: 0,
                sequence_number: i as u16,
                loss: 0,
                mark: i == 2,
                payload_type: 96,
            }
            .write(&mut buf, payload.iter().copied());
            d.push_collect(&pkt);
        }
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            o => panic!("{o:#?}"),
        };
        // The default `ParameterSetInsertion::EachKeyFrame` prepends the
        // parameters to random access points.
        let sps_nal = b"\x67\x4d\x00\x2a\x95\xa8\x1e\x00\x89\xf9\x61\
                        \x00\x00\x03\x00\x01\x00\x00\x03\x00\x32\x84";
        let pps_nal = b"\x68\xee\x3c\x80";
        let mut expected = Vec::new();
        for nal in [&sps_nal[..], &pps_nal[..], &sei_nal[..], &non_idr[..]] {
            expected.extend_from_slice(&u32::try_from(nal.len()).unwrap().to_be_bytes());
            expected.extend_from_slice(nal);
        }
        assert_eq_hex!(frame.data(), &expected);
        assert!(frame.is_random_access_point());
    }

    /// Pushes `pkts` (`(timestamp, mark, payload)`) through a fresh depacketizer
    /// with `accumulate`, returning the `FrameEnd` events' flags as
    /// `(is_random_access_point, is_disposable, has_new_parameters)`.
    fn frame_end_flags(
        accumulate: crate::codec::Accumulate,
        pkts: &[(i64, bool, &[u8])],
    ) -> Vec<(bool, bool, bool)> {
        use crate::codec::events::testutil::{Event, Recorder};
        let mut buf = MarkBuf::new(65536);
        let mut d = Depacketizer::new(90_000, Some(EVENTS_FMTP)).unwrap();
        let mut h = Recorder::new(accumulate);
        for (i, &(timestamp, mark, payload)) in pkts.iter().enumerate() {
            push_events(
                &mut d, &mut buf, i as u16, timestamp, mark, 0, payload, &mut h,
            );
        }
        h.events
            .drain(..)
            .filter_map(|e| match e {
                Event::FrameEnd {
                    is_random_access_point,
                    is_disposable,
                    has_new_parameters,
                    ..
                } => Some((is_random_access_point, is_disposable, has_new_parameters)),
                Event::Loss(l) => panic!("unexpected loss {l:?}"),
                _ => None,
            })
            .collect()
    }

    /// Tests a recovery point SEI that follows the first slice and is
    /// fragmented via FU-A. Under `Accumulate::No`, the depacketizer must
    /// retain the SEI's first fragment (already delivered) to parse it.
    #[test]
    fn recovery_point_fu_a_after_slice() {
        use crate::codec::Accumulate;
        init_logging();
        let pkts: &[(i64, bool, &[u8])] = &[
            (0, false, b"\x41p"),
            // SEI `\x06\x06\x01\xc4\x80` as in `recovery_point_random_access`.
            (0, false, b"\x1c\x86\x06\x01"), // FU-A start
            (0, false, b"\x1c\x46\xc4\x80"), // FU-A end
            (0, true, b"\x41q"),
        ];
        for accumulate in [Accumulate::Yes, Accumulate::No] {
            assert_eq!(
                frame_end_flags(accumulate, pkts),
                [(true, false, false)],
                "{accumulate:?}"
            );
        }
    }

    /// Tests a repeated SPS that follows the first slice and is fragmented via
    /// FU-A. It matches the active SPS, so the following frame doesn't have
    /// new parameters. Under `Accumulate::No`, the depacketizer must retain
    /// the SPS's first fragment (already delivered) to compare it.
    #[test]
    fn repeated_sps_fu_a_after_slice() {
        use crate::codec::Accumulate;
        init_logging();
        // SPS `67 4d 00 2a 95 a8 1e 00 89 f9 61 00 00 03 00 01 00 00 03 00 32 84`,
        // matching `EVENTS_FMTP`.
        let pkts: &[(i64, bool, &[u8])] = &[
            (0, false, b"\x41p"),
            (0, false, b"\x7c\x87\x4d\x00\x2a\x95\xa8"), // FU-A start
            (
                0,
                false,
                b"\x7c\x47\x1e\x00\x89\xf9\x61\x00\x00\x03\x00\x01\x00\x00\x03\x00\x32\x84",
            ), // FU-A end
            (0, true, b"\x41q"),
            (1, true, b"\x41r"),
        ];
        for accumulate in [Accumulate::Yes, Accumulate::No] {
            assert_eq!(
                frame_end_flags(accumulate, pkts),
                [(false, false, false), (false, false, false)],
                "{accumulate:?}"
            );
        }
    }

    /// Helper: writes payload into `buf`, then pushes to depacketizer with a handler.
    #[allow(clippy::too_many_arguments)]
    fn push_events(
        d: &mut Depacketizer<crate::PacketContext>,
        buf: &mut MarkBuf,
        sequence_number: u16,
        timestamp: i64,
        mark: bool,
        loss: u16,
        payload: &[u8],
        h: &mut crate::codec::events::testutil::Recorder,
    ) {
        let meta = crate::rtp::ReceivedPacketMeta {
            ctx: crate::PacketContext::dummy(),
            payload_type: 96,
            timestamp: crate::Timestamp {
                timestamp,
                clock_rate: NonZeroU32::new(90_000).unwrap(),
                start: 0,
            },
            ssrc: 0,
            sequence_number,
            mark,
            continuity: crate::rtp::Continuity::from_loss(loss),
            extensions: Default::default(),
        };
        let pos = buf.end();
        buf.extend(payload);
        buf.advance_unparsed(buf.end());
        let pkt = ReceivedPacketRef::new(meta, buf, pos, payload.len() as u16);
        d.push(&pkt, h)
    }

    const EVENTS_FMTP: &str = "packetization-mode=1;profile-level-id=4d002a;\
                               sprop-parameter-sets=Z00AKpWoHgCJ+WEAAAMAAQAAAwAyhA==,aO48gA==";

    #[test]
    fn events_accumulate() {
        use crate::codec::events::testutil::{Event, Recorder, hex};
        use crate::codec::{Accumulate, Position};
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = Depacketizer::new(90_000, Some(EVENTS_FMTP)).unwrap();
        let mut h = Recorder::new(Accumulate::Yes);
        push_events(&mut d, &mut buf, 0, 0, false, 0, b"\x06plain", &mut h);
        push_events(
            &mut d,
            &mut buf,
            1,
            0,
            false,
            0,
            b"\x7c\x85fu-a start, ",
            &mut h,
        );
        push_events(&mut d, &mut buf, 2, 0, true, 0, b"\x7c\x45fu-a end", &mut h);
        assert_eq!(
            h.take(),
            vec![
                Event::FrameStart {
                    is_random_access_point: true,
                    is_disposable: false,
                    has_new_parameters: false,
                },
                Event::Data(Position::Complete, hex(b"\x06plain")),
                Event::Data(Position::Start, hex(b"\x65fu-a start, ")),
                Event::Data(Position::End, hex(b"fu-a end")),
                Event::FrameEnd {
                    is_random_access_point: true,
                    is_disposable: false,
                    has_new_parameters: false,
                    data: Some(hex(
                        b"\x00\x00\x00\x06\x06plain\x00\x00\x00\x15\x65fu-a start, fu-a end"
                    )),
                },
            ]
        );

        // A disposable, non-IDR frame ended by a timestamp change.
        push_events(&mut d, &mut buf, 3, 1, false, 0, b"\x01slice", &mut h);
        push_events(&mut d, &mut buf, 4, 2, false, 0, b"\x01next", &mut h);
        assert_eq!(
            h.take(),
            vec![
                Event::FrameStart {
                    is_random_access_point: false,
                    is_disposable: true,
                    has_new_parameters: false,
                },
                Event::Data(Position::Complete, hex(b"\x01slice")),
                Event::FrameEnd {
                    is_random_access_point: false,
                    is_disposable: true,
                    has_new_parameters: false,
                    data: Some(hex(b"\x00\x00\x00\x06\x01slice")),
                },
                // The next frame starts streaming immediately.
                Event::FrameStart {
                    is_random_access_point: false,
                    is_disposable: true,
                    has_new_parameters: false,
                },
                Event::Data(Position::Complete, hex(b"\x01next")),
            ]
        );
    }

    #[test]
    fn events_no_accumulate() {
        use crate::codec::events::testutil::{Event, Recorder, hex};
        use crate::codec::{Accumulate, Position};
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = Depacketizer::new(90_000, Some(EVENTS_FMTP)).unwrap();
        let mut h = Recorder::new(Accumulate::No);
        push_events(&mut d, &mut buf, 0, 0, true, 0, b"\x65slice", &mut h);
        assert_eq!(
            h.take(),
            vec![
                Event::FrameStart {
                    is_random_access_point: true,
                    is_disposable: false,
                    has_new_parameters: false,
                },
                Event::Data(Position::Complete, hex(b"\x65slice")),
                Event::FrameEnd {
                    is_random_access_point: true,
                    is_disposable: false,
                    has_new_parameters: false,
                    data: None,
                },
            ]
        );
    }

    #[test]
    fn events_fu_a_interrupted_by_timestamp_change() {
        use crate::codec::events::testutil::{Event, Recorder, hex};
        use crate::codec::{Accumulate, LossReason, Position};
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = Depacketizer::new(90_000, Some(EVENTS_FMTP)).unwrap();
        let mut h = Recorder::new(Accumulate::Yes);
        push_events(&mut d, &mut buf, 0, 0, false, 0, b"\x7c\x85start", &mut h);
        assert_eq!(
            h.take(),
            vec![
                Event::FrameStart {
                    is_random_access_point: true,
                    is_disposable: false,
                    has_new_parameters: false,
                },
                Event::Data(Position::Start, hex(b"\x65start")),
            ]
        );
        push_events(&mut d, &mut buf, 1, 1, true, 0, b"\x41slice", &mut h);
        let events = h.take();
        assert!(
            matches!(&events[..], [Event::Loss(LossReason::Corrupt { .. }), ..]),
            "{events:#?}"
        );
        assert_eq!(
            events[1..],
            [
                Event::FrameStart {
                    is_random_access_point: false,
                    is_disposable: false,
                    has_new_parameters: false,
                },
                Event::Data(Position::Complete, hex(b"\x41slice")),
                Event::FrameEnd {
                    is_random_access_point: false,
                    is_disposable: false,
                    has_new_parameters: false,
                    data: Some(hex(b"\x00\x00\x00\x06\x41slice")),
                },
            ]
        );
    }

    /// Filler data NALs, whether single or fragmented, are neither streamed
    /// nor included in the frame data.
    #[test]
    fn events_filler_dropped() {
        use crate::codec::events::testutil::{Event, Recorder, hex};
        use crate::codec::{Accumulate, Position};
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = Depacketizer::new(90_000, Some(EVENTS_FMTP)).unwrap();
        let mut h = Recorder::new(Accumulate::Yes);
        push_events(&mut d, &mut buf, 0, 0, false, 0, b"\x65slice", &mut h);
        push_events(
            &mut d,
            &mut buf,
            1,
            0,
            false,
            0,
            b"\x1c\x8c\xff\xff",
            &mut h,
        );
        push_events(
            &mut d,
            &mut buf,
            2,
            0,
            false,
            0,
            b"\x1c\x4c\xff\x80",
            &mut h,
        );
        // Not even retained: the slice is still the last NAL.
        assert_eq!(d.analyzer.last_nal_hdr().map(u8::from), Some(0x65));
        push_events(&mut d, &mut buf, 3, 0, true, 0, b"\x0c\xff\x80", &mut h);
        assert_eq!(
            h.take(),
            vec![
                Event::FrameStart {
                    is_random_access_point: true,
                    is_disposable: false,
                    has_new_parameters: false,
                },
                Event::Data(Position::Complete, hex(b"\x65slice")),
                Event::FrameEnd {
                    is_random_access_point: true,
                    is_disposable: false,
                    has_new_parameters: false,
                    data: Some(hex(b"\x00\x00\x00\x06\x65slice")),
                },
            ]
        );
    }

    /// Builds a NAL unit from a header byte and RBSP syntax elements, adding
    /// the stop bit and alignment.
    struct NalBuilder(Vec<u8>, String);

    impl NalBuilder {
        fn new(hdr: u8) -> Self {
            Self(vec![hdr], String::new())
        }

        /// Appends `n` bits of `v`.
        fn u(mut self, n: usize, v: u32) -> Self {
            self.1.push_str(&format!("{v:0n$b}"));
            self
        }

        /// Appends an unsigned Exp-Golomb code.
        fn ue(mut self, v: u32) -> Self {
            let b = format!("{:b}", v + 1);
            self.1.push_str(&"0".repeat(b.len() - 1));
            self.1.push_str(&b);
            self
        }

        fn build(mut self) -> Vec<u8> {
            self.1.push('1'); // rbsp_stop_one_bit
            while !self.1.len().is_multiple_of(8) {
                self.1.push('0');
            }
            let bits = self.1.as_bytes();
            self.0.extend(
                bits.chunks(8)
                    .map(|c| u8::from_str_radix(std::str::from_utf8(c).unwrap(), 2).unwrap()),
            );
            self.0
        }
    }

    /// The STAP-A header's F bit is set if either NAL's is.
    #[cfg(feature = "unstable-send")]
    #[test]
    fn aggregation_header_f_bit() {
        use crate::codec::h26x::packetizer::Codec as _;
        assert_eq!(PacketizeCodec::aggregation_header([0x81], [0x21]), [0xb8]);
        assert_eq!(PacketizeCodec::aggregation_header([0x81], [0xc1]), [0xd8]);
        assert_eq!(PacketizeCodec::aggregation_header([0x01], [0x61]), [0x78]);
    }

    /// Parameter set ids at and beyond their limits (H.264 sections 7.4.2.1.1
    /// and 7.4.2.2).
    #[test]
    fn set_key_id_ranges() {
        let sps = |id| nal_set_key(&NalBuilder::new(0x67).u(24, 0x4d002a).ue(id).build());
        let pps = |id, sps_id| nal_set_key(&NalBuilder::new(0x68).ue(id).ue(sps_id).build());
        let key = |kind, id, refers_to| Ok((SetKey { kind, id }, refers_to));
        assert_eq!(sps(31), key(SetKind::Sps, 31, 0));
        assert!(sps(32).is_err());
        assert_eq!(pps(255, 31), key(SetKind::Pps, 255, 31));
        assert!(pps(256, 0).is_err());
        assert!(pps(0, 32).is_err());
    }

    /// Cropping is in chroma sample units: 2 luma samples horizontally for
    /// 4:2:0 and 4:2:2, 2 vertically for 4:2:0 (H.264 equations 7-19 to 7-22).
    #[test]
    fn crop_units() {
        let dims = |chroma_format_idc| {
            // High profile, 2x2 macroblocks, cropped by 1 unit on each side.
            let nal = NalBuilder::new(0x67)
                .u(24, 0x64001e)
                .ue(0) // seq_parameter_set_id
                .ue(chroma_format_idc)
                .ue(0) // bit_depth_luma_minus8
                .ue(0) // bit_depth_chroma_minus8
                .u(2, 0) // qpprime_y_zero_transform_bypass_flag, seq_scaling_matrix_present_flag
                .ue(0) // log2_max_frame_num_minus4
                .ue(0) // pic_order_cnt_type
                .ue(0) // log2_max_pic_order_cnt_lsb_minus4
                .ue(1) // max_num_ref_frames
                .u(1, 0) // gaps_in_frame_num_value_allowed_flag
                .ue(1) // pic_width_in_mbs_minus1
                .ue(1) // pic_height_in_map_units_minus1
                .u(3, 0b111) // frame_mbs_only_flag, direct_8x8_inference_flag, frame_cropping_flag
                .ue(1)
                .ue(1)
                .ue(1)
                .ue(1)
                .u(1, 0) // vui_parameters_present_flag
                .build();
            let d =
                InternalParameters::all_pixel_dimensions(&parse_sps(&nal).unwrap().sps).unwrap();
            assert_eq!(d.coded, (32, 32));
            d.display
        };
        assert_eq!(dims(0), (30, 30), "monochrome");
        assert_eq!(dims(1), (28, 28), "4:2:0");
        assert_eq!(dims(2), (28, 30), "4:2:2");
    }

    /// The shortest possible SPS: Baseline, one macroblock, no VUI. Its RBSP
    /// is 5 bytes.
    #[test]
    fn parse_shortest_sps() {
        let p = parse_sps(b"\x67\x42\x00\x1e\xfb\xc8").unwrap();
        assert_eq!(p.sps.pic_width_in_mbs_minus1, 0);
    }

    /// Multi-slice pictures sent as single-NAL packets stream per packet;
    /// earlier non-VCL NALs are held until the first slice.
    #[test]
    fn events_stream_single_nal_slices() {
        use crate::codec::events::testutil::{Event, Recorder, hex};
        use crate::codec::{Accumulate, Position};
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = Depacketizer::new(90_000, Some(EVENTS_FMTP)).unwrap();
        let mut h = Recorder::new(Accumulate::Yes);
        push_events(&mut d, &mut buf, 0, 0, false, 0, b"\x06sei", &mut h);
        assert_eq!(h.take(), vec![]);
        push_events(&mut d, &mut buf, 1, 0, false, 0, b"\x65slice 1", &mut h);
        assert_eq!(
            h.take(),
            vec![
                Event::FrameStart {
                    is_random_access_point: true,
                    is_disposable: false,
                    has_new_parameters: false,
                },
                Event::Data(Position::Complete, hex(b"\x06sei")),
                Event::Data(Position::Complete, hex(b"\x65slice 1")),
            ]
        );
        push_events(&mut d, &mut buf, 2, 0, true, 0, b"\x65slice 2", &mut h);
        assert_eq!(
            h.take(),
            vec![
                Event::Data(Position::Complete, hex(b"\x65slice 2")),
                Event::FrameEnd {
                    is_random_access_point: true,
                    is_disposable: false,
                    has_new_parameters: false,
                    data: Some(hex(b"\x00\x00\x00\x04\x06sei\
                          \x00\x00\x00\x08\x65slice 1\
                          \x00\x00\x00\x08\x65slice 2")),
                },
            ]
        );
    }

    /// A slice within a STAP-A starts the frame; parameter sets are omitted from `data`.
    #[test]
    fn events_stream_stap_a() {
        use crate::codec::events::testutil::{Event, Recorder, hex};
        use crate::codec::{Accumulate, Position};
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = Depacketizer::new(90_000, Some(EVENTS_FMTP)).unwrap();
        let mut h = Recorder::new(Accumulate::No);

        // STAP-A with the same SPS and PPS as in `EVENTS_FMTP`, then a slice.
        let mut stap_a = vec![0x18];
        for nal in [
            &b"\x67\x4d\x00\x2a\x95\xa8\x1e\x00\x89\xf9\x61\x00\x00\x03\x00\x01\x00\x00\x03\x00\x32\x84"[..],
            b"\x68\xee\x3c\x80",
            b"\x65slice 1",
        ] {
            stap_a.extend_from_slice(&(nal.len() as u16).to_be_bytes());
            stap_a.extend_from_slice(nal);
        }
        push_events(&mut d, &mut buf, 0, 0, false, 0, &stap_a, &mut h);
        assert_eq!(
            h.take(),
            vec![
                Event::FrameStart {
                    is_random_access_point: true,
                    is_disposable: false,
                    has_new_parameters: false,
                },
                Event::Data(Position::Complete, hex(b"\x65slice 1")),
            ]
        );
        assert!(
            !d.analyzer.has_mark(),
            "data should be released once delivered"
        );
        push_events(&mut d, &mut buf, 1, 0, true, 0, b"\x65slice 2", &mut h);
        assert_eq!(
            h.take(),
            vec![
                Event::Data(Position::Complete, hex(b"\x65slice 2")),
                Event::FrameEnd {
                    is_random_access_point: true,
                    is_disposable: false,
                    has_new_parameters: false,
                    data: None,
                },
            ]
        );
    }

    /// New parameters are available at `frame_start` but not committed until `frame_end`.
    #[test]
    fn events_new_parameters() {
        use crate::codec::events::testutil::{Event, Recorder, hex};
        use crate::codec::{Accumulate, Position};
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = Depacketizer::new(90_000, None).unwrap();
        let mut h = Recorder::new(Accumulate::Yes);
        push_events(
            &mut d,
            &mut buf,
            0,
            0,
            false,
            0,
            b"\x67\x4d\x00\x2a\x95\xa8\x1e\x00\x89\xf9\x61\x00\x00\x03\x00\x01\x00\x00\x03\x00\x32\x84",
            &mut h,
        );
        push_events(
            &mut d,
            &mut buf,
            1,
            0,
            false,
            0,
            b"\x68\xee\x3c\x80",
            &mut h,
        );
        push_events(&mut d, &mut buf, 2, 0, false, 0, b"\x7c\x85start", &mut h);
        assert_eq!(
            h.take(),
            vec![
                Event::FrameStart {
                    is_random_access_point: true,
                    is_disposable: false,
                    has_new_parameters: true,
                },
                Event::Data(Position::Start, hex(b"\x65start")),
            ]
        );
        assert!(d.parameters().is_none());
        push_events(&mut d, &mut buf, 3, 0, true, 0, b"\x7c\x45 end", &mut h);
        assert_eq!(
            h.take(),
            vec![
                Event::Data(Position::End, hex(b" end")),
                Event::FrameEnd {
                    is_random_access_point: true,
                    is_disposable: false,
                    has_new_parameters: true,
                    data: Some(hex(b"\x00\x00\x00\x0a\x65start end")),
                },
            ]
        );
        assert!(d.parameters().is_some());
    }

    /// The `can_end_au` workaround for cameras which set MARK on SEI NALs
    /// must apply after streaming has begun.
    #[test]
    fn events_stream_sei_with_mark() {
        use crate::codec::events::testutil::{Event, Recorder, hex};
        use crate::codec::{Accumulate, Position};
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = Depacketizer::new(90_000, Some(EVENTS_FMTP)).unwrap();
        let mut h = Recorder::new(Accumulate::Yes);
        push_events(&mut d, &mut buf, 0, 0, false, 0, b"\x65slice 1", &mut h);
        push_events(&mut d, &mut buf, 1, 0, true, 0, b"\x06sei", &mut h);
        push_events(&mut d, &mut buf, 2, 0, true, 0, b"\x65slice 2", &mut h);
        let events = h.take();
        assert_eq!(
            events,
            vec![
                Event::FrameStart {
                    is_random_access_point: true,
                    is_disposable: false,
                    has_new_parameters: false,
                },
                Event::Data(Position::Complete, hex(b"\x65slice 1")),
                Event::Data(Position::Complete, hex(b"\x06sei")),
                Event::Data(Position::Complete, hex(b"\x65slice 2")),
                Event::FrameEnd {
                    is_random_access_point: true,
                    is_disposable: false,
                    has_new_parameters: false,
                    data: Some(hex(b"\x00\x00\x00\x08\x65slice 1\
                          \x00\x00\x00\x04\x06sei\
                          \x00\x00\x00\x08\x65slice 2")),
                },
            ]
        );
    }

    /// Under `Accumulate::No`, a fragmented NAL occupies about one packet of buffer.
    #[test]
    fn events_stream_releases_buffer() {
        use crate::codec::events::testutil::{Event, Recorder, hex};
        use crate::codec::{Accumulate, Position};
        init_logging();
        let mut buf = MarkBuf::new(64);
        let mut d = Depacketizer::new(90_000, Some(EVENTS_FMTP)).unwrap();
        let mut h = Recorder::new(Accumulate::No);
        push_events(&mut d, &mut buf, 0, 0, false, 0, b"\x7c\x85start", &mut h);
        for i in 1..100 {
            push_events(
                &mut d,
                &mut buf,
                i,
                0,
                false,
                0,
                b"\x7c\x05 middle.......",
                &mut h,
            );
            assert!(!d.analyzer.has_mark());
            assert_eq!(
                h.take().last(),
                Some(&Event::Data(Position::Middle, hex(b" middle.......")))
            );
        }
        push_events(&mut d, &mut buf, 100, 0, true, 0, b"\x7c\x45 end", &mut h);
        assert_eq!(buf.capacity(), 64, "buffer should not have grown");
        assert_eq!(
            h.take(),
            vec![
                Event::Data(Position::End, hex(b" end")),
                Event::FrameEnd {
                    is_random_access_point: true,
                    is_disposable: false,
                    has_new_parameters: false,
                    data: None,
                },
            ]
        );
    }

    /// Packet loss mid-frame abandons it with a `loss` event.
    #[test]
    fn events_loss_mid_frame() {
        use crate::codec::events::testutil::{Event, Recorder, hex};
        use crate::codec::{Accumulate, LossReason, Position};
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = Depacketizer::new(90_000, Some(EVENTS_FMTP)).unwrap();
        let mut h = Recorder::new(Accumulate::Yes);
        push_events(&mut d, &mut buf, 0, 0, false, 0, b"\x7c\x85start", &mut h);
        push_events(&mut d, &mut buf, 2, 0, true, 1, b"\x7c\x45 end", &mut h);
        push_events(&mut d, &mut buf, 3, 1, true, 0, b"\x41slice", &mut h);
        assert_eq!(
            h.take(),
            vec![
                Event::FrameStart {
                    is_random_access_point: true,
                    is_disposable: false,
                    has_new_parameters: false,
                },
                Event::Data(Position::Start, hex(b"\x65start")),
                Event::Loss(LossReason::PacketLoss { packets: 1 }),
                Event::FrameStart {
                    is_random_access_point: false,
                    is_disposable: false,
                    has_new_parameters: false,
                },
                Event::Data(Position::Complete, hex(b"\x41slice")),
                Event::FrameEnd {
                    is_random_access_point: false,
                    is_disposable: false,
                    has_new_parameters: false,
                    data: Some(hex(b"\x00\x00\x00\x06\x41slice")),
                },
            ]
        );
    }

    /// `VideoFrameStart::set_parameters` overrides parameters, surviving
    /// repeats of the in-band parameters it replaced.
    #[test]
    fn set_parameters() {
        use crate::codec::{Accumulate, FrameFormat, VideoFrameEnd, VideoFrameStart, VideoHandler};
        const SPS_A: &[u8] = b"\x67\x4d\x00\x2a\x95\xa8\x1e\x00\x89\xf9\x61\x00\x00\x03\x00\x01\x00\x00\x03\x00\x32\x84";
        const PPS_A: &[u8] = b"\x68\xee\x3c\x80";
        const SPS_B: &[u8] = b"\x67\x64\x00\x1e\xac\x2c\x6a\x82\xc0\xf6\x9b\x82\x80\x82\xa0\x00\x00\x03\x00\x20\x00\x00\x03\x03\xd0\x80";
        const PPS_B: &[u8] = b"\x68\xee\x31\xb2\x1b";

        /// Records `(has_new_parameters at start, SPS at start, has_new_parameters at end, data)`.
        #[derive(Default)]
        struct Overrider {
            overridden: bool,
            frames: Vec<(bool, Vec<u8>, bool, Vec<u8>)>,
            start: Option<(bool, Vec<u8>)>,
        }
        fn sps(p: Option<&crate::codec::VideoParameters>) -> Vec<u8> {
            p.unwrap().parameter_sets().next().unwrap().to_vec()
        }
        impl VideoHandler<crate::PacketContext> for Overrider {
            fn frame_start(
                &mut self,
                fs: &mut VideoFrameStart<'_, crate::PacketContext>,
            ) -> Accumulate {
                if !self.overridden {
                    // In either order.
                    let p = VideoParameters::from_h264_parameter_sets([PPS_B, SPS_B]).unwrap();
                    fs.set_parameters(&p).unwrap();
                    self.overridden = true;
                }
                self.start = Some((fs.has_new_parameters(), sps(fs.parameters())));
                Accumulate::Yes
            }
            fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, crate::PacketContext>) {
                let (start_new, start_sps) = self.start.take().unwrap();
                let data = fe.complete_frame(FrameFormat::TEST).unwrap();
                self.frames
                    .push((start_new, start_sps, fe.has_new_parameters(), data));
            }
        }

        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = Depacketizer::new(90_000, Some(EVENTS_FMTP)).unwrap();
        let mut h = Overrider::default();
        let mut push = |d: &mut Depacketizer<_>, seq: u16, ts: i64, mark: bool, payload: &[u8]| {
            let meta = crate::rtp::ReceivedPacketMeta {
                ctx: crate::PacketContext::dummy(),
                payload_type: 96,
                timestamp: crate::Timestamp {
                    timestamp: ts,
                    clock_rate: NonZeroU32::new(90_000).unwrap(),
                    start: 0,
                },
                ssrc: 0,
                sequence_number: seq,
                mark,
                continuity: crate::rtp::Continuity::Contiguous,
                extensions: Default::default(),
            };
            let pos = buf.end();
            buf.extend(payload);
            buf.advance_unparsed(buf.end());
            d.push(
                &ReceivedPacketRef::new(meta, &buf, pos, payload.len() as u16),
                &mut h,
            );
        };
        let mut expected_frame = Vec::new();
        for nal in [SPS_B, PPS_B, b"\x65slice"] {
            expected_frame.extend_from_slice(&(nal.len() as u32).to_be_bytes());
            expected_frame.extend_from_slice(nal);
        }
        for (i, ts) in [0, 1].into_iter().enumerate() {
            let seq = 3 * i as u16;
            push(&mut d, seq, ts, false, SPS_A);
            push(&mut d, seq + 1, ts, false, PPS_A);
            push(&mut d, seq + 2, ts, true, b"\x65slice");
        }
        assert_eq!(
            h.frames,
            vec![
                // overridden
                (true, SPS_B.to_vec(), true, expected_frame.clone()),
                // in-band SPS_A doesn't undo override
                (false, SPS_B.to_vec(), false, expected_frame),
            ]
        );
        let Some(v) = d.parameters() else { panic!() };
        assert_eq!(v.parameter_sets().next().unwrap(), SPS_B);
    }

    /// `VideoParameters::from_h264_parameter_sets` accepts sets in any order,
    /// requiring exactly one SPS and one PPS.
    #[test]
    fn from_parameter_sets() {
        const SPS: &[u8] = b"\x67\x4d\x00\x2a\x95\xa8\x1e\x00\x89\xf9\x61\x00\x00\x03\x00\x01\x00\x00\x03\x00\x32\x84";
        const PPS: &[u8] = b"\x68\xee\x3c\x80";
        let p = VideoParameters::from_h264_parameter_sets([SPS, PPS]).unwrap();
        assert_eq!(p.parameter_sets().collect::<Vec<_>>(), [SPS, PPS]);
        assert_eq!(
            VideoParameters::from_h264_parameter_sets([PPS, SPS]).unwrap(),
            p
        );
        VideoParameters::from_h264_parameter_sets([SPS]).unwrap_err();
        VideoParameters::from_h264_parameter_sets([SPS, PPS, PPS]).unwrap_err();
        VideoParameters::from_h264_parameter_sets([SPS, PPS, b"\x41slice"]).unwrap_err();
        VideoParameters::from_h264_parameter_sets([SPS, PPS, b""]).unwrap_err();
    }
}

#[cfg(all(test, feature = "unstable-send"))]
mod packetizer_tests {
    use std::num::NonZeroU32;

    use super::*;
    use crate::codec::{
        ParameterSetInsertion, Payload, PayloadSink, Position, VideoFrameInfo,
        VideoPacketizerOptions,
    };
    use crate::testutil::HexDebug;

    const SPS: &[u8] =
        b"\x67\x4d\x00\x2a\x95\xa8\x1e\x00\x89\xf9\x61\x00\x00\x03\x00\x01\x00\x00\x03\x00\x32\x84";
    const PPS: &[u8] = b"\x68\xee\x3c\x80";

    /// A different SPS and PPS, for in-band parameter changes.
    const SPS_B: &[u8] = b"\x67\x64\x00\x1e\xac\x2c\x6a\x82\xc0\xf6\x9b\x82\x80\x82\xa0\x00\x00\x03\x00\x20\x00\x00\x03\x03\xd0\x80";
    const PPS_B: &[u8] = b"\x68\xee\x31\xb2\x1b";

    /// Returns a STAP-A of the given NALs, with the given payload header.
    fn stap_a_of(hdr: u8, nals: &[&[u8]]) -> Vec<u8> {
        let mut out = vec![hdr];
        for nal in nals {
            out.extend_from_slice(&(nal.len() as u16).to_be_bytes());
            out.extend_from_slice(nal);
        }
        out
    }

    /// A payload as recorded by `Recorder`: `(mark, frame_start, data)`.
    type Recorded = (bool, bool, HexDebug);

    struct Recorder {
        payloads: Vec<Recorded>,
        discontinuities: usize,
        congested: bool,
        max_payload_size: u16,
    }

    impl Default for Recorder {
        fn default() -> Self {
            Self::new(1400)
        }
    }

    impl Recorder {
        fn new(max_payload_size: u16) -> Self {
            Self {
                payloads: Default::default(),
                discontinuities: Default::default(),
                congested: Default::default(),
                max_payload_size,
            }
        }

        fn take(&mut self) -> Vec<Recorded> {
            std::mem::take(&mut self.payloads)
        }
    }

    impl PayloadSink for Recorder {
        fn payload(&mut self, p: &Payload<'_>) {
            self.payloads.push((
                p.mark(),
                p.position().is_first(),
                HexDebug(p.data().concat()),
            ));
        }

        fn discontinuity(&mut self) {
            self.discontinuities += 1;
        }

        fn congested(&self) -> bool {
            self.congested
        }

        fn max_payload_size(&self) -> u16 {
            self.max_payload_size
        }
    }

    fn rec(mark: bool, frame_start: bool, data: &[u8]) -> Recorded {
        (mark, frame_start, HexDebug(data.to_vec()))
    }

    fn packetizer(parameter_set_insertion: ParameterSetInsertion) -> Packetizer {
        let params = VideoParameters::from_h264_parameter_sets([SPS, PPS]).unwrap();
        Packetizer::new(
            &params,
            VideoPacketizerOptions::default().parameter_set_insertion(parameter_set_insertion),
        )
        .unwrap()
    }

    fn frame(ts: i64, is_random_access_point: bool) -> VideoFrameInfo {
        VideoFrameInfo::new(crate::Timestamp::new(ts, NonZeroU32::new(90_000).unwrap(), 0).unwrap())
            .with_random_access_point(is_random_access_point)
    }

    /// Parameter sets and small NALs are aggregated into a STAP-A.
    #[test]
    fn stap_a() {
        let mut p = packetizer(ParameterSetInsertion::EachKeyFrame);
        let mut r = Recorder::default();
        p.start_frame(frame(0, true), &mut r);
        p.push_unit(Position::Complete, &[b"\x06s", b"ei"], &mut r);
        p.push_unit(Position::Complete, &[b"\x65", b"idr"], &mut r);
        assert_eq!(r.take(), []); // held until the frame's end.
        p.end_frame(&mut r);
        let mut expected = vec![0x78]; // STAP-A with NRI of the SPS.
        for nal in [SPS, PPS, b"\x06sei", b"\x65idr"] {
            expected.extend_from_slice(&(nal.len() as u16).to_be_bytes());
            expected.extend_from_slice(nal);
        }
        assert_eq!(r.take(), [rec(true, true, &expected)]);

        // No parameter sets for a non-key frame; a lone NAL goes in a single NAL unit packet.
        p.start_frame(frame(1, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x41p"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\x41p")]);
    }

    /// A STAP-A is used exactly when it fits the payload limit.
    #[test]
    fn stap_a_limit() {
        let nals: [&[u8]; 3] = [b"\x06sei", b"\x06tum", b"\x65idr"];
        let two_stap_a = || {
            vec![
                rec(false, true, &stap_a_of(0x18, &nals[..2])),
                rec(true, false, nals[2]),
            ]
        };
        for (limit, expected) in [
            (19, vec![rec(true, true, &stap_a_of(0x78, &nals))]),
            (18, two_stap_a()),
            (13, two_stap_a()),
            (
                12,
                vec![
                    rec(false, true, nals[0]),
                    rec(false, false, nals[1]),
                    rec(true, false, nals[2]),
                ],
            ),
        ] {
            let mut p = packetizer(ParameterSetInsertion::Never);
            let mut r = Recorder::new(limit);
            p.start_frame(frame(0, true), &mut r);
            for nal in nals {
                p.push_unit(Position::Complete, &[nal], &mut r);
            }
            p.end_frame(&mut r);
            assert_eq!(r.take(), expected, "limit={limit}");
        }
    }

    /// Fragments are delivered as soon as they're known not to be last,
    /// referencing the input; the final fragment is held for the marker bit.
    #[test]
    fn fu_a_streaming() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::new(6);
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Start, &[b"\x41abc"], &mut r);
        assert_eq!(r.take(), []); // might still fit in a single NAL unit packet.
        p.push_unit(Position::Middle, &[b"defghij"], &mut r);
        assert_eq!(
            r.take(),
            [
                rec(false, true, b"\x5c\x81abcd"),
                rec(false, false, b"\x5c\x01efgh")
            ]
        );
        p.push_unit(Position::End, &[b""], &mut r);
        assert_eq!(r.take(), []);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, false, b"\x5c\x41ij")]);
    }

    /// `flush` releases the held payload unmarked; `end_frame` then delivers
    /// a filler NAL to carry the marker bit.
    #[test]
    fn flush() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x06sei"], &mut r);
        p.flush(&mut r);
        assert_eq!(r.take(), []); // held until a VCL NAL ends.
        p.push_unit(Position::Complete, &[b"\x41p"], &mut r);
        p.flush(&mut r);
        assert_eq!(
            r.take(),
            [rec(false, true, b"\x58\x00\x04\x06sei\x00\x02\x41p")]
        );
        p.flush(&mut r);
        assert_eq!(r.take(), []);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, false, b"\x0c\x80")]);

        // A frame ended before `flush` needs no filler.
        p.start_frame(frame(1, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x41q"], &mut r);
        p.end_frame(&mut r);
        p.flush(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\x41q")]);

        // Nor does one with data supplied after the last `flush`.
        p.start_frame(frame(2, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x41r"], &mut r);
        p.flush(&mut r);
        p.push_unit(Position::Complete, &[b"\x41s"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(
            r.take(),
            [rec(false, true, b"\x41r"), rec(true, false, b"\x41s")]
        );
    }

    /// `flush` doesn't deliver data of a NAL still in progress.
    #[test]
    fn flush_mid_nal() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::new(6);
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Start, &[b"\x41abcdef"], &mut r);
        p.flush(&mut r);
        assert_eq!(r.take(), [rec(false, true, b"\x5c\x81abcd")]);
        p.push_unit(Position::End, &[b"g"], &mut r);
        p.flush(&mut r);
        assert_eq!(r.take(), [rec(false, false, b"\x5c\x41efg")]);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, false, b"\x0c\x80")]);
    }

    /// `flush` delivers a truncated NAL marked, as it ends the frame; nothing
    /// follows it.
    #[test]
    fn flush_truncated() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x41p"], &mut r);
        r.congested = true;
        p.push_unit(Position::Complete, &[b"\x41q"], &mut r);
        p.flush(&mut r);
        assert_eq!(
            r.take(),
            [rec(false, true, b"\x41p"), rec(true, false, b"\xc1")]
        );
        p.flush(&mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), []);
    }

    /// `flush` holds an end of sequence NAL, which filler can't follow.
    #[test]
    fn flush_end_of_sequence() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x41p"], &mut r);
        p.flush(&mut r);
        p.push_unit(Position::Complete, &[b"\x0a"], &mut r);
        p.flush(&mut r);
        assert_eq!(r.take(), [rec(false, true, b"\x41p")]);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, false, b"\x0a")]);
    }

    /// A NAL which exactly fits isn't fragmented; one byte more is.
    #[test]
    fn fu_a_boundary() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::new(4);
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x41abc"], &mut r);
        p.push_unit(Position::Complete, &[b"\x41abcd"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(
            r.take(),
            [
                rec(false, true, b"\x41abc"),
                rec(false, false, b"\x5c\x81ab"),
                rec(true, false, b"\x5c\x41cd"),
            ]
        );
    }

    /// NAL types which would be mistaken for aggregation or fragmentation
    /// packets are discarded by `push_unit`, including any continuation chunks.
    #[test]
    fn invalid_nal_type() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::new(100);
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x7cx"], &mut r); // type 28 (FU-A)
        p.push_unit(Position::Start, &[b"\x00x"], &mut r); // type 0
        p.push_unit(Position::End, &[b"yz"], &mut r);
        p.push_unit(Position::Complete, &[b"\x41p"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\x41p")]);
    }

    /// NALs with the F bit set are discarded too, even parameter sets.
    #[test]
    fn f_bit_discarded() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::new(100);
        let before = p.payload_format();
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Complete, &[b"\xe8\xee\x31\xb2\x1b"], &mut r); // damaged PPS
        p.push_unit(Position::Start, &[b"\xc1x"], &mut r); // damaged slice
        p.push_unit(Position::End, &[b"yz"], &mut r);
        p.push_unit(Position::Complete, &[b"\x41p"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\x41p")]);
        assert_eq!(p.payload_format(), before);
    }

    /// `push_frame` rejects invalid NAL types without delivering anything.
    #[test]
    fn push_frame_invalid_nal_type() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::new(100);
        let e = p
            .push_frame(
                frame(0, false),
                crate::codec::h26x::Framing::FourByteLength,
                b"\x00\x00\x00\x02\x41p\x00\x00\x00\x02\x7cx",
                &mut r,
            )
            .unwrap_err();
        assert!(e.to_string().contains("invalid type"), "{e}");
        assert_eq!(r.take(), []);
    }

    fn disposable(mut f: VideoFrameInfo) -> VideoFrameInfo {
        f.is_disposable = true;
        f
    }

    /// Congestion mid-fragment truncates the NAL: the fragment which would
    /// have been delivered next becomes its last, with the F bit set, and
    /// ends the frame. Frames are then dropped until a random access point.
    #[test]
    fn throttle_fu_a() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::new(6);
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Start, &[b"\x41abc"], &mut r);
        p.push_unit(Position::Middle, &[b"defghij"], &mut r);
        assert_eq!(
            r.take(),
            [
                rec(false, true, b"\x5c\x81abcd"),
                rec(false, false, b"\x5c\x01efgh")
            ]
        );
        r.congested = true;
        p.push_unit(Position::Middle, &[b"klmn"], &mut r);
        p.push_unit(Position::End, &[b"op"], &mut r);
        p.push_unit(Position::Complete, &[b"\x41q"], &mut r);
        assert_eq!(r.take(), []);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, false, b"\xdc\x41ijkl")]);

        // Uncongested, but awaiting a random access point.
        r.congested = false;
        p.start_frame(frame(1, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x41r"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), []);
        p.start_frame(frame(2, true), &mut r);
        p.push_unit(Position::Complete, &[b"\x65s"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\x65s")]);
        assert_eq!(r.discontinuities, 0);
    }

    /// Congestion before a NAL that isn't yet fragmenting truncates it to a
    /// single NAL unit packet.
    #[test]
    fn throttle_before_first_fragment() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::new(4);
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Start, &[b"\x41ab"], &mut r);
        r.congested = true;
        p.push_unit(Position::End, &[b"cdef"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\xc1abc")]);

        // Likewise when the buffered bytes fill the payload.
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::new(4);
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Start, &[b"\x41abc"], &mut r);
        r.congested = true;
        p.push_unit(Position::End, &[b"def"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\xc1abc")]);
    }

    /// Congestion at a NAL boundary truncates the next NAL to its header. A
    /// disposable frame's loss doesn't affect later frames.
    #[test]
    fn throttle_nal_boundary() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        p.start_frame(disposable(frame(0, false)), &mut r);
        p.push_unit(Position::Complete, &[b"\x01a"], &mut r);
        r.congested = true;
        p.push_unit(Position::Start, &[b"\x01b"], &mut r);
        p.push_unit(Position::End, &[b"c"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(
            r.take(),
            [rec(false, true, b"\x01a"), rec(true, false, b"\x81")]
        );
        r.congested = false;
        p.start_frame(frame(1, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x41d"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\x41d")]);
    }

    /// Congestion at a frame's start drops it entirely. In-band parameter
    /// sets in a dropped random access point take effect at the next one
    /// sent.
    #[test]
    fn throttle_frame_start() {
        const PPS_C: &[u8] = b"\x68\xee\x3c\x81";
        let mut p = packetizer(ParameterSetInsertion::EachKeyFrame);
        let mut r = Recorder::default();
        let before = p.payload_format();
        r.congested = true;
        p.start_frame(frame(0, true), &mut r);
        p.push_unit(Position::Complete, &[PPS_C], &mut r);
        p.push_unit(Position::Complete, &[b"\x65a"], &mut r);
        p.end_frame(&mut r);
        p.start_frame(disposable(frame(1, false)), &mut r);
        p.push_unit(Position::Complete, &[b"\x01b"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), []);
        assert_eq!(p.payload_format(), before);
        r.congested = false;
        p.start_frame(frame(2, true), &mut r);
        p.push_unit(Position::Complete, &[b"\x65c"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(
            r.take(),
            [rec(true, true, &stap_a_of(0x78, &[SPS, PPS_C, b"\x65c"]))]
        );
        assert_ne!(p.payload_format(), before);
    }

    /// A discontinuity abandons the frame, dropping held data, then drops
    /// frames until the next random access point.
    #[test]
    fn discontinuity() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x41p"], &mut r);
        p.discontinuity(&mut r);
        p.end_frame(&mut r); // no-op after a discontinuity.
        assert_eq!(r.take(), []);
        assert_eq!(r.discontinuities, 1);
        p.start_frame(frame(1, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x41q"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), []); // may depend on the lost data.
        p.start_frame(frame(2, true), &mut r);
        p.push_unit(Position::Complete, &[b"\x65r"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\x65r")]);
    }

    /// A frame with deps: `seq` with references `refs` and reference set
    /// `live`, in the GOP starting at `rap_seq`.
    fn deps_frame(seq: u64, rap_seq: u64, refs: &[u64], live: &[u64]) -> VideoFrameInfo {
        let deps = crate::codec::deps::FrameDeps::for_test(seq, rap_seq, refs, live, false);
        VideoFrameInfo {
            deps: Some(deps),
            ..frame(seq as i64, seq == rap_seq)
        }
    }

    /// Sends a single-NAL frame, returning what was delivered.
    fn send(p: &mut Packetizer, r: &mut Recorder, f: VideoFrameInfo) -> Vec<Recorded> {
        let nal: &[u8] = if f.is_random_access_point {
            b"\x65i"
        } else {
            b"\x41p"
        };
        p.start_frame(f, r);
        p.push_unit(Position::Complete, &[nal], r);
        p.end_frame(r);
        r.take()
    }

    /// With deps, after congestion drops a frame, the packetizer resumes at
    /// the first frame that doesn't depend on it, before the next random
    /// access point. This is Smart Codec's structure: a long-term IDR, P
    /// frames referencing the previous frame, and refresh frames
    /// referencing only the IDR.
    #[test]
    fn throttle_with_deps() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        assert_eq!(send(&mut p, &mut r, deps_frame(2, 2, &[], &[2])).len(), 1);
        assert_eq!(
            send(&mut p, &mut r, deps_frame(3, 2, &[2], &[2, 3])).len(),
            1
        );
        r.congested = true;
        assert_eq!(send(&mut p, &mut r, deps_frame(4, 2, &[3], &[2, 4])), []);
        r.congested = false;
        assert_eq!(send(&mut p, &mut r, deps_frame(5, 2, &[4], &[2, 5])), []);
        assert_eq!(
            send(&mut p, &mut r, deps_frame(6, 2, &[2], &[2, 6])),
            [rec(true, true, b"\x41p")]
        );
        assert_eq!(p.decode_tracker().last_delivered(), Some(6));
        assert!(p.decode_tracker().holds(2) && p.decode_tracker().holds(6));
    }

    /// Truncating a frame mid-way leaves it undelivered, so frames
    /// referencing it are dropped.
    #[test]
    fn throttle_truncation_with_deps() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        send(&mut p, &mut r, deps_frame(2, 2, &[], &[2]));
        p.start_frame(deps_frame(3, 2, &[2], &[2, 3]), &mut r);
        p.push_unit(Position::Complete, &[b"\x41a"], &mut r);
        r.congested = true;
        p.push_unit(Position::Complete, &[b"\x41b"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(
            r.take(),
            [rec(false, true, b"\x41a"), rec(true, false, b"\xc1")]
        );
        r.congested = false;
        assert!(!p.decode_tracker().holds(3));
        assert_eq!(send(&mut p, &mut r, deps_frame(4, 2, &[3], &[2, 4])), []);
    }

    /// A new packetizer starts at a random access point, skipping an open
    /// GOP's leading pictures that reference the previous GOP, unless a
    /// catchup plan brings it up to date.
    #[test]
    fn join_with_deps() {
        use crate::codec::deps::CatchupIndex;
        let frames = [
            deps_frame(2, 2, &[], &[2]),
            deps_frame(3, 2, &[2], &[2, 3]),
            deps_frame(4, 2, &[3], &[2, 4]),
        ];
        let mut index = CatchupIndex::default();
        for f in &frames {
            index.push(f.deps.as_ref().unwrap(), 1).for_each(drop);
        }

        // Without catchup, frame 5 is dropped.
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        assert_eq!(send(&mut p, &mut r, deps_frame(5, 2, &[4], &[2, 5])), []);

        // With it, frame 5 is sent.
        let mut p = packetizer(ParameterSetInsertion::Never);
        let plan = index.plan(p.decode_tracker()).unwrap();
        assert_eq!(plan.seqs(), [2, 3, 4]);
        for &s in plan.seqs() {
            assert_eq!(send(&mut p, &mut r, frames[s as usize - 2]).len(), 1);
        }
        assert_eq!(
            send(&mut p, &mut r, deps_frame(5, 2, &[4], &[2, 5])).len(),
            1
        );

        // A CRA at 6: its RASL picture 7 references 5, from the previous GOP.
        // A packetizer that joins at 6 skips 7 but sends 8.
        let mut p = packetizer(ParameterSetInsertion::Never);
        assert_eq!(
            send(&mut p, &mut r, deps_frame(6, 6, &[], &[5, 6])).len(),
            1
        );
        assert_eq!(send(&mut p, &mut r, deps_frame(7, 6, &[5, 6], &[6])), []);
        assert_eq!(
            send(&mut p, &mut r, deps_frame(8, 6, &[6], &[6, 8])).len(),
            1
        );
    }

    /// With deps, a discontinuity forgets the receiver's references but
    /// keeps its position. Numbering that restarts forgets both.
    #[test]
    fn discontinuity_with_deps() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        send(&mut p, &mut r, deps_frame(2, 2, &[], &[2]));
        send(&mut p, &mut r, deps_frame(3, 2, &[2], &[2, 3]));
        p.discontinuity(&mut r);
        assert_eq!(send(&mut p, &mut r, deps_frame(4, 2, &[2], &[2, 4])), []);
        assert_eq!(p.decode_tracker().last_delivered(), Some(3));

        // A new depacketizer without `with_first_seq` numbers frames afresh.
        assert_eq!(send(&mut p, &mut r, deps_frame(3, 2, &[2], &[2, 3])), []);
        assert_eq!(send(&mut p, &mut r, deps_frame(2, 2, &[], &[2])).len(), 1);
    }

    /// Misuse of `push_unit` and `end_frame` is tolerated rather than panicking.
    #[test]
    fn misuse() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();

        // Outside a frame: discarded.
        p.push_unit(Position::Complete, &[b"\x41x"], &mut r);

        p.start_frame(frame(0, false), &mut r);

        // Continuing a unit which wasn't started: discarded.
        p.push_unit(Position::Middle, &[b"x"], &mut r);
        p.push_unit(Position::End, &[b"x"], &mut r);

        // Starting a unit while another is in progress ends the other.
        p.push_unit(Position::Start, &[b"\x41a"], &mut r);
        p.push_unit(Position::Start, &[b"\x41b"], &mut r);

        // Ending the frame mid-unit ends the unit.
        p.end_frame(&mut r);
        assert_eq!(
            r.take(),
            [rec(true, true, b"\x58\x00\x02\x41a\x00\x02\x41b")]
        );
    }

    /// Payloads carry their position within the frame, and the frame's
    /// properties.
    #[test]
    fn payload_metadata() {
        #[derive(Default)]
        struct Meta(Vec<(Position, bool, bool)>);
        impl PayloadSink for Meta {
            fn payload(&mut self, p: &Payload<'_>) {
                assert_eq!(p.mark(), p.position().is_last());
                self.0
                    .push((p.position(), p.is_random_access_point(), p.is_disposable()));
            }
            fn max_payload_size(&self) -> u16 {
                4
            }
        }
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut m = Meta::default();
        p.start_frame(frame(0, true), &mut m);
        p.push_unit(Position::Complete, &[b"\x65abcdef"], &mut m); // three FU-As.
        p.end_frame(&mut m);
        p.start_frame(frame(1, false).with_disposable(true), &mut m);
        p.push_unit(Position::Complete, &[b"\x01p"], &mut m);
        p.end_frame(&mut m);
        assert_eq!(
            m.0,
            [
                (Position::Start, true, false),
                (Position::Middle, true, false),
                (Position::End, true, false),
                (Position::Complete, false, true),
            ]
        );
    }

    /// `VideoParameters::parameter_sets` returns the SPS and PPS as given.
    #[test]
    fn parameter_sets() {
        let p = VideoParameters::from_h264_parameter_sets([SPS, PPS]).unwrap();
        assert_eq!(p.parameter_sets().collect::<Vec<_>>(), [SPS, PPS]);
    }

    /// `VideoParameters` is a pointer-sized handle. Clones share contents;
    /// separately built parameters with the same sets are still equal, with
    /// equal hashes.
    #[test]
    fn parameters_handle() {
        use std::hash::BuildHasher as _;
        assert_eq!(size_of::<VideoParameters>(), size_of::<usize>());
        let a = VideoParameters::from_h264_parameter_sets([SPS, PPS]).unwrap();
        let b = VideoParameters::from_h264_parameter_sets([PPS, SPS]).unwrap();
        assert!(!std::sync::Arc::ptr_eq(&a.0, &b.0));
        assert_eq!(a, b);
        let h = std::hash::RandomState::new();
        assert_eq!(h.hash_one(&a), h.hash_one(&b));
        let c = a.clone();
        assert!(std::sync::Arc::ptr_eq(&a.0, &c.0));
        assert_ne!(
            a,
            VideoParameters::from_h264_parameter_sets([SPS_B, PPS_B]).unwrap()
        );
    }

    /// The payload format is available from the parameters alone.
    #[test]
    fn payload_format_from_parameters() {
        let p = packetizer(ParameterSetInsertion::Never);
        assert_eq!(p.parameters().payload_format(), Some(p.payload_format()));
    }

    /// `push_frame` splits Annex B data and takes over in-band parameter sets.
    #[test]
    fn push_frame_annex_b() {
        let mut p = packetizer(ParameterSetInsertion::EachKeyFrame);
        let mut r = Recorder::default();
        let mut data = Vec::new();
        for nal in [SPS_B, PPS_B, b"\x65idr"] {
            data.extend_from_slice(b"\x00\x00\x00\x01");
            data.extend_from_slice(nal);
        }
        data.extend_from_slice(b"\x00\x00"); // trailing_zero_8bits
        p.push_frame(
            frame(0, true),
            crate::codec::h26x::Framing::AnnexB,
            &data,
            &mut r,
        )
        .unwrap();
        let mut expected = vec![0x78];
        for nal in [SPS_B, PPS_B, b"\x65idr"] {
            expected.extend_from_slice(&(nal.len() as u16).to_be_bytes());
            expected.extend_from_slice(nal);
        }
        assert_eq!(r.take(), [rec(true, true, &expected)]);
        assert!(
            p.payload_format()
                .fmtp()
                .unwrap()
                .contains("profile-level-id=64001E")
        );

        // Repeated parameter sets are inserted once, not duplicated.
        p.push_frame(
            frame(1, true),
            crate::codec::h26x::Framing::AnnexB,
            &data,
            &mut r,
        )
        .unwrap();
        assert_eq!(r.take(), [rec(true, true, &expected)]);

        assert!(
            p.push_frame(
                frame(2, false),
                crate::codec::h26x::Framing::AnnexB,
                b"\x41p",
                &mut r
            )
            .is_err()
        );
    }

    /// In-band parameter sets supplied via `push_unit`, even in pieces, are
    /// taken over: applied before the frame's first other unit (after any
    /// access unit delimiter) and inserted there as the option says, just
    /// as with `push_frame`.
    /// Tests in-band parameter sets with new ids: a PPS adds to the sets in
    /// effect; an SPS replaces the active one and its PPSs.
    #[test]
    fn in_band_parameter_sets_with_new_ids() {
        const PPS1: &[u8] = b"\x68\x5b\x8f\x20"; // PPS 1, referring to SPS 0.
        const SPS1: &[u8] =
            b"\x67\x4d\x00\x2a\x45\x6a\x07\x80\x22\x7e\x58\x40\x00\x00\x03\x00\x40\x00\x00\x0c\xa1";
        const PPS2: &[u8] = b"\x68\x6a\xe3\xc8"; // PPS 2, referring to SPS 1.
        let mut p = packetizer(ParameterSetInsertion::EachKeyFrame);
        let mut r = Recorder::default();
        let mut push = |p: &mut Packetizer, ts, nals: &[&[u8]]| {
            p.start_frame(frame(ts, true), &mut r);
            for nal in nals {
                p.push_unit(Position::Complete, &[nal], &mut r);
            }
            p.end_frame(&mut r);
            p.parameters()
                .parameter_sets()
                .map(<[u8]>::to_vec)
                .collect::<Vec<_>>()
        };
        assert_eq!(push(&mut p, 0, &[PPS1, b"\x65idr"]), [SPS, PPS, PPS1]);
        assert!(p.payload_format().fmtp().unwrap().contains(&format!(
            "sprop-parameter-sets={},{},{}",
            base64::engine::general_purpose::STANDARD.encode(SPS),
            base64::engine::general_purpose::STANDARD.encode(PPS),
            base64::engine::general_purpose::STANDARD.encode(PPS1),
        )));
        assert_eq!(push(&mut p, 1, &[SPS1, PPS2, b"\x65idr"]), [SPS1, PPS2]);
    }

    #[test]
    fn push_unit_in_band_parameter_sets() {
        let au: [&[u8]; 5] = [b"\x09\xf0", SPS_B, PPS_B, b"\x06sei", b"\x65idr"];
        let mut p = packetizer(ParameterSetInsertion::EachKeyFrame);
        let mut r = Recorder::default();
        p.start_frame(frame(0, true), &mut r);
        for nal in au {
            if nal == SPS_B {
                p.push_unit(Position::Start, &[&nal[..1], &nal[1..5]], &mut r);
                p.push_unit(Position::End, &[&nal[5..]], &mut r);
            } else {
                p.push_unit(Position::Complete, &[nal], &mut r);
            }
        }
        p.end_frame(&mut r);
        let streamed = r.take();
        assert_eq!(streamed, [rec(true, true, &stap_a_of(0x78, &au))]);
        assert!(
            p.payload_format()
                .fmtp()
                .unwrap()
                .contains("profile-level-id=64001E")
        );

        // The same through `push_frame`.
        let mut p = packetizer(ParameterSetInsertion::EachKeyFrame);
        let mut data = Vec::new();
        for nal in au {
            data.extend_from_slice(&(nal.len() as u32).to_be_bytes());
            data.extend_from_slice(nal);
        }
        p.push_frame(
            frame(0, true),
            crate::codec::h26x::Framing::FourByteLength,
            &data,
            &mut r,
        )
        .unwrap();
        assert_eq!(r.take(), streamed);

        // Repeated parameter sets are inserted once, not duplicated.
        p.start_frame(frame(1, true), &mut r);
        for nal in au {
            p.push_unit(Position::Complete, &[nal], &mut r);
        }
        p.end_frame(&mut r);
        assert_eq!(r.take(), streamed);
    }

    /// With `EachKeyFrame`, in-band copies of the current parameter sets
    /// replace the inserted ones rather than duplicating them.
    #[test]
    fn in_band_parameter_sets_not_duplicated() {
        let mut p = packetizer(ParameterSetInsertion::EachKeyFrame);
        let mut r = Recorder::default();
        p.start_frame(frame(0, true), &mut r);
        for nal in [SPS, PPS, b"\x65idr"] {
            p.push_unit(Position::Complete, &[nal], &mut r);
        }
        p.end_frame(&mut r);
        assert_eq!(
            r.take(),
            [rec(true, true, &stap_a_of(0x78, &[SPS, PPS, b"\x65idr"]))]
        );
    }

    /// At a random access point, a parameter set after the insertion point
    /// but before the first VCL NAL is delivered where it was supplied if
    /// it's a change, and applied.
    #[test]
    fn late_parameter_set() {
        let mut p = packetizer(ParameterSetInsertion::EachKeyFrame);
        let mut r = Recorder::default();
        let before = p.payload_format();
        p.start_frame(frame(0, true), &mut r);
        for nal in [b"\x06sei", PPS_B, b"\x65idr"] {
            p.push_unit(Position::Complete, &[nal], &mut r);
        }
        p.end_frame(&mut r);
        assert_eq!(
            r.take(),
            [rec(
                true,
                true,
                &stap_a_of(0x78, &[SPS, PPS, b"\x06sei", PPS_B, b"\x65idr"])
            )]
        );
        assert_ne!(p.payload_format(), before);

        // Not inserted again until the next random access point.
        p.start_frame(frame(1, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x41p"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\x41p")]);

        // A repeat of the now-current set after the insertion point isn't
        // delivered.
        p.start_frame(frame(2, false), &mut r);
        for nal in [b"\x06sei", PPS_B, b"\x41p"] {
            p.push_unit(Position::Complete, &[nal], &mut r);
        }
        p.end_frame(&mut r);
        assert_eq!(
            r.take(),
            [rec(true, true, &stap_a_of(0x58, &[b"\x06sei", b"\x41p"]))]
        );
    }

    /// A frame which isn't a random access point and changes the parameters
    /// in-band, before or after its insertion point, is dropped, as are the
    /// frames after it until the next random access point, which applies the
    /// change. The parameters don't change until then.
    #[test]
    fn mid_gop_parameter_change() {
        for (late, insertion) in [
            (false, ParameterSetInsertion::EachKeyFrame),
            (true, ParameterSetInsertion::EachKeyFrame),
            (false, ParameterSetInsertion::Never),
        ] {
            let mut p = packetizer(insertion);
            let mut r = Recorder::default();
            let before = p.payload_format();
            p.start_frame(frame(0, false), &mut r);
            let nals: [&[u8]; 3] = if late {
                [b"\x06sei", PPS_B, b"\x41p"]
            } else {
                [PPS_B, b"\x06sei", b"\x41p"]
            };
            for nal in nals {
                p.push_unit(Position::Complete, &[nal], &mut r);
            }
            p.end_frame(&mut r);
            p.start_frame(frame(1, false), &mut r);
            p.push_unit(Position::Complete, &[b"\x41q"], &mut r);
            p.end_frame(&mut r);
            assert_eq!(r.take(), [], "late={late}");
            assert_eq!(p.payload_format(), before);

            p.start_frame(frame(2, true), &mut r);
            p.push_unit(Position::Complete, &[b"\x65r"], &mut r);
            p.end_frame(&mut r);
            let expected = match insertion {
                ParameterSetInsertion::Never => b"\x65r".to_vec(),
                _ => stap_a_of(0x78, &[SPS, PPS_B, b"\x65r"]),
            };
            assert_eq!(r.take(), [rec(true, true, &expected)]);
            assert_ne!(p.payload_format(), before);
        }
    }

    /// Parameter sets after a frame's first VCL NAL, or in a frame of their
    /// own, are for the next frame: no loss if that's a random access point.
    #[test]
    fn parameter_sets_before_random_access_point() {
        let mut p = packetizer(ParameterSetInsertion::EachKeyFrame);
        let mut r = Recorder::default();
        let before = p.payload_format();
        p.start_frame(frame(0, false), &mut r);
        for nal in [b"\x41p", PPS_B] {
            p.push_unit(Position::Complete, &[nal], &mut r);
        }
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\x41p")]);
        assert_eq!(p.payload_format(), before);
        p.start_frame(frame(1, false), &mut r);
        p.push_unit(Position::Complete, &[SPS_B], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), []);
        p.start_frame(frame(2, true), &mut r);
        p.push_unit(Position::Complete, &[b"\x65r"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(
            r.take(),
            [rec(true, true, &stap_a_of(0x78, &[SPS_B, PPS_B, b"\x65r"]))]
        );
    }

    /// Filler data supplied by the caller, whole or in chunks, isn't sent.
    #[test]
    fn filler_dropped() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x41p"], &mut r);
        p.push_unit(Position::Start, &[b"\x0c\xff"], &mut r);
        p.push_unit(Position::End, &[b"\xff\x80"], &mut r);
        p.push_unit(Position::Complete, &[b"\x0c\xff\x80"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\x41p")]);
    }

    /// An in-band SPS which differs from the current one only in trailing
    /// data isn't a change, before or after the insertion point.
    #[test]
    fn in_band_sps_trailing_data() {
        let sps_with_trailing = [SPS, b"\x01\x02"].concat();
        let mut p = packetizer(ParameterSetInsertion::EachKeyFrame);
        let mut r = Recorder::default();
        let before = p.payload_format();
        p.start_frame(frame(0, false), &mut r);
        for nal in [
            b"\x06sei",
            &sps_with_trailing[..],
            b"\x41p",
            &sps_with_trailing[..],
        ] {
            p.push_unit(Position::Complete, &[nal], &mut r);
        }
        p.end_frame(&mut r);
        assert_eq!(
            r.take(),
            [rec(true, true, &stap_a_of(0x58, &[b"\x06sei", b"\x41p"]))]
        );
        assert_eq!(p.payload_format(), before);
    }

    /// In-band parameter sets which can't be parsed are passed through at
    /// the insertion point, leaving the parameters unchanged.
    #[test]
    fn unparsed_parameter_set() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        let before = p.payload_format();
        p.start_frame(frame(0, true), &mut r);
        for nal in [&b"\x67\x00"[..], b"\x65idr"] {
            p.push_unit(Position::Complete, &[nal], &mut r);
        }
        p.end_frame(&mut r);
        assert_eq!(
            r.take(),
            [rec(
                true,
                true,
                &stap_a_of(0x78, &[b"\x67\x00", b"\x65idr"])
            )]
        );
        assert_eq!(p.payload_format(), before);

        p.start_frame(frame(1, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x41p"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\x41p")]);
    }

    /// An unparsed set after a random access point's insertion point is
    /// passed through once: where it was supplied if it's delivered there,
    /// else at the next random access point's insertion point.
    #[test]
    fn late_unparsed_parameter_set() {
        let unparsed = &b"\x67\x00"[..];
        for insertion in [
            ParameterSetInsertion::EachKeyFrame,
            ParameterSetInsertion::Never,
        ] {
            let sets: &[&[u8]] = match insertion {
                ParameterSetInsertion::Never => &[],
                _ => &[SPS, PPS],
            };
            let mut p = packetizer(insertion);
            let mut r = Recorder::default();
            p.start_frame(frame(0, true), &mut r);
            for nal in [b"\x06sei", unparsed, b"\x65idr"] {
                p.push_unit(Position::Complete, &[nal], &mut r);
            }
            p.end_frame(&mut r);
            let mut nals = sets.to_vec();
            nals.push(b"\x06sei");
            if !sets.is_empty() {
                nals.push(unparsed);
            }
            nals.push(b"\x65idr");
            assert_eq!(
                r.take(),
                [rec(true, true, &stap_a_of(0x78, &nals))],
                "{insertion:?}"
            );

            p.start_frame(frame(1, true), &mut r);
            p.push_unit(Position::Complete, &[b"\x65idr"], &mut r);
            p.end_frame(&mut r);
            let mut nals = sets.to_vec();
            if sets.is_empty() {
                nals.push(unparsed);
            }
            nals.push(b"\x65idr");
            assert_eq!(
                r.take(),
                [rec(true, true, &stap_a_of(0x78, &nals))],
                "{insertion:?}"
            );
        }
    }

    /// An in-band PPS alone keeps the current SPS active, even when the
    /// current PPS's id differs from the SPS's.
    #[test]
    fn new_pps_keeps_active_sps() {
        const PPS_1: &[u8] = b"\x68\x5b\x8f\x20"; // pps_id 1, sps_id 0.
        let params = VideoParameters::from_h264_parameter_sets([SPS, PPS_1]).unwrap();
        let mut p = Packetizer::new(
            &params,
            VideoPacketizerOptions::default()
                .parameter_set_insertion(ParameterSetInsertion::EachKeyFrame),
        )
        .unwrap();
        let mut r = Recorder::default();
        p.start_frame(frame(0, true), &mut r);
        for nal in [PPS, b"\x65idr"] {
            p.push_unit(Position::Complete, &[nal], &mut r);
        }
        p.end_frame(&mut r);
        assert_eq!(
            r.take(),
            [rec(
                true,
                true,
                &stap_a_of(0x78, &[SPS, PPS, PPS_1, b"\x65idr"])
            )]
        );
    }

    /// In-band parameter sets in a random access point dropped for
    /// congestion take effect at the next one sent, which inserts them.
    #[test]
    fn parameter_sets_in_dropped_frame() {
        let mut p = packetizer(ParameterSetInsertion::EachKeyFrame);
        let mut r = Recorder {
            congested: true,
            ..Default::default()
        };
        let before = p.payload_format();
        p.start_frame(frame(0, true), &mut r);
        for nal in [SPS_B, PPS_B, b"\x65idr"] {
            p.push_unit(Position::Complete, &[nal], &mut r);
        }
        p.end_frame(&mut r);
        assert_eq!(r.take(), []);
        assert_eq!(p.payload_format(), before);

        r.congested = false;
        p.start_frame(frame(1, true), &mut r);
        p.push_unit(Position::Complete, &[b"\x65idr"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(
            r.take(),
            [rec(
                true,
                true,
                &stap_a_of(0x78, &[SPS_B, PPS_B, b"\x65idr"])
            )]
        );
        assert!(
            p.payload_format()
                .fmtp()
                .unwrap()
                .contains("profile-level-id=64001E")
        );
    }
}
