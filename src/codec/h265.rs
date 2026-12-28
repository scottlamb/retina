// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! [H.265](https://www.itu.int/rec/T-REC-H.265)-encoded video,
//! with RTP encoding as in [RFC 7798](https://tools.ietf.org/html/rfc7798).

#[doc(hidden)] // `pub` only for fuzz tests.
pub mod nal;

mod analyzer;
mod record;

#[cfg(not(feature = "unstable-codec-analyzer"))]
pub(crate) use analyzer::Analyzer;
#[cfg(feature = "unstable-codec-analyzer")]
#[cfg_attr(docsrs, doc(cfg(feature = "unstable-codec-analyzer")))]
pub use analyzer::Analyzer;

use std::convert::TryFrom;

use base64::Engine as _;
use bytes::Bytes;

use crate::buf::{BufRange, MarkBuf};
use crate::codec::h26x::{
    KeyedSet, NalAnalyzer as _, RbspEnd, SetKey, SetKind, SetTable, TolerantBitReader,
};
use crate::codec::{FmtpParser, LossReason, VideoHandler, VideoParameters};
use crate::inputs::Input as _;
use crate::rtp::ReceivedPacketRef;

/// Returns parameters for the given VPS, SPS, and PPS, in that order.
pub(super) fn parameters_from_sets(sets: &[&[u8]]) -> Result<VideoParameters, super::Error> {
    InternalParameters::from_sets(sets.iter().copied(), true).map(|p| p.generic_parameters)
}

/// A [super::Depacketizer] implementation which finds access unit boundaries
/// and produces unfragmented NAL units as specified in [RFC
/// 7798](https://tools.ietf.org/html/rfc7798).
///
/// This inspects the contents of the NAL units only minimally, and largely for
/// logging. In particular, it doesn't completely enforce verify compliance with
/// H.265 section 7.4.2.4 "Order of NAL units and association to coded pictures,
/// access units and coded video sequences". For compatibility with some broken
/// cameras that change timestamps or set the mark bit mid-AU, it does extend
/// AUs if they end with parameter sets or prefix SEI. See `can_end_au`.
///
/// Currently expects that the stream starts at an access unit boundary unless
/// packet loss is indicated.
#[derive(Debug)]
pub(crate) struct Depacketizer<Ctx> {
    input_state: DepacketizerInputState,

    /// Completed items ready to be pulled via the test-only `push_collect`/`pull` interface.
    #[cfg(test)]
    pending: super::testutil::Pending,

    /// The transport-independent layer, which holds the current access unit's
    /// NALs (in state `PreMark`) and the stream's parameters.
    analyzer: Analyzer<Ctx>,

    /// True if we've seen a FU sequence where the NAL headers differ between
    /// fragments.
    seen_inconsistent_fu_nal_hdr: bool,

    /// True if we've seen a FU with both S and E bits set (a single-fragment
    /// FU, forbidden by RFC 7798 section 4.4.3).
    seen_single_fragment_fu: bool,

    /// See [`super::VideoDepacketizer::set_max_frame_bytes`].
    max_frame_bytes: usize,

    /// The format used by the test-only `push_collect`/`pull` interface.
    #[cfg(test)]
    test_format: super::FrameFormat,
}

type Nal = super::h26x::Nal<nal::Header>;

impl super::h26x::NalHeader for nal::Header {
    type Bytes = [u8; 2];

    #[inline]
    fn bytes(self) -> [u8; 2] {
        *self
    }

    #[inline]
    fn is_stripped(self) -> bool {
        matches!(
            self.unit_type(),
            nal::UnitType::VpsNut
                | nal::UnitType::SpsNut
                | nal::UnitType::PpsNut
                | nal::UnitType::FdNut
        )
    }

    #[inline]
    fn is_filler(self) -> bool {
        self.unit_type() == nal::UnitType::FdNut
    }
}

/// RTP-level state of an access unit being accumulated during `PreMark` state.
/// The rest of its state is in the [`Analyzer`].
#[derive(Debug)]
struct AccessUnit {
    /// The initial header of the NAL being assembled from fragmentation
    /// units, if any.
    fu: Option<nal::Header>,

    /// Payload bytes retained since the access unit started or the analyzer
    /// last released its data, for [`Depacketizer::max_frame_bytes`].
    retained: usize,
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

impl<Ctx: Clone> Depacketizer<Ctx> {
    pub(super) fn new(
        clock_rate: u32,
        format_specific_params: Option<&str>,
    ) -> Result<Self, super::Error> {
        if clock_rate != 90_000 {
            return Err(super::Error::invalid(format!(
                "invalid H.265 clock rate {clock_rate}; must always be 90000"
            )));
        }

        let parameters = match format_specific_params {
            None => None,
            // The sprop parameters are optional (RFC 7798 section 7.1); without them
            // the parameter sets come in-band.
            Some(fp)
                if !FmtpParser::new(fp)
                    .any(|(k, _)| matches!(k, "sprop-vps" | "sprop-sps" | "sprop-pps")) =>
            {
                tracing::debug!(
                    fmtp = ?fp,
                    "No parameter sets in H.265 format-specific-params; expecting them in-band"
                );
                None
            }
            Some(fp) => match InternalParameters::parse_format_specific_params(fp) {
                Ok(p) => Some(p),
                Err(e) => {
                    tracing::warn!(
                        fmtp = ?fp,
                        error = %e,
                        "Ignoring bad H.265 format-specific-params"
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
            seen_inconsistent_fu_nal_hdr: false,
            seen_single_fragment_fu: false,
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
            fu: None,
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
        let evicted = self.analyzer.is_evicted();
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
                        if access_unit.fu.is_some() {
                            // Something went wrong: perhaps the end of the last fragmentation unit was dropped
                            // without loss being indicated. Report corruption, but also process the current packet.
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
                            let last_nal_hdr = self
                                .analyzer
                                .last_nal_hdr()
                                .ok_or_else(|| "nals should not be empty".to_string())?;
                            if can_end_au(last_nal_hdr.unit_type()) {
                                self.analyzer.finish_au_with(buf, &meta.ctx, handler);
                                self.start_au(meta)
                            } else {
                                tracing::debug!(
                                    nal_header = ?last_nal_hdr,
                                    "Bogus mid-access unit timestamp change"
                                );
                                self.analyzer.set_au_timestamp(meta.timestamp);
                                access_unit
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

        if payload_len < 2 {
            return Err("Short NAL".into());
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
        self.analyzer.pin_at(buf, pkt.pin_pos());

        let payload = pkt.payload();

        let hdr_bytes = payload.peek_array::<2>();
        let hdr = nal::Header::try_from(hdr_bytes).map_err(|e| e.0)?;

        match u8::from(hdr.unit_type()) {
            0..=47 => {
                // Single NAL Unit. https://datatracker.ietf.org/doc/html/rfc7798#section-4.4.1
                if access_unit.fu.is_some() {
                    return Err(format!(
                        "Non-fragmented NAL {hdr:?} while fragment in progress"
                    ));
                }
                self.push_nal(buf, hdr_bytes, payload_pos + 2, payload_len - 2)?;
            }
            48 => {
                // Aggregation Packet. https://datatracker.ietf.org/doc/html/rfc7798#section-4.4.2
                if access_unit.fu.is_some() {
                    return Err(format!(
                        "Aggregation packet {hdr:?} while fragment in progress"
                    ));
                }
                // Skip the 2-byte AP header.
                let mut payload = payload;
                payload.advance(2);
                let mut pos = payload_pos + 2;
                loop {
                    if payload.len() < 2 {
                        return Err(format!(
                            "AP has {} remaining bytes; expecting 2-byte length",
                            payload.len(),
                        ));
                    }
                    let nal_len = u16::from_be_bytes(payload.peek_array::<2>());
                    payload.advance(2);
                    pos += 2;
                    if usize::from(nal_len) > payload.len() {
                        return Err(format!(
                            "AP too short: {} bytes remaining, expecting {nal_len}-byte NAL",
                            payload.len(),
                        ));
                    }
                    if nal_len < 2 {
                        return Err("Short NAL".into());
                    }
                    self.push_nal(buf, payload.peek_array::<2>(), pos + 2, nal_len - 2)?;
                    payload.advance(usize::from(nal_len));
                    pos += u64::from(nal_len);
                    if payload.is_empty() {
                        break;
                    }
                }
            }
            49 => {
                // Fragmentation Unit. https://datatracker.ietf.org/doc/html/rfc7798#section-4.4.3
                // Empty fragments are silly but allowed.
                if payload_len < 3 {
                    return Err(format!("FU len {payload_len} too short"));
                }
                let fu_header = payload.byte_at(2);
                let start = (fu_header & 0b10000000) != 0;
                let end = (fu_header & 0b01000000) != 0;
                let fu_type = nal::UnitType::try_from(fu_header & 0b00111111)
                    .expect("all 6-bit ints should be valid UnitTypes");
                let hdr = hdr.with_unit_type(fu_type);

                // Note: as only `tx-mode` `SRST` is supported, there is no DONL
                // field to decode.

                if !end && mark {
                    return Err("FU pkt with MARK && !END".into());
                }
                let frag = BufRange {
                    pos: payload_pos + 3,
                    len: u32::from(payload_len - 3),
                };
                match (start, access_unit.fu.take()) {
                    (true, Some(_)) => {
                        return Err("FU with start bit while frag in progress".into());
                    }
                    (true, None) => {
                        if end && !self.seen_single_fragment_fu {
                            // RFC 7798 section 4.4.3: "the Start bit and End bit MUST NOT both be
                            // set to one in the same FU header". Some cameras violate this by
                            // wrapping small NALs in a single-fragment FU.
                            // Tolerate by treating them as a complete NAL.
                            tracing::warn!(
                                fu_header = format_args!("{fu_header:02x}"),
                                "FU header has both start and end bits set; \
                                 treating as a complete NAL. \
                                 Will not log about this again for this stream."
                            );
                            self.seen_single_fragment_fu = true;
                        }
                        self.analyzer
                            .start_nal(&*hdr, buf, frag.pos, crate::to_usize(frag.len))
                            .map_err(|e| e.to_string())?;
                        self.push_fragment(buf, None, end)?;
                        if !end {
                            access_unit.fu = Some(hdr);
                        }
                    }
                    (false, Some(initial_hdr)) => {
                        if hdr != initial_hdr && !self.seen_inconsistent_fu_nal_hdr {
                            tracing::warn!(
                                initial_nal_header = ?initial_hdr,
                                nal_header = ?hdr,
                                "FU has inconsistent NAL header; \
                                 will not log about this again for this stream",
                            );
                            self.seen_inconsistent_fu_nal_hdr = true;
                        }
                        self.push_fragment(buf, Some(frag), end)?;
                        if !end {
                            access_unit.fu = Some(initial_hdr);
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
                        return Err("FU has start bit unset while no frag in progress".into());
                    }
                }
            }
            _ => return Err(format!("unexpected/bad nal header {hdr:?}")),
        }

        self.analyzer.stream_with(buf, handler);
        if !self.analyzer.has_mark() {
            access_unit.retained = 0;
        }
        self.input_state = if mark {
            let last_nal_hdr = self
                .analyzer
                .last_nal_hdr()
                .ok_or_else(|| "nals should not be empty after mark".to_string())?;
            if can_end_au(last_nal_hdr.unit_type()) {
                self.analyzer.finish_au_with(buf, &meta.ctx, handler);
                DepacketizerInputState::New
            } else {
                tracing::debug!(
                    nal_header = ?last_nal_hdr,
                    "Bogus mid-access unit mark"
                );
                self.analyzer.set_au_timestamp(timestamp);
                DepacketizerInputState::PreMark(access_unit)
            }
        } else {
            DepacketizerInputState::PreMark(access_unit)
        };
        Ok(())
    }

    /// Supplies a complete NAL with the given header, whose body is at
    /// `[pos, pos + len)`.
    fn push_nal(&mut self, buf: &MarkBuf, hdr: [u8; 2], pos: u64, len: u16) -> Result<(), String> {
        self.analyzer
            .start_nal(&hdr, buf, pos, usize::from(len))
            .map_err(|e| e.to_string())?;
        self.push_fragment(buf, None, true)
    }

    /// Supplies part of the NAL in progress, ending it if `end`.
    fn push_fragment(
        &mut self,
        buf: &MarkBuf,
        frag: Option<BufRange>,
        end: bool,
    ) -> Result<(), String> {
        if let Some(frag) = frag {
            self.analyzer
                .extend_nal(buf, frag.pos, crate::to_usize(frag.len))
                .map_err(|e| e.to_string())?;
        }
        if end {
            self.analyzer.finish_nal().map_err(|e| e.to_string())?;
        }
        Ok(())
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

    /// Returns the parameter set NALs to prepend to the frame in the given format.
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
        if !prepend {
            return None;
        }
        self.parameters
            .as_ref()
            .map(|p| p.generic_parameters.parameter_sets().collect())
    }

    pub(super) fn data_len(&self, format: super::FrameFormat) -> Option<usize> {
        let au = self.au.as_ref()?;
        let params = self.prepend_params(format);
        Some(super::h26x::frame_len(
            au.nals,
            params.as_ref().map_or(&[][..], |p| &p[..]),
        ))
    }

    pub(super) fn visit(
        &self,
        format: super::FrameFormat,
        visitor: &mut impl FnMut(&[u8]),
    ) -> bool {
        let Some(au) = self.au.as_ref() else {
            return false;
        };
        let params = self.prepend_params(format);
        super::h26x::visit_frame(
            au.nals,
            au.pieces,
            au.buf,
            params.as_ref().map_or(&[][..], |p| &p[..]),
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

/// Returns true for a "random access skipped leading (RASL)" VCL NAL unit.
///
/// H.265 section 7.4.2.2 / Table 7-1: these may reference pictures preceding
/// their associated IRAP picture in decoding order.
fn is_rasl(hdr: nal::Header) -> bool {
    matches!(hdr.unit_type(), nal::UnitType::RaslN | nal::UnitType::RaslR)
}

/// Returns true if we allow the given NAL unit type to end an access unit.
fn can_end_au(nal_unit_type: nal::UnitType) -> bool {
    // H.265 section 7.4.2.4.4 "Order of NAL units and coded pictures and their
    // association to access units" says "When any VPS NAL units, SPS NAL units,
    // PPS NAL units, prefix SEI NAL units, NAL units with nal_unit_type in the
    // range of RSV_NVCL41..RSV_NVCL44, or NAL units with nal_unit_type in the
    // range of UNSPEC48..UNSPEC55 are present, they shall not follow the last
    // VCL NAL unit of the access unit."
    !matches!(
        nal_unit_type,
        nal::UnitType::VpsNut
            | nal::UnitType::SpsNut
            | nal::UnitType::PpsNut
            | nal::UnitType::PrefixSeiNut
            | nal::UnitType::RsvNvcl41
            | nal::UnitType::RsvNvcl42
            | nal::UnitType::RsvNvcl43
            | nal::UnitType::RsvNvcl44
            | nal::UnitType::Unspec48
            | nal::UnitType::Unspec49
            | nal::UnitType::Unspec50
            | nal::UnitType::Unspec51
            | nal::UnitType::Unspec52
            | nal::UnitType::Unspec53
            | nal::UnitType::Unspec54
            | nal::UnitType::Unspec55
    )
}

#[derive(Clone, Debug)]
struct InternalParameters {
    /// The parameters presented: those of the active sets in `in_band`, or an
    /// override set via [`VideoFrameStart::set_parameters`].
    generic_parameters: super::VideoParameters,

    /// Every parameter set received in-band (or via `sprop-*`, or out of
    /// band), as received, by key. A decoder keeps them all; each picture's
    /// PPS chooses among them.
    in_band: SetTable,

    /// The id of the active SPS within `in_band`.
    active_sps: u32,

    seen_extra_trailing_data: bool,

    /// The active SPS's `sps_max_sub_layers_minus1 + 1`.
    max_sub_layers: u8,

    /// For parsing slice segment headers' references, by PPS id: each PPS in
    /// `in_band` that parses, along with its SPS.
    slice_params: std::sync::Arc<[(u32, nal::SliceParams)]>,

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
        if !parameters.is_for(super::VideoCodec::H265) {
            return Err(super::Error::invalid(
                "parameters aren't for an H.265 stream",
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

/// Returns a parameter set NAL unit's key and referent, without copying it.
fn nal_set_key(nal: &[u8]) -> Result<(SetKey, u32), String> {
    let hex = crate::hex::LimitedHex::new(nal, 64);
    let (hdr, bits) = nal::split(nal).map_err(|e| format!("{e}: {hex}"))?;
    nal::set_key(hdr, bits).map_err(|e| format!("{e}: {hex}"))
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

/// Parses an SPS, returning it and its canonical form; see
/// [`super::h26x::canonical_nal`].
fn parse_sps(nal: &[u8]) -> Result<(nal::Sps, Bytes, bool), super::Error> {
    let hex = crate::hex::LimitedHex::new(nal, 256);
    let (_, bits) = nal::split(nal).map_err(|e| {
        super::Error::invalid(format!("{e}\nwhile parsing SPS: {hex}")).with_source(e)
    })?;
    let mut end = RbspEnd::default();
    let sps = nal::Sps::from_bits(TolerantBitReader::new(bits, &mut end)).map_err(|e| {
        super::Error::invalid(format!("{e}\nwhile parsing SPS: {hex}")).with_source(e)
    })?;
    let canonical = Bytes::copy_from_slice(&super::h26x::canonical_nal(nal, 2, &end));
    Ok((sps, canonical, end.has_extra_trailing_data))
}

/// As [`parse_sps`], for a PPS.
fn parse_pps(nal: &[u8]) -> Result<(nal::Pps, Bytes, bool), super::Error> {
    let hex = crate::hex::LimitedHex::new(nal, 256);
    let (_, bits) = nal::split(nal).map_err(|e| {
        super::Error::invalid(format!("{e}\nwhile parsing PPS: {hex}")).with_source(e)
    })?;
    let mut end = RbspEnd::default();
    let pps = nal::Pps::from_bits(TolerantBitReader::new(bits, &mut end)).map_err(|e| {
        super::Error::invalid(format!("{e}\nwhile parsing PPS: {hex}")).with_source(e)
    })?;
    let canonical = Bytes::copy_from_slice(&super::h26x::canonical_nal(nal, 2, &end));
    Ok((pps, canonical, end.has_extra_trailing_data))
}

impl InternalParameters {
    /// Parses metadata from the `format-specific-params` of a SDP `fmtp` media attribute.
    fn parse_format_specific_params(format_specific_params: &str) -> Result<Self, String> {
        let mut sets = Vec::new();
        for p in FmtpParser::new(format_specific_params) {
            match p {
                ("tx-mode", "SRST") => {}
                ("tx-mode", v) => {
                    return Err(format!("unsupported/unexpected tx-mode {v}; expected SRST"));
                }
                ("sprop-vps" | "sprop-sps" | "sprop-pps", v) => {
                    // RFC 7798 section 7.1: each may hold several sets,
                    // comma-separated.
                    for part in v.split(',') {
                        let nal = base64::engine::general_purpose::STANDARD
                            .decode(part)
                            .map_err(|e| {
                                format!("bad parameter {}: invalid base64 encoding: {e}", p.0)
                            })?;
                        if nal.is_empty() {
                            return Err(format!("bad parameter {}: empty NAL", p.0));
                        }
                        sets.push(keyed_set(&nal).map_err(|e| format!("bad {}: {e}", p.0))?);
                    }
                }
                (_, _) => {}
            }
        }
        let table = SetTable::from_distinct(sets)
            .map_err(|k| format!("multiple {:?} parameter sets with id {}", k.kind, k.id))?;
        Self::from_table(table, None, false).map_err(|e| e.to_string())
    }

    /// Returns parameters for the given sets, which must be exactly one VPS
    /// and SPS and one or more PPSs referring to them, with distinct ids.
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
        if count(SetKind::Vps) != 1 || count(SetKind::Sps) != 1 || count(SetKind::Pps) == 0 {
            return Err(super::Error::invalid(
                "expected a VPS, an SPS, and one or more PPSs",
            ));
        }
        let table = SetTable::from_distinct(sets)
            .map_err(|k| super::Error::invalid(format!("multiple PPSs with id {}", k.id)))?;
        let p = Self::from_table(table, None, seen_extra_trailing_data)?;
        if p.in_band.iter().count() != p.generic_parameters.parameter_sets().count() {
            return Err(super::Error::invalid(
                "PPS or SPS refers to a parameter set not supplied",
            ));
        }
        Ok(p)
    }

    /// Returns parameters for `in_band`, with SPS `active_sps` (or else
    /// [`SetTable::default_sps`]) active.
    fn from_table(
        in_band: SetTable,
        active_sps: Option<u32>,
        mut seen_extra_trailing_data: bool,
    ) -> Result<Self, super::Error> {
        let key = |kind, id| SetKey { kind, id };

        // Store SPSs and PPSs without trailing data, so that repetitions
        // which differ only in trailing data are recognized as the same.
        // Neither's syntax has `more_rbsp_data()`, so this doesn't change their
        // meaning. The VPS isn't parsed, so it's left as is. Sets which don't
        // parse are kept as is too; they're an error only if active.
        let mut canonical = SetTable::default();
        for set in in_band.iter() {
            let nal = match set.key.kind {
                SetKind::Vps => None,
                SetKind::Sps => parse_sps(&set.nal).ok().map(|(_, n, _)| n),
                SetKind::Pps => parse_pps(&set.nal).ok().map(|(_, n, _)| n),
            };
            canonical.insert(KeyedSet {
                nal: nal.unwrap_or_else(|| set.nal.clone()),
                ..set.clone()
            });
        }
        let in_band_raw = in_band;
        let in_band = canonical;
        let active_sps = active_sps
            .or_else(|| in_band.default_sps())
            .ok_or_else(|| super::Error::invalid("no SPS"))?;
        let sps_set = in_band
            .get(key(SetKind::Sps, active_sps))
            .ok_or_else(|| super::Error::invalid(format!("no SPS with id {active_sps}")))?;
        let vps_set = in_band
            .get(key(SetKind::Vps, sps_set.refers_to))
            .ok_or_else(|| {
                super::Error::invalid(format!("no VPS with id {}", sps_set.refers_to))
            })?;
        let mut note_trailing = |had: bool, what: &str, nal: &[u8]| {
            if had && !seen_extra_trailing_data {
                tracing::warn!(
                    nal = %crate::hex::LimitedHex::new(nal, 256),
                    "Ignoring trailing data in {what}; \
                     will not log about trailing data again for this stream."
                );
                seen_extra_trailing_data = true;
            }
        };
        let raw = |k| &in_band_raw.get(k).expect("same keys").nal[..];
        let sps_raw = raw(sps_set.key);
        let (sps, sps_nal, had) = parse_sps(sps_raw)?;
        note_trailing(had, "SPS", sps_raw);
        let mut ppss = Vec::new();
        for pps_set in in_band.ppss_of(active_sps) {
            let pps_raw = raw(pps_set.key);
            let (pps, pps_nal, had) = parse_pps(pps_raw)?;
            note_trailing(had, "PPS", pps_raw);
            ppss.push((pps_set.key.id, pps, pps_nal));
        }
        if ppss.is_empty() {
            return Err(super::Error::invalid(format!(
                "no PPS refers to SPS {active_sps}"
            )));
        }

        // Slice parameters for every PPS, including those of other SPSs,
        // whose slices would activate a different SPS.
        let mut slice_params = Vec::new();
        for pps_set in in_band.iter().filter(|s| s.key.kind == SetKind::Pps) {
            let parsed = in_band
                .get(key(SetKind::Sps, pps_set.refers_to))
                .and_then(|s| parse_sps(&s.nal).ok())
                .zip(parse_pps(&pps_set.nal).ok());
            if let Some(((sps, _, _), (pps, _, _))) = parsed {
                slice_params.push((pps_set.key.id, nal::SliceParams::new(&sps, &pps)));
            }
        }

        let rfc6381_codec = sps.rfc6381_codec();
        let all_pixel_dimensions = sps.all_pixel_dimensions().map_err(|e| {
            super::Error::invalid(format!(
                "{e}\nin SPS: {}",
                crate::hex::LimitedHex::new(&sps_set.nal, 256)
            ))
            .with_source(e)
        })?;
        let (pixel_aspect_ratio, frame_rate);
        if let Some(v) = sps.vui() {
            pixel_aspect_ratio = v
                .aspect_ratio()
                .and_then(nal::AspectRatioInfo::get)
                .map(|(v, h)| (u32::from(v), u32::from(h)));
            frame_rate = v
                .timing_info()
                .map(|t| (t.num_units_in_tick(), t.time_scale()))
        } else {
            pixel_aspect_ratio = None;
            frame_rate = None;
        }

        let pps_refs: Vec<(&nal::Pps, &[u8])> = ppss.iter().map(|(_, p, n)| (p, &n[..])).collect();
        let out = record::decoder_configuration_record(&pps_refs, &sps_nal, &sps, &vps_set.nal);
        let mut sets = vec![out.vps, out.sps];
        sets.extend(out.ppss);
        let set_refs: Vec<&[u8]> = sets.iter().map(|s| &s[..]).collect();
        Ok(InternalParameters {
            generic_parameters: super::VideoParameters::new(
                super::VideoCodec::H265,
                rfc6381_codec,
                all_pixel_dimensions,
                pixel_aspect_ratio,
                frame_rate,
                &out.record,
                &set_refs,
            ),
            in_band,
            active_sps,
            seen_extra_trailing_data,
            max_sub_layers: sps.max_sub_layers(),
            slice_params: slice_params.into(),
            in_band_parameters: None,
        })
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

    /// Returns slice parameters for PPS `pps_id`, if it's known and parses.
    fn slice_params(&self, pps_id: u32) -> Option<&nal::SliceParams> {
        self.slice_params
            .iter()
            .find(|(id, _)| *id == pps_id)
            .map(|(_, p)| p)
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
}

/// Packetizes H.265 NAL units per RFC 7798.
///
/// Emits single NAL unit packets, aggregation packets (if enabled), and
/// fragmentation units. Only `tx-mode=SRST` with `sprop-max-don-diff=0` is
/// supported, so there are no DONL or DOND fields. See
/// [`crate::codec::VideoPacketizer`].
#[cfg(feature = "unstable-send")]
pub(crate) type Packetizer = super::h26x::packetizer::Packetizer<PacketizeCodec>;

#[cfg(feature = "unstable-send")]
#[derive(Debug)]
pub(crate) enum PacketizeCodec {}

#[cfg(feature = "unstable-send")]
impl super::h26x::packetizer::Codec for PacketizeCodec {
    type Header = [u8; 2];
    type FuHeader = [u8; 3];
    fn tolerates_trailing_data(kind: SetKind) -> bool {
        matches!(kind, SetKind::Sps | SetKind::Pps)
    }

    fn accepts(parameters: &VideoParameters) -> bool {
        parameters.is_for(super::VideoCodec::H265)
    }

    fn parameters(sets: &[&[u8]]) -> Result<VideoParameters, super::Error> {
        parameters_from_sets(sets)
    }

    fn payload_format(parameters: &VideoParameters) -> super::PayloadFormat {
        // RFC 7798 section 7.1: each `sprop-*` is a comma-separated list.
        let e = &base64::engine::general_purpose::STANDARD;
        let of = |t: nal::UnitType| {
            parameters
                .parameter_sets()
                .filter(|s| unit_type([s[0], s[1]]) == t)
                .map(|s| e.encode(s))
                .collect::<Vec<_>>()
                .join(",")
        };
        super::PayloadFormat::new("video", "H265", 90_000).with_fmtp(format!(
            "sprop-vps={};sprop-sps={};sprop-pps={}",
            of(nal::UnitType::VpsNut),
            of(nal::UnitType::SpsNut),
            of(nal::UnitType::PpsNut),
        ))
    }

    fn set_key(nal: &[u8]) -> Result<(SetKey, u32), String> {
        nal_set_key(nal)
    }

    fn set_kind(hdr: [u8; 2]) -> Option<SetKind> {
        match unit_type(hdr) {
            nal::UnitType::VpsNut => Some(SetKind::Vps),
            nal::UnitType::SpsNut => Some(SetKind::Sps),
            nal::UnitType::PpsNut => Some(SetKind::Pps),
            _ => None,
        }
    }

    /// Types 48–63 are unspecified by H.265, and RFC 7798 uses 48–50 for
    /// aggregation packets, fragmentation units, and PACI packets.
    fn invalid_header(hdr: [u8; 2]) -> Option<&'static str> {
        if hdr[0] >> 1 & 0b11_1111 >= 48 {
            Some("invalid type")
        } else if hdr[1] & 0b111 == 0 {
            Some("zero TemporalId plus 1")
        } else {
            None
        }
    }

    /// Per RFC 7798 section 4.4.2, the F bit is the OR of the aggregated NALs'
    /// F bits, and the LayerId and TID are the minimums of theirs.
    fn aggregation_header(a: [u8; 2], b: [u8; 2]) -> [u8; 2] {
        let f = (a[0] | b[0]) & 0b1000_0000;
        let layer_id = |h: [u8; 2]| (h[0] & 0b1) << 5 | h[1] >> 3;
        let layer_id = layer_id(a).min(layer_id(b));
        let tid = (a[1] & 0b111).min(b[1] & 0b111);
        [
            f | 48 << 1 | layer_id >> 5,
            (layer_id & 0b1_1111) << 3 | tid,
        ]
    }

    /// Per RFC 7798 section 4.4.3, the payload header is the NAL's header with
    /// type 49, followed by an FU header with the start and end bits and the
    /// NAL's type.
    fn fu_header(hdr: [u8; 2], start: bool, end: bool) -> [u8; 3] {
        [
            (hdr[0] & 0b1000_0001) | 49 << 1,
            hdr[1],
            u8::from(start) << 7 | u8::from(end) << 6 | (hdr[0] >> 1 & 0b11_1111),
        ]
    }

    fn is_vcl(hdr: [u8; 2]) -> bool {
        matches!(
            unit_type(hdr).unit_type_class(),
            nal::UnitTypeClass::Vcl { .. }
        )
    }

    fn is_access_unit_delimiter(hdr: [u8; 2]) -> bool {
        unit_type(hdr) == nal::UnitType::AudNut
    }

    fn is_filler(hdr: [u8; 2]) -> bool {
        unit_type(hdr) == nal::UnitType::FdNut
    }

    fn ends_sequence(hdr: [u8; 2]) -> bool {
        matches!(
            unit_type(hdr),
            nal::UnitType::EosNut | nal::UnitType::EobNut
        )
    }

    /// Per section 7.4.2.2, the filler's `TemporalId` must match the access
    /// unit's, so this copies the VCL NAL's layer ID and TID.
    fn filler_header(vcl: Option<[u8; 2]>) -> [u8; 2] {
        let vcl = vcl.unwrap_or([0, 1]);
        [u8::from(nal::UnitType::FdNut) << 1 | (vcl[0] & 0b1), vcl[1]]
    }
}

/// Returns the type of a NAL with the given header.
///
/// Unlike [`nal::Header::try_from`], this tolerates the `forbidden_zero_bit`,
/// which the packetizer sets on NALs it truncates.
#[cfg(feature = "unstable-send")]
fn unit_type(hdr: [u8; 2]) -> nal::UnitType {
    nal::UnitType::try_from(hdr[0] >> 1 & 0b11_1111).expect("6-bit type is in range")
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroU32;

    use crate::{
        PacketContext,
        buf::MarkBuf,
        codec::testutil::Item,
        rtp::ReceivedPacketRef,
        testutil::TestPacket,
        testutil::{assert_eq_hex, init_logging},
    };

    #[test]
    fn depacketize() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = super::Depacketizer::new(90_000, Some("profile-id=1;sprop-sps=QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE=;sprop-pps=RAHA8saNA7NA;sprop-vps=QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA==")).unwrap();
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
                // plain PREFIX_SEI packet.
                ctx: PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 0,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x4e\x01plain");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // aggregation packet.
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 1,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            // .build(*b"\x18\x00\x09\x06stap-a 1\x00\x09\x06stap-a 2")
            .write(
                &mut buf,
                *b"\x60\x01\x00\x0a\x4e\x01stap-a 1\x00\x0a\x4e\x01stap-a 2",
            );
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // FU packet, start.
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 2,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x62\x01\x94fu start, ");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // FU packet, middle.
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 3,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x62\x01\x14fu middle, ");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // FU packet, end.
                ctx: crate::PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 4,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x62\x01\x54fu end");
            d.push_collect(&pkt);
        }
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            _ => panic!(),
        };
        assert_eq_hex!(
            frame.data(),
            b"\x00\x00\x00\x07\x4e\x01plain\
              \x00\x00\x00\x0a\x4e\x01stap-a 1\
              \x00\x00\x00\x0a\x4e\x01stap-a 2\
              \x00\x00\x00\x1d\x28\x01fu start, fu middle, fu end"
        );
        assert!(!d.seen_inconsistent_fu_nal_hdr);
    }

    /// Packets reordered by the RTP layer can arrive out of buffer order. The
    /// pin position given with the first keeps the second's data pinned.
    #[test]
    fn out_of_buffer_order() {
        init_logging();
        let mut buf = MarkBuf::new(256);
        let mut d = super::Depacketizer::new(
            90_000,
            Some(
                "sprop-vps=QAEMAf//AWAAAAMAkAAAAwAAAwA/LAwAAgAAAwAoAAIAAgACgA==;\
                 sprop-sps=QgEBAWAAAAMAkAAAAwAAAwA/oAUCAXFlLkkyS7I=;sprop-pps=RAHA8vAzJA==",
            ),
        )
        .unwrap();
        d.set_frame_format(crate::codec::FrameFormat {
            parameter_set_insertion: crate::codec::ParameterSetInsertion::Never,
            ..crate::codec::FrameFormat::TEST
        });
        let timestamp = crate::Timestamp::new(0, NonZeroU32::new(90_000).unwrap(), 0).unwrap();
        let write = |buf: &mut MarkBuf, seq: u16, mark: bool, payload: &[u8]| {
            let raw =
                crate::rtp::build_raw_rtp(seq, 0, 96, 0, mark, payload.iter().copied()).unwrap();
            let range = crate::rtp::PacketHeader::validate(&raw[..])
                .unwrap()
                .payload;
            let pos = buf.end();
            buf.extend(&raw);
            buf.advance_unparsed(buf.end());
            (pos + u64::from(range.start), range.end - range.start)
        };

        // An IDR_W_RADL in two fragments; the second is buffered first.
        // The reorderer holds it meanwhile.
        let (end_pos, end_len) = write(&mut buf, 1, true, b"\x62\x01\x53r");
        let held = buf.add_mark_at(end_pos);
        let (start_pos, start_len) = write(&mut buf, 0, false, b"\x62\x01\x93\xaeid");
        for (seq, mark, pos, len) in [
            (0, false, start_pos, start_len),
            (1, true, end_pos, end_len),
        ] {
            let pkt = ReceivedPacketRef::new(
                crate::rtp::ReceivedPacketMeta {
                    ctx: PacketContext::dummy(),
                    timestamp,
                    payload_type: 96,
                    sequence_number: seq,
                    ssrc: 0,
                    mark,
                    continuity: crate::rtp::Continuity::from_loss(0),
                    extensions: Default::default(),
                },
                &buf,
                pos,
                len,
            )
            .with_pin_pos(end_pos);
            d.push_collect(&pkt);
        }
        drop(held);
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            o => panic!("{o:?}"),
        };
        assert_eq_hex!(frame.data(), b"\x00\x00\x00\x06\x26\x01\xaeidr");
    }

    /// Tests that inline VPS/SPS/PPS NALs are stripped when `strip_inline_parameters` is true,
    /// and retained by default.
    ///
    /// The VPS/SPS/PPS bytes are sent as single-NAL RTP packets, matching the sprop parameters
    /// used to initialize the depacketizer (so no re-parse is triggered). An IDR_W_RADL (type 19)
    /// closes the access unit.
    #[test]
    fn depacketize_strip_inline_parameters() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        use base64::Engine as _;
        let b64 = base64::engine::general_purpose::STANDARD;

        // These VPS/SPS/PPS bytes match the sprop parameters in the depacketize test.
        let vps_nal = b64
            .decode("QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA==")
            .unwrap();
        let sps_nal = b64
            .decode("QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE=")
            .unwrap();
        let pps_nal = b64.decode("RAHA8saNA7NA").unwrap();
        // IDR_W_RADL NAL (type 19, 0x26; byte 0): \x26\x01 + data
        let idr_nal: &[u8] = b"\x26\x01idr";

        let sprop = "profile-id=1;sprop-sps=QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE=;sprop-pps=RAHA8saNA7NA;sprop-vps=QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA==";
        let timestamp = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };

        let push_pkts = |d: &mut super::Depacketizer<PacketContext>, buf: &mut MarkBuf| {
            // VPS (mark=false: parameter sets can't end an AU).
            {
                let pkt = TestPacket {
                    ctx: PacketContext::dummy(),
                    timestamp,
                    ssrc: 0,
                    sequence_number: 0,
                    loss: 0,
                    mark: false,
                    payload_type: 0,
                }
                .write(buf, vps_nal.clone());
                d.push_collect(&pkt);
            }
            assert_eq!(d.pull(), None);
            // SPS
            {
                let pkt = TestPacket {
                    ctx: PacketContext::dummy(),
                    timestamp,
                    ssrc: 0,
                    sequence_number: 1,
                    loss: 0,
                    mark: false,
                    payload_type: 0,
                }
                .write(buf, sps_nal.clone());
                d.push_collect(&pkt);
            }
            assert_eq!(d.pull(), None);
            // PPS
            {
                let pkt = TestPacket {
                    ctx: PacketContext::dummy(),
                    timestamp,
                    ssrc: 0,
                    sequence_number: 2,
                    loss: 0,
                    mark: false,
                    payload_type: 0,
                }
                .write(buf, pps_nal.clone());
                d.push_collect(&pkt);
            }
            assert_eq!(d.pull(), None);
            // IDR_W_RADL (mark=true: ends the access unit).
            {
                let pkt = TestPacket {
                    ctx: PacketContext::dummy(),
                    timestamp,
                    ssrc: 0,
                    sequence_number: 3,
                    loss: 0,
                    mark: true,
                    payload_type: 0,
                }
                .write(buf, idr_nal.iter().copied());
                d.push_collect(&pkt);
            }
        };

        // Without stripping: VPS/SPS/PPS are included in frame data.
        {
            let mut d = super::Depacketizer::new(90_000, Some(sprop)).unwrap();
            push_pkts(&mut d, &mut buf);
            let frame = match d.pull() {
                Some(Ok(Item::Video(frame))) => frame,
                o => panic!("{o:#?}"),
            };
            let expected_len = (4 + vps_nal.len())
                + (4 + sps_nal.len())
                + (4 + pps_nal.len())
                + (4 + idr_nal.len());
            assert_eq!(
                frame.data().len(),
                expected_len,
                "without stripping, all NALs including VPS/SPS/PPS should be in output"
            );
        }

        // With stripping: only the IDR NAL is in frame data.
        {
            let mut d = super::Depacketizer::new(90_000, Some(sprop)).unwrap();
            d.set_frame_format(crate::codec::FrameFormat::MP4);
            push_pkts(&mut d, &mut buf);
            let frame = match d.pull() {
                Some(Ok(Item::Video(frame))) => frame,
                o => panic!("{o:#?}"),
            };
            let mut expected = Vec::new();
            expected.extend_from_slice(&(idr_nal.len() as u32).to_be_bytes());
            expected.extend_from_slice(idr_nal);
            // Only IDR NAL: 4-byte length prefix + idr_nal bytes.
            assert_eq_hex!(frame.data(), &expected);
        }

        // SIMPLE mode (Annex B framing, parameter sets prepended on each key frame).
        {
            let mut d = super::Depacketizer::new(90_000, Some(sprop)).unwrap();
            d.set_frame_format(crate::codec::FrameFormat::SIMPLE);
            push_pkts(&mut d, &mut buf);
            let frame = match d.pull() {
                Some(Ok(Item::Video(frame))) => frame,
                o => panic!("{o:#?}"),
            };
            let mut expected = Vec::new();
            for nal in [&*vps_nal, &*sps_nal, &*pps_nal, idr_nal] {
                expected.extend_from_slice(&super::super::h26x::ANNEX_B_START_CODE);
                expected.extend_from_slice(nal);
            }
            assert_eq_hex!(frame.data(), &expected);
        }
    }

    /// Filler data NALs (`FD_NUT`) aren't included in the frame data.
    #[test]
    fn filler_dropped() {
        init_logging();
        let mut d = super::Depacketizer::new(
            90_000,
            Some(
                "profile-id=1;sprop-sps=QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE=;\
                 sprop-pps=RAHA8saNA7NA;sprop-vps=QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA==",
            ),
        )
        .unwrap();
        d.set_frame_format(crate::codec::FrameFormat {
            parameter_set_insertion: crate::codec::ParameterSetInsertion::Never,
            ..crate::codec::FrameFormat::MP4
        });
        let mut buf = MarkBuf::new(65536);
        // An IDR, then filler as a single NAL packet and as a fragmentation unit.
        let payloads: [&[u8]; 4] = [
            b"\x26\x01idr",
            b"\x4c\x01\xff\x80",
            b"\x62\x01\xa6\xff",
            b"\x62\x01\x66\xff\x80",
        ];
        for (i, payload) in payloads.iter().enumerate() {
            let pkt = TestPacket {
                ctx: PacketContext::dummy(),
                timestamp: crate::Timestamp {
                    timestamp: 0,
                    clock_rate: NonZeroU32::new(90_000).unwrap(),
                    start: 0,
                },
                ssrc: 0,
                sequence_number: i as u16,
                loss: 0,
                mark: i == payloads.len() - 1,
                payload_type: 0,
            }
            .write(&mut buf, payload.iter().copied());
            d.push_collect(&pkt);
            if i == 2 {
                // Not even retained: the slice is still the last NAL.
                assert_eq!(
                    d.analyzer.last_nal_hdr().map(|h| h.unit_type()),
                    Some(super::nal::UnitType::IdrWRadl)
                );
            }
        }
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            o => panic!("unexpected pull result {o:#?}"),
        };
        assert_eq_hex!(frame.data(), b"\x00\x00\x00\x05\x26\x01idr");
    }

    /// SPSs and PPSs which differ only in trailing data are the same
    /// parameters, and the parameters hold them without trailing data. VPSs
    /// aren't parsed, so must match exactly.
    #[test]
    fn trailing_data_not_a_change() {
        init_logging();
        use base64::Engine as _;
        let b64 = base64::engine::general_purpose::STANDARD;
        let vps = b64
            .decode("QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA==")
            .unwrap();
        let sps = b64
            .decode("QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE=")
            .unwrap();
        let pps = b64.decode("RAHA8saNA7NA").unwrap();
        let with_trailing = |nal: &[u8], trailing: &[u8]| -> Vec<u8> { [nal, trailing].concat() };

        // `sprop-sps` and `sprop-pps` with trailing data yield the sets without.
        let sprop = format!(
            "profile-id=1;sprop-sps={};sprop-pps={};sprop-vps={}",
            b64.encode(with_trailing(&sps, b"\x04")),
            b64.encode(with_trailing(&pps, b"\x00\x00")),
            b64.encode(&vps),
        );
        let mut d = super::Depacketizer::new(90_000, Some(&sprop)).unwrap();
        d.set_frame_format(crate::codec::FrameFormat::MP4);
        let expected_sets = [&vps[..], &sps[..], &pps[..]];
        assert_eq!(
            d.parameters().unwrap().parameter_sets().collect::<Vec<_>>(),
            expected_sets
        );

        let mut buf = MarkBuf::new(65536);
        let mut seq = 0;
        let mut push_frame = |nals: &[&[u8]]| {
            for (i, nal) in nals.iter().chain([&&b"\x26\x01idr"[..]]).enumerate() {
                let pkt = TestPacket {
                    ctx: PacketContext::dummy(),
                    timestamp: crate::Timestamp {
                        timestamp: i64::from(seq),
                        clock_rate: NonZeroU32::new(90_000).unwrap(),
                        start: 0,
                    },
                    ssrc: 0,
                    sequence_number: seq,
                    loss: 0,
                    mark: i == nals.len(),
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
            let sets = d.parameters().unwrap().parameter_sets().map(<[u8]>::to_vec);
            (frame.has_new_parameters, sets.collect::<Vec<_>>())
        };

        let mut garbage_in_stop_byte = pps.clone();
        *garbage_in_stop_byte.last_mut().unwrap() = 0x5f;
        for (sps, pps) in [
            (sps.clone(), pps.clone()),
            (
                with_trailing(&sps, b"\x05\x06"),
                with_trailing(&pps, b"\x80"),
            ),
            (with_trailing(&sps, b"\x00\x00"), garbage_in_stop_byte),
        ] {
            let (new, sets) = push_frame(&[&vps, &sps, &pps]);
            assert!(!new, "SPS {sps:02x?} PPS {pps:02x?}");
            assert_eq!(sets, expected_sets);
        }

        // A VPS with trailing data is a change, though it parses the same.
        let vps_with_trailing = with_trailing(&vps, b"\x01");
        let (new, sets) = push_frame(&[&vps_with_trailing, &sps, &pps]);
        assert!(new);
        assert_eq!(sets, [&vps_with_trailing[..], &sps[..], &pps[..]]);
    }

    /// Returns a depacketizer with parameters from its SDP, so its frames
    /// aren't [`crate::codec::LossReason::MissingParameters`], which doesn't
    /// prepend them to frames.
    fn test_depacketizer() -> super::Depacketizer<PacketContext> {
        let mut d = super::Depacketizer::new(
            90_000,
            Some(
                "sprop-vps=QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA==;\
                 sprop-sps=QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE=;\
                 sprop-pps=RAHA8saNA7NA",
            ),
        )
        .unwrap();
        d.set_frame_format(crate::codec::FrameFormat {
            parameter_set_insertion: crate::codec::ParameterSetInsertion::Never,
            ..crate::codec::FrameFormat::TEST
        });
        d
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
        let vps = b64
            .decode("QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA==")
            .unwrap();
        let sps0 = b64
            .decode("QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE=")
            .unwrap();
        let pps0 = b64.decode("RAHA8saNA7NA").unwrap();
        // The same, with ids changed: PPS 1 (SPS 0); SPS 1; PPS 2 (SPS 1).
        let pps1 = hex("4401503cb1a340ecd0");
        let sps1 = hex(
            "420101016000000300b0000003000003005a480160807858dae4914bf370506050400000030040000003032840",
        );
        let pps2 = hex("4401680f2c68d03b34");

        // `VideoParameters` takes one VPS and SPS and any number of PPSs
        // referring to them, in any order.
        let p = crate::codec::VideoParameters::from_h265_parameter_sets([
            &pps1[..],
            &vps,
            &pps0,
            &sps0,
        ])
        .unwrap();
        assert_eq!(
            p.parameter_sets().collect::<Vec<_>>(),
            [&vps[..], &sps0, &pps0, &pps1]
        );
        let record = p.extra_data(crate::codec::FrameFormat::MP4);
        assert!(
            record.ends_with(&[&[0xa2, 0, 2, 0, 9][..], &pps0, &[0, 9], &pps1].concat()),
            "PPS array holds both: {record:02x?}"
        );
        #[cfg(feature = "unstable-send")]
        assert!(
            p.payload_format()
                .unwrap()
                .fmtp()
                .unwrap()
                .contains(&format!(
                    "sprop-pps={},{}",
                    b64.encode(&pps0),
                    b64.encode(&pps1)
                )),
        );
        for bad in [
            &[&vps[..], &sps0, &pps0, &pps0][..],    // two PPSs with id 0.
            &[&vps[..], &sps0, &sps1, &pps0, &pps2], // two SPSs.
            &[&vps[..], &sps0, &pps0, &pps2],        // PPS 2 refers to SPS 1.
        ] {
            crate::codec::VideoParameters::from_h265_parameter_sets(bad.iter().copied())
                .unwrap_err();
        }

        // So does `sprop-pps`.
        let sprop = format!(
            "profile-id=1;sprop-vps={};sprop-sps={};sprop-pps={},{}",
            b64.encode(&vps),
            b64.encode(&sps0),
            b64.encode(&pps0),
            b64.encode(&pps1),
        );
        let mut d = super::Depacketizer::new(90_000, Some(&sprop)).unwrap();
        assert_eq!(d.parameters(), Some(&p));

        // Each picture's slices name a PPS; the first slice segment's header
        // begins with `first_slice_segment_in_pic_flag`, (for IRAP pictures)
        // `no_output_of_prior_pics_flag`, and `slice_pic_parameter_set_id`.
        // ue(0) is `1`, ue(1) is `010`, ue(2) is `011`. These SPSs and PPSs
        // have no extra slice header bits, 16-bit POC LSBs, no candidate
        // short-term RPSs, and long-term references.
        let idr = |pps_id: u8| -> Vec<u8> {
            // 1, 0, ue(pps_id), ue(2) (I slice).
            [
                &[0x26, 0x01][..],
                if pps_id == 0 { b"\xae" } else { b"\x9b\x80" },
            ]
            .concat()
        };
        let trail = |pps_id: u8| -> Vec<u8> {
            // 1, ue(pps_id), ue(2), 16 POC LSBs, 0 (explicit short-term RPS),
            // ue(0) and ue(0) (empty), ue(0) (no long-term pictures).
            let hdr: &[u8] = if pps_id == 0 {
                b"\xd8\x00\x03\xc0"
            } else {
                b"\xa6\x00\x00\xf0"
            };
            [&[0x02, 0x01][..], hdr].concat()
        };
        let mut buf = MarkBuf::new(65536);
        let mut seq = 0;
        let mut push_frame = |nals: &[&[u8]]| {
            for (i, nal) in nals.iter().enumerate() {
                let pkt = TestPacket {
                    ctx: PacketContext::dummy(),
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
            let sets = d.parameters().unwrap().parameter_sets().map(<[u8]>::to_vec);
            (frame.has_new_parameters, sets.collect::<Vec<_>>())
        };

        // Pictures alternating between PPSs, which repeat in-band, don't
        // change the parameters.
        let want = vec![vps.clone(), sps0.clone(), pps0.clone(), pps1.clone()];
        for (i, nals) in [
            &[&vps[..], &sps0, &pps0, &pps1, &idr(0)][..],
            &[&trail(1)],
            &[&trail(0)],
            &[&pps1, &trail(1)],
        ]
        .iter()
        .enumerate()
        {
            assert_eq!(push_frame(nals), (false, want.clone()), "frame {i}");
        }

        // SPS 1 and PPS 2 arrive; they aren't active until a picture refers
        // to PPS 2.
        assert_eq!(push_frame(&[&sps1, &pps2, &trail(0)]), (false, want));
        assert_eq!(
            push_frame(&[&idr(2)]),
            (true, vec![vps.clone(), sps1.clone(), pps2.clone()])
        );
    }

    /// Tests that every IRAP picture type (not just IDR) is a random access
    /// point, and so gets the parameter sets prepended in `SIMPLE` mode.
    /// See [#132](https://github.com/scottlamb/retina/issues/132).
    #[test]
    fn irap_random_access() {
        init_logging();
        use base64::Engine as _;
        let b64 = base64::engine::general_purpose::STANDARD;
        let vps_nal = b64
            .decode("QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA==")
            .unwrap();
        let sps_nal = b64
            .decode("QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE=")
            .unwrap();
        let pps_nal = b64.decode("RAHA8saNA7NA").unwrap();
        let sprop = "profile-id=1;sprop-sps=QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE=;sprop-pps=RAHA8saNA7NA;sprop-vps=QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA==";

        // The SPS has a single temporal sub-layer, so every sub-layer
        // non-reference picture is disposable.
        for (vcl_nal, want_rap, want_disposable) in [
            (&b"\x2a\x01cra"[..], true, false),
            (&b"\x20\x01bla_w_lp"[..], true, false),
            (&b"\x22\x01bla_w_radl"[..], true, false),
            (&b"\x24\x01bla_n_lp"[..], true, false),
            (&b"\x26\x01idr_w_radl"[..], true, false),
            (&b"\x28\x01idr_n_lp"[..], true, false),
            (&b"\x00\x01trail_n"[..], false, true),
            (&b"\x02\x01trail_r"[..], false, false),
            (&b"\x10\x01rasl_n"[..], false, true),
        ] {
            let mut buf = MarkBuf::new(65536);
            let mut d = super::Depacketizer::new(90_000, Some(sprop)).unwrap();
            d.set_frame_format(crate::codec::FrameFormat::SIMPLE);
            let pkt = TestPacket {
                ctx: PacketContext::dummy(),
                timestamp: crate::Timestamp {
                    timestamp: 0,
                    clock_rate: NonZeroU32::new(90_000).unwrap(),
                    start: 0,
                },
                ssrc: 0,
                sequence_number: 0,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, vcl_nal.iter().copied());
            d.push_collect(&pkt);
            let frame = match d.pull() {
                Some(Ok(Item::Video(frame))) => frame,
                o => panic!("{o:#?}"),
            };
            assert_eq!(
                frame.is_random_access_point(),
                want_rap,
                "NAL header {:02x?}",
                &vcl_nal[..2]
            );
            assert_eq!(
                frame.is_disposable,
                want_disposable,
                "NAL header {:02x?}",
                &vcl_nal[..2]
            );
            let mut expected = Vec::new();
            let param_nals: &[&[u8]] = if want_rap {
                &[&vps_nal, &sps_nal, &pps_nal]
            } else {
                &[]
            };
            for nal in param_nals.iter().copied().chain([vcl_nal]) {
                expected.extend_from_slice(&super::super::h26x::ANNEX_B_START_CODE);
                expected.extend_from_slice(nal);
            }
            assert_eq_hex!(frame.data(), &expected);
        }
    }

    /// Test that a prefix SEI NAL with the mark bit set doesn't end an access unit.
    ///
    /// The TP-Link Tapo C560WS sends prefix SEI NALs as individual RTP packets
    /// with the mark bit set, at the same timestamp as the picture sent just
    /// before them. Per H.265 section 7.4.2.4.4, a prefix SEI NAL can't follow the
    /// last VCL NAL of an access unit, so these belong to the next access unit.
    /// They must not be returned as a frame of their own with a duplicate timestamp.
    #[test]
    fn depacketize_prefix_sei_with_mark() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = super::Depacketizer::new(90_000, Some("profile-id=1;sprop-sps=QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE=;sprop-pps=RAHA8saNA7NA;sprop-vps=QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA==")).unwrap();
        d.set_frame_format(crate::codec::FrameFormat {
            parameter_set_insertion: crate::codec::ParameterSetInsertion::Never,
            ..crate::codec::FrameFormat::TEST
        });
        let mut sequence_number = 0;
        let mut push = |timestamp: i64, payload: &'static [u8]| {
            let pkt = TestPacket {
                ctx: PacketContext::dummy(),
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
            }
            .write(&mut buf, payload.iter().copied());
            sequence_number += 1;
            d.push_collect(&pkt);
            match d.pull() {
                Some(Ok(Item::Video(f))) => Some(f),
                None => None,
                o => panic!("unexpected pull result {o:?}"),
            }
        };

        // IDR_W_RADL slice.
        let frame = push(0, b"\x26\x01idr").expect("IDR should complete a frame");
        assert_eq!(frame.timestamp.timestamp, 0);
        assert_eq_hex!(frame.data(), b"\x00\x00\x00\x05\x26\x01idr");

        // Two PREFIX_SEI NALs with (incorrect) marks, at the previous picture's timestamp.
        assert!(push(0, b"\x4e\x01sei 1").is_none());
        assert!(push(0, b"\x4e\x01sei 2").is_none());

        // TRAIL_R slice of the next picture.
        let frame = push(3_600, b"\x02\x01trail").expect("TRAIL_R should complete a frame");
        assert_eq!(frame.timestamp.timestamp, 3_600);
        assert_eq_hex!(
            frame.data(),
            b"\x00\x00\x00\x07\x4e\x01sei 1\
              \x00\x00\x00\x07\x4e\x01sei 2\
              \x00\x00\x00\x07\x02\x01trail"
        );
    }

    #[test]
    fn allow_inconsistent_fu_nal_header() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = test_depacketizer();
        let timestamp = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        {
            let pkt = TestPacket {
                // FU packet, start.
                ctx: PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 0,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x62\x01\x94fu start, ");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // FU packet, end.
                ctx: PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 2,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x62\x01\x66fu end"); // incorrect NAL type FdNut.
            d.push_collect(&pkt);
        }
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            _ => panic!(),
        };
        assert_eq_hex!(frame.data(), b"\x00\x00\x00\x12\x28\x01fu start, fu end");
        assert!(d.seen_inconsistent_fu_nal_hdr);
    }
    /// Tests that a stream joined mid-NAL drops the partial access unit.
    #[test]
    fn join_mid_fu() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = test_depacketizer();
        let pkt = |timestamp, sequence_number| TestPacket {
            ctx: PacketContext::dummy(),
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
        // FU end fragment (S=0 E=1, TRAIL_R) as the first packet.
        d.push_collect(&pkt(0, 0).write(&mut buf, *b"\x62\x01\x41tail"));
        assert!(d.pull().is_none());
        // The next access unit comes through.
        d.push_collect(&pkt(3000, 1).write(&mut buf, *b"\x02\x01next"));
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            o => panic!("unexpected pull result: {o:?}"),
        };
        assert_eq_hex!(frame.data(), b"\x00\x00\x00\x06\x02\x01next");
    }

    /// Tests that a FU with both S and E bits set is treated as a complete NAL
    /// rather than rejected. RFC 7798 section 4.4.3 forbids this, but some cameras
    /// send it anyway for small NALs.
    #[test]
    fn single_fragment_fu() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = test_depacketizer();
        let timestamp = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        assert!(!d.seen_single_fragment_fu);
        // FU packet with S=1 E=1 FuType=1 (TRAIL_R) — header 0xc1,
        // as observed in the wild.
        let pkt = TestPacket {
            ctx: PacketContext::dummy(),
            timestamp,
            ssrc: 0,
            sequence_number: 0,
            loss: 0,
            mark: true,
            payload_type: 0,
        }
        .write(&mut buf, *b"\x62\x01\xc1small nal");
        d.push_collect(&pkt);
        assert!(d.seen_single_fragment_fu);
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            o => panic!("unexpected pull result: {o:?}"),
        };
        // Reconstructed NAL: type=1 layer=0 TID=1 -> header \x02\x01, then payload.
        // Length = 2 (header) + 9 (payload) = 11 = 0x0b.
        assert_eq_hex!(frame.data(), b"\x00\x00\x00\x0b\x02\x01small nal");
    }

    /// Tests that empty FU fragments (no payload bytes after the FU header) are
    /// accepted and ignored, as some cameras send them.
    #[test]
    fn empty_fragment() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = test_depacketizer();
        let timestamp = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        {
            let pkt = TestPacket {
                // FU packet, start (with data).
                ctx: PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 0,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x62\x01\x94start, ");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // FU packet, middle (empty payload after FU header).
                ctx: PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 1,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x62\x01\x14");
            d.push_collect(&pkt);
        }
        assert_eq!(d.pull(), None);
        {
            let pkt = TestPacket {
                // FU packet, end (with data).
                ctx: PacketContext::dummy(),
                timestamp,
                ssrc: 0,
                sequence_number: 2,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x62\x01\x54end");
            d.push_collect(&pkt);
        }
        let frame = match d.pull() {
            Some(Ok(Item::Video(frame))) => frame,
            _ => panic!(),
        };
        assert_eq_hex!(frame.data(), b"\x00\x00\x00\x0c\x28\x01start, end");
    }

    #[test]
    fn skip_end_of_fragment() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = test_depacketizer();
        let timestamp0 = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        {
            let pkt = TestPacket {
                // FU packet, start.
                ctx: PacketContext::dummy(),
                timestamp: timestamp0,
                ssrc: 0,
                sequence_number: 0,
                loss: 0,
                mark: false,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x62\x01\x94fu start, ");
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
                // plain TRAIL_R packet.
                ctx: PacketContext::dummy(),
                timestamp: timestamp1,
                ssrc: 0,
                sequence_number: 0,
                loss: 0,
                mark: true,
                payload_type: 0,
            }
            .write(&mut buf, *b"\x02\x01plain");
            d.push_collect(&pkt);
        }
        let Some(Err(e)) = d.pull() else { panic!() };
        assert_eq!(
            e,
            "timestamp changed from 0 (mod-2^32: 0), npt 0.000 to 1 (mod-2^32: 1), npt 0.000 in the middle of a fragmented NAL"
        );
        let Some(Ok(Item::Video(f))) = d.pull() else {
            panic!()
        };
        assert_eq!(f.data, *b"\x00\x00\x00\x07\x02\x01plain");
        assert_eq!(d.pull(), None);
    }

    /// An aggregation packet while a fragment is in progress should be rejected rather than
    /// panic when the access unit is finalized. Found by fuzzing.
    #[test]
    fn aggregation_packet_during_fragment() {
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = super::Depacketizer::new(90_000, None).unwrap();
        let timestamp = crate::Timestamp {
            timestamp: 0,
            clock_rate: NonZeroU32::new(90_000).unwrap(),
            start: 0,
        };
        let pkt = |mark| TestPacket {
            ctx: PacketContext::dummy(),
            timestamp,
            ssrc: 0,
            sequence_number: 0,
            loss: 0,
            mark,
            payload_type: 0,
        };
        // FU packet, start, not end.
        d.push_collect(&pkt(false).write(&mut buf, *b"\x62\xed\x92"));
        assert!(d.pull().is_none());
        // Aggregation packet with mark, containing one 4-byte NAL.
        d.push_collect(&pkt(true).write(&mut buf, *b"\x60\x6f\x00\x04\x04\x41\xe3\x03"));
        match d.pull() {
            Some(Err(e)) => assert!(e.contains("while fragment in progress"), "{e}"),
            o => panic!("unexpected pull result: {o:?}"),
        }
        assert!(d.pull().is_none());
    }

    /// RFC 7798 section 7.1 makes the sprop parameters optional.
    #[test]
    fn fmtp_without_sprop() {
        init_logging();
        let d = super::Depacketizer::<crate::PacketContext>::new(
            90_000,
            Some("profile-id=1;tx-mode=SRST"),
        )
        .unwrap();
        assert!(d.parameters().is_none());
    }

    #[test]
    fn parse_tenda_cp3pro_format_specific_params() {
        init_logging();
        let p = super::InternalParameters::parse_format_specific_params(
            "profile-space=0;\
             profile-id=1;\
             tier-flag=0;\
             level-id=63;\
             interop-constraints=900000000000;\
             sprop-vps=QAEMAf//AWAAAAMAkAAAAwAAAwA/LAwAAgAAAwAoAAIAAgACgA==;\
             sprop-sps=QgEBAWAAAAMAkAAAAwAAAwA/oAUCAXFlLkkyS7I=;\
             sprop-pps=RAHA8vAzJA==",
        )
        .unwrap();
        assert_eq!(p.generic_parameters.pixel_dimensions(), (640, 368));
    }

    /// Parses `format-specific-params` from <https://github.com/scottlamb/moonfire-nvr/issues/333>.
    #[test]
    fn parse_hacked_xiaomi_yi_pro_2k_home_format_specific_params() {
        init_logging();
        let p = super::InternalParameters::parse_format_specific_params(
            "profile-space=0;\
             profile-id=1;\
             tier-flag=0;\
             level-id=186;\
             interop-constraints=000000000000;\
             sprop-vps=QAEMAf//AWAAAAMAAAMAAAMAAAMAuqwJ;\
             sprop-sps=QgEBAWAAAAMAAAMAAAMAAAMAuqABICAFEf5a7kSIi/Lc1AQEBAI=;\
             sprop-pps=RAHA8oSJAzJA",
        )
        .unwrap();
        assert_eq!(p.generic_parameters.pixel_dimensions(), (2304, 1296));
    }

    #[test]
    fn parse_provision_trailing_semicolon_format_specific_params() {
        init_logging();
        let p = super::InternalParameters::parse_format_specific_params(
            "profile-space=0;\
             profile-id=1;\
             tier-flag=0;\
             level-id=0;\
             sprop-vps=QAEMAf//AWAAAAMAAAMAAAMAAAMAlqwJ;\
             sprop-sps=QgEBAWAAAAMAAAMAAAMAAAMAlqACgIAtH+KrTuiS7kIAAAMACACD1gAM3+YAQA==;\
             sprop-pps=RAHAcvAbJA==;",
        )
        .unwrap();
        assert_eq!(p.generic_parameters.pixel_dimensions(), (1280, 720));
    }

    #[test]
    fn events_stream() {
        use crate::codec::events::testutil::{Event, Recorder, hex};
        use crate::codec::{Accumulate, Position};
        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = test_depacketizer();
        for accumulate in [Accumulate::Yes, Accumulate::No] {
            let mut h = Recorder::new(accumulate);
            let push = |d: &mut super::Depacketizer<PacketContext>,
                        buf: &mut MarkBuf,
                        seq: u16,
                        ts: i64,
                        mark: bool,
                        payload: &[u8],
                        h: &mut Recorder| {
                let meta = crate::rtp::ReceivedPacketMeta {
                    ctx: PacketContext::dummy(),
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
                    &ReceivedPacketRef::new(meta, buf, pos, payload.len() as u16),
                    h,
                );
            };

            // IDR_W_RADL, fragmented.
            push(&mut d, &mut buf, 0, 0, false, b"\x62\x01\x93start", &mut h);
            assert_eq!(
                h.take(),
                vec![
                    Event::FrameStart {
                        is_random_access_point: true,
                        is_disposable: false,
                        has_new_parameters: false,
                    },
                    Event::Data(Position::Start, hex(b"\x26\x01start")),
                ]
            );
            push(&mut d, &mut buf, 1, 0, true, b"\x62\x01\x53 end", &mut h);
            assert_eq!(
                h.take(),
                vec![
                    Event::Data(Position::End, hex(b" end")),
                    Event::FrameEnd {
                        is_random_access_point: true,
                        is_disposable: false,
                        has_new_parameters: false,
                        data: (accumulate == Accumulate::Yes)
                            .then(|| hex(b"\x00\x00\x00\x0b\x26\x01start end")),
                    },
                ]
            );
            assert!(!d.analyzer.has_mark());

            // TRAIL_R, as a single NAL.
            push(&mut d, &mut buf, 2, 1, true, b"\x02\x01slice", &mut h);
            assert_eq!(
                h.take(),
                vec![
                    Event::FrameStart {
                        is_random_access_point: false,
                        is_disposable: false,
                        has_new_parameters: false,
                    },
                    Event::Data(Position::Complete, hex(b"\x02\x01slice")),
                    Event::FrameEnd {
                        is_random_access_point: false,
                        is_disposable: false,
                        has_new_parameters: false,
                        data: (accumulate == Accumulate::Yes)
                            .then(|| hex(b"\x00\x00\x00\x07\x02\x01slice")),
                    },
                ]
            );
        }
    }

    /// `VideoFrameStart::set_parameters` overrides parameters, surviving
    /// repeats of the in-band parameters it replaced.
    #[test]
    fn set_parameters() {
        use crate::codec::{Accumulate, FrameFormat, VideoFrameEnd, VideoFrameStart, VideoHandler};
        use base64::Engine as _;
        let b64 = |s: &str| base64::engine::general_purpose::STANDARD.decode(s).unwrap();
        let (vps_a, sps_a, pps_a) = (
            b64("QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA=="),
            b64("QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE="),
            b64("RAHA8saNA7NA"),
        );
        let (vps_b, sps_b, pps_b) = (
            b64("QAEMAf//AWAAAAMAkAAAAwAAAwA/LAwAAgAAAwAoAAIAAgACgA=="),
            b64("QgEBAWAAAAMAkAAAAwAAAwA/oAUCAXFlLkkyS7I="),
            b64("RAHA8vAzJA=="),
        );

        /// Records `(has_new_parameters at start, SPS at start, has_new_parameters at end, data)`.
        struct Overrider<'a> {
            b: [&'a [u8]; 3],
            overridden: bool,
            frames: Vec<(bool, Vec<u8>, bool, Vec<u8>)>,
            start: Option<(bool, Vec<u8>)>,
        }
        fn sps(p: Option<&crate::codec::VideoParameters>) -> Vec<u8> {
            p.unwrap().parameter_sets().nth(1).unwrap().to_vec()
        }
        impl VideoHandler<PacketContext> for Overrider<'_> {
            fn frame_start(&mut self, fs: &mut VideoFrameStart<'_, PacketContext>) -> Accumulate {
                if !self.overridden {
                    let p =
                        crate::codec::VideoParameters::from_h265_parameter_sets(self.b).unwrap();
                    fs.set_parameters(&p).unwrap();
                    self.overridden = true;
                }
                self.start = Some((fs.has_new_parameters(), sps(fs.parameters())));
                Accumulate::Yes
            }
            fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, PacketContext>) {
                let (start_new, start_sps) = self.start.take().unwrap();
                let data = fe.complete_frame(FrameFormat::TEST).unwrap();
                self.frames
                    .push((start_new, start_sps, fe.has_new_parameters(), data));
            }
        }

        init_logging();
        let mut buf = MarkBuf::new(65536);
        let mut d = super::Depacketizer::new(90_000, None).unwrap();
        let mut h = Overrider {
            b: [&vps_b, &sps_b, &pps_b],
            overridden: false,
            frames: Vec::new(),
            start: None,
        };
        let mut push =
            |d: &mut super::Depacketizer<_>, seq: u16, ts: i64, mark: bool, payload: &[u8]| {
                let meta = crate::rtp::ReceivedPacketMeta {
                    ctx: PacketContext::dummy(),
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
        const IDR: &[u8] = b"\x26\x01slice";
        let mut expected_frame = Vec::new();
        for nal in [&vps_b[..], &sps_b[..], &pps_b[..], IDR] {
            expected_frame.extend_from_slice(&(nal.len() as u32).to_be_bytes());
            expected_frame.extend_from_slice(nal);
        }
        for (i, ts) in [0, 1].into_iter().enumerate() {
            let seq = 4 * i as u16;
            push(&mut d, seq, ts, false, &vps_a);
            push(&mut d, seq + 1, ts, false, &sps_a);
            push(&mut d, seq + 2, ts, false, &pps_a);
            push(&mut d, seq + 3, ts, true, IDR);
        }
        assert_eq!(
            h.frames,
            vec![
                // overridden
                (true, sps_b.clone(), true, expected_frame.clone()),
                // in-band set A doesn't undo override
                (false, sps_b.clone(), false, expected_frame),
            ]
        );
        let Some(v) = d.parameters() else { panic!() };
        assert_eq!(v.parameter_sets().nth(1).unwrap(), &sps_b[..]);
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

    fn b64(s: &str) -> Vec<u8> {
        base64::engine::general_purpose::STANDARD.decode(s).unwrap()
    }

    fn parameter_sets() -> [Vec<u8>; 3] {
        [
            b64("QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA=="),
            b64("QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE="),
            b64("RAHA8saNA7NA"),
        ]
    }

    /// A payload as recorded by `Recorder`: `(mark, frame_start, data)`.
    type Recorded = (bool, bool, HexDebug);

    struct Recorder {
        payloads: Vec<Recorded>,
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
        let [vps, sps, pps] = parameter_sets();
        let params = InternalParameters::from_sets([&vps[..], &sps, &pps], false)
            .unwrap()
            .generic_parameters;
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

    /// Parameter sets and small NALs are aggregated into an aggregation packet.
    #[test]
    fn aggregation() {
        let mut p = packetizer(ParameterSetInsertion::EachKeyFrame);
        let mut r = Recorder::default();
        p.start_frame(frame(0, true), &mut r);
        p.push_unit(Position::Complete, &[b"\x4e\x01sei"], &mut r);
        p.push_unit(Position::Complete, &[b"\x26\x01", b"idr"], &mut r);
        assert_eq!(r.take(), []); // held until the frame's end.
        p.end_frame(&mut r);
        let [vps, sps, pps] = parameter_sets();
        let mut expected = vec![0x60, 0x01]; // AP with layer 0, TID 0.
        for nal in [&vps[..], &sps, &pps, b"\x4e\x01sei", b"\x26\x01idr"] {
            expected.extend_from_slice(&(nal.len() as u16).to_be_bytes());
            expected.extend_from_slice(nal);
        }
        assert_eq!(r.take(), [rec(true, true, &expected)]);

        // No parameter sets for a non-key frame; a lone NAL goes in a single NAL unit packet.
        p.start_frame(frame(1, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x02\x01p"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\x02\x01p")]);
    }

    /// After `flush`, `end_frame` delivers a filler NAL with the VCL NAL's
    /// layer ID and TID.
    #[test]
    fn flush() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x03\x0bp"], &mut r); // layer 33, TID plus 1 = 3
        p.flush(&mut r);
        assert_eq!(r.take(), [rec(false, true, b"\x03\x0bp")]);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, false, b"\x4d\x0b\x80")]);
    }

    /// As in H.264, filler data NALs are dropped, whole or in pieces.
    #[test]
    fn packetizer_filler_dropped() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x02\x01p"], &mut r);
        p.push_unit(Position::Start, &[b"\x4c\x01\xff"], &mut r);
        p.push_unit(Position::End, &[b"\xff\x80"], &mut r);
        p.push_unit(Position::Complete, &[b"\x4c\x01\xff\x80"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\x02\x01p")]);
    }

    /// As in H.264, an end of sequence NAL after `flush` carries the marker
    /// bit, rather than a filler NAL.
    #[test]
    fn flush_end_of_sequence() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x02\x01p"], &mut r);
        p.flush(&mut r);
        p.push_unit(Position::Complete, &[b"\x48\x01"], &mut r);
        p.flush(&mut r);
        assert_eq!(r.take(), [rec(false, true, b"\x02\x01p")]);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, false, b"\x48\x01")]);
    }

    /// The filler after `flush` copies the VCL NAL's header, not a later
    /// suffix SEI's.
    #[test]
    fn flush_after_suffix_sei() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x03\x0bp"], &mut r); // layer 33, TID plus 1 = 3
        p.push_unit(Position::Complete, &[b"\x50\x01s"], &mut r); // SUFFIX_SEI_NUT
        p.flush(&mut r);
        r.take();
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, false, b"\x4d\x0b\x80")]);
    }

    /// The aggregation packet's header has the minimum layer ID and TID.
    #[test]
    fn aggregation_header() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x02\x0bp"], &mut r); // layer 1, TID plus 1 = 3
        p.push_unit(Position::Complete, &[b"\x03\x02q"], &mut r); // layer 32, TID plus 1 = 2
        p.end_frame(&mut r);
        assert_eq!(
            r.take(),
            [rec(
                true,
                true,
                b"\x60\x0a\x00\x03\x02\x0bp\x00\x03\x03\x02q"
            )]
        );
    }

    /// The aggregation packet header's F bit is set if either NAL's is; its
    /// layer ID and TID are the minimum of either's.
    #[test]
    fn aggregation_header_fields() {
        use crate::codec::h26x::packetizer::Codec as _;
        let agg = PacketizeCodec::aggregation_header;
        assert_eq!(agg([0x82, 0x01], [0x02, 0x01]), [0xe0, 0x01]);
        assert_eq!(agg([0x82, 0x01], [0x82, 0x01]), [0xe0, 0x01]);
        assert_eq!(agg([0x02, 0x01], [0x02, 0x03]), [0x60, 0x01]); // TID 0.
        assert_eq!(agg([0x03, 0x09], [0x03, 0x0a]), [0x61, 0x09]); // layer 33.
    }

    /// Fragments are delivered as soon as they're known not to be last,
    /// referencing the input; the final fragment is held for the marker bit.
    #[test]
    fn fu_streaming() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::new(7);
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Start, &[b"\x02\x01abc"], &mut r);
        assert_eq!(r.take(), []); // might still fit in a single NAL unit packet.
        p.push_unit(Position::Middle, &[b"defghij"], &mut r);
        assert_eq!(
            r.take(),
            [
                rec(false, true, b"\x62\x01\x81abcd"),
                rec(false, false, b"\x62\x01\x01efgh")
            ]
        );
        p.push_unit(Position::End, &[b""], &mut r);
        assert_eq!(r.take(), []);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, false, b"\x62\x01\x41ij")]);
    }

    /// A NAL which exactly fits isn't fragmented; one byte more is.
    #[test]
    fn fu_boundary() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::new(5);
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x02\x01abc"], &mut r);
        p.push_unit(Position::Complete, &[b"\x02\x01abcd"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(
            r.take(),
            [
                rec(false, true, b"\x02\x01abc"),
                rec(false, false, b"\x62\x01\x81ab"),
                rec(true, false, b"\x62\x01\x41cd"),
            ]
        );
    }

    /// The two-byte NAL header may be split across chunks.
    #[test]
    fn split_header() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x02", b"\x01p"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\x02\x01p")]);
    }

    /// Invalid NALs are discarded by `push_unit`, including any continuation
    /// chunks: types which would be mistaken for aggregation or fragmentation
    /// packets, a zero TID, or a truncated header.
    #[test]
    fn invalid_nal() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::new(100);
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x62\x01x"], &mut r); // type 49 (FU)
        p.push_unit(Position::Start, &[b"\x02\x00x"], &mut r); // TID 0
        p.push_unit(Position::End, &[b"yz"], &mut r);
        p.push_unit(Position::Complete, &[b"\x02"], &mut r);
        p.push_unit(Position::Complete, &[b"\x02\x01p"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\x02\x01p")]);
    }

    /// `push_frame` rejects invalid NALs without delivering anything.
    #[test]
    fn push_frame_invalid_nal() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::new(100);
        for (data, expected) in [
            (
                &b"\x00\x00\x00\x03\x02\x01p\x00\x00\x00\x03\x60\x01x"[..],
                "invalid type",
            ),
            (b"\x00\x00\x00\x03\x82\x01p", "F bit"),
            (b"\x00\x00\x00\x03\x02\x00p", "zero TemporalId"),
            (b"\x00\x00\x00\x01\x02", "shorter than a NAL header"),
        ] {
            let e = p
                .push_frame(
                    frame(0, false),
                    crate::codec::h26x::Framing::FourByteLength,
                    data,
                    &mut r,
                )
                .unwrap_err();
            assert!(e.to_string().contains(expected), "{e}");
            assert_eq!(r.take(), []);
        }
    }

    /// `push_frame` splits Annex B data and takes over in-band parameter sets.
    #[test]
    fn push_frame_annex_b() {
        let vps_b = b64("QAEMAf//AWAAAAMAkAAAAwAAAwA/LAwAAgAAAwAoAAIAAgACgA==");
        let sps_b = b64("QgEBAWAAAAMAkAAAAwAAAwA/oAUCAXFlLkkyS7I=");
        let pps_b = b64("RAHA8vAzJA==");
        let mut p = packetizer(ParameterSetInsertion::EachKeyFrame);
        let mut r = Recorder::default();
        let mut data = Vec::new();
        for nal in [&vps_b[..], &sps_b, &pps_b, b"\x26\x01idr"] {
            data.extend_from_slice(b"\x00\x00\x00\x01");
            data.extend_from_slice(nal);
        }
        p.push_frame(
            frame(0, true),
            crate::codec::h26x::Framing::AnnexB,
            &data,
            &mut r,
        )
        .unwrap();
        let mut expected = vec![0x60, 0x01];
        for nal in [&vps_b[..], &sps_b, &pps_b, b"\x26\x01idr"] {
            expected.extend_from_slice(&(nal.len() as u16).to_be_bytes());
            expected.extend_from_slice(nal);
        }
        assert_eq!(r.take(), [rec(true, true, &expected)]);
        assert_eq!(
            p.payload_format().fmtp().unwrap(),
            "sprop-vps=QAEMAf//AWAAAAMAkAAAAwAAAwA/LAwAAgAAAwAoAAIAAgACgA==;\
             sprop-sps=QgEBAWAAAAMAkAAAAwAAAwA/oAUCAXFlLkkyS7I=;sprop-pps=RAHA8vAzJA=="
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
    }

    /// As with H.264, in-band parameter sets supplied via `push_unit` are
    /// inserted after any access unit delimiter, which stays first.
    #[test]
    fn push_unit_in_band_parameter_sets() {
        let vps_b = b64("QAEMAf//AWAAAAMAkAAAAwAAAwA/LAwAAgAAAwAoAAIAAgACgA==");
        let sps_b = b64("QgEBAWAAAAMAkAAAAwAAAwA/oAUCAXFlLkkyS7I=");
        let pps_b = b64("RAHA8vAzJA==");
        let au = [&b"\x46\x01\x50"[..], &vps_b, &sps_b, &pps_b, b"\x26\x01idr"];
        let mut p = packetizer(ParameterSetInsertion::EachKeyFrame);
        let mut r = Recorder::default();
        p.start_frame(frame(0, true), &mut r);
        for nal in au {
            p.push_unit(Position::Complete, &[nal], &mut r);
        }
        p.end_frame(&mut r);
        let mut expected = vec![0x60, 0x01];
        for nal in au {
            expected.extend_from_slice(&(nal.len() as u16).to_be_bytes());
            expected.extend_from_slice(nal);
        }
        assert_eq!(r.take(), [rec(true, true, &expected)]);
        assert!(
            p.payload_format()
                .fmtp()
                .unwrap()
                .contains("sprop-pps=RAHA8vAzJA==")
        );
        assert_eq!(
            p.parameters().parameter_sets().collect::<Vec<_>>(),
            [&vps_b[..], &sps_b, &pps_b]
        );
    }

    /// In-band SPSs and PPSs which differ only in trailing data repeat the
    /// current ones, so they don't drop a non-key frame; VPSs, which aren't
    /// parsed, must match exactly.
    #[test]
    fn push_unit_trailing_data() {
        let [vps, sps, pps] = parameter_sets();
        let with_trailing = |nal: &[u8], trailing: &[u8]| [nal, trailing].concat();
        let mut p = packetizer(ParameterSetInsertion::Never);
        let original = p.parameters().clone();
        let mut r = Recorder::default();
        let mut push_frame = |ts, nals: &[&[u8]]| {
            let slice = nals.last().unwrap();
            p.start_frame(frame(ts, slice[0] >> 1 == 19), &mut r);
            for nal in nals {
                p.push_unit(Position::Complete, &[nal], &mut r);
            }
            p.end_frame(&mut r);
            (p.parameters().clone(), r.take().len())
        };
        let idr = b"\x26\x01idr";
        let trail = b"\x02\x01p";
        let sps_t = with_trailing(&sps, b"\x04");
        let pps_t = with_trailing(&pps, b"\x00\x00");
        assert_eq!(push_frame(0, &[&vps, &sps_t, &pps_t, idr]).0, original);
        assert_eq!(
            push_frame(1, &[&sps_t, &pps_t, trail]),
            (original.clone(), 1)
        );
        let mut vps_t = vps.clone();
        *vps_t.last_mut().unwrap() |= 0b111; // garbage after the stop bit.
        let (changed, _) = push_frame(2, &[&vps_t, idr]);
        assert_eq!(changed.parameter_sets().next(), Some(&vps_t[..]));
    }

    /// As in the H.264 `throttle_fu_a`: congestion mid-fragment truncates the
    /// NAL, setting the F bit in the final fragment's payload header, and
    /// frames are then dropped until a random access point.
    #[test]
    fn throttle_fu() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::new(7);
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Start, &[b"\x02\x01abc"], &mut r);
        p.push_unit(Position::Middle, &[b"defghij"], &mut r);
        assert_eq!(
            r.take(),
            [
                rec(false, true, b"\x62\x01\x81abcd"),
                rec(false, false, b"\x62\x01\x01efgh")
            ]
        );
        r.congested = true;
        p.push_unit(Position::Middle, &[b"klmn"], &mut r);
        p.push_unit(Position::End, &[b"op"], &mut r);
        p.push_unit(Position::Complete, &[b"\x02\x01q"], &mut r);
        assert_eq!(r.take(), []);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, false, b"\xe2\x01\x41ijkl")]);

        // Uncongested, but awaiting a random access point.
        r.congested = false;
        p.start_frame(frame(1, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x02\x01r"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), []);
        p.start_frame(frame(2, true), &mut r);
        p.push_unit(Position::Complete, &[b"\x26\x01s"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(r.take(), [rec(true, true, b"\x26\x01s")]);
    }

    /// Congestion at a NAL boundary truncates the next NAL to its header.
    #[test]
    fn throttle_nal_boundary() {
        let mut p = packetizer(ParameterSetInsertion::Never);
        let mut r = Recorder::default();
        p.start_frame(frame(0, false), &mut r);
        p.push_unit(Position::Complete, &[b"\x02\x01a"], &mut r);
        r.congested = true;
        p.push_unit(Position::Start, &[b"\x02\x01b"], &mut r);
        p.push_unit(Position::End, &[b"c"], &mut r);
        p.end_frame(&mut r);
        assert_eq!(
            r.take(),
            [
                rec(false, true, b"\x02\x01a"),
                rec(true, false, b"\x82\x01")
            ]
        );
    }
}
