// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Transport-independent analysis of H.265 access units.

use std::fmt::Write as _;

use crate::codec::h26x::NalHeader as _;
use bytes::Bytes;
use tracing::{debug, enabled, trace, warn};

use super::{AuData, FrameEndBody, InternalParameters, Nal, ParametersOverride, is_rasl, nal};
use crate::buf::{BufRange, Mark, MarkBuf};
use crate::codec::h26x::{Delivery, NalAnalyzer, SetKey, SetKind, check_range};
use crate::codec::{
    Accumulate, Corruption, DecodabilityState, DecodabilityTracker, Error, FrameBody, Loss,
    LossReason, VideoFrameEnd, VideoFrameStart, VideoHandler, VideoParameters,
};

/// Analyzes H.265 access units (frames), regardless of how they're transported.
///
/// This is the codec layer beneath the H.265 RTP depacketizer. Its interface
/// is [`NalAnalyzer`]; see there for an overview and example.
///
/// It detects leading (RASL) pictures from their NAL unit types. It reports a
/// frame as disposable if it's a sub-layer non-reference picture (such as
/// `TRAIL_N`) in the highest temporal sub-layer the SPS allows.
#[derive(Debug)]
pub struct Analyzer<Ctx> {
    parameters: Option<InternalParameters>,

    /// Parameter sets which differ from `parameters`, to take effect at the
    /// next access unit's first slice. These were supplied via
    /// [`NalAnalyzer::push_parameter_set`], followed the first slice of an
    /// earlier access unit, or were in an access unit without slices.
    /// They're consumed when an access unit with a slice finishes, and
    /// survive losses before then.
    pending: Option<Box<NewParams>>,

    /// Mark pinning buffer data for the current access unit's pieces.
    /// Set when the first piece is added; cleared when the access unit ends
    /// or [`Analyzer::stream`] releases its data.
    mark: Option<Mark>,

    /// Byte ranges of the current access unit's NAL bodies (excluding header
    /// bytes). Kept around (empty) between access units to re-use the
    /// backing allocation.
    pieces: Vec<BufRange>,

    /// An entry for each of the current access unit's complete NALs.
    /// Kept around (empty) between access units to re-use the backing allocation.
    nals: Vec<Nal>,

    /// The current access unit, if any.
    au: Option<AuState<Ctx>>,

    decodability: DecodabilityState,

    /// The POC of the previous `TemporalId` 0 picture other than a RASL,
    /// RADL, or sub-layer non-reference picture (`prevTid0Pic`, H.265
    /// section 8.3.1), if any.
    prev_tid0_poc: Option<i32>,

    /// True if the next picture is the first, or the first after an end of
    /// sequence or end of bitstream NAL unit.
    after_eos: bool,

    /// True if input was lost since the last access unit started, or none
    /// has started: the stream may begin mid-picture, as when its first
    /// packets are lost.
    lost: bool,

    /// The timestamp of the previous access unit, if any, for logging.
    prev_timestamp: Option<crate::Timestamp>,

    /// True if a mid-GOP parameter change has been logged since the last
    /// random access point, so it's logged once rather than per lost frame.
    logged_mid_gop_change: bool,
}

#[derive(Debug)]
struct AuState<Ctx> {
    timestamp: crate::Timestamp,

    /// The context of the access unit's first input unit (such as a packet).
    start_ctx: Ctx,

    /// Header extension values of the access unit's input units so far.
    extensions: crate::rtp::Extensions,

    /// True if data was lost just before this access unit, so it may be
    /// missing its beginning.
    after_loss: bool,

    /// True if this access unit has the same timestamp as the previous one,
    /// which is noted when logging bad access units.
    same_ts_as_prev: bool,

    /// The NAL unit in progress, if any.
    in_progress: Option<InProgressNal>,

    /// Metadata from the NALs scanned so far.
    meta: FrameMeta,

    /// The number of `Analyzer::nals` reflected in `meta`.
    scanned_nals: u32,

    /// Set once `frame_start` has been called.
    started: Option<Accumulate>,

    delivery: Delivery,

    /// True if `Analyzer::nals` and `Analyzer::pieces` have been trimmed
    /// mid-access unit, so they no longer describe all of it.
    /// Only happens under `Accumulate::No`.
    trimmed: bool,
}

/// Tracks the NAL unit in progress, between `start_nal` and `finish_nal`.
#[derive(Debug)]
struct InProgressNal {
    hdr: nal::Header,

    /// The length so far, including the header bytes.
    len: u32,
}

/// Metadata about an access unit, gathered as its NALs are scanned.
#[derive(Debug)]
struct FrameMeta {
    /// True unless a non-IRAP VCL NAL has been seen.
    is_random_access_point: bool,

    /// True if a RASL VCL NAL has been seen; see [`VideoFrameStart::is_rasl`].
    is_rasl: bool,

    /// True if this is an IRAP picture with `NoRaslOutputFlag` 1; see the
    /// function `starts_sequence`. Set from the first VCL NAL.
    starts_sequence: bool,

    /// True if an end of sequence or end of bitstream NAL has been seen
    /// before any VCL NAL. It belongs at the end of the previous access unit,
    /// but may be sent with a later timestamp or after a marker bit.
    eos_before_vcl: bool,

    /// True if one has been seen after a VCL NAL.
    eos_after_vcl: bool,

    /// True if a VCL NAL has been seen.
    seen_vcl: bool,

    /// True unless a VCL NAL other than a sub-layer non-reference (SLNR) type
    /// has been seen. See `is_disposable`.
    all_vcl_slnr: bool,

    /// The lowest `nuh_temporal_id_plus1` of the VCL NALs seen, if any.
    min_temporal_id_plus1: Option<u8>,

    /// Parameter sets for this frame which differ from
    /// `Analyzer::parameters`, if any: `Analyzer::pending`, updated by the
    /// sets preceding the first slice. Boxed because they're rare.
    new_params: Option<Box<NewParams>>,

    /// Parameter sets following the first slice which differ from those in
    /// `new_params` or `Analyzer::parameters`, if any. These are for later
    /// frames; see `AuView::scan_meta`.
    deferred: Option<Box<NewParams>>,

    /// Whether the first VCL NAL begins a picture, once known. If packets
    /// were lost just before this access unit and this isn't `Some(true)`,
    /// the access unit may be missing its beginning.
    first_vcl_starts_picture: Option<bool>,

    /// The header of the last complete NAL, for `can_end_au`.
    last_nal_hdr: Option<nal::Header>,

    /// Parameters set via [`VideoFrameStart::set_parameters`], to be
    /// committed (after any in-band `new_params`) when the frame ends.
    param_override: Option<ParametersOverride>,

    /// The picture's POC and reference picture set, from its first slice
    /// segment header, once complete and if parsed successfully.
    pic_refs: Option<crate::codec::deps::PicRefs>,

    /// The picture's POC if it's a `prevTid0Pic` candidate.
    tid0_poc: Option<i32>,

    /// True once the first slice segment header has been parsed (or found
    /// unparseable) for `pic_refs` and `tid0_poc`.
    pic_refs_parsed: bool,

    /// The SPS the picture's PPS refers to, if it's not the one active
    /// before this access unit.
    activate: Option<u32>,

    /// Why the access unit is corrupt, if its first slice segment header
    /// shows it is. The frame doesn't start; it's reported as loss.
    corrupt: Option<String>,
}

impl FrameMeta {
    /// Updates `all_vcl_slnr` and `min_temporal_id_plus1` for a VCL NAL.
    fn note_vcl_for_disposable(&mut self, hdr: nal::Header) {
        self.all_vcl_slnr &= hdr.unit_type().is_sub_layer_non_reference();
        let tid = hdr.nuh_temporal_id_plus1();
        self.min_temporal_id_plus1 = Some(self.min_temporal_id_plus1.map_or(tid, |m| m.min(tid)));
    }
}

/// Returns true if `new` would change the presented parameters, `old`.
///
/// The first parameters aren't a change: frames before them are lost anyway,
/// as [`LossReason::MissingParameters`].
fn changes_parameters(old: Option<&InternalParameters>, new: &InternalParameters) -> bool {
    old.is_some_and(|o| o.generic_parameters != new.generic_parameters)
}

/// Returns true if a frame is disposable: all its VCL NALs are sub-layer
/// non-reference types, and it's in the highest temporal sub-layer `params`
/// allows. A lower sub-layer's SLNR picture may still be referenced by
/// pictures in higher sub-layers.
fn is_disposable(
    all_vcl_slnr: bool,
    min_temporal_id_plus1: Option<u8>,
    params: Option<&InternalParameters>,
) -> bool {
    all_vcl_slnr
        && match (min_temporal_id_plus1, params) {
            (Some(tid), Some(p)) => tid >= p.max_sub_layers,
            _ => false,
        }
}

impl Default for FrameMeta {
    fn default() -> Self {
        FrameMeta {
            is_random_access_point: true,
            is_rasl: false,
            starts_sequence: false,
            eos_before_vcl: false,
            eos_after_vcl: false,
            seen_vcl: false,
            all_vcl_slnr: true,
            min_temporal_id_plus1: None,
            new_params: None,
            deferred: None,
            first_vcl_starts_picture: None,
            last_nal_hdr: None,
            param_override: None,
            pic_refs: None,
            tid0_poc: None,
            pic_refs_parsed: false,
            activate: None,
            corrupt: None,
        }
    }
}

type NewParams = crate::codec::h26x::NewParams<InternalParameters>;

/// Returns the kind of a parameter set Retina tracks, if `hdr` is one.
fn set_kind(hdr: nal::Header) -> Option<SetKind> {
    match hdr.unit_type() {
        nal::UnitType::VpsNut => Some(SetKind::Vps),
        nal::UnitType::SpsNut => Some(SetKind::Sps),
        nal::UnitType::PpsNut => Some(SetKind::Pps),
        _ => None,
    }
}

/// Returns true if sets of this kind are equivalent despite differing
/// trailing data; see [`crate::codec::h26x::set_matches`].
///
/// Not the VPS, which isn't parsed.
fn tolerates_trailing_data(kind: SetKind) -> bool {
    matches!(kind, SetKind::Sps | SetKind::Pps)
}

fn is_vcl(hdr: nal::Header) -> bool {
    matches!(
        hdr.unit_type().unit_type_class(),
        nal::UnitTypeClass::Vcl { .. }
    )
}

impl<Ctx: Clone> Default for Analyzer<Ctx> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg_attr(not(feature = "unstable-codec-analyzer"), allow(dead_code))]
impl<Ctx: Clone> Analyzer<Ctx> {
    /// Creates an analyzer which has no parameters until they arrive in-band.
    pub fn new() -> Self {
        Self::with_internal_parameters(None)
    }

    /// Creates an analyzer with initial parameters received out-of-band.
    ///
    /// Returns an [`crate::codec::ErrorKind::Invalid`] error if `parameters`
    /// aren't for H.265.
    pub fn with_parameters(parameters: &VideoParameters) -> Result<Self, Error> {
        if !parameters.is_for(super::super::VideoCodec::H265) {
            return Err(Error::invalid("parameters aren't for an H.265 stream"));
        }
        let p = InternalParameters::from_sets(parameters.parameter_sets(), false)?;
        Ok(Self::with_internal_parameters(Some(p)))
    }

    pub_if_unstable_frame_deps! {
        /// Numbers frames' [`crate::codec::deps::FrameDeps::seq`] from
        /// `first_seq`, as
        /// [`crate::codec::VideoDepacketizer::with_first_seq`] does.
        ///
        /// # Panics
        ///
        /// If `first_seq` is 0, which means unset.
        #[must_use]
        pub fn with_first_seq(mut self, first_seq: u64) -> Self {
            self.set_first_seq(first_seq);
            self
        }
    }

    pub(crate) fn set_first_seq(&mut self, first_seq: u64) {
        self.decodability.set_first_seq(first_seq);
    }
}

impl<Ctx: Clone> NalAnalyzer<Ctx> for Analyzer<Ctx> {
    fn parameters(&self) -> Option<&VideoParameters> {
        self.parameters.as_ref().map(|p| &p.generic_parameters)
    }

    fn push_parameter_set(&mut self, nal: &[u8]) -> Result<(), Error> {
        assert!(
            self.au.is_none(),
            "push_parameter_set while an access unit is in progress"
        );
        let Some(&[h0, h1]) = nal.first_chunk::<2>() else {
            return Err(Error::invalid("NAL unit shorter than its header"));
        };
        let hdr = nal::Header::try_from([h0, h1]).map_err(|e| Error::invalid(e.0))?;
        let Some(kind) = set_kind(hdr) else {
            return Err(Error::invalid(format!(
                "{:?} NAL unit isn't a parameter set",
                hdr.unit_type()
            )));
        };
        match nal::split(nal).and_then(|(hdr, bits)| nal::set_key(hdr, bits)) {
            Ok((key, refers_to)) => NewParams::note(
                &mut self.pending,
                key,
                refers_to,
                self.parameters.as_ref().and_then(|p| p.in_band_set(key)),
                |b| crate::codec::h26x::set_matches(b, tolerates_trailing_data(kind), [nal]),
                || Bytes::copy_from_slice(nal),
            ),
            Err(e) => NewParams::note_invalid(&mut self.pending, e.to_string()),
        }
        Ok(())
    }

    fn start_au(&mut self, timestamp: crate::Timestamp, ctx: Ctx) {
        assert!(self.au.is_none(), "access unit already in progress");
        debug_assert!(self.nals.is_empty() && self.pieces.is_empty() && self.mark.is_none());
        self.au = Some(AuState {
            timestamp,
            start_ctx: ctx,
            extensions: crate::rtp::Extensions::default(),
            after_loss: std::mem::take(&mut self.lost),
            same_ts_as_prev: self
                .prev_timestamp
                .is_some_and(|p| p.timestamp == timestamp.timestamp),
            in_progress: None,
            meta: FrameMeta {
                new_params: self.pending.as_deref().map(NewParams::sets),
                ..FrameMeta::default()
            },
            scanned_nals: 0,
            started: None,
            delivery: Delivery::default(),
            trimmed: false,
        });
    }

    #[cfg(feature = "unstable-extensions")]
    fn add_extensions(&mut self, extensions: &crate::rtp::Extensions) {
        Analyzer::add_extensions(self, extensions)
    }

    fn push_nal(&mut self, buf: &MarkBuf, pos: u64, len: usize) -> Result<(), Error> {
        check_range(buf, pos, len);
        if len < 2 {
            return Err(Error::invalid("NAL unit shorter than its header"));
        }
        let mut hdr = [0u8; 2];
        let (s1, s2) = buf.split(pos, 2).slices();
        hdr[..s1.len()].copy_from_slice(s1);
        hdr[s1.len()..].copy_from_slice(s2);
        self.start_nal(&hdr, buf, pos + 2, len - 2)?;
        self.finish_nal()
    }

    fn start_nal(
        &mut self,
        header: &[u8],
        buf: &MarkBuf,
        body_pos: u64,
        body_len: usize,
    ) -> Result<(), Error> {
        let au = self.au.as_mut().expect("start_nal without start_au");
        assert!(
            au.in_progress.is_none(),
            "start_nal while a NAL unit is in progress"
        );
        check_range(buf, body_pos, body_len);
        let Ok(&hdr) = <&[u8; 2]>::try_from(header) else {
            return Err(Error::invalid(format!(
                "expected a 2-byte NAL header; got {} bytes",
                header.len()
            )));
        };
        let hdr = nal::Header::try_from(hdr).map_err(|e| Error::invalid(e.0))?;
        au.in_progress = Some(InProgressNal { hdr, len: 2 });
        self.add_piece(buf, body_pos, body_len)
    }

    fn extend_nal(&mut self, buf: &MarkBuf, pos: u64, len: usize) -> Result<(), Error> {
        assert!(self.has_nal(), "extend_nal without start_nal");
        check_range(buf, pos, len);
        self.add_piece(buf, pos, len)
    }

    fn finish_nal(&mut self) -> Result<(), Error> {
        let ip = self
            .au
            .as_mut()
            .and_then(|au| au.in_progress.take())
            .expect("finish_nal without start_nal");
        if ip.hdr.is_filler() {
            return Ok(()); // filler is dropped; see `NalHeader::is_stripped`.
        }
        self.nals.push(Nal {
            hdr: ip.hdr,
            next_piece_idx: u32::try_from(self.pieces.len()).expect("piece count fits in u32"),
            len: ip.len,
        });
        Ok(())
    }

    fn stream(&mut self, buf: &MarkBuf, handler: &mut dyn VideoHandler<Ctx>) {
        self.stream_with(buf, handler)
    }

    fn finish_au(&mut self, buf: &MarkBuf, end_ctx: &Ctx, handler: &mut dyn VideoHandler<Ctx>) {
        self.finish_au_with(buf, end_ctx, handler)
    }

    fn discontinuity(&mut self, ctx: &Ctx, handler: &mut dyn VideoHandler<Ctx>) {
        self.loss(ctx, LossReason::Discontinuity, handler);
    }
}

/// The crate-internal interface, for the RTP depacketizer.
impl<Ctx: Clone> Analyzer<Ctx> {
    /// As [`NalAnalyzer::stream`], statically dispatched, for the RTP layer.
    pub(crate) fn stream_with<H: VideoHandler<Ctx> + ?Sized>(
        &mut self,
        buf: &MarkBuf,
        handler: &mut H,
    ) {
        let Some(au) = self.au.as_ref() else {
            return;
        };
        if self.is_evicted() {
            let ctx = au.start_ctx.clone();
            return self.loss(&ctx, LossReason::Evicted, handler);
        }
        let mut decodability = self.decodability;
        self.stream_inner(
            buf,
            &mut DecodabilityTracker {
                state: &mut decodability,
                inner: handler,
            },
        );
        self.decodability = decodability;
    }

    /// As [`NalAnalyzer::finish_au`], statically dispatched, for the RTP layer.
    pub(crate) fn finish_au_with<H: VideoHandler<Ctx> + ?Sized>(
        &mut self,
        buf: &MarkBuf,
        end_ctx: &Ctx,
        handler: &mut H,
    ) {
        let mut au = self.au.take().expect("finish_au without start_au");
        self.prev_timestamp = Some(au.timestamp);
        let r = if self.is_evicted() {
            Err(LossReason::Evicted)
        } else if au.in_progress.is_some() {
            Err(LossReason::Corrupt(Corruption::new(
                "access unit ended in the middle of a NAL unit",
            )))
        } else {
            let mut decodability = self.decodability;
            let r = self.finalize(
                &mut au,
                end_ctx,
                buf,
                &mut DecodabilityTracker {
                    state: &mut decodability,
                    inner: handler,
                },
            );
            self.decodability = decodability;
            r
        };
        self.discard_au();
        if let Err(reason) = r {
            self.loss(end_ctx, reason, handler);
        }
    }

    /// Changes the current access unit's timestamp, if any, affecting only
    /// events not yet delivered. For senders which erroneously change
    /// timestamps mid-access unit.
    /// See [`NalAnalyzer::add_extensions`].
    pub(crate) fn add_extensions(&mut self, extensions: &crate::rtp::Extensions) {
        self.au
            .as_mut()
            .expect("add_extensions requires an access unit in progress")
            .extensions
            .fill_from(extensions);
    }

    pub(crate) fn set_au_timestamp(&mut self, timestamp: crate::Timestamp) {
        if let Some(au) = self.au.as_mut() {
            if au.timestamp.timestamp != timestamp.timestamp {
                au.same_ts_as_prev = false;
            }
            au.timestamp = timestamp;
        }
    }

    pub(super) fn with_internal_parameters(parameters: Option<InternalParameters>) -> Self {
        Analyzer {
            parameters,
            pending: None,
            mark: None,
            pieces: Vec::new(),
            nals: Vec::new(),
            au: None,
            decodability: DecodabilityState::default(),
            prev_tid0_poc: None,
            after_eos: true,
            lost: true,
            prev_timestamp: None,
            logged_mid_gop_change: false,
        }
    }

    /// Reports lost or unusable input, as [`Analyzer::discontinuity`] does
    /// for [`LossReason::Discontinuity`].
    ///
    /// Discards any in-progress access unit and notes that the next one may
    /// be missing its beginning.
    pub(crate) fn loss<H: VideoHandler<Ctx> + ?Sized>(
        &mut self,
        ctx: &Ctx,
        reason: LossReason,
        handler: &mut H,
    ) {
        self.loss_without_report();
        DecodabilityTracker {
            state: &mut self.decodability,
            inner: handler,
        }
        .loss(&Loss { ctx, reason });
    }

    /// Discards the access unit in progress, which follows loss already
    /// reported, without reporting it. The next access unit also follows loss.
    pub(crate) fn discard_lossy_au(&mut self) {
        self.loss_without_report();
    }

    /// Pins `buf` from `pos` onward if nothing is pinned yet, so data the RTP
    /// layer supplies (at or after `pos`) may arrive out of buffer order.
    ///
    /// `pos` must be at or before all data supplied until the access unit
    /// ends or [`NalAnalyzer::stream`] releases its data, as a packet's
    /// [`crate::rtp::ReceivedPacketRef::with_pin_pos`] is for the packets
    /// pushed after it.
    pub(crate) fn pin_at(&mut self, buf: &MarkBuf, pos: u64) {
        crate::codec::h26x::pin_at(&mut self.mark, buf, pos);
    }

    /// Returns the current access unit's timestamp, if any.
    pub(crate) fn au_timestamp(&self) -> Option<crate::Timestamp> {
        self.au.as_ref().map(|au| au.timestamp)
    }

    /// Returns true if the buffer has discarded data pinned for this access unit.
    pub(crate) fn is_evicted(&self) -> bool {
        self.mark.as_ref().is_some_and(Mark::is_revoked)
    }

    /// Returns true if buffer data is pinned.
    pub(crate) fn has_mark(&self) -> bool {
        self.mark.is_some()
    }

    /// Returns true if no access unit data is held.
    pub(crate) fn is_idle(&self) -> bool {
        self.au.is_none() && self.nals.is_empty() && self.pieces.is_empty() && self.mark.is_none()
    }

    /// Returns the header of the last complete NAL in the access unit, if any.
    ///
    /// Transports pass this to [`super::can_end_au`] to decide if an apparent
    /// access unit boundary is plausible.
    pub(crate) fn last_nal_hdr(&self) -> Option<nal::Header> {
        self.nals
            .last()
            .map(|n| n.hdr)
            .or_else(|| self.au.as_ref()?.meta.last_nal_hdr)
    }
}

/// Implementation details.
impl<Ctx: Clone> Analyzer<Ctx> {
    /// Returns true if a NAL unit is in progress, between
    /// [`Analyzer::start_nal`] and [`Analyzer::finish_nal`].
    fn has_nal(&self) -> bool {
        self.au.as_ref().is_some_and(|au| au.in_progress.is_some())
    }

    /// Adds `[pos, pos + len)` to the NAL unit in progress, pinning it.
    fn add_piece(&mut self, buf: &MarkBuf, pos: u64, len: usize) -> Result<(), Error> {
        if len == 0 {
            return Ok(());
        }
        let ip = self
            .au
            .as_mut()
            .and_then(|au| au.in_progress.as_mut())
            .expect("NAL unit in progress");
        let piece_len = u32::try_from(len).map_err(|_| Error::invalid("excessively long NAL"))?;
        ip.len = ip
            .len
            .checked_add(piece_len)
            .ok_or_else(|| Error::invalid("excessively long NAL"))?;
        if ip.hdr.is_filler() {
            return Ok(()); // filler is dropped; don't retain it.
        }
        crate::codec::h26x::pin(&mut self.mark, buf, pos);
        self.pieces.push(BufRange {
            pos,
            len: piece_len,
        });
        Ok(())
    }

    /// Abandons the in-progress access unit, if any, without reporting it.
    fn discard_au(&mut self) {
        self.nals.clear();
        self.pieces.clear();
        self.mark = None;
        self.au = None;
    }

    /// Discards any access unit in progress, noting that the next one may be
    /// missing its beginning.
    fn loss_without_report(&mut self) {
        if let Some(au) = self.au.as_ref() {
            self.prev_timestamp = Some(au.timestamp);
        }
        self.discard_au();
        self.lost = true;
    }

    /// Starts the frame if possible and delivers its data so far.
    fn stream_inner(&mut self, buf: &MarkBuf, handler: &mut impl VideoHandler<Ctx>) {
        let Some(au) = self.au.as_mut() else {
            return;
        };
        let view = AuView {
            parameters: &self.parameters,
            prev_tid0_poc: self.prev_tid0_poc,
            after_eos: self.after_eos,
            nals: &self.nals,
            pieces: &self.pieces,
        };
        view.scan_meta(au, buf);
        let in_progress = au.in_progress.as_ref().map(|ip| ip.hdr);
        if au.started.is_none() && (au.meta.seen_vcl || in_progress.is_some_and(is_vcl)) {
            view.start_frame(au, buf, handler);
        }
        let Some(accumulate) = au.started else {
            return;
        };
        au.delivery
            .deliver(&self.nals, &self.pieces, in_progress, buf, handler);
        if accumulate == Accumulate::No && au.delivery.caught_up(self.pieces.len()) {
            // Everything has been delivered, and parameter sets have been
            // copied into `au.meta`. Release the buffer space.
            self.nals.clear();
            self.pieces.clear();
            au.scanned_nals = 0;
            au.delivery.cleared();
            au.trimmed = true;
            self.mark = None;
        }
    }

    /// Delivers the remaining events for a complete access unit.
    ///
    /// The caller must then discard the access unit's data.
    fn finalize(
        &mut self,
        au: &mut AuState<Ctx>,
        end_ctx: &Ctx,
        buf: &MarkBuf,
        handler: &mut impl VideoHandler<Ctx>,
    ) -> Result<(), LossReason> {
        let corrupt = |e: String| LossReason::Corrupt(Corruption::new(e));
        if !au.trimmed && enabled!(tracing::Level::DEBUG) {
            log_access_unit(&self.nals, au);
        }
        let view = AuView {
            parameters: &self.parameters,
            prev_tid0_poc: self.prev_tid0_poc,
            after_eos: self.after_eos,
            nals: &self.nals,
            pieces: &self.pieces,
        };
        view.scan_meta(au, buf);
        if au.meta.seen_vcl {
            self.after_eos = au.meta.eos_after_vcl;
        } else {
            self.after_eos |= au.meta.eos_before_vcl;
        }
        if au.meta.seen_vcl {
            // The access unit is complete, so `NeedMoreData` is impossible.
            let _ = view.parse_pic_refs(au, buf);
            if let Some(e) = au.meta.corrupt.take() {
                // Its parameter sets still take effect, at the next slice.
                let mut pending = au.meta.new_params.take().map(|np| np.sets());
                if let Some(d) = au.meta.deferred.take() {
                    pending = Some(match pending {
                        None => d,
                        Some(mut p) => {
                            p.apply(*d);
                            p
                        }
                    });
                }
                self.pending = pending;
                return Err(corrupt(e));
            }
        }
        if au.started.is_none() && !au.meta.seen_vcl {
            // No frame_start, so no frame_end is owed. The parameter sets
            // (`pending`, updated by this access unit's) take effect at the
            // next slice.
            self.pending = au.meta.new_params.take().map(|np| np.sets());
            return Ok(());
        }

        // This frame consumes `pending` (via `new_params`), even if its
        // parameters turn out to be invalid. Sets after its first slice
        // await the next.
        self.pending = au.meta.deferred.take();

        // Commit new parameters before building the frame, so prepended
        // params reflect the latest VPS/SPS/PPS.
        let is_random_access_point = au.meta.is_random_access_point;
        let new_params = match au.meta.new_params.take() {
            None => None,
            Some(mut np) => {
                let parsed = match np.parsed.take() {
                    Some(p) => Some(p),
                    None => view
                        .parse_new_params(&np, au.meta.activate)
                        .map_err(corrupt)?,
                };
                let mid_gop = !is_random_access_point
                    && parsed
                        .as_ref()
                        .is_some_and(|p| changes_parameters(view.parameters.as_ref(), p));
                if parsed.is_some() && !mid_gop {
                    parsed
                } else {
                    // Incomplete (such as a PPS whose SPS hasn't arrived), or
                    // a change that must wait for a random access point. Keep
                    // them for a later slice.
                    if mid_gop && !self.logged_mid_gop_change {
                        self.logged_mid_gop_change = true;
                        warn!(
                            timestamp = %au.timestamp,
                            changes = %np.describe(view.parameters.as_ref().map(|p| &p.in_band)),
                            "H.265 parameters changed mid-GOP; frames are lost until the next \
                             random access point",
                        );
                    }
                    let mut keep = np.sets();
                    if let Some(d) = self.pending.take() {
                        keep.apply(*d);
                    }
                    self.pending = Some(keep);
                    if mid_gop {
                        return Err(LossReason::ParametersChangedMidGop);
                    }
                    None
                }
            }
        };
        let mut has_new_parameters = false;
        if let Some(p) = new_params {
            has_new_parameters = self
                .parameters
                .as_ref()
                .is_none_or(|o| o.generic_parameters != p.generic_parameters);
            self.parameters = Some(p);
        }
        if self.parameters.is_none() {
            return Err(LossReason::MissingParameters);
        }
        if is_random_access_point {
            self.logged_mid_gop_change = false;
        }

        let missing_prefix = au.after_loss && au.meta.first_vcl_starts_picture != Some(true);
        let is_disposable = is_disposable(
            au.meta.all_vcl_slnr,
            au.meta.min_temporal_id_plus1,
            self.parameters.as_ref(),
        );
        let accumulate = match au.started {
            Some(a) => a,
            None => handler.frame_start(&mut VideoFrameStart {
                is_usable: true,
                missing_prefix,
                is_rasl: au.meta.is_rasl,
                breaks_link: au.meta.starts_sequence,
                temporal_id: au
                    .meta
                    .min_temporal_id_plus1
                    .map_or(0, |t| t.saturating_sub(1)),
                pic_refs: au.meta.pic_refs.as_ref(),
                deps: Default::default(),
                timestamp: au.timestamp,
                ctx: &au.start_ctx,
                extensions: au.extensions,
                is_random_access_point: au.meta.is_random_access_point,
                is_disposable,
                has_new_parameters,
                parameters: self.parameters.as_ref().map(|p| &p.generic_parameters),
                param_override: Some(&mut au.meta.param_override),
            }),
        };
        if let Some(o) = au.meta.param_override.take() {
            self.parameters = Some(o.commit(self.parameters.as_ref()));
            has_new_parameters = true;
        }
        au.delivery
            .deliver(&self.nals, &self.pieces, None, buf, handler);

        handler.frame_end(&mut VideoFrameEnd {
            is_usable: true,
            missing_prefix,
            is_rasl: au.meta.is_rasl,
            breaks_link: au.meta.starts_sequence,
            temporal_id: au
                .meta
                .min_temporal_id_plus1
                .map_or(0, |t| t.saturating_sub(1)),
            pic_refs: au.meta.pic_refs.as_ref(),
            deps: Default::default(),
            timestamp: au.timestamp,
            start_ctx: &au.start_ctx,
            extensions: au.extensions,
            end_ctx,
            is_random_access_point: au.meta.is_random_access_point,
            is_disposable,
            has_new_parameters,
            body: FrameBody::H265(FrameEndBody {
                au: (accumulate == Accumulate::Yes && !au.trimmed).then_some(AuData {
                    nals: &self.nals,
                    pieces: &self.pieces,
                    buf,
                }),
                parameters: &self.parameters,
                is_random_access_point: au.meta.is_random_access_point,
                has_new_parameters,
            }),
        });
        if let Some(poc) = au.meta.tid0_poc {
            self.prev_tid0_poc = Some(poc);
        }
        Ok(())
    }
}

/// The analyzer's state other than the current access unit, borrowed
/// separately from it.
struct AuView<'a> {
    parameters: &'a Option<InternalParameters>,
    prev_tid0_poc: Option<i32>,
    after_eos: bool,
    nals: &'a [Nal],
    pieces: &'a [BufRange],
}

impl AuView<'_> {
    /// Updates `au.meta` to reflect NALs completed since the last call.
    fn scan_meta<Ctx>(&self, au: &mut AuState<Ctx>, buf: &MarkBuf) {
        let scanned_nals = crate::to_usize(au.scanned_nals);
        let mut piece_idx = match scanned_nals {
            0 => 0,
            i => crate::to_usize(self.nals[i - 1].next_piece_idx),
        };
        let meta = &mut au.meta;
        for nal in &self.nals[scanned_nals..] {
            let next_piece_idx = crate::to_usize(nal.next_piece_idx);
            let nal_pieces = &self.pieces[piece_idx..next_piece_idx];
            if let Some(kind) = set_kind(nal.hdr) {
                let key = nal::set_key(
                    nal.hdr,
                    h264_reader::rbsp::BitReader::new(h264_reader::rbsp::ByteReader::without_skip(
                        crate::codec::h26x::PiecesReader::new(buf, nal_pieces, true),
                    )),
                );
                match key {
                    Ok((key, refers_to)) => {
                        let in_band = self.parameters.as_ref().and_then(|p| p.in_band_set(key));
                        let matches = |b: &[u8]| nal_matches(b, kind, nal.hdr, nal_pieces, buf);
                        let copy = || to_bytes(nal.hdr, nal.len, nal_pieces, buf);
                        if meta.seen_vcl {
                            // A parameter set after the first slice is for a
                            // later picture. Either it's a repeat, or it has a
                            // different id than the active set and will be
                            // referred to later (H.265 sections cited):
                            // * a picture's slice segments all refer to the
                            //   same PPS id (section 7.4.7.1).
                            // * the active PPS's content can change only
                            //   between pictures, and the active VPS's and
                            //   SPS's only between coded video sequences
                            //   (section 7.4.2.4.2).
                            let base = meta
                                .new_params
                                .as_ref()
                                .and_then(|np| np.get(key))
                                .map(|b| &b[..])
                                .or(in_band);
                            NewParams::note(
                                &mut meta.deferred,
                                key,
                                refers_to,
                                base,
                                matches,
                                copy,
                            );
                        } else {
                            NewParams::note(
                                &mut meta.new_params,
                                key,
                                refers_to,
                                in_band,
                                matches,
                                copy,
                            );
                        }
                    }
                    Err(e) if meta.seen_vcl => {
                        NewParams::note_invalid(&mut meta.deferred, e.to_string())
                    }
                    Err(e) => NewParams::note_invalid(&mut meta.new_params, e.to_string()),
                }
            }
            match nal.hdr.unit_type().unit_type_class() {
                nal::UnitTypeClass::Vcl { irap } => {
                    if !meta.seen_vcl {
                        meta.starts_sequence = starts_sequence(
                            nal.hdr.unit_type(),
                            self.after_eos || meta.eos_before_vcl,
                        );
                    }
                    meta.seen_vcl = true;
                    meta.first_vcl_starts_picture
                        .get_or_insert_with(|| crate::codec::h26x::starts_picture(nal_pieces, buf));
                    if !irap {
                        meta.is_random_access_point = false;
                    }
                    if is_rasl(nal.hdr) {
                        meta.is_rasl = true;
                    }
                    meta.note_vcl_for_disposable(nal.hdr);
                }
                nal::UnitTypeClass::NonVcl => {
                    if matches!(
                        nal.hdr.unit_type(),
                        nal::UnitType::EosNut | nal::UnitType::EobNut
                    ) {
                        if meta.seen_vcl {
                            meta.eos_after_vcl = true;
                        } else {
                            meta.eos_before_vcl = true;
                        }
                    }
                }
            }
            meta.last_nal_hdr = Some(nal.hdr);
            piece_idx = next_piece_idx;
        }
        au.scanned_nals = u32::try_from(self.nals.len()).expect("NAL count fits in u32");
    }

    /// Returns the access unit's first VCL NAL's header and body pieces, and
    /// whether it's complete.
    ///
    /// Only valid before the access unit has been trimmed.
    fn first_slice_nal<Ctx>(&self, au: &AuState<Ctx>) -> Option<(nal::Header, &[BufRange], bool)> {
        let mut piece_idx = 0;
        for nal in self.nals {
            let next_piece_idx = crate::to_usize(nal.next_piece_idx);
            if is_vcl(nal.hdr) {
                return Some((nal.hdr, &self.pieces[piece_idx..next_piece_idx], true));
            }
            piece_idx = next_piece_idx;
        }
        au.in_progress
            .as_ref()
            .map(|ip| ip.hdr)
            .filter(|&hdr| is_vcl(hdr))
            .map(|hdr| (hdr, &self.pieces[piece_idx..], false))
    }

    /// Parses the first slice segment header for the picture's POC and
    /// references, setting `au.meta.pic_refs` and `au.meta.tid0_poc`.
    ///
    /// Returns `Err(NeedMoreData)` if the slice segment is incomplete and
    /// ends within the part of its header that's needed.
    fn parse_pic_refs<Ctx>(
        &self,
        au: &mut AuState<Ctx>,
        buf: &MarkBuf,
    ) -> Result<(), NeedMoreData> {
        if au.meta.pic_refs_parsed {
            return Ok(());
        }
        if au.trimmed {
            // Can't happen: trimming follows `frame_start`, which follows this.
            au.meta.pic_refs_parsed = true;
            return Ok(());
        }
        if let Some(np) = au.meta.new_params.as_mut()
            && np.parsed.is_none()
        {
            np.parsed = self.parse_new_params(np, None).ok().flatten();
        }
        let Some((hdr, pieces, complete)) = self.first_slice_nal(au) else {
            au.meta.pic_refs_parsed = true;
            return Ok(());
        };
        if au
            .meta
            .new_params
            .as_ref()
            .and_then(|np| np.parsed.as_ref())
            .is_none()
            && self.parameters.is_none()
        {
            // No parameters yet, so the picture isn't decodable, and its
            // slice segment header can't be checked.
            au.meta.pic_refs_parsed = true;
            return Ok(());
        }
        let mut r = h264_reader::rbsp::BitReader::new(h264_reader::rbsp::ByteReader::without_skip(
            crate::codec::h26x::PiecesReader::new(buf, pieces, complete),
        ));
        let pps_id = match nal::slice_pps_id(hdr, &mut r) {
            Ok(Some(id)) => id,
            Ok(None) => {
                // Not the first slice segment: the picture is missing its start.
                au.meta.pic_refs_parsed = true;
                return Ok(());
            }
            Err(nal::SliceError::Incomplete) => return Err(NeedMoreData),
            Err(nal::SliceError::Invalid(e)) => {
                au.meta.corrupt = Some(format!("invalid slice segment header: {e}"));
                au.meta.pic_refs_parsed = true;
                return Ok(());
            }
        };

        // The PPS chooses the active SPS. If that's a different one than the
        // parameters in effect, activate it.
        let params = au
            .meta
            .new_params
            .as_ref()
            .and_then(|np| np.parsed.as_ref())
            .or(self.parameters.as_ref());
        if let Some(params) = params
            && let Some(sps) = params.sps_of_pps(pps_id)
            && sps != params.active_sps
        {
            au.meta.activate = Some(sps);
            let np = au.meta.new_params.get_or_insert_default();
            np.parsed = self.parse_new_params(np, Some(sps)).ok().flatten();
        }
        let params = au
            .meta
            .new_params
            .as_ref()
            .and_then(|np| np.parsed.as_ref())
            .or(self.parameters.as_ref());
        let Some(params) = params else {
            // Activating the PPS's SPS failed (it's unknown or doesn't parse),
            // and no parameters were in effect before.
            au.meta.corrupt = Some(format!(
                "slice segment's PPS {pps_id} refers to an unusable SPS"
            ));
            au.meta.pic_refs_parsed = true;
            return Ok(());
        };
        let Some(sp) = params.slice_params(pps_id) else {
            // Either the PPS is unknown, or it or its SPS doesn't parse.
            // Either way, the picture can't be decoded.
            au.meta.corrupt = Some(format!("slice segment refers to unknown PPS {pps_id}"));
            au.meta.pic_refs_parsed = true;
            return Ok(());
        };
        match sp.parse_refs(hdr, r) {
            Ok(refs) => {
                let (pic_refs, tid0_poc) =
                    pic_refs(hdr, &refs, sp, self.prev_tid0_poc, au.meta.starts_sequence);
                au.meta.pic_refs = pic_refs;
                au.meta.tid0_poc = tid0_poc;
            }
            Err(nal::SliceError::Incomplete) => return Err(NeedMoreData),
            Err(nal::SliceError::Invalid(e)) => {
                au.meta.corrupt = Some(format!("invalid slice segment header: {e}"));
            }
        }
        au.meta.pic_refs_parsed = true;
        Ok(())
    }

    /// Parses new parameters, returning `None` if they're incomplete.
    ///
    /// `activate` is the SPS the frame's PPS refers to, if known.
    fn parse_new_params(
        &self,
        np: &NewParams,
        activate: Option<u32>,
    ) -> Result<Option<InternalParameters>, String> {
        if let Some(e) = &np.invalid {
            return Err(e.clone());
        }
        let old_ip = self.parameters.as_ref();
        let mut table = old_ip.map(|p| p.in_band.clone()).unwrap_or_default();
        for set in &np.sets {
            table.insert(set.clone());
        }
        let has = |kind, id| table.get(SetKey { kind, id }).is_some();
        let active = activate
            .or(old_ip
                .map(|p| p.active_sps)
                .filter(|&id| has(SetKind::Sps, id)))
            .or_else(|| table.default_sps());
        let complete = active.is_some_and(|id| {
            let vps = table
                .get(SetKey {
                    kind: SetKind::Sps,
                    id,
                })
                .map(|s| s.refers_to);
            vps.is_some_and(|v| has(SetKind::Vps, v)) && table.ppss_of(id).next().is_some()
        });
        if !complete {
            return Ok(None);
        }
        let seen_extra_trailing_data = old_ip.map(|o| o.seen_extra_trailing_data).unwrap_or(false);
        let mut p = InternalParameters::from_table(table, active, seen_extra_trailing_data)
            .map_err(|e| e.to_string())?;
        p.carry_override(old_ip);
        Ok(Some(p))
    }

    /// Calls `frame_start` for a frame which is still in progress, unless
    /// its first slice segment header is incomplete.
    ///
    /// The frame's metadata so far is provisional. In particular, parameters
    /// are parsed but not committed to `parameters` until the frame ends.
    fn start_frame<Ctx>(
        &self,
        au: &mut AuState<Ctx>,
        buf: &MarkBuf,
        handler: &mut impl VideoHandler<Ctx>,
    ) {
        if au.meta.first_vcl_starts_picture.is_none() {
            // The first VCL NAL is still in progress; its pieces follow the
            // last complete NAL's.
            let first_piece = self
                .nals
                .last()
                .map_or(0, |n| crate::to_usize(n.next_piece_idx));
            if first_piece == self.pieces.len() {
                return; // try again once the byte after its header arrives.
            }
            if let Some(ip) = au.in_progress.as_ref() {
                au.meta.starts_sequence =
                    starts_sequence(ip.hdr.unit_type(), self.after_eos || au.meta.eos_before_vcl);
            }
            au.meta.first_vcl_starts_picture = Some(crate::codec::h26x::starts_picture(
                &self.pieces[first_piece..],
                buf,
            ));
        }
        if self.parse_pic_refs(au, buf).is_err() {
            return; // try again once more of the slice segment header arrives.
        }
        if au.meta.corrupt.is_some() {
            return; // `finalize` reports the loss.
        }
        let has_params = au
            .meta
            .new_params
            .as_ref()
            .and_then(|np| np.parsed.as_ref())
            .or(self.parameters.as_ref())
            .is_some();
        if !has_params {
            // `finalize` reports the loss: corrupt or missing parameters.
            return;
        }
        let mut is_random_access_point = au.meta.is_random_access_point;
        let mut is_rasl = au.meta.is_rasl;
        let (mut all_vcl_slnr, mut min_temporal_id_plus1) =
            (au.meta.all_vcl_slnr, au.meta.min_temporal_id_plus1);
        if let Some(ip) = au.in_progress.as_ref() {
            if matches!(
                ip.hdr.unit_type().unit_type_class(),
                nal::UnitTypeClass::Vcl { irap: false }
            ) {
                is_random_access_point = false;
            }
            is_rasl |= super::is_rasl(ip.hdr);
            if let nal::UnitTypeClass::Vcl { .. } = ip.hdr.unit_type().unit_type_class() {
                all_vcl_slnr &= ip.hdr.unit_type().is_sub_layer_non_reference();
                let tid = ip.hdr.nuh_temporal_id_plus1();
                min_temporal_id_plus1 = Some(min_temporal_id_plus1.map_or(tid, |m| m.min(tid)));
            }
        }
        if let Some(np) = au.meta.new_params.as_mut()
            && np.parsed.is_none()
        {
            // On error, leave `parsed` empty; `finalize` will try again and
            // report the error.
            np.parsed = self.parse_new_params(np, au.meta.activate).ok().flatten();
        }
        let new_params = au
            .meta
            .new_params
            .as_ref()
            .and_then(|np| np.parsed.as_ref());
        if !is_random_access_point
            && new_params.is_some_and(|p| changes_parameters(self.parameters.as_ref(), p))
        {
            return; // `finalize` reports the loss.
        }
        let mut param_override = None;
        au.started = Some(
            handler.frame_start(&mut VideoFrameStart {
                is_usable: true,
                missing_prefix: au.after_loss && au.meta.first_vcl_starts_picture != Some(true),
                is_rasl,
                breaks_link: au.meta.starts_sequence,
                temporal_id: min_temporal_id_plus1.map_or(0, |t| t.saturating_sub(1)),
                pic_refs: au.meta.pic_refs.as_ref(),
                deps: Default::default(),
                timestamp: au.timestamp,
                ctx: &au.start_ctx,
                extensions: au.extensions,
                is_random_access_point,
                is_disposable: is_disposable(
                    all_vcl_slnr,
                    min_temporal_id_plus1,
                    new_params.or(self.parameters.as_ref()),
                ),
                has_new_parameters: new_params.is_some_and(|p| {
                    self.parameters
                        .as_ref()
                        .is_none_or(|o| o.generic_parameters != p.generic_parameters)
                }),
                parameters: new_params
                    .or(self.parameters.as_ref())
                    .map(|p| &p.generic_parameters),
                param_override: Some(&mut param_override),
            }),
        );
        au.meta.param_override = param_override;
    }
}

/// Returns true if a picture is an IRAP picture with `NoRaslOutputFlag` 1
/// (H.265 section 8.1.3): an IDR or BLA picture, or a CRA picture that's the
/// first picture or the first after an end of sequence NAL unit.
fn starts_sequence(t: nal::UnitType, after_eos: bool) -> bool {
    match t {
        nal::UnitType::IdrWRadl
        | nal::UnitType::IdrNLp
        | nal::UnitType::BlaWLp
        | nal::UnitType::BlaWRadl
        | nal::UnitType::BlaNLp => true,
        nal::UnitType::CraNut => after_eos,
        _ => false,
    }
}

/// Derives a picture's POC (H.265 section 8.3.1) and reference picture set
/// (section 8.3.2) from its slice segment header.
///
/// `starts_sequence` is from the function of that name. Such a picture resets
/// the POC's most significant bits, and empties the reference picture set,
/// whatever its slice segment header says.
///
/// Returns the references, or `None` if they overflow, and the POC if the
/// picture is a `prevTid0Pic` candidate. A POC that doesn't fit in 32 bits,
/// as in a corrupt stream, wraps.
fn pic_refs(
    hdr: nal::Header,
    refs: &nal::SliceRefs,
    sp: &nal::SliceParams,
    prev_tid0_poc: Option<i32>,
    starts_sequence: bool,
) -> (Option<crate::codec::deps::PicRefs>, Option<i32>) {
    use crate::codec::deps::{PicRefs, PocRef};
    let t = hdr.unit_type();
    let max_lsb = sp.max_pic_order_cnt_lsb() as i32;
    let lsb = refs.pic_order_cnt_lsb as i32;
    let msb = match prev_tid0_poc {
        Some(prev) if !starts_sequence => {
            let prev_lsb = prev & (max_lsb - 1);
            let prev_msb = prev - prev_lsb;
            if lsb < prev_lsb && prev_lsb - lsb >= max_lsb / 2 {
                prev_msb.wrapping_add(max_lsb)
            } else if lsb > prev_lsb && lsb - prev_lsb > max_lsb / 2 {
                prev_msb.wrapping_sub(max_lsb)
            } else {
                prev_msb
            }
        }
        _ => 0,
    };
    let poc = msb + lsb;
    let tid0 = hdr.nuh_temporal_id_plus1() == 1
        && !matches!(
            t,
            nal::UnitType::RadlN
                | nal::UnitType::RadlR
                | nal::UnitType::RaslN
                | nal::UnitType::RaslR
        )
        && !t.is_sub_layer_non_reference();
    let mut out = PicRefs {
        poc,
        ..PicRefs::default()
    };
    if starts_sequence {
        return (Some(out), tid0.then_some(poc));
    }
    let mut ok = true;
    for (d, used) in refs.short_term.entries() {
        ok &= out
            .push(PocRef {
                poc: poc.wrapping_add(d),
                lsb_mask: u32::MAX,
                curr: used,
            })
            .is_ok();
    }
    for lt in refs.long_term() {
        let r = match lt.delta_poc_msb_cycle {
            None => PocRef {
                poc: lt.poc_lsb as i32,
                lsb_mask: (max_lsb - 1) as u32,
                curr: lt.used,
            },
            Some(cycle) => PocRef {
                poc: poc
                    .wrapping_sub((cycle as i32).wrapping_mul(max_lsb))
                    .wrapping_sub(lsb - lt.poc_lsb as i32),
                lsb_mask: u32::MAX,
                curr: lt.used,
            },
        };
        ok &= out.push(r).is_ok();
    }
    (ok.then_some(out), tid0.then_some(poc))
}

/// Returned when the first slice segment header is incomplete.
struct NeedMoreData;

/// Logs information about each access unit.
/// Currently, "bad" access units (violating certain specification rules)
/// are logged at debug priority, and others are logged at trace priority.
fn log_access_unit<Ctx>(nals: &[Nal], au: &AuState<Ctx>) {
    let mut errs = String::new();
    if au.same_ts_as_prev {
        errs.push_str("\n* same timestamp as previous access unit");
    }
    validate_order(nals, &mut errs);
    if !errs.is_empty() {
        let mut nals_str = String::new();
        for (i, nal) in nals.iter().enumerate() {
            let _ = write!(&mut nals_str, "\n  {}: {:?}", i, nal.hdr);
        }
        debug!(
            timestamp = %au.timestamp,
            "bad access unit\nerrors are:{errs}\nNALs are:{nals_str}"
        );
    } else if enabled!(tracing::Level::TRACE) {
        let mut nals_str = String::new();
        for (i, nal) in nals.iter().enumerate() {
            let _ = write!(&mut nals_str, "\n  {}: {:?}", i, nal.hdr);
        }
        trace!(timestamp = %au.timestamp, "access unit; NALs are:{nals_str}");
    }
}

/// Checks NAL unit type ordering against (some of the) rules of H.265 section
/// 7.4.2.4.4.
fn validate_order(nals: &[Nal], errs: &mut String) {
    let mut seen_layer0_vcl = false;
    for (i, nal) in nals.iter().enumerate() {
        let l = nal.hdr.nuh_layer_id();
        let u = nal.hdr.unit_type();
        if l == 0 && matches!(u.unit_type_class(), nal::UnitTypeClass::Vcl { .. }) {
            seen_layer0_vcl = true;
        } else if l == 0 && u == nal::UnitType::AudNut {
            if i != 0 {
                let _ = write!(
                    errs,
                    "\n* layer-0 access unit delimiter must be first in AU; was preceded by {:?}",
                    nals[i - 1].hdr
                );
            }
        } else if u == nal::UnitType::EosNut {
            if !seen_layer0_vcl {
                let _ = write!(errs, "\n* end of sequence without layer-0 VCL");
            }
        } else if u == nal::UnitType::EobNut {
            #[allow(clippy::collapsible_if)]
            if i != nals.len() - 1 {
                errs.push_str("\n* end of bitstream NAL isn't last");
            }
        }
    }
    if !seen_layer0_vcl {
        errs.push_str("\n* no layer-0 VCL");
    }
}

/// Returns true iff stored parameter set `nal` is equivalent to `[hdr, ..pieces]`;
/// see [`crate::codec::h26x::set_matches`].
fn nal_matches(
    nal: &[u8],
    kind: SetKind,
    hdr: nal::Header,
    pieces: &[BufRange],
    buf: &MarkBuf,
) -> bool {
    crate::codec::h26x::set_matches(
        nal,
        tolerates_trailing_data(kind),
        std::iter::once(&hdr[..]).chain(pieces.iter().flat_map(|piece| {
            let (s1, s2) = buf.split(piece.pos, crate::to_usize(piece.len)).slices();
            [s1, s2]
        })),
    )
}

/// Saves the given NAL to a contiguous `Bytes`.
fn to_bytes(hdr: nal::Header, len: u32, pieces: &[BufRange], buf: &MarkBuf) -> Bytes {
    let len = crate::to_usize(len);
    let mut out = Vec::with_capacity(len);
    out.extend(&*hdr);
    for piece in pieces {
        let (s1, s2) = buf.split(piece.pos, crate::to_usize(piece.len)).slices();
        out.extend_from_slice(s1);
        out.extend_from_slice(s2);
    }
    debug_assert_eq!(len, out.len());
    out.into()
}

#[cfg(test)]
mod tests {
    use super::Analyzer;

    /// Out-of-range POCs, as in a corrupt stream, don't panic.
    #[test]
    fn pic_refs_out_of_range() {
        use super::nal::{Header, LongTermRef, ShortTermRefPicSet, SliceParams, SliceRefs};
        let sp = SliceParams::for_test(16);
        let hdr = Header::try_from([1 << 1, 1]).unwrap(); // TRAIL_R.
        let st = || ShortTermRefPicSet::from_delta_pocs(&[(-9, true)], &[(9, true)]);
        for cycle in [1 << 15, u32::MAX] {
            let lt = [LongTermRef {
                poc_lsb: 0,
                used: true,
                delta_poc_msb_cycle: Some(cycle),
            }];
            let max_msb = i32::MAX - 0xffff;
            for (lsb, prev) in [
                (0, 0),
                (0xffff, 0),
                (0, i32::MAX),             // msb is above the maximum.
                (0xffff, max_msb),         // msb is `max_msb - 65536`.
                (0xffff, max_msb + 40000), // poc is `i32::MAX`.
                (0xffff, i32::MIN),        // msb is below the minimum.
                (0, i32::MIN),
            ] {
                let refs = SliceRefs::for_test(lsb, st(), &lt);
                let (r, tid0) = super::pic_refs(hdr, &refs, &sp, Some(prev), false);
                let r = r.unwrap();
                assert_eq!(tid0, Some(r.poc));
                assert_eq!(r.poc as u32 & 0xffff, lsb);
            }
        }
    }

    /// POC derivation (H.265 section 8.3.1) and the reference picture set.
    #[test]
    fn pic_refs() {
        use super::nal::{Header, LongTermRef, ShortTermRefPicSet, SliceParams, SliceRefs};
        use crate::codec::deps::PocRef;
        let sp = SliceParams::for_test(4); // MaxPicOrderCntLsb = 16.
        let empty = || ShortTermRefPicSet::from_delta_pocs(&[], &[]);
        let poc_after = |after_eos, unit_type: u8, tid_plus1: u8, lsb, prev| {
            let hdr = Header::try_from([unit_type << 1, tid_plus1]).unwrap();
            let refs = SliceRefs::for_test(lsb, empty(), &[]);
            let starts = super::starts_sequence(hdr.unit_type(), after_eos);
            let (r, tid0) = super::pic_refs(hdr, &refs, &sp, prev, starts);
            let r = r.unwrap();
            assert_eq!(r.len, 0);
            (r.poc, tid0)
        };
        let poc =
            |unit_type, tid_plus1, lsb, prev| poc_after(false, unit_type, tid_plus1, lsb, prev);
        const TRAIL_N: u8 = 0;
        const TRAIL_R: u8 = 1;
        const RADL_R: u8 = 7;
        const RASL_R: u8 = 9;
        const BLA_W_LP: u8 = 16;
        const IDR_W_RADL: u8 = 19;
        const CRA: u8 = 21;
        assert_eq!(poc(TRAIL_R, 1, 5, None), (5, Some(5)));

        // prevTid0Pic's POC 37: lsb 5, msb 32.
        for (lsb, want) in [(3, 35), (5, 37), (13, 45), (14, 30), (15, 31)] {
            assert_eq!(poc(TRAIL_R, 1, lsb, Some(37)).0, want, "{lsb}");
        }

        // prevTid0Pic's POC 44: lsb 12, msb 32.
        for (lsb, want) in [(4, 52), (5, 37), (11, 43), (12, 44), (14, 46)] {
            assert_eq!(poc(TRAIL_R, 1, lsb, Some(44)).0, want, "{lsb}");
        }

        // prevTid0Pic's POC -3: lsb 13, msb -16.
        assert_eq!(poc(TRAIL_R, 1, 2, Some(-3)).0, 2);

        // IDR and BLA pictures restart the POC; CRA pictures don't, except
        // after an end of sequence NAL unit.
        assert_eq!(poc(IDR_W_RADL, 1, 0, Some(37)), (0, Some(0)));
        assert_eq!(poc(BLA_W_LP, 1, 14, Some(37)), (14, Some(14)));
        assert_eq!(poc(CRA, 1, 14, Some(37)), (30, Some(30)));
        assert_eq!(poc_after(true, CRA, 1, 14, Some(37)), (14, Some(14)));

        // Only temporal sub-layer 0 reference pictures other than RADL/RASL
        // are prevTid0Pic candidates.
        assert_eq!(poc(TRAIL_R, 2, 5, Some(37)), (37, None));
        assert_eq!(poc(TRAIL_N, 1, 5, Some(37)), (37, None));
        assert_eq!(poc(RADL_R, 1, 5, Some(37)), (37, None));
        assert_eq!(poc(RASL_R, 1, 5, Some(37)), (37, None));

        // The reference picture set.
        let hdr = Header::try_from([TRAIL_R << 1, 1]).unwrap();
        let st = ShortTermRefPicSet::from_delta_pocs(&[(-1, true), (-4, false)], &[(2, true)]);
        let lt = [
            LongTermRef {
                poc_lsb: 9,
                used: true,
                delta_poc_msb_cycle: None,
            },
            LongTermRef {
                poc_lsb: 3,
                used: false,
                delta_poc_msb_cycle: Some(2),
            },
        ];
        let refs = SliceRefs::for_test(5, st, &lt);
        let (r, _) = super::pic_refs(hdr, &refs, &sp, Some(37), false);
        let r = r.unwrap();
        let full = |poc, curr| PocRef {
            poc,
            lsb_mask: u32::MAX,
            curr,
        };
        assert_eq!(r.poc, 37);
        assert_eq!(
            &r.rps[..usize::from(r.len)],
            &[
                full(36, true),
                full(33, false),
                full(39, true),
                PocRef {
                    poc: 9,
                    lsb_mask: 15,
                    curr: true,
                },
                full(37 - 2 * 16 - (5 - 3), false),
            ]
        );

        // Overflowing the RPS, in short- or long-term pictures.
        let s0: Vec<_> = (1..=16).map(|i| (-i, true)).collect();
        let s0_15: Vec<_> = (1..=15).map(|i| (-i, true)).collect();
        for (st, lt, ok) in [
            (&s0[..], &lt[..0], true),
            (&s0[..], &lt[..1], false),
            (&s0_15[..], &lt[..1], true),
            (&s0_15[..], &lt[..2], false),
        ] {
            let st = ShortTermRefPicSet::from_delta_pocs(st, &[]);
            let refs = SliceRefs::for_test(5, st, lt);
            let (r, _) = super::pic_refs(hdr, &refs, &sp, Some(37), false);
            assert_eq!(
                r.is_some(),
                ok,
                "{} {}",
                refs.short_term.entries().count(),
                lt.len()
            );
        }
    }
    use crate::buf::MarkBuf;
    use crate::codec::h26x::NalAnalyzer as _;
    use crate::codec::{
        Accumulate, FrameFormat, Loss, LossReason, ParameterSetInsertion, VideoFrameEnd,
        VideoFrameStart, VideoHandler, VideoParameters,
    };

    /// An event delivered to [`Events`].
    #[derive(Debug, PartialEq, Eq)]
    enum Event {
        Start,
        Data {
            first: bool,
            last: bool,
            bytes: Vec<u8>,
        },
        End,
        Loss,
    }

    /// Records every event, streaming (with [`Accumulate::No`]).
    #[derive(Default)]
    struct Events(Vec<Event>);

    impl VideoHandler<u32> for Events {
        fn frame_start(&mut self, _: &mut VideoFrameStart<'_, u32>) -> Accumulate {
            self.0.push(Event::Start);
            Accumulate::No
        }

        fn data(&mut self, data: &crate::codec::VideoData<'_>) {
            self.0.push(Event::Data {
                first: data.position.is_first(),
                last: data.position.is_last(),
                bytes: data.data.concat(),
            });
        }

        fn frame_end(&mut self, _: &mut VideoFrameEnd<'_, u32>) {
            self.0.push(Event::End);
        }

        fn loss(&mut self, _: &Loss<'_, u32>) {
            self.0.push(Event::Loss);
        }
    }

    /// Appends `data` to `buf` as a transport would, returning its position.
    fn append_data(buf: &mut MarkBuf, data: &[u8]) -> u64 {
        let pos = buf.end();
        buf.extend(data);
        buf.advance_unparsed(buf.end());
        pos
    }

    fn ts() -> crate::Timestamp {
        crate::Timestamp::new(0, std::num::NonZeroU32::new(90_000).unwrap(), 0).unwrap()
    }

    /// Checks that `events` are a NAL unit's data, split into several
    /// chunks, with only the first marked first and the last marked last.
    fn assert_chunks(events: &[Event], nal: &[u8]) {
        assert!(
            events.len() > 1,
            "expected several chunks; got {}",
            events.len()
        );
        let mut bytes = Vec::new();
        for (i, e) in events.iter().enumerate() {
            let Event::Data {
                first,
                last,
                bytes: b,
            } = e
            else {
                panic!("unexpected event {e:?}");
            };
            assert_eq!(*first, i == 0);
            assert_eq!(*last, i == events.len() - 1);
            bytes.extend_from_slice(b);
        }
        assert!(bytes == nal, "chunks don't reassemble the NAL unit");
    }

    /// Records `(ctx, is_random_access_point, is_rasl_decodable, data)` per
    /// frame, and the number of losses.
    #[derive(Default)]
    struct Recorder {
        frames: Vec<(u32, bool, bool, Vec<u8>)>,
        losses: usize,
    }

    impl VideoHandler<u32> for Recorder {
        fn frame_start(&mut self, _: &mut VideoFrameStart<'_, u32>) -> Accumulate {
            Accumulate::Yes
        }

        fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, u32>) {
            let data = fe
                .complete_frame(FrameFormat {
                    parameter_set_insertion: ParameterSetInsertion::Never,
                    ..crate::codec::FrameFormat::TEST
                })
                .unwrap();
            self.frames.push((
                *fe.start_ctx(),
                fe.is_random_access_point(),
                fe.is_usable(),
                data,
            ));
        }

        fn loss(&mut self, _: &Loss<'_, u32>) {
            self.losses += 1;
        }
    }

    /// Reports tier 1 references from slice headers: a Dahua "Smart Codec"
    /// stream, whose IDR is a long-term reference for its refresh frames, and
    /// each other P frame references the previous frame. The slices are
    /// truncated after their headers.
    #[test]
    fn smart_codec_references() {
        fn hex(s: &str) -> Vec<u8> {
            (0..s.len())
                .step_by(2)
                .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
                .collect()
        }
        let aus: Vec<Vec<Vec<u8>>> = [
            &[
                "40010c01ffff016000000300b00000030000030099bc0c0000030004000003007aa8",
                "420101016000000300b00000030000030099a001502005f1634f92452fcdc14181410000030001000003001ea1",
                "4401c0f2c68d03b240",
                "2601af1378772b3636c4f4f4ffa2a3f49e005f58f8ffd3bc20d364ebb6e90201ee0926783ebb8f8d",
            ][..],
            &["0201d0000b400017085bc0f3eaec000a119f2f9261695f9001a12c0130615002161660e2f808db25"],
            &["0201d000117400007085bcf3eaec000a119f2f9261695f9054024e10c918003c56301daa86774604"],
            &["0201d000197400007085bcf3eaec000a119f2f92616a828f5d90014cf180023c36007c7a17e91325"],
        ]
        .iter()
        .map(|au| au.iter().map(|n| hex(n)).collect())
        .collect();

        #[derive(Default)]
        struct Deps(Vec<crate::codec::deps::FrameDeps>);
        impl VideoHandler<u32> for Deps {
            fn frame_start(&mut self, _: &mut VideoFrameStart<'_, u32>) -> Accumulate {
                Accumulate::No
            }
            fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, u32>) {
                self.0.push(*fe.deps());
            }
        }

        let mut a = Analyzer::new();
        let mut h = Deps::default();
        for (i, au) in aus.iter().enumerate() {
            let mut buf = MarkBuf::new(4096);
            a.start_au(ts(), i as u32);
            for nal in au {
                let pos = append_data(&mut buf, nal);
                a.push_nal(&buf, pos, nal.len()).unwrap();
            }
            a.finish_au(&buf, &(i as u32), &mut h);
        }
        let sorted = |it: &mut dyn Iterator<Item = u64>| {
            let mut v: Vec<u64> = it.collect();
            v.sort_unstable();
            v
        };
        let [idr, refresh, p2, p3] = &h.0[..] else {
            panic!("{:?}", h.0);
        };
        assert_eq!(sorted(&mut idr.refs()), [] as [u64; 0]);
        assert_eq!(sorted(&mut refresh.refs()), [idr.seq()]);
        assert_eq!(sorted(&mut refresh.live()), [idr.seq(), refresh.seq()]);
        assert_eq!(sorted(&mut p2.refs()), [refresh.seq()]);
        assert_eq!(sorted(&mut p2.live()), [idr.seq(), refresh.seq(), p2.seq()]);
        assert_eq!(sorted(&mut p3.refs()), [p2.seq()]);
        assert_eq!(sorted(&mut p3.live()), [idr.seq(), p2.seq(), p3.seq()]);
    }

    /// Checks that tier 1 references are available at `frame_start` while the
    /// slice NAL is still arriving: `frame_start` waits only for the part of
    /// its first slice segment header that's needed, not the whole NAL, and
    /// data is released as it's delivered.
    #[test]
    fn references_at_frame_start_while_streaming() {
        fn hex(s: &str) -> Vec<u8> {
            (0..s.len())
                .step_by(2)
                .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
                .collect()
        }
        let params = [
            "40010c01ffff016000000300b00000030000030099bc0c0000030004000003007aa8",
            "420101016000000300b00000030000030099a001502005f1634f92452fcdc14181410000030001000003001ea1",
            "4401c0f2c68d03b240",
        ];
        let idr =
            "2601af1378772b3636c4f4f4ffa2a3f49e005f58f8ffd3bc20d364ebb6e90201ee0926783ebb8f8d";
        let refresh =
            hex("0201d0000b400017085bc0f3eaec000a119f2f9261695f9001a12c0130615002161660e2f808db25");
        // Altered from temporal id 0 to 1, to check frame_start's temporal
        // id while the slice is still streaming.
        let p2 =
            hex("0202d000117400007085bcf3eaec000a119f2f9261695f9054024e10c918003c56301daa86774604");

        #[derive(Default)]
        struct H {
            starts: Vec<crate::codec::deps::FrameDeps>,
            ends: Vec<crate::codec::deps::FrameDeps>,
            data_before_end: usize,
        }
        impl VideoHandler<u32> for H {
            fn frame_start(&mut self, fs: &mut VideoFrameStart<'_, u32>) -> Accumulate {
                self.starts.push(*fs.deps());
                self.data_before_end = 0;
                Accumulate::No
            }
            fn data(&mut self, _: &crate::codec::VideoData<'_>) {
                self.data_before_end += 1;
            }
            fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, u32>) {
                self.ends.push(*fe.deps());
            }
        }

        let mut a = Analyzer::new();
        let mut h = H::default();
        let mut buf = MarkBuf::new(4096);
        a.start_au(ts(), 0);
        for nal in params.iter().chain([&idr]) {
            let nal = hex(nal);
            let pos = append_data(&mut buf, &nal);
            a.push_nal(&buf, pos, nal.len()).unwrap();
        }
        a.finish_au(&buf, &0, &mut h);
        a.start_au(ts(), 1);
        let pos = append_data(&mut buf, &refresh);
        a.push_nal(&buf, pos, refresh.len()).unwrap();
        a.finish_au(&buf, &1, &mut h);
        let [idr_deps, refresh_deps] = h.ends[..] else {
            panic!("{:?}", h.ends);
        };

        // Stream the next slice a byte at a time.
        a.start_au(ts(), 2);
        let (hdr, body) = p2.split_at(2);
        a.start_nal(hdr, &buf, buf.end(), 0).unwrap();
        let mut started_after = None;
        for (i, b) in body.iter().enumerate() {
            let pos = append_data(&mut buf, std::slice::from_ref(b));
            a.extend_nal(&buf, pos, 1).unwrap();
            a.stream(&buf, &mut h);
            if h.starts.len() == 3 && started_after.is_none() {
                started_after = Some(i + 1);
                assert!(!a.has_mark(), "delivered data is released");
            }
        }
        let started_after = started_after.expect("frame_start before the NAL ends");
        assert!(
            (2..body.len()).contains(&started_after),
            "frame_start waits for the slice header, not the NAL: {started_after} of {}",
            body.len()
        );
        a.finish_nal().unwrap();
        a.finish_au(&buf, &2, &mut h);
        let start = h.starts[2];
        assert_eq!(h.ends[2], start, "frame_start's deps are final");
        assert_eq!(start.temporal_id(), 1);
        let mut live: Vec<u64> = start.live().collect();
        live.sort_unstable();
        assert_eq!(
            live,
            [idr_deps.seq(), refresh_deps.seq(), start.seq()],
            "tier 1: the long-term IDR is still live"
        );
        assert_eq!(start.refs().collect::<Vec<_>>(), [refresh_deps.seq()]);
    }

    /// After an IRAP picture that starts a sequence (a BLA picture, or a CRA
    /// picture after an end of sequence NAL unit), RASL pictures aren't usable
    /// even without loss, as decoders discard them. Their references don't
    /// match pictures from before it, even with the same POC.
    #[test]
    fn rasl_after_sequence_start() {
        use crate::codec::deps::{DecodeTracker, FrameDeps};
        use base64::Engine as _;
        let b64 = |s| base64::engine::general_purpose::STANDARD.decode(s).unwrap();
        let vps = b64("QAEMAf//AWAAAAMAkAAAAwAAAwA/LAwAAgAAAwAoAAIAAgACgA==");
        let sps = b64("QgEBAWAAAAMAkAAAAwAAAwA/oAUCAXFlLkkyS7I=");
        let pps = b64("RAHA8vAzJA==");

        /// Returns a slice segment with the given POC (which must fit in the
        /// SPS's 8 bits of LSBs) and short-term RPS of `(POC, used)`: negative
        /// deltas from closest to furthest, then positive likewise.
        fn slice(unit_type: u8, poc: i32, rps: &[(i32, bool)]) -> Vec<u8> {
            fn ue(bits: &mut String, v: u32) {
                let b = format!("{:b}", v + 1);
                bits.push_str(&"0".repeat(b.len() - 1));
                bits.push_str(&b);
            }
            let mut b = "1".to_owned(); // first_slice_segment_in_pic_flag
            if unit_type >= 16 {
                b.push('0'); // no_output_of_prior_pics_flag
            }
            ue(&mut b, 0); // slice_pic_parameter_set_id
            ue(&mut b, if unit_type >= 16 { 2 } else { 0 }); // slice_type: I or B
            b.push_str(&format!("{poc:08b}")); // slice_pic_order_cnt_lsb
            b.push('0'); // short_term_ref_pic_set_sps_flag
            b.push('0'); // inter_ref_pic_set_prediction_flag
            let (neg, pos): (Vec<_>, Vec<_>) = rps.iter().partition(|(p, _)| *p < poc);
            ue(&mut b, neg.len() as u32);
            ue(&mut b, pos.len() as u32);
            for side in [neg, pos] {
                let mut prev = poc;
                for (p, used) in side {
                    ue(&mut b, p.abs_diff(prev) - 1);
                    b.push(if used { '1' } else { '0' });
                    prev = p;
                }
            }
            b.push('1');
            while b.len() % 8 != 0 {
                b.push('0');
            }
            let mut nal = vec![unit_type << 1, 1];
            nal.extend(
                (0..b.len())
                    .step_by(8)
                    .map(|i| u8::from_str_radix(&b[i..i + 8], 2).unwrap()),
            );
            nal.extend_from_slice(b"slice");
            nal
        }

        /// Records `(is_usable, deps)`, checking that `frame_start`'s match.
        #[derive(Default)]
        struct H(Vec<(bool, FrameDeps)>, Option<(bool, FrameDeps)>);
        impl VideoHandler<u32> for H {
            fn frame_start(&mut self, fs: &mut VideoFrameStart<'_, u32>) -> Accumulate {
                self.1 = Some((fs.is_usable(), *fs.deps()));
                Accumulate::No
            }
            fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, u32>) {
                let end = (fe.is_usable(), *fe.deps());
                assert_eq!(self.1.take(), Some(end));
                self.0.push(end);
            }
            fn loss(&mut self, l: &Loss<'_, u32>) {
                panic!("{:?}", l.reason);
            }
        }

        const TRAIL_R: u8 = 1;
        const RADL_R: u8 = 7;
        const RASL_R: u8 = 9;
        const BLA_W_LP: u8 = 16;
        const CRA: u8 = 21;
        const IDR: &[u8] = b"\x26\x01\xaeidr"; // IDR_W_RADL.
        const EOS: &[u8] = b"\x48\x01";
        const EOB: &[u8] = b"\x4a\x01";
        let trail = slice(TRAIL_R, 5, &[(0, true)]);
        let irap = |t| slice(t, 10, &[(5, false)]);
        let (cra, bla) = (irap(CRA), irap(BLA_W_LP));

        // The access units from the previous GOP's end through the IRAP
        // picture, and whether the IRAP picture starts a sequence.
        type Au<'a> = &'a [&'a [u8]];
        let cases: [(&str, &[Au<'_>], bool); 6] = [
            ("CRA", &[&[&trail], &[&cra]], false),
            ("BLA", &[&[&trail], &[&bla]], true),
            ("EOS ending an AU", &[&[&trail, EOS], &[&cra]], true),
            ("EOS alone", &[&[&trail], &[EOS], &[&cra]], true),
            ("EOS starting an AU", &[&[&trail], &[EOS, &cra]], true),
            ("EOB", &[&[&trail, EOB], &[&cra]], true),
        ];
        // In pieces, frames start with their first slice still in progress.
        let runs = cases.iter().flat_map(|c| [(c, false), (c, true)]);
        for (&(name, aus, starts_sequence), in_pieces) in runs {
            let mut buf = MarkBuf::new(4096);
            let mut a = Analyzer::new();
            let mut h = H::default();
            let mut ctx = 0;
            let mut au = |nals: &[&[u8]]| {
                a.start_au(ts(), ctx);
                for nal in nals {
                    if in_pieces {
                        a.start_nal(&nal[..2], &buf, buf.end(), 0).unwrap();
                        for piece in nal[2..].chunks(1) {
                            let pos = append_data(&mut buf, piece);
                            a.extend_nal(&buf, pos, piece.len()).unwrap();
                            a.stream(&buf, &mut h);
                        }
                        a.finish_nal().unwrap();
                    } else {
                        let pos = append_data(&mut buf, nal);
                        a.push_nal(&buf, pos, nal.len()).unwrap();
                        a.stream(&buf, &mut h);
                    }
                }
                a.finish_au(&buf, &ctx, &mut h);
                ctx += 1;
            };
            au(&[&vps, &sps, &pps, IDR]);
            for nals in aus {
                au(nals);
            }

            // The first RASL picture's POC 5 reference is from before the IRAP
            // picture; the second references only the IRAP picture.
            au(&[&slice(RASL_R, 8, &[(5, true), (10, true)])]);
            au(&[&slice(RASL_R, 7, &[(10, true)])]);
            au(&[&slice(RADL_R, 9, &[(10, true)])]);
            au(&[&slice(TRAIL_R, 12, &[(10, true)])]);

            // The next CRA picture is an ordinary one, and so are its RASL
            // pictures.
            au(&[&slice(CRA, 20, &[(12, false)])]);
            au(&[&slice(RASL_R, 18, &[(12, true), (20, true)])]);

            let usable: Vec<bool> = h.0.iter().map(|(u, _)| *u).collect();
            let r = !starts_sequence;
            assert_eq!(
                usable,
                [true, true, true, r, r, true, true, true, true],
                "{name}"
            );
            let mut tracker = DecodeTracker::default();
            for (i, (usable, deps)) in h.0.iter().enumerate() {
                assert_eq!(tracker.can_use(deps), *usable, "{name} frame {i}: {deps:?}");
                if *usable {
                    tracker.delivered(deps);
                }
            }
            let sorted = |it: &mut dyn Iterator<Item = u64>| {
                let mut v: Vec<u64> = it.collect();
                v.sort_unstable();
                v
            };
            let d = |i: usize| h.0[i].1;
            let (trail, irap) = (d(1).seq(), d(2).seq());
            let irap_live = if r { vec![trail, irap] } else { vec![irap] };
            assert_eq!(sorted(&mut d(2).live()), irap_live, "{name}");
            if r {
                assert_eq!(sorted(&mut d(3).refs()), [trail, irap], "{name}");
            }
            assert_eq!(sorted(&mut d(5).refs()), [irap], "{name}");
            assert_eq!(sorted(&mut d(6).refs()), [irap], "{name}");
        }

        // The first picture starts a sequence.
        let mut buf = MarkBuf::new(4096);
        let mut a = Analyzer::new();
        let mut h = H::default();
        let rasl = slice(RASL_R, 8, &[(10, true)]);
        for (i, nals) in [&[&vps, &sps, &pps, &cra][..], &[&rasl]].iter().enumerate() {
            a.start_au(ts(), i as u32);
            for nal in *nals {
                let pos = append_data(&mut buf, nal);
                a.push_nal(&buf, pos, nal.len()).unwrap();
            }
            a.finish_au(&buf, &(i as u32), &mut h);
        }
        let [(true, cra), (false, rasl)] = h.0[..] else {
            panic!("{:?}", h.0);
        };
        let mut tracker = DecodeTracker::default();
        assert!(tracker.can_use(&cra));
        tracker.delivered(&cra);
        assert!(!tracker.can_use(&rasl));
    }

    #[test]
    #[should_panic(expected = "extend_nal without start_nal")]
    fn extend_nal_without_start_nal() {
        let mut buf = MarkBuf::new(64);
        let mut a = Analyzer::<u32>::new();
        a.start_au(ts(), 0);
        let pos = append_data(&mut buf, b"x");
        let _ = a.extend_nal(&buf, pos, 1);
    }

    /// Exercises the public interface as a non-RTP transport would, including
    /// a CRA picture's leading pictures after a discontinuity.
    #[test]
    fn public_interface() {
        use base64::Engine as _;
        let b64 = |s| base64::engine::general_purpose::STANDARD.decode(s).unwrap();
        let vps = b64("QAEMAf//AWAAAAMAkAAAAwAAAwA/LAwAAgAAAwAoAAIAAgACgA==");
        let sps = b64("QgEBAWAAAAMAkAAAAwAAAwA/oAUCAXFlLkkyS7I=");
        let pps = b64("RAHA8vAzJA==");
        // Slice segment headers valid for this SPS and PPS, through their
        // references; see `crate::codec::h265::nal::SliceParams::parse_refs`.
        const IDR: &[u8] = b"\x26\x01\xaeidr"; // IDR_W_RADL.
        const TRAIL: &[u8] = b"\x02\x01\xd8\x06t"; // TRAIL_R.
        const CRA: &[u8] = b"\x2a\x01\xac\x03cra"; // CRA_NUT.
        const RASL: &[u8] = b"\x10\x01\xd8\x06rasl"; // RASL_R.
        let mut buf = MarkBuf::new(64);
        let mut a = Analyzer::new();
        let mut r = Recorder::default();
        let timestamp =
            |t| crate::Timestamp::new(t, std::num::NonZeroU32::new(90_000).unwrap(), 0).unwrap();
        let au = |a: &mut Analyzer<u32>,
                  buf: &mut MarkBuf,
                  r: &mut Recorder,
                  ctx: u32,
                  nals: &[&[u8]]| {
            a.start_au(timestamp(i64::from(ctx) * 3000), ctx);
            assert!(!a.is_idle());
            for nal in nals {
                let pos = buf.end();
                buf.extend(nal);
                buf.advance_unparsed(buf.end());
                a.push_nal(buf, pos, nal.len()).unwrap();
            }
            a.finish_au(buf, &ctx, r);
            assert!(a.is_idle());
        };
        au(&mut a, &mut buf, &mut r, 0, &[&vps, &sps, &pps, IDR]);
        assert!(a.parameters().unwrap().rfc6381_codec().starts_with("hvc1."));

        // Out-of-band parameters, and frame numbering from a given seq.
        {
            let params = a.parameters().unwrap().clone();
            let mut a = Analyzer::<u32>::with_parameters(&params).unwrap();
            assert_eq!(a.parameters(), Some(&params));
            #[cfg(feature = "unstable-frame-deps")]
            {
                struct Seq(Option<u64>);
                impl VideoHandler<u32> for Seq {
                    fn frame_start(&mut self, _: &mut VideoFrameStart<'_, u32>) -> Accumulate {
                        Accumulate::No
                    }
                    fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, u32>) {
                        self.0 = Some(fe.deps().seq());
                    }
                }
                a = a.with_first_seq(100);
                let mut h = Seq(None);
                a.start_au(timestamp(1_000_000), 400);
                let pos = buf.end();
                buf.extend(IDR);
                buf.advance_unparsed(buf.end());
                a.push_nal(&buf, pos, IDR.len()).unwrap();
                a.finish_au(&buf, &400, &mut h);
                assert_eq!(h.0, Some(101));
            }
            let _ = &mut a;
        }
        au(&mut a, &mut buf, &mut r, 1, &[CRA]);
        au(&mut a, &mut buf, &mut r, 2, &[RASL]);
        a.discontinuity(&3, &mut r);
        au(&mut a, &mut buf, &mut r, 4, &[TRAIL]);
        au(&mut a, &mut buf, &mut r, 5, &[CRA]);
        au(&mut a, &mut buf, &mut r, 6, &[RASL]);
        au(&mut a, &mut buf, &mut r, 7, &[TRAIL]);
        let len = |nal: &[u8]| [&(nal.len() as u32).to_be_bytes()[..], nal].concat();
        assert_eq!(r.losses, 1);
        assert_eq!(
            r.frames,
            [
                (0, true, true, len(IDR)),
                (1, true, true, len(CRA)),
                (2, false, true, len(RASL)), // references intact since the IDR.
                (4, false, false, len(TRAIL)),
                (5, true, true, len(CRA)),
                (6, false, false, len(RASL)), // may reference lost pictures.
                (7, false, true, len(TRAIL)),
            ]
        );

        // Without accumulation, there's no complete frame, even when nothing
        // was streamed before the access unit ended.
        {
            struct H(Option<bool>);
            impl VideoHandler<u32> for H {
                fn frame_start(&mut self, _: &mut VideoFrameStart<'_, u32>) -> Accumulate {
                    Accumulate::No
                }
                fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, u32>) {
                    self.0 = Some(fe.complete_frame(FrameFormat::MP4).is_some());
                }
            }
            let mut h = H(None);
            a.start_au(timestamp(600_000), 200);
            let pos = buf.end();
            buf.extend(IDR);
            buf.advance_unparsed(buf.end());
            a.push_nal(&buf, pos, IDR.len()).unwrap();
            a.finish_au(&buf, &200, &mut h);
            assert_eq!(h.0, Some(false));
        }

        // Extensions supplied through the trait reach the frame.
        #[cfg(feature = "unstable-extensions")]
        {
            use crate::rtp::{AbsCaptureTime, Extensions};
            struct H(Option<AbsCaptureTime>);
            impl VideoHandler<u32> for H {
                fn frame_start(&mut self, fs: &mut VideoFrameStart<'_, u32>) -> Accumulate {
                    self.0 = fs.extensions().get::<AbsCaptureTime>().cloned();
                    Accumulate::No
                }
            }
            let t = AbsCaptureTime {
                capture_time: crate::NtpTimestamp(1 << 32),
                estimated_capture_clock_offset: None,
            };
            let mut h = H(None);
            a.start_au(timestamp(300_000), 100);
            crate::codec::h26x::NalAnalyzer::add_extensions(&mut a, &Extensions::default().with(t));
            let pos = buf.end();
            buf.extend(IDR);
            buf.advance_unparsed(buf.end());
            a.push_nal(&buf, pos, IDR.len()).unwrap();
            a.finish_au(&buf, &100, &mut h);
            assert_eq!(h.0, Some(t));
        }

        // A NAL unit must hold at least its two-byte header.
        let mut a = Analyzer::<u32>::new();
        a.start_au(timestamp(900_000), 300);
        let pos = buf.end();
        buf.extend(b"\x46\x01"); // AUD_NUT.
        buf.advance_unparsed(buf.end());
        assert!(a.push_nal(&buf, pos, 1).is_err());
        a.push_nal(&buf, pos, 2).unwrap();
    }

    /// Reports access units whose first slice segment header shows they're
    /// corrupt as loss, without starting a frame. Their parameter sets still
    /// take effect.
    #[test]
    fn corrupt_slice_segment_headers() {
        use base64::Engine as _;
        let b64 = |s| base64::engine::general_purpose::STANDARD.decode(s).unwrap();
        let vps = b64("QAEMAf//AWAAAAMAkAAAAwAAAwA/LAwAAgAAAwAoAAIAAgACgA==");
        let sps = b64("QgEBAWAAAAMAkAAAAwAAAwA/oAUCAXFlLkkyS7I=");
        let pps = b64("RAHA8vAzJA==");
        const IDR: &[u8] = b"\x26\x01\xaeidr";
        const TRAIL: &[u8] = b"\x02\x01\xd8\x06t";

        // 1, ue(5) = `00110`: PPS 5, which isn't known.
        const UNKNOWN_PPS: &[u8] = b"\x02\x01\x98t";

        // 1, ue(0), ue(2), then the NAL ends within the POC LSBs.
        const TRUNCATED: &[u8] = b"\x02\x01\xd8";

        #[derive(Default)]
        struct Events {
            starts: usize,
            ends: Vec<u32>,
            corrupt: Vec<u32>,
        }
        impl VideoHandler<u32> for Events {
            fn frame_start(&mut self, _: &mut VideoFrameStart<'_, u32>) -> Accumulate {
                self.starts += 1;
                Accumulate::No
            }
            fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, u32>) {
                self.ends.push(*fe.start_ctx());
            }
            fn loss(&mut self, l: &Loss<'_, u32>) {
                assert!(
                    matches!(l.reason(), LossReason::Corrupt(_)),
                    "{:?}",
                    l.reason()
                );
                self.corrupt.push(*l.ctx());
            }
        }
        let mut a = Analyzer::new();
        let mut buf = MarkBuf::new(4096);
        let mut e = Events::default();
        let mut au = |ctx: u32, nals: &[&[u8]], e: &mut Events| {
            a.start_au(ts(), ctx);
            for nal in nals {
                let pos = append_data(&mut buf, nal);
                a.push_nal(&buf, pos, nal.len()).unwrap();
                a.stream(&buf, e);
            }
            a.finish_au(&buf, &ctx, e);
        };
        au(0, &[&vps, &sps, &pps, IDR], &mut e);
        au(1, &[UNKNOWN_PPS], &mut e);
        au(2, &[TRUNCATED], &mut e);
        au(3, &[TRAIL], &mut e);
        assert_eq!(e.ends, [0, 3]);
        assert_eq!(e.corrupt, [1, 2]);
        assert_eq!(e.starts, 2, "corrupt access units don't start frames");

        // A corrupt access unit's parameter sets take effect at the next
        // (random access point's) slice.
        let mut sps_c = sps.clone();
        sps_c[17] = 0x5a; // general_level_idc
        au(4, &[&sps_c, UNKNOWN_PPS], &mut e);
        assert_eq!(e.corrupt, [1, 2, 4]);
        au(5, &[IDR], &mut e);
        assert_eq!(e.ends, [0, 3, 5]);

        // A parameter set whose key can't be parsed corrupts the access unit
        // that consumes it: the same one before its first slice, or else the
        // next.
        const UNKEYED: &[u8] = b"\x44\x01"; // a PPS without even an id.
        au(6, &[UNKEYED, TRAIL], &mut e);
        assert_eq!((&e.ends[3..], &e.corrupt[3..]), (&[][..], &[6][..]));
        au(7, &[TRAIL, UNKEYED], &mut e);
        assert_eq!((&e.ends[3..], &e.corrupt[3..]), (&[7][..], &[6][..]));
        au(8, &[TRAIL], &mut e);
        assert_eq!((&e.ends[3..], &e.corrupt[3..]), (&[7][..], &[6, 8][..]));

        let sps_now = a.parameters().unwrap().parameter_sets().nth(1).unwrap();
        assert_eq!(sps_now, &sps_c[..]);
    }

    /// A slice whose PPS names an SPS that isn't known, before any
    /// parameters are in effect, is corrupt. (This used to panic: the
    /// parameter sets were complete with SPS 0 active, but activating SPS 12
    /// for the slice failed.)
    #[test]
    fn pps_with_unknown_sps() {
        fn hex(s: &str) -> Vec<u8> {
            hex::decode(s).unwrap()
        }
        let vps = hex("40010c01ffff016000000300b0000003000003005aac0c00000302540000030032a8");
        let sps = hex(
            "420101016000000300b0000003000003005aa0058201e1636b92452fcdc14181410000030001000003000ca1",
        );
        let pps0 = hex("44018dc000030032a8"); // PPS 0, naming SPS 12.
        let pps6 = hex("44013f0d3e8d03b310"); // PPS 6, naming SPS 0.
        const IDR: &[u8] = b"\x26\x01\xafidr";

        #[derive(Default)]
        struct Events {
            ends: usize,
            corrupt: usize,
        }
        impl VideoHandler<u32> for Events {
            fn frame_start(&mut self, _: &mut VideoFrameStart<'_, u32>) -> Accumulate {
                Accumulate::No
            }
            fn frame_end(&mut self, _: &mut VideoFrameEnd<'_, u32>) {
                self.ends += 1;
            }
            fn loss(&mut self, l: &Loss<'_, u32>) {
                assert!(
                    matches!(l.reason(), LossReason::Corrupt(_)),
                    "{:?}",
                    l.reason()
                );
                self.corrupt += 1;
            }
        }
        let mut a = Analyzer::new();
        let mut buf = MarkBuf::new(4096);
        let mut e = Events::default();
        for set in [&vps, &sps, &pps0, &pps6] {
            a.push_parameter_set(set).unwrap();
        }
        a.start_au(ts(), 0);
        let pos = append_data(&mut buf, IDR);
        a.push_nal(&buf, pos, IDR.len()).unwrap();
        a.finish_au(&buf, &0, &mut e);
        assert_eq!((e.ends, e.corrupt), (0, 1));
        assert!(a.parameters().is_none());
    }

    /// Parameters change only at random access points: frames from a mid-GOP
    /// change to the next random access point are lost, and that random
    /// access point presents the change. Repeats aren't changes.
    #[test]
    fn mid_gop_change_is_loss() {
        use base64::Engine as _;
        let b64 = |s| base64::engine::general_purpose::STANDARD.decode(s).unwrap();
        let vps = b64("QAEMAf//AWAAAAMAkAAAAwAAAwA/LAwAAgAAAwAoAAIAAgACgA==");
        let sps = b64("QgEBAWAAAAMAkAAAAwAAAwA/oAUCAXFlLkkyS7I=");
        let pps = b64("RAHA8vAzJA==");
        let mut sps_c = sps.clone();
        sps_c[17] = 0x5a; // general_level_idc
        const IDR: &[u8] = b"\x26\x01\xaeidr";
        const TRAIL: &[u8] = b"\x02\x01\xd8\x06t";

        #[derive(Default)]
        struct Events {
            starts: Vec<u32>,

            /// `(ctx, has_new_parameters)` of each frame.
            ends: Vec<(u32, bool)>,
            losses: Vec<(u32, LossReason)>,
        }
        impl VideoHandler<u32> for Events {
            fn frame_start(&mut self, fs: &mut VideoFrameStart<'_, u32>) -> Accumulate {
                self.starts.push(*fs.ctx());
                Accumulate::No
            }
            fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, u32>) {
                self.ends.push((*fe.start_ctx(), fe.has_new_parameters()));
            }
            fn loss(&mut self, l: &Loss<'_, u32>) {
                self.losses.push((*l.ctx(), l.reason().clone()));
            }
        }
        let mut a = Analyzer::new();
        let mut buf = MarkBuf::new(4096);
        let mut e = Events::default();
        let mut au = |ctx: u32, nals: &[&[u8]], e: &mut Events| {
            a.start_au(ts(), ctx);
            for nal in nals {
                let pos = append_data(&mut buf, nal);
                a.push_nal(&buf, pos, nal.len()).unwrap();
                a.stream(&buf, e);
            }
            a.finish_au(&buf, &ctx, e);
        };
        au(0, &[&vps, &sps, &pps, IDR], &mut e);
        au(1, &[&vps, &sps, &pps, TRAIL], &mut e); // repeats.
        au(2, &[&sps_c, TRAIL], &mut e);
        au(3, &[TRAIL], &mut e);
        au(4, &[IDR], &mut e);
        assert_eq!(e.starts, [0, 1, 4], "lost frames don't start");
        assert_eq!(e.ends, [(0, true), (1, false), (4, true)]);
        assert_eq!(
            e.losses,
            [
                (2, LossReason::ParametersChangedMidGop),
                (3, LossReason::ParametersChangedMidGop),
            ]
        );
        let sps_now = a.parameters().unwrap().parameter_sets().nth(1).unwrap();
        assert_eq!(sps_now, &sps_c[..]);
    }

    /// Parameters lacking a VPS or PPS are missing, not corrupt.
    #[test]
    fn incomplete_parameters_are_missing() {
        use base64::Engine as _;
        let b64 = |s| base64::engine::general_purpose::STANDARD.decode(s).unwrap();
        let vps = b64("QAEMAf//AWAAAAMAkAAAAwAAAwA/LAwAAgAAAwAoAAIAAgACgA==");
        let sps = b64("QgEBAWAAAAMAkAAAAwAAAwA/oAUCAXFlLkkyS7I=");
        let pps = b64("RAHA8vAzJA==");
        const IDR: &[u8] = b"\x26\x01\xaeidr";
        struct Losses(Vec<LossReason>);
        impl VideoHandler<u32> for Losses {
            fn frame_start(&mut self, _: &mut VideoFrameStart<'_, u32>) -> Accumulate {
                panic!("no frame should start");
            }
            fn loss(&mut self, l: &Loss<'_, u32>) {
                self.0.push(l.reason().clone());
            }
        }
        for nals in [&[&vps[..], &sps, IDR], &[&sps[..], &pps, IDR]] {
            let mut a = Analyzer::new();
            let mut buf = MarkBuf::new(4096);
            let mut l = Losses(Vec::new());
            a.start_au(ts(), 0);
            for nal in nals {
                let pos = append_data(&mut buf, nal);
                a.push_nal(&buf, pos, nal.len()).unwrap();
                a.stream(&buf, &mut l);
            }
            a.finish_au(&buf, &0, &mut l);
            assert_eq!(l.0, [LossReason::MissingParameters]);
        }
    }

    /// A parameter set takes effect at the first slice that follows it,
    /// whether out-of-band, after an earlier access unit's first slice, or in
    /// an access unit without slices.
    #[test]
    fn parameter_sets_take_effect_at_next_slice() {
        use base64::Engine as _;
        let b64 = |s| base64::engine::general_purpose::STANDARD.decode(s).unwrap();
        let vps = b64("QAEMAf//AWAAAAMAkAAAAwAAAwA/LAwAAgAAAwAoAAIAAgACgA==");
        let sps_a = b64("QgEBAWAAAAMAkAAAAwAAAwA/oAUCAXFlLkkyS7I=");
        let pps = b64("RAHA8vAzJA==");
        let mut sps_c = sps_a.clone();
        assert_eq!(sps_c[17], 0x3f); // general_level_idc
        sps_c[17] = 0x5a;
        // Slice segment headers valid for this SPS and PPS, through their
        // references; see `crate::codec::h265::nal::SliceParams::parse_refs`.
        const IDR: &[u8] = b"\x26\x01\xaeidr"; // IDR_W_RADL.
        const TRAIL: &[u8] = b"\x02\x01\xd8\x06t"; // TRAIL_R.

        /// Records `(has_new_parameters, SPS)` at the start and end of each
        /// frame, streaming.
        #[derive(Default)]
        struct ParamRecorder {
            start: Option<(bool, Vec<u8>)>,
            frames: Vec<[(bool, Vec<u8>); 2]>,
        }
        fn sps_of(p: Option<&VideoParameters>) -> Vec<u8> {
            p.expect("parameters")
                .parameter_sets()
                .nth(1)
                .unwrap()
                .to_vec()
        }
        impl VideoHandler<u32> for ParamRecorder {
            fn frame_start(&mut self, fs: &mut VideoFrameStart<'_, u32>) -> Accumulate {
                self.start = Some((fs.has_new_parameters(), sps_of(fs.parameters())));
                Accumulate::No
            }
            fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, u32>) {
                let start = self.start.take().expect("frame started");
                self.frames
                    .push([start, (fe.has_new_parameters(), sps_of(fe.parameters()))]);
            }
            fn loss(&mut self, _: &Loss<'_, u32>) {}
        }

        let mut buf = MarkBuf::new(256);
        let mut a = Analyzer::new();
        let mut r = ParamRecorder::default();
        let au =
            |a: &mut Analyzer<u32>, buf: &mut MarkBuf, r: &mut ParamRecorder, nals: &[&[u8]]| {
                a.start_au(ts(), 0);
                for nal in nals {
                    let pos = append_data(buf, nal);
                    a.push_nal(buf, pos, nal.len()).unwrap();
                    a.stream(buf, r);
                }
                a.finish_au(buf, &0, r);
            };
        let new = |sps: &[u8]| [(true, sps.to_vec()), (true, sps.to_vec())];
        let same = |sps: &[u8]| [(false, sps.to_vec()), (false, sps.to_vec())];

        // Out-of-band parameter sets apply to the next access unit.
        for p in [&vps, &sps_a, &pps] {
            a.push_parameter_set(p).unwrap();
        }
        a.push_parameter_set(b"\x40").unwrap_err();
        a.push_parameter_set(IDR).unwrap_err();
        assert!(a.parameters().is_none());
        au(&mut a, &mut buf, &mut r, &[IDR]);
        assert_eq!(r.frames.pop().unwrap(), new(&sps_a));

        // A change between two slice segments is deferred to the next
        // access unit, surviving a discontinuity.
        au(&mut a, &mut buf, &mut r, &[TRAIL, &sps_c, TRAIL]);
        assert_eq!(r.frames.pop().unwrap(), same(&sps_a));
        a.discontinuity(&0, &mut r);
        au(&mut a, &mut buf, &mut r, &[&sps_c, IDR]);
        assert_eq!(r.frames.pop().unwrap(), new(&sps_c));

        // An access unit without slices produces no events, but its
        // parameter sets apply to the next one.
        au(&mut a, &mut buf, &mut r, &[&vps, &sps_a]);
        assert!(r.frames.is_empty());
        au(&mut a, &mut buf, &mut r, &[IDR]);
        assert_eq!(r.frames.pop().unwrap(), new(&sps_a));
    }

    /// An override survives a new parameter set which isn't active, but not
    /// a change to the active ones.
    #[test]
    fn override_survives_inactive_set() {
        use base64::Engine as _;
        let b64 = |s| base64::engine::general_purpose::STANDARD.decode(s).unwrap();
        let vps = b64("QAEMAf//AWAAAAMAkAAAAwAAAwA/LAwAAgAAAwAoAAIAAgACgA==");
        let sps = b64("QgEBAWAAAAMAkAAAAwAAAwA/oAUCAXFlLkkyS7I=");
        let pps = b64("RAHA8vAzJA==");
        let mut sps_c = sps.clone();
        sps_c[17] = 0x5a; // general_level_idc
        // `pps` as id 1, referring to SPS 1, which doesn't exist.
        const PPS_B: &[u8] = b"\x44\x01\x48\x0f\x2f\x03\x32\x40";
        const IDR: &[u8] = b"\x26\x01\xaeidr";
        let fix = VideoParameters::from_h265_parameter_sets([
            &b64("QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA==")[..],
            &b64("QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE=")[..],
            &b64("RAHA8saNA7NA")[..],
        ])
        .unwrap();

        /// Records each frame's `(has_new_parameters, parameters)`, overriding
        /// the first frame's parameters with `fix`.
        struct Recorder {
            fix: Option<VideoParameters>,
            frames: Vec<(bool, VideoParameters)>,
        }
        impl VideoHandler<u32> for Recorder {
            fn frame_start(&mut self, fs: &mut VideoFrameStart<'_, u32>) -> Accumulate {
                if let Some(fix) = self.fix.take() {
                    fs.set_parameters(&fix).unwrap();
                }
                self.frames
                    .push((fs.has_new_parameters(), fs.parameters().unwrap().clone()));
                Accumulate::No
            }
        }

        let mut buf = MarkBuf::new(256);
        let mut a = Analyzer::new();
        let mut r = Recorder {
            fix: Some(fix.clone()),
            frames: Vec::new(),
        };
        for p in [&vps, &sps, &pps] {
            a.push_parameter_set(p).unwrap();
        }
        for nals in [&[IDR][..], &[PPS_B, IDR], &[&sps_c, IDR]] {
            a.start_au(ts(), 0);
            for nal in nals {
                let pos = append_data(&mut buf, nal);
                a.push_nal(&buf, pos, nal.len()).unwrap();
            }
            a.finish_au(&buf, &0, &mut r);
        }
        let changed = VideoParameters::from_h265_parameter_sets([&vps[..], &sps_c, &pps]).unwrap();
        assert_eq!(
            r.frames,
            [(true, fix.clone()), (false, fix), (true, changed)]
        );
    }

    /// Shows how data is delivered: nothing on `start_nal`/`extend_nal`/
    /// `push_nal` alone; each [`Analyzer::stream`] call delivers what's new,
    /// including part of a NAL unit still in progress.
    #[test]
    fn streams_nal_fragments() {
        let mut buf = MarkBuf::new(64);
        let mut a = Analyzer::new();
        let mut e = Events::default();
        a.start_au(ts(), 0);
        for p in {
            use base64::Engine as _;
            let b64 = |s| base64::engine::general_purpose::STANDARD.decode(s).unwrap();
            [
                b64("QAEMAf//AWAAAAMAkAAAAwAAAwA/LAwAAgAAAwAoAAIAAgACgA=="),
                b64("QgEBAWAAAAMAkAAAAwAAAwA/oAUCAXFlLkkyS7I="),
                b64("RAHA8vAzJA=="),
            ]
        } {
            let pos = append_data(&mut buf, &p);
            a.push_nal(&buf, pos, p.len()).unwrap();
        }
        a.stream(&buf, &mut e);
        assert_eq!(e.0, [], "parameter sets alone don't start a frame");

        // An IDR slice, arriving in three fragments.
        // A slice segment header valid for this SPS and PPS, then data.
        const IDR: &[u8] = b"\x26\x01\xaeidr slice data";
        let (f1, rest) = IDR.split_at(2 + 3);
        let (f2, f3) = rest.split_at(4);
        let (hdr, f1_body) = f1.split_at(2);
        a.start_nal(hdr, &buf, buf.end(), 0).unwrap();
        assert_eq!(e.0, [], "start_nal alone delivers nothing");
        a.stream(&buf, &mut e);
        assert_eq!(
            e.0,
            [],
            "the frame waits for the slice's first byte after its header"
        );
        let pos = append_data(&mut buf, f1_body);
        a.extend_nal(&buf, pos, f1_body.len()).unwrap();
        a.stream(&buf, &mut e);
        let data = |first, last, bytes: &[u8]| Event::Data {
            first,
            last,
            bytes: bytes.to_vec(),
        };
        assert_eq!(e.0, [Event::Start, data(true, false, f1)]);
        assert!(
            !a.has_mark(),
            "delivered data is released under Accumulate::No"
        );
        e.0.clear();

        let pos = append_data(&mut buf, f2);
        a.extend_nal(&buf, pos, f2.len()).unwrap();
        a.stream(&buf, &mut e);
        assert_eq!(e.0, [data(false, false, f2)]);
        e.0.clear();

        let pos = append_data(&mut buf, f3);
        a.extend_nal(&buf, pos, f3.len()).unwrap();
        a.finish_nal().unwrap();
        assert_eq!(e.0, []);
        a.stream(&buf, &mut e);
        assert_eq!(e.0, [data(false, true, f3)]);
        e.0.clear();
        a.finish_au(&buf, &0, &mut e);
        assert_eq!(e.0, [Event::End]);
        e.0.clear();

        // A large slice via `push_nal` is delivered in one chunk.
        let mut big = b"\x02\x01\xd8\x06".to_vec();
        big.extend((0..600_000).map(|i| (i % 251) as u8 | 1));
        a.start_au(ts(), 1);
        let pos = append_data(&mut buf, &big);
        a.push_nal(&buf, pos, big.len()).unwrap();
        assert_eq!(e.0, [], "push_nal alone delivers nothing");
        a.stream(&buf, &mut e);
        assert_eq!(e.0[0], Event::Start);
        assert_eq!(e.0[1..], [data(true, true, &big)]);
        e.0.clear();
        a.finish_au(&buf, &1, &mut e);
        assert_eq!(e.0, [Event::End]);
        e.0.clear();

        // Many fragments delivered by one `stream` call are batched into
        // several chunks.
        a.start_au(ts(), 2);
        let (first, rest) = big.split_at(1000);
        let (hdr, body) = first.split_at(2);
        let pos = append_data(&mut buf, body);
        a.start_nal(hdr, &buf, pos, body.len()).unwrap();
        for frag in rest.chunks(rest.len() / 20 + 1) {
            let pos = append_data(&mut buf, frag);
            a.extend_nal(&buf, pos, frag.len()).unwrap();
        }
        a.finish_nal().unwrap();
        a.stream(&buf, &mut e);
        assert_eq!(e.0[0], Event::Start);
        assert_chunks(&e.0[1..], &big);
        e.0.clear();
        a.finish_au(&buf, &2, &mut e);
        assert_eq!(e.0, [Event::End]);
        e.0.clear();

        // Ending an access unit mid-NAL is an error.
        a.start_au(ts(), 3);
        let pos = append_data(&mut buf, &big[2..10]);
        a.start_nal(&big[..2], &buf, pos, 10 - 2).unwrap();
        a.finish_au(&buf, &3, &mut e);
        assert_eq!(e.0, [Event::Loss]);
        assert!(a.is_idle());
    }
}
