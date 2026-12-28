// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Transport-independent analysis of H.264 access units.

use std::fmt::Write as _;

use crate::codec::h26x::NalHeader as _;
use bytes::Bytes;
use h264_reader::nal::sei::recovery_point::RecoveryPoint;
use h264_reader::nal::{NalHeader, UnitType};
use tracing::{debug, enabled, trace, warn};

use super::{
    AuData, FrameEndBody, InternalParameters, Nal, ParametersOverride, is_non_idr_slice, is_vcl,
};
use crate::buf::{BufRange, Mark, MarkBuf};
use crate::codec::h26x::{Delivery, NalAnalyzer, PiecesReader, SetKey, SetKind, check_range};
use crate::codec::{
    Accumulate, Corruption, DecodabilityState, DecodabilityTracker, Error, FrameBody, Loss,
    LossReason, VideoFrameEnd, VideoFrameStart, VideoHandler, VideoParameters,
};

/// Analyzes H.264 access units (frames), regardless of how they're transported.
///
/// This is the codec layer beneath the H.264 RTP depacketizer. Its interface
/// is [`NalAnalyzer`]; see there for an overview and example.
///
/// Leading pictures of open GOP random access points are detected via
/// picture order count, for `pic_order_cnt_type` 0 only.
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

    /// Picture order count state since the latest recovery point, if any.
    recovery_point_poc: Option<RecoveryPointPoc>,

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
    hdr: NalHeader,

    /// The length so far, including the header byte.
    len: u32,
}

type NewParams = crate::codec::h26x::NewParams<InternalParameters>;

/// Returns the kind of a parameter set Retina tracks, if `hdr` is one.
fn set_kind(hdr: NalHeader) -> Option<SetKind> {
    match hdr.nal_unit_type() {
        UnitType::SeqParameterSet => Some(SetKind::Sps),
        UnitType::PicParameterSet => Some(SetKind::Pps),
        _ => None,
    }
}

/// Returns true if sets of this kind are equivalent despite differing
/// trailing data; see [`crate::codec::h26x::set_matches`].
///
/// Not the PPS: its `more_rbsp_data()` makes trailing data significant.
fn tolerates_trailing_data(kind: SetKind) -> bool {
    kind == SetKind::Sps
}

/// Returns a parameter set's key from its body pieces.
fn piece_set_key(
    kind: SetKind,
    pieces: &[BufRange],
    buf: &MarkBuf,
) -> Result<(SetKey, u32), String> {
    super::set_key(
        kind,
        h264_reader::rbsp::BitReader::new(h264_reader::rbsp::ByteReader::without_skip(
            PiecesReader::new(buf, pieces, true),
        )),
    )
}

/// Metadata about an access unit, gathered as its NALs are scanned.
#[derive(Debug)]
struct FrameMeta {
    /// True if a non-IDR slice has been seen.
    has_non_idr_slice: bool,

    /// True if a recovery point SEI message with `recovery_frame_cnt == 0`
    /// has been seen; see `recovery_point_sei`.
    has_recovery_point: bool,

    /// That message's `broken_link_flag`; see [`VideoFrameStart::breaks_link`].
    broken_link: bool,

    /// True unless a VCL NAL with `nal_ref_idc != 0` has been seen.
    ///
    /// Parameter sets and SEI typically have a non-zero `nal_ref_idc` but
    /// don't say whether the picture is a reference picture.
    is_disposable: bool,

    /// True if a VCL (slice) NAL has been seen.
    seen_vcl: bool,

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
    last_nal_hdr: Option<NalHeader>,

    /// Parameters set via [`VideoFrameStart::set_parameters`], to be
    /// committed (after any in-band `new_params`) when the frame ends.
    param_override: Option<ParametersOverride>,

    /// Set when the frame starts.
    leading: Option<Leading>,

    /// True once `AuView::activate` has checked which SPS the picture's PPS
    /// refers to (or found it needn't).
    activation_checked: bool,

    /// The SPS the picture's PPS refers to, if it's not the one active
    /// before this access unit.
    activate: Option<u32>,
}

impl Default for FrameMeta {
    fn default() -> Self {
        FrameMeta {
            has_non_idr_slice: false,
            has_recovery_point: false,
            broken_link: false,
            is_disposable: true,
            seen_vcl: false,
            new_params: None,
            deferred: None,
            first_vcl_starts_picture: None,
            last_nal_hdr: None,
            param_override: None,
            leading: None,
            activation_checked: false,
            activate: None,
        }
    }
}

impl FrameMeta {
    /// Returns true if this is an IDR picture or an open GOP's I picture (see
    /// `recovery_point_sei`).
    fn is_random_access_point(&self) -> bool {
        !self.has_non_idr_slice || self.has_recovery_point
    }
}

/// What's needed from a picture's first slice header to detect leading
/// pictures. H.264 section 7.4.3 requires that all of a picture's slice
/// headers agree on these.
#[derive(Debug)]
struct SliceInfo {
    /// `pic_order_cnt_lsb`, if `pic_order_cnt_type` is 0.
    pic_order_cnt_lsb: Option<u32>,

    /// `MaxPicOrderCntLsb`, if `pic_order_cnt_type` is 0.
    max_pic_order_cnt_lsb: u32,

    /// True if `dec_ref_pic_marking` includes `memory_management_control_operation` 5.
    has_mmco5: bool,

    /// True if `nal_ref_idc != 0`.
    is_reference: bool,
}

/// Picture order count state since the latest recovery point, for detecting
/// its leading pictures; see [`VideoFrameStart::is_rasl`].
///
/// This follows H.264 section 8.2.1.1, which applies to `pic_order_cnt_type`
/// 0, taking the recovery point's `PicOrderCntMsb` as 0. Leading pictures are
/// those which follow the recovery point in decoding order and have a lower
/// picture order count. Type 2 has no leading pictures; type 1 isn't
/// supported, so its leading pictures go undetected.
#[derive(Clone, Debug)]
struct RecoveryPointPoc {
    /// The recovery point's picture order count.
    poc: i64,

    max_pic_order_cnt_lsb: u32,

    /// `prevPicOrderCntMsb`, from the previous reference picture.
    prev_ref_msb: i64,

    /// `prevPicOrderCntLsb`, from the previous reference picture.
    prev_ref_lsb: u32,
}

impl RecoveryPointPoc {
    /// Returns `PicOrderCntMsb` for a picture, as in H.264 equation 8-3.
    fn msb(&self, lsb: u32) -> i64 {
        let (lsb, prev_lsb) = (i64::from(lsb), i64::from(self.prev_ref_lsb));
        let max = i64::from(self.max_pic_order_cnt_lsb);
        if lsb < prev_lsb && prev_lsb - lsb >= max / 2 {
            self.prev_ref_msb + max
        } else if lsb > prev_lsb && lsb - prev_lsb > max / 2 {
            self.prev_ref_msb - max
        } else {
            self.prev_ref_msb
        }
    }
}

/// An access unit's leading picture status, determined when it starts.
#[derive(Debug)]
struct Leading {
    /// See [`VideoFrameStart::is_rasl`].
    is_rasl: bool,

    /// The value for `Analyzer::recovery_point_poc` after this access unit.
    next: Option<RecoveryPointPoc>,
}

/// Returned when a slice header is incomplete.
struct NeedMoreData;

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
    /// aren't for H.264.
    pub fn with_parameters(parameters: &VideoParameters) -> Result<Self, Error> {
        if !parameters.is_for(super::super::VideoCodec::H264) {
            return Err(Error::invalid("parameters aren't for an H.264 stream"));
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
        let &hdr = nal
            .first()
            .ok_or_else(|| Error::invalid("empty NAL unit"))?;
        let hdr =
            NalHeader::new(hdr).map_err(|_| Error::invalid(format!("bad NAL header {hdr:02x}")))?;
        let Some(kind) = set_kind(hdr) else {
            return Err(Error::invalid(format!(
                "{:?} NAL unit isn't a parameter set",
                hdr.nal_unit_type()
            )));
        };
        let r = h264_reader::rbsp::BitReader::new(h264_reader::rbsp::ByteReader::without_skip(
            &nal[1..],
        ));
        match super::set_key(kind, r) {
            Ok((key, refers_to)) => NewParams::note(
                &mut self.pending,
                key,
                refers_to,
                self.parameters.as_ref().and_then(|p| p.in_band_set(key)),
                |b| crate::codec::h26x::set_matches(b, tolerates_trailing_data(kind), [nal]),
                || Bytes::copy_from_slice(nal),
            ),
            Err(e) => NewParams::note_invalid(&mut self.pending, e),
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
        if len == 0 {
            return Err(Error::invalid("empty NAL unit"));
        }
        let hdr = [buf.split(pos, 1).slices().0[0]];
        self.start_nal(&hdr, buf, pos + 1, len - 1)?;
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
        let &[hdr] = header else {
            return Err(Error::invalid(format!(
                "expected a 1-byte NAL header; got {} bytes",
                header.len()
            )));
        };
        let hdr =
            NalHeader::new(hdr).map_err(|_| Error::invalid(format!("bad NAL header {hdr:02x}")))?;
        au.in_progress = Some(InProgressNal { hdr, len: 1 });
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
        let Some(au) = self.au.as_mut() else {
            return;
        };
        if self.mark.as_ref().is_some_and(Mark::is_revoked) {
            let ctx = au.start_ctx.clone();
            return self.loss(&ctx, LossReason::Evicted, handler);
        }
        Self::stream_inner(
            &mut self.parameters,
            &self.recovery_point_poc,
            &mut self.mark,
            &mut self.nals,
            &mut self.pieces,
            au,
            buf,
            &mut DecodabilityTracker {
                state: &mut self.decodability,
                inner: handler,
            },
        );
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
            recovery_point_poc: None,
            mark: None,
            pieces: Vec::new(),
            nals: Vec::new(),
            au: None,
            decodability: DecodabilityState::default(),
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

    /// Discards any access unit in progress, noting that the next one may be
    /// missing its beginning.
    fn loss_without_report(&mut self) {
        if let Some(au) = self.au.as_ref() {
            self.prev_timestamp = Some(au.timestamp);
        }
        self.discard_au();
        self.lost = true;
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
    pub(crate) fn last_nal_hdr(&self) -> Option<NalHeader> {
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

    #[allow(clippy::too_many_arguments)]
    fn stream_inner(
        parameters: &mut Option<InternalParameters>,
        recovery_point_poc: &Option<RecoveryPointPoc>,
        mark: &mut Option<Mark>,
        nals: &mut Vec<Nal>,
        pieces: &mut Vec<BufRange>,
        au: &mut AuState<Ctx>,
        buf: &MarkBuf,
        handler: &mut impl VideoHandler<Ctx>,
    ) {
        let state = AuView {
            parameters,
            recovery_point_poc,
            nals,
            pieces,
        };
        state.scan_meta(au, buf);
        let in_progress = au.in_progress.as_ref().map(|ip| ip.hdr);
        if au.started.is_none() && (au.meta.seen_vcl || in_progress.is_some_and(is_vcl)) {
            state.start_frame(au, buf, handler);
        }
        let Some(accumulate) = au.started else {
            return;
        };
        au.delivery.deliver(nals, pieces, in_progress, buf, handler);
        if accumulate == Accumulate::No
            && au.delivery.caught_up(pieces.len())
            && !in_progress.is_some_and(|hdr| needs_scan(hdr, &au.meta))
        {
            // Everything has been delivered, and complete NALs have been
            // scanned into `au.meta`. Release the buffer space.
            nals.clear();
            pieces.clear();
            au.scanned_nals = 0;
            au.delivery.cleared();
            au.trimmed = true;
            *mark = None;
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
        let view = AuView {
            parameters: &mut self.parameters,
            recovery_point_poc: &self.recovery_point_poc,
            nals: &mut self.nals,
            pieces: &mut self.pieces,
        };
        if !au.trimmed && enabled!(tracing::Level::DEBUG) {
            log_access_unit(view.nals, au);
        }
        view.scan_meta(au, buf);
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
        // params reflect the latest SPS/PPS.
        // The access unit is complete, so `NeedMoreData` is impossible.
        let _ = view.activate(au, buf);
        let is_random_access_point = au.meta.is_random_access_point();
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
                            "H.264 parameters changed mid-GOP; frames are lost until the next \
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
            has_new_parameters = view
                .parameters
                .as_ref()
                .is_none_or(|o| o.generic_parameters != p.generic_parameters);
            *view.parameters = Some(p);
        }
        if view.parameters.is_none() {
            return Err(LossReason::MissingParameters);
        }
        if is_random_access_point {
            self.logged_mid_gop_change = false;
        }

        if au.meta.leading.is_none() {
            // The access unit is complete, so `NeedMoreData` is impossible.
            au.meta.leading = view
                .leading(
                    au,
                    buf,
                    au.meta.is_random_access_point(),
                    view.parameters.as_ref(),
                )
                .ok();
        }
        let is_rasl = au.meta.leading.as_ref().is_some_and(|l| l.is_rasl);
        let missing_prefix = au.after_loss && au.meta.first_vcl_starts_picture != Some(true);
        let accumulate = match au.started {
            Some(a) => a,
            None => handler.frame_start(&mut VideoFrameStart {
                is_usable: true,
                missing_prefix,
                is_rasl,
                breaks_link: au.meta.broken_link,
                temporal_id: 0,
                pic_refs: None,
                deps: Default::default(),
                timestamp: au.timestamp,
                ctx: &au.start_ctx,
                extensions: au.extensions,
                is_random_access_point: au.meta.is_random_access_point(),
                is_disposable: au.meta.is_disposable,
                has_new_parameters,
                parameters: view.parameters.as_ref().map(|p| &p.generic_parameters),
                param_override: Some(&mut au.meta.param_override),
            }),
        };
        if let Some(o) = au.meta.param_override.take() {
            *view.parameters = Some(o.commit(view.parameters.as_ref()));
            has_new_parameters = true;
        }
        au.delivery
            .deliver(view.nals, view.pieces, None, buf, handler);

        handler.frame_end(&mut VideoFrameEnd {
            is_usable: true,
            missing_prefix,
            is_rasl,
            breaks_link: au.meta.broken_link,
            temporal_id: 0,
            pic_refs: None,
            deps: Default::default(),
            timestamp: au.timestamp,
            start_ctx: &au.start_ctx,
            extensions: au.extensions,
            end_ctx,
            is_random_access_point: au.meta.is_random_access_point(),
            is_disposable: au.meta.is_disposable,
            has_new_parameters,
            body: FrameBody::H264(FrameEndBody {
                au: (accumulate == Accumulate::Yes && !au.trimmed).then_some(AuData {
                    nals: &view.nals[..],
                    pieces: &view.pieces[..],
                    buf,
                }),
                parameters: &*view.parameters,
                is_random_access_point: au.meta.is_random_access_point(),
                has_new_parameters,
            }),
        });
        self.recovery_point_poc = au.meta.leading.take().and_then(|l| l.next);
        Ok(())
    }
}

/// The analyzer's state other than the current access unit, borrowed
/// separately from it.
struct AuView<'a> {
    parameters: &'a mut Option<InternalParameters>,
    recovery_point_poc: &'a Option<RecoveryPointPoc>,
    nals: &'a mut Vec<Nal>,
    pieces: &'a mut Vec<BufRange>,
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
                match piece_set_key(kind, nal_pieces, buf) {
                    Ok((key, refers_to)) => {
                        let in_band = self.parameters.as_ref().and_then(|p| p.in_band_set(key));
                        let matches = |b: &[u8]| nal_matches(b, kind, nal.hdr, nal_pieces, buf);
                        let copy = || to_bytes(nal.hdr, nal.len, nal_pieces, buf);
                        if meta.seen_vcl {
                            // A parameter set after the first slice is for a
                            // later picture. Either it's a repeat, or it has a
                            // different id than the active set and will be
                            // referred to later (H.264 sections cited):
                            // * a picture's slices all refer to the same PPS
                            //   id (section 7.4.3).
                            // * the active PPS's content can change only
                            //   between pictures, and the active SPS's only
                            //   between coded video sequences (section
                            //   7.4.1.2.1).
                            // * parameter sets may be referred to by
                            //   subsequent access units (section 7.4.1.2.3
                            //   NOTE 3).
                            // One exception: an H.264 redundant coded picture
                            // may refer to a different PPS than its primary
                            // coded picture (section 7.4.3), which may be sent
                            // between the primary picture's slices. Deferring
                            // is harmless then: redundant coded pictures have
                            // no normative effect on decoding (section 3.121),
                            // and only the Baseline and Extended profiles
                            // allow them (section A.2).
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
                    Err(e) if meta.seen_vcl => NewParams::note_invalid(&mut meta.deferred, e),
                    Err(e) => NewParams::note_invalid(&mut meta.new_params, e),
                }
            } else if nal.hdr.nal_unit_type() == UnitType::SEI
                && !meta.has_recovery_point
                && let Some(rp) = recovery_point_sei(nal_pieces, buf)
            {
                meta.has_recovery_point = true;
                meta.broken_link = rp.broken_link_flag;
            }
            if is_vcl(nal.hdr) {
                meta.seen_vcl = true;
                meta.first_vcl_starts_picture
                    .get_or_insert_with(|| crate::codec::h26x::starts_picture(nal_pieces, buf));
            }
            if is_non_idr_slice(nal.hdr) {
                meta.has_non_idr_slice = true;
            }
            if is_vcl(nal.hdr) && nal.hdr.nal_ref_idc() != 0 {
                meta.is_disposable = false;
            }
            meta.last_nal_hdr = Some(nal.hdr);
            piece_idx = next_piece_idx;
        }
        au.scanned_nals = u32::try_from(self.nals.len()).expect("NAL count fits in u32");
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
        let has_sps = |id| {
            table
                .get(SetKey {
                    kind: SetKind::Sps,
                    id,
                })
                .is_some()
        };
        let active = activate
            .or(old_ip.map(|p| p.active_sps).filter(|&id| has_sps(id)))
            .or_else(|| table.default_sps());
        if !active.is_some_and(|id| table.ppss_of(id).next().is_some()) {
            return Ok(None);
        }
        let seen_extra_trailing_data = old_ip.map(|o| o.seen_extra_trailing_data).unwrap_or(false);
        // TODO: could map this to a RtpPacketError more accurately.
        let mut p = InternalParameters::from_table(table, active, seen_extra_trailing_data)?;
        p.carry_override(old_ip);
        Ok(Some(p))
    }

    /// If the parameters in effect have several SPSs, activates the one the
    /// first slice's PPS refers to, setting `au.meta.activate` and new
    /// parameters if it's not already active.
    ///
    /// Returns `Err(NeedMoreData)` if the slice is incomplete and ends
    /// before its `pic_parameter_set_id`.
    fn activate<Ctx>(&self, au: &mut AuState<Ctx>, buf: &MarkBuf) -> Result<(), NeedMoreData> {
        if au.meta.activation_checked {
            return Ok(());
        }
        let params = au
            .meta
            .new_params
            .as_ref()
            .and_then(|np| np.parsed.as_ref())
            .or(self.parameters.as_ref());
        let Some(params) = params.filter(|p| p.has_several_spss()) else {
            au.meta.activation_checked = true;
            return Ok(());
        };
        let Some((hdr, pieces, complete)) = self.first_slice_nal(au) else {
            au.meta.activation_checked = true;
            return Ok(());
        };
        if !matches!(
            hdr.nal_unit_type(),
            UnitType::SliceLayerWithoutPartitioningNonIdr
                | UnitType::SliceDataPartitionALayer
                | UnitType::SliceLayerWithoutPartitioningIdr
        ) {
            au.meta.activation_checked = true;
            return Ok(()); // data partitions B and C have no slice header.
        }
        use h264_reader::rbsp::BitRead as _;
        let mut r = h264_reader::rbsp::BitReader::new(h264_reader::rbsp::ByteReader::without_skip(
            PiecesReader::new(buf, pieces, complete),
        ));
        let pps_id = r
            .read_ue("first_mb_in_slice")
            .and_then(|_| r.read_ue("slice_type"))
            .and_then(|_| r.read_ue("pic_parameter_set_id"));
        let pps_id = match pps_id {
            Ok(id) => id,
            Err(h264_reader::rbsp::BitReaderError::ReaderError(_, e))
                if e.kind() == std::io::ErrorKind::WouldBlock =>
            {
                return Err(NeedMoreData);
            }
            Err(e) => {
                debug!(error = ?e, "Can't parse slice header's pic_parameter_set_id");
                au.meta.activation_checked = true;
                return Ok(());
            }
        };
        au.meta.activation_checked = true;
        if let Some(sps) = params.sps_of_pps(pps_id)
            && sps != params.active_sps
        {
            au.meta.activate = Some(sps);
            let np = au.meta.new_params.get_or_insert_default();
            np.parsed = self.parse_new_params(np, Some(sps)).ok().flatten();
        }
        Ok(())
    }

    /// Returns the access unit's first slice NAL's header and body pieces, and
    /// whether it's complete.
    ///
    /// Only valid before the access unit has been trimmed.
    fn first_slice_nal<Ctx>(&self, au: &AuState<Ctx>) -> Option<(NalHeader, &[BufRange], bool)> {
        let mut piece_idx = 0;
        for nal in self.nals.iter() {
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

    /// Parses the access unit's first slice header, without copying it.
    ///
    /// Returns `Ok(None)` if there's no slice header or it can't be parsed, or
    /// `Err(NeedMoreData)` if the slice NAL is incomplete and ends within its
    /// header.
    fn slice_info<Ctx>(
        &self,
        au: &AuState<Ctx>,
        buf: &MarkBuf,
        parameters: Option<&InternalParameters>,
    ) -> Result<Option<SliceInfo>, NeedMoreData> {
        use h264_reader::nal::slice::{
            DecRefPicMarking, MemoryManagementControlOperation, PicOrderCountLsb, SliceHeader,
            SliceHeaderError,
        };
        use h264_reader::nal::sps::PicOrderCntType;
        use h264_reader::rbsp::{BitReader, BitReaderError, ByteReader};
        let Some((hdr, pieces, complete)) = self.first_slice_nal(au) else {
            return Ok(None);
        };
        if !matches!(
            hdr.nal_unit_type(),
            UnitType::SliceLayerWithoutPartitioningNonIdr
                | UnitType::SliceDataPartitionALayer
                | UnitType::SliceLayerWithoutPartitioningIdr
        ) {
            return Ok(None); // data partitions B and C have no slice header.
        }
        let Some(ctx) = parameters.and_then(|p| p.slice_ctx.as_deref()) else {
            return Ok(None);
        };
        let mut r = BitReader::new(ByteReader::without_skip(PiecesReader::new(
            buf, pieces, complete,
        )));
        match SliceHeader::from_bits(ctx, &mut r, hdr, None) {
            Ok((sh, sps, _pps)) => Ok(Some(SliceInfo {
                pic_order_cnt_lsb: match sh.pic_order_cnt_lsb {
                    Some(
                        PicOrderCountLsb::Frame(lsb)
                        | PicOrderCountLsb::FieldsAbsolute {
                            pic_order_cnt_lsb: lsb,
                            ..
                        },
                    ) => Some(lsb),
                    _ => None,
                },
                max_pic_order_cnt_lsb: match sps.pic_order_cnt {
                    PicOrderCntType::TypeZero {
                        log2_max_pic_order_cnt_lsb_minus4,
                    } => 1 << (log2_max_pic_order_cnt_lsb_minus4 + 4),
                    _ => 0,
                },
                has_mmco5: matches!(
                    &sh.dec_ref_pic_marking,
                    Some(DecRefPicMarking::Adaptive(ops))
                        if ops.iter().any(|op| matches!(
                            op,
                            MemoryManagementControlOperation::AllRefPicturesUnused
                        ))
                ),
                is_reference: hdr.nal_ref_idc() != 0,
            })),
            Err(SliceHeaderError::RbspError(BitReaderError::ReaderError(_, e)))
                if e.kind() == std::io::ErrorKind::WouldBlock =>
            {
                Err(NeedMoreData)
            }
            Err(e) => {
                debug!(error = ?e, "Can't parse slice header; won't detect leading pictures");
                Ok(None)
            }
        }
    }

    /// Determines an access unit's leading picture status as it starts.
    ///
    /// Returns `Err(NeedMoreData)` if this requires more of its first slice header.
    fn leading<Ctx>(
        &self,
        au: &AuState<Ctx>,
        buf: &MarkBuf,
        is_random_access_point: bool,
        parameters: Option<&InternalParameters>,
    ) -> Result<Leading, NeedMoreData> {
        let not_rasl = |next| Leading {
            is_rasl: false,
            next,
        };
        let meta = &au.meta;
        if is_random_access_point && !meta.has_recovery_point {
            // IDR: no following picture references any before it.
            return Ok(not_rasl(None));
        }
        if !meta.has_recovery_point && self.recovery_point_poc.is_none() {
            return Ok(not_rasl(None));
        }
        let slice = self.slice_info(au, buf, parameters)?;
        let Some((slice, lsb)) = slice.and_then(|s| s.pic_order_cnt_lsb.map(|lsb| (s, lsb))) else {
            // `pic_order_cnt_type` isn't 0 or the slice header couldn't be
            // parsed; keep any existing state, though it may go stale.
            return Ok(not_rasl(if meta.has_recovery_point {
                None
            } else {
                self.recovery_point_poc.clone()
            }));
        };
        if slice.has_mmco5 {
            // No following picture references any before this one.
            return Ok(not_rasl(None));
        }
        if meta.has_recovery_point {
            return Ok(not_rasl(Some(RecoveryPointPoc {
                poc: i64::from(lsb),
                max_pic_order_cnt_lsb: slice.max_pic_order_cnt_lsb,
                prev_ref_msb: 0,
                prev_ref_lsb: lsb,
            })));
        }
        let rp = self
            .recovery_point_poc
            .as_ref()
            .expect("recovery_point_poc is set");
        let msb = rp.msb(lsb);
        Ok(Leading {
            is_rasl: msb + i64::from(lsb) < rp.poc,
            next: Some(if slice.is_reference {
                RecoveryPointPoc {
                    prev_ref_msb: msb,
                    prev_ref_lsb: lsb,
                    ..rp.clone()
                }
            } else {
                rp.clone()
            }),
        })
    }

    /// Calls `frame_start` for a frame which is still in progress, unless
    /// its first slice header is needed and incomplete.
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
            au.meta.first_vcl_starts_picture = Some(crate::codec::h26x::starts_picture(
                &self.pieces[first_piece..],
                buf,
            ));
        }
        let mut is_random_access_point = au.meta.is_random_access_point();
        let mut is_disposable = au.meta.is_disposable;
        if let Some(ip) = au.in_progress.as_ref() {
            if is_non_idr_slice(ip.hdr) {
                is_random_access_point = au.meta.has_recovery_point;
            }
            if is_vcl(ip.hdr) && ip.hdr.nal_ref_idc() != 0 {
                is_disposable = false;
            }
        }
        if let Some(np) = au.meta.new_params.as_mut()
            && np.parsed.is_none()
        {
            // On error, leave `parsed` empty; `finalize` will try again and
            // report the error.
            np.parsed = self.parse_new_params(np, au.meta.activate).ok().flatten();
        }
        if self.activate(au, buf).is_err() {
            return; // try again after more data.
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
        let Ok(leading) = self.leading(
            au,
            buf,
            is_random_access_point,
            new_params.or(self.parameters.as_ref()),
        ) else {
            return; // try again after more data.
        };
        let is_rasl = leading.is_rasl;
        au.meta.leading = Some(leading);
        let new_params = au
            .meta
            .new_params
            .as_ref()
            .and_then(|np| np.parsed.as_ref());
        let mut param_override = None;
        au.started = Some(
            handler.frame_start(&mut VideoFrameStart {
                is_usable: true,
                missing_prefix: au.after_loss && au.meta.first_vcl_starts_picture != Some(true),
                is_rasl,
                breaks_link: au.meta.broken_link,
                temporal_id: 0,
                pic_refs: None,
                deps: Default::default(),
                timestamp: au.timestamp,
                ctx: &au.start_ctx,
                extensions: au.extensions,
                is_random_access_point,
                is_disposable,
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

/// Returns true if `new` would change the presented parameters, `old`.
///
/// The first parameters aren't a change: frames before them are lost anyway,
/// as [`LossReason::MissingParameters`].
fn changes_parameters(old: Option<&InternalParameters>, new: &InternalParameters) -> bool {
    old.is_some_and(|o| o.generic_parameters != new.generic_parameters)
}

/// Returns true if `AuView::scan_meta` will read the body of a NAL with the
/// given header once it's complete, so its pieces must be retained even
/// after they've been delivered.
///
/// Parameter sets are also read, but they're never delivered (see
/// `NalHeader::is_stripped`), so `Delivery` doesn't consider them caught up.
fn needs_scan(hdr: NalHeader, meta: &FrameMeta) -> bool {
    hdr.nal_unit_type() == UnitType::SEI && !meta.has_recovery_point
}

/// Returns the first recovery point SEI message in the given SEI NAL unit (as
/// pieces excluding the header), if it has `recovery_frame_cnt == 0`.
///
/// H.264 section D.2.8: this means the picture is a random access point whose
/// output (and that of all following pictures in output order) is correct
/// when decoding starts here. Encoders such as `libx264` with `open-gop=1`
/// use this on the non-IDR I pictures that start each GOP. Leading pictures
/// may still reference pictures before it. Non-zero values indicate gradual
/// decoding refresh, which is not treated as a random access point.
fn recovery_point_sei(pieces: &[BufRange], buf: &MarkBuf) -> Option<RecoveryPoint> {
    use h264_reader::nal::sei::{HeaderType, SeiReader};
    use h264_reader::rbsp::ByteReader;
    let rbsp = ByteReader::without_skip(PiecesReader::new(buf, pieces, true));
    let mut scratch = Vec::new();
    let mut r = SeiReader::from_rbsp_bytes(rbsp, &mut scratch);
    loop {
        match r.next() {
            Ok(Some(msg)) if msg.payload_type == HeaderType::RecoveryPoint => {
                return RecoveryPoint::read(&msg)
                    .ok()
                    .filter(|rp| rp.recovery_frame_cnt == 0);
            }
            Ok(Some(_)) => {}
            Ok(None) | Err(_) => return None,
        }
    }
}

/// Checks NAL unit type ordering against rules of H.264 section 7.4.1.2.3.
///
/// This doesn't precisely check every rule there but enough to diagnose some
/// problems.
fn validate_order(nals: &[Nal], errs: &mut String) {
    let mut seen_vcl = false;
    for (i, nal) in nals.iter().enumerate() {
        match nal.hdr.nal_unit_type() {
            /* 1 */ UnitType::SliceLayerWithoutPartitioningNonIdr |
            /* 2 */ UnitType::SliceDataPartitionALayer |
            /* 3 */ UnitType::SliceDataPartitionBLayer |
            /* 4 */ UnitType::SliceDataPartitionCLayer |
            /* 5 */ UnitType::SliceLayerWithoutPartitioningIdr => {
                seen_vcl = true;
            }
            /* 6 */ UnitType::SEI
                if seen_vcl => {
                    errs.push_str("\n* SEI after VCL");
                }
            /* 9 */ UnitType::AccessUnitDelimiter
                if i != 0 => {
                    let _ = write!(errs, "\n* access unit delimiter must be first in AU; was preceded by {:?}",
                                nals[i-1].hdr);
                }
            /* 10 */ UnitType::EndOfSeq
                if !seen_vcl => {
                    errs.push_str("\n* end of sequence without VCL");
                }
            /* 11 */ UnitType::EndOfStream
                if i != nals.len() - 1 => {
                    errs.push_str("\n* end of stream NAL isn't last");
                }
            _ => {}
        }
    }
    if !seen_vcl {
        errs.push_str("\n* missing VCL");
    }
}

/// Returns true iff stored parameter set `nal` is equivalent to `[hdr, ..pieces]`;
/// see [`crate::codec::h26x::set_matches`].
fn nal_matches(
    nal: &[u8],
    kind: SetKind,
    hdr: NalHeader,
    pieces: &[BufRange],
    buf: &MarkBuf,
) -> bool {
    let hdr = [u8::from(hdr)];
    crate::codec::h26x::set_matches(
        nal,
        tolerates_trailing_data(kind),
        std::iter::once(&hdr[..]).chain(pieces.iter().flat_map(|piece| {
            let (s1, s2) = buf.split(piece.pos, piece.len as usize).slices();
            [s1, s2]
        })),
    )
}

/// Saves the given NAL to a contiguous `Bytes`.
fn to_bytes(hdr: NalHeader, len: u32, pieces: &[BufRange], buf: &MarkBuf) -> Bytes {
    let len = crate::to_usize(len);
    let mut out = Vec::with_capacity(len);
    out.push(hdr.into());
    for piece in pieces {
        let (s1, s2) = buf.split(piece.pos, piece.len as usize).slices();
        out.extend_from_slice(s1);
        out.extend_from_slice(s2);
    }
    debug_assert_eq!(len, out.len());
    out.into()
}

#[cfg(test)]
mod tests {
    use super::{Analyzer, RecoveryPointPoc};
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

    /// Reports frames before any parameters as
    /// [`crate::codec::LossReason::MissingParameters`], without starting them.
    #[test]
    fn missing_parameters() {
        const SPS: &[u8] = b"\x67\x4d\x00\x2a\x95\xa8\x1e\x00\x89\xf9\x61\x00\x00\x03\x00\x01\x00\x00\x03\x00\x32\x84";
        const PPS: &[u8] = b"\x68\xee\x3c\x80";
        #[derive(Default)]
        struct Events {
            starts: usize,
            ends: Vec<u32>,
            missing: Vec<u32>,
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
                assert_eq!(l.reason(), &crate::codec::LossReason::MissingParameters);
                self.missing.push(*l.ctx());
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
        au(0, &[b"\x41p"], &mut e);
        au(1, &[PPS, b"\x65idr"], &mut e); // a PPS alone isn't enough.
        au(2, &[SPS, b"\x65idr"], &mut e); // nor an SPS, but now both are known.
        au(3, &[b"\x41p"], &mut e);
        assert_eq!(e.missing, [0, 1]);
        assert_eq!(e.ends, [2, 3]);
        assert_eq!(e.starts, 2);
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

    const SPS: &[u8] = b"\x67\x64\x00\x1e\xac\x2c\x6a\x82\xc0\xf6\x9b\x82\x80\x82\xa0\x00\x00\x03\x00\x20\x00\x00\x03\x03\xd0\x80";
    const PPS: &[u8] = b"\x68\xee\x31\xb2\x1b";
    const IDR: &[u8] = b"\x65\x88idr";
    const P: &[u8] = b"\x41\x9ap";

    /// Records `(ctx, is_random_access_point, is_usable, has_new_parameters, data)`
    /// per frame, and the number of losses.
    #[derive(Default)]
    struct Recorder {
        frames: Vec<(u32, bool, bool, bool, Vec<u8>)>,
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
                fe.has_new_parameters(),
                data,
            ));
        }

        fn loss(&mut self, _: &Loss<'_, u32>) {
            self.losses += 1;
        }
    }

    /// Appends `nal` to `buf` as a transport would, returning its position.
    fn append(buf: &mut MarkBuf, nal: &[u8]) -> u64 {
        let pos = buf.end();
        buf.extend(nal);
        buf.advance_unparsed(buf.end());
        pos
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

    /// Exercises the public interface as a non-RTP transport (such as FLV)
    /// would: whole access units, out-of-band parameter sets supplied as NAL
    /// units, and a discontinuity.
    #[test]
    fn public_interface() {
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
            for nal in nals {
                let pos = append(buf, nal);
                a.push_nal(buf, pos, nal.len()).unwrap();
                a.stream(buf, r);
            }
            a.finish_au(buf, &ctx, r);
            assert!(a.is_idle());
        };
        au(&mut a, &mut buf, &mut r, 0, &[SPS, PPS, IDR]);
        assert!(
            a.parameters()
                .unwrap()
                .rfc6381_codec()
                .starts_with("avc1.64001E")
        );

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
        au(&mut a, &mut buf, &mut r, 1, &[P]);
        a.discontinuity(&2, &mut r);
        au(&mut a, &mut buf, &mut r, 3, &[P]);
        au(&mut a, &mut buf, &mut r, 4, &[IDR]);
        let avcc = |nal: &[u8]| [&(nal.len() as u32).to_be_bytes()[..], nal].concat();
        assert_eq!(r.losses, 1);
        assert_eq!(
            r.frames,
            [
                (0, true, true, true, avcc(IDR)),
                (1, false, true, false, avcc(P)),
                (3, false, false, false, avcc(P)),
                (4, true, true, false, avcc(IDR)),
            ]
        );

        // An invalid NAL header is rejected without disturbing the access unit.
        a.start_au(timestamp(15_000), 5);
        assert!(!a.is_idle());
        let pos = append(&mut buf, b"\x80bad");
        assert!(a.push_nal(&buf, pos, 4).is_err());
        let pos = append(&mut buf, P);
        a.push_nal(&buf, pos, P.len()).unwrap();
        a.finish_au(&buf, &5, &mut r);
        assert_eq!(r.frames.last().unwrap().4, avcc(P));

        // An access unit without slices produces no events.
        let frames = r.frames.len();
        au(&mut a, &mut buf, &mut r, 6, &[b"\x09\xf0"]);
        assert_eq!((r.frames.len(), r.losses), (frames, 1));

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
    }

    const SPS_A: &[u8] =
        b"\x67\x4d\x00\x2a\x95\xa8\x1e\x00\x89\xf9\x61\x00\x00\x03\x00\x01\x00\x00\x03\x00\x32\x84";
    const PPS_A: &[u8] = b"\x68\xee\x3c\x80";

    /// `SPS_A` with a different `level_idc`.
    const SPS_C: &[u8] =
        b"\x67\x4d\x00\x28\x95\xa8\x1e\x00\x89\xf9\x61\x00\x00\x03\x00\x01\x00\x00\x03\x00\x32\x84";

    /// Records `(has_new_parameters, SPS)` at the start and end of each frame,
    /// streaming. If `fix` is set, overrides the parameters with it whenever a
    /// frame starts with new parameters, as liveview does.
    #[derive(Default)]
    struct ParamRecorder {
        fix: Option<VideoParameters>,
        start: Option<(bool, Vec<u8>)>,
        frames: Vec<[(bool, Vec<u8>); 2]>,
        losses: Vec<crate::codec::LossReason>,
    }

    fn sps_of(p: Option<&VideoParameters>) -> Vec<u8> {
        p.expect("parameters")
            .parameter_sets()
            .next()
            .unwrap()
            .to_vec()
    }

    impl VideoHandler<u32> for ParamRecorder {
        fn frame_start(&mut self, fs: &mut VideoFrameStart<'_, u32>) -> Accumulate {
            if fs.has_new_parameters()
                && let Some(fix) = &self.fix
            {
                fs.set_parameters(fix).unwrap();
            }
            self.start = Some((fs.has_new_parameters(), sps_of(fs.parameters())));
            Accumulate::No
        }

        fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, u32>) {
            let start = self.start.take().expect("frame started");
            self.frames
                .push([start, (fe.has_new_parameters(), sps_of(fe.parameters()))]);
        }

        fn loss(&mut self, l: &Loss<'_, u32>) {
            self.losses.push(l.reason().clone());
        }
    }

    /// Supplies an access unit of `nals`, streaming after each.
    fn param_au(a: &mut Analyzer<u32>, buf: &mut MarkBuf, r: &mut ParamRecorder, nals: &[&[u8]]) {
        a.start_au(ts(), 0);
        for nal in nals {
            let pos = append(buf, nal);
            a.push_nal(buf, pos, nal.len()).unwrap();
            a.stream(buf, r);
        }
        a.finish_au(buf, &0, r);
    }

    /// A parameter set takes effect at the first slice that follows it,
    /// whether out-of-band, after an earlier access unit's first slice, or in
    /// an access unit without slices.
    #[test]
    fn parameter_sets_take_effect_at_next_slice() {
        let mut buf = MarkBuf::new(256);
        let mut a = Analyzer::new();
        let mut r = ParamRecorder::default();
        let new = |sps: &[u8]| [(true, sps.to_vec()), (true, sps.to_vec())];
        let same = |sps: &[u8]| [(false, sps.to_vec()), (false, sps.to_vec())];

        // Out-of-band parameter sets apply to the next access unit.
        a.push_parameter_set(SPS_A).unwrap();
        a.push_parameter_set(PPS_A).unwrap();
        a.push_parameter_set(b"").unwrap_err();
        a.push_parameter_set(IDR).unwrap_err();
        assert!(a.parameters().is_none());
        param_au(&mut a, &mut buf, &mut r, &[IDR]);
        assert_eq!(r.frames.pop().unwrap(), new(SPS_A));

        // A change between two slices is deferred to the next access unit.
        // A repeat of it there isn't another change.
        param_au(&mut a, &mut buf, &mut r, &[P, SPS_C, P]);
        assert_eq!(r.frames.pop().unwrap(), same(SPS_A));
        assert_eq!(sps_of(a.parameters()), SPS_A);
        param_au(&mut a, &mut buf, &mut r, &[SPS_C, IDR]);
        assert_eq!(r.frames.pop().unwrap(), new(SPS_C));

        // Deferred parameter sets survive a discontinuity.
        param_au(&mut a, &mut buf, &mut r, &[P, SPS_A]);
        assert_eq!(r.frames.pop().unwrap(), same(SPS_C));
        a.discontinuity(&0, &mut r);
        param_au(&mut a, &mut buf, &mut r, &[IDR]);
        assert_eq!(r.frames.pop().unwrap(), new(SPS_A));

        // A repeat of the current set undoes a pending change.
        a.push_parameter_set(SPS_C).unwrap();
        param_au(&mut a, &mut buf, &mut r, &[SPS_A, IDR]);
        assert_eq!(r.frames.pop().unwrap(), same(SPS_A));

        // An access unit without slices produces no events, but its
        // parameter sets apply to the next one.
        param_au(&mut a, &mut buf, &mut r, &[SPS_C, PPS_A]);
        assert!(r.frames.is_empty());
        param_au(&mut a, &mut buf, &mut r, &[IDR]);
        assert_eq!(r.frames.pop().unwrap(), new(SPS_C));
        assert!(r.losses.iter().all(|l| *l == LossReason::Discontinuity));
    }

    /// Parameters change only at random access points. Frames from a mid-GOP
    /// change to the next random access point are lost; sets that arrive
    /// early, or repeat those in effect, cost nothing.
    #[test]
    fn mid_gop_change_is_loss() {
        let mut buf = MarkBuf::new(256);
        let mut a = Analyzer::new();
        let mut r = ParamRecorder::default();
        let new = |sps: &[u8]| [(true, sps.to_vec()), (true, sps.to_vec())];
        let same = |sps: &[u8]| [(false, sps.to_vec()), (false, sps.to_vec())];
        a.push_parameter_set(SPS_A).unwrap();
        a.push_parameter_set(PPS_A).unwrap();
        param_au(&mut a, &mut buf, &mut r, &[IDR]);
        assert_eq!(r.frames.pop().unwrap(), new(SPS_A));

        // Repeats aren't changes.
        param_au(&mut a, &mut buf, &mut r, &[SPS_A, PPS_A, P]);
        assert_eq!(r.frames.pop().unwrap(), same(SPS_A));

        // A change before a non-RAP's first slice: lost until the next RAP,
        // which presents it. The lost frames don't start.
        param_au(&mut a, &mut buf, &mut r, &[SPS_C, P]);
        assert_eq!(r.start, None);
        param_au(&mut a, &mut buf, &mut r, &[P]);
        assert!(r.frames.is_empty());
        assert_eq!(
            r.losses,
            [
                LossReason::ParametersChangedMidGop,
                LossReason::ParametersChangedMidGop
            ]
        );
        assert_eq!(sps_of(a.parameters()), SPS_A);
        param_au(&mut a, &mut buf, &mut r, &[IDR]);
        assert_eq!(r.frames.pop().unwrap(), new(SPS_C));

        // Sets after the last frame's first slice, or in their own access
        // unit, apply at the RAP that follows without loss.
        r.losses.clear();
        param_au(&mut a, &mut buf, &mut r, &[P, SPS_A]);
        assert_eq!(r.frames.pop().unwrap(), same(SPS_C));
        param_au(&mut a, &mut buf, &mut r, &[IDR]);
        assert_eq!(r.frames.pop().unwrap(), new(SPS_A));
        param_au(&mut a, &mut buf, &mut r, &[SPS_C, PPS_A]);
        param_au(&mut a, &mut buf, &mut r, &[IDR]);
        assert_eq!(r.frames.pop().unwrap(), new(SPS_C));
        assert!(r.losses.is_empty());

        // A change undone before the next frame never takes effect.
        param_au(&mut a, &mut buf, &mut r, &[P, SPS_A]);
        param_au(&mut a, &mut buf, &mut r, &[SPS_C, P]);
        assert_eq!(r.frames, [same(SPS_C), same(SPS_C)]);
        assert!(r.losses.is_empty());

        // A mid-GOP change undone after the first slice loses only that
        // frame.
        r.frames.clear();
        param_au(&mut a, &mut buf, &mut r, &[SPS_A, P, SPS_C]);
        param_au(&mut a, &mut buf, &mut r, &[P]);
        assert_eq!(r.losses, [LossReason::ParametersChangedMidGop]);
        assert_eq!(r.frames, [same(SPS_C)]);

        // Partly undone: the PPS change remains.
        r.frames.clear();
        r.losses.clear();
        param_au(&mut a, &mut buf, &mut r, &[SPS_A, PPS, P, SPS_C]);
        param_au(&mut a, &mut buf, &mut r, &[P]);
        assert_eq!(
            r.losses,
            [
                LossReason::ParametersChangedMidGop,
                LossReason::ParametersChangedMidGop
            ]
        );
        assert!(r.frames.is_empty());
    }

    /// Within an access unit, the last of several sets with a key wins; one
    /// repeating the set in effect undoes only that key's change.
    #[test]
    fn repeated_keys_in_access_unit() {
        /// `SPS_A` with yet another `level_idc`.
        const SPS_D: &[u8] = b"\x67\x4d\x00\x29\x95\xa8\x1e\x00\x89\xf9\x61\x00\x00\x03\x00\x01\x00\x00\x03\x00\x32\x84";
        let mut buf = MarkBuf::new(256);
        let mut a = Analyzer::new();
        let mut r = ParamRecorder::default();
        let new = |sps: &[u8]| [(true, sps.to_vec()), (true, sps.to_vec())];
        a.push_parameter_set(SPS_A).unwrap();
        a.push_parameter_set(PPS_A).unwrap();
        param_au(&mut a, &mut buf, &mut r, &[IDR]);
        assert_eq!(r.frames.pop().unwrap(), new(SPS_A));
        param_au(&mut a, &mut buf, &mut r, &[SPS_C, SPS_D, IDR]);
        assert_eq!(r.frames.pop().unwrap(), new(SPS_D));
        param_au(&mut a, &mut buf, &mut r, &[SPS_C, PPS, SPS_D, IDR]);
        assert_eq!(r.frames.pop().unwrap(), new(SPS_D)); // new PPS.
        assert_eq!(a.parameters().unwrap().parameter_sets().nth(1), Some(PPS));
    }

    /// Data after an SPS's stop bit doesn't make it a change; after a PPS's,
    /// it does, as `more_rbsp_data()` sees it.
    #[test]
    fn trailing_data() {
        /// `SPS_A` with garbage after its stop bit.
        const SPS_A_TRAILING: &[u8] = b"\x67\x4d\x00\x2a\x95\xa8\x1e\x00\x89\xf9\x61\x00\x00\x03\x00\x01\x00\x00\x03\x00\x32\x87\x55";
        /// `PPS_A` with data after its stop bit.
        const PPS_A_TRAILING: &[u8] = b"\x68\xee\x3c\x81\x55";
        let mut buf = MarkBuf::new(256);
        let mut a = Analyzer::new();
        let mut r = ParamRecorder::default();
        let same = |sps: &[u8]| [(false, sps.to_vec()), (false, sps.to_vec())];
        a.push_parameter_set(SPS_A).unwrap();
        a.push_parameter_set(PPS_A).unwrap();
        param_au(&mut a, &mut buf, &mut r, &[IDR]);
        r.frames.clear();
        param_au(&mut a, &mut buf, &mut r, &[SPS_A_TRAILING, P]);
        assert_eq!(r.frames, [same(SPS_A)]);
        assert!(r.losses.is_empty());
        param_au(&mut a, &mut buf, &mut r, &[PPS_A_TRAILING, P]);
        assert_eq!(r.frames, [same(SPS_A)]);
        assert_eq!(r.losses.len(), 1);
    }

    /// A parameter set whose key can't be parsed corrupts the frame that
    /// consumes it: the same one before its first slice, or else the next.
    #[test]
    fn unkeyed_parameter_set_is_corrupt() {
        let mut buf = MarkBuf::new(256);
        let mut a = Analyzer::new();
        let mut r = ParamRecorder::default();
        a.push_parameter_set(SPS_A).unwrap();
        a.push_parameter_set(PPS_A).unwrap();
        param_au(&mut a, &mut buf, &mut r, &[IDR]);
        r.frames.clear();
        param_au(&mut a, &mut buf, &mut r, &[b"\x67", P]);
        assert!(r.frames.is_empty());
        assert!(matches!(&r.losses[..], [LossReason::Corrupt(_)]));
        param_au(&mut a, &mut buf, &mut r, &[P, b"\x68"]);
        assert_eq!(r.frames.len(), 1);
        param_au(&mut a, &mut buf, &mut r, &[P]);
        assert_eq!(r.frames.len(), 1);
        assert!(
            matches!(
                &r.losses[..],
                [LossReason::Corrupt(_), LossReason::Corrupt(_)]
            ),
            "{:?}",
            r.losses
        );
    }

    /// An override set when a frame starts covers the whole frame, even if a
    /// changed parameter set arrives after its first slice.
    #[test]
    fn override_covers_late_parameter_sets() {
        let mut buf = MarkBuf::new(256);
        let mut a = Analyzer::new();
        let mut r = ParamRecorder {
            fix: Some(VideoParameters::from_h264_parameter_sets([SPS, PPS]).unwrap()),
            ..Default::default()
        };
        a.push_parameter_set(SPS_A).unwrap();
        a.push_parameter_set(PPS_A).unwrap();
        param_au(&mut a, &mut buf, &mut r, &[IDR]); // overridden.
        param_au(&mut a, &mut buf, &mut r, &[P, SPS_C, P]); // change deferred.
        param_au(&mut a, &mut buf, &mut r, &[IDR]); // overridden again.
        param_au(&mut a, &mut buf, &mut r, &[SPS_C, P]); // repeat of overridden set.
        let fixed = |new| [(new, SPS.to_vec()), (new, SPS.to_vec())];
        assert_eq!(
            r.frames,
            [fixed(true), fixed(false), fixed(true), fixed(false)]
        );
    }

    /// An override survives a new parameter set which isn't active.
    #[test]
    fn override_survives_inactive_set() {
        /// `PPS_A` as id 1, referring to SPS 1, which doesn't exist.
        const PPS_B: &[u8] = b"\x68\x4a\xe3\xc8";
        let mut buf = MarkBuf::new(256);
        let mut a = Analyzer::new();
        let mut r = ParamRecorder {
            fix: Some(VideoParameters::from_h264_parameter_sets([SPS, PPS]).unwrap()),
            ..Default::default()
        };
        a.push_parameter_set(SPS_A).unwrap();
        a.push_parameter_set(PPS_A).unwrap();
        param_au(&mut a, &mut buf, &mut r, &[IDR]); // overridden.
        r.fix = None;
        param_au(&mut a, &mut buf, &mut r, &[PPS_B, IDR]);
        let fixed = |new| [(new, SPS.to_vec()), (new, SPS.to_vec())];
        assert_eq!(r.frames, [fixed(true), fixed(false)]);
    }

    /// A frame's disposability when it starts reflects its slices, not a
    /// later non-VCL NAL in progress.
    #[test]
    fn disposable_with_parameter_set_in_progress() {
        struct H(Vec<bool>);
        impl VideoHandler<u32> for H {
            fn frame_start(&mut self, fs: &mut VideoFrameStart<'_, u32>) -> Accumulate {
                self.0.push(fs.is_disposable());
                Accumulate::No
            }
            fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, u32>) {
                self.0.push(fe.is_disposable());
            }
        }
        const B: &[u8] = b"\x01\x9ab"; // a slice with nal_ref_idc 0.
        let mut buf = MarkBuf::new(64);
        let mut a = Analyzer::new();
        let mut h = H(Vec::new());
        a.push_parameter_set(SPS).unwrap();
        a.push_parameter_set(PPS).unwrap();
        a.start_au(ts(), 0);
        let pos = append_data(&mut buf, B);
        a.push_nal(&buf, pos, B.len()).unwrap();
        a.start_nal(&SPS[..1], &buf, buf.end(), 0).unwrap();
        a.stream(&buf, &mut h);
        let pos = append_data(&mut buf, &SPS[1..]);
        a.extend_nal(&buf, pos, SPS.len() - 1).unwrap();
        a.finish_nal().unwrap();
        a.finish_au(&buf, &0, &mut h);
        assert_eq!(h.0, [true, true]);
    }

    /// `PicOrderCntMsb` follows `pic_order_cnt_lsb` across wraparound in
    /// either direction.
    #[test]
    fn recovery_point_poc_wraparound() {
        let rp = RecoveryPointPoc {
            poc: 250,
            max_pic_order_cnt_lsb: 256,
            prev_ref_msb: 0,
            prev_ref_lsb: 250,
        };
        assert_eq!(rp.msb(248), 0); // leading: 248 < 250.
        assert_eq!(rp.msb(2), 256); // trailing: 258 > 250.
        let rp = RecoveryPointPoc {
            poc: 2,
            prev_ref_lsb: 2,
            ..rp
        };
        assert_eq!(rp.msb(254), -256); // leading: -2 < 2.
        assert_eq!(rp.msb(6), 0);

        // The boundaries: a difference of half the range wraps backward,
        // but not forward.
        assert_eq!(rp.msb(130), 0);
        assert_eq!(rp.msb(131), -256);
        let rp = RecoveryPointPoc {
            prev_ref_lsb: 250,
            ..rp
        };
        assert_eq!(rp.msb(122), 256);
        assert_eq!(rp.msb(123), 0);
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
        for p in [SPS, PPS] {
            let pos = append_data(&mut buf, p);
            a.push_nal(&buf, pos, p.len()).unwrap();
        }
        a.stream(&buf, &mut e);
        assert_eq!(e.0, [], "parameter sets alone don't start a frame");

        // An IDR slice, arriving in three fragments.
        const IDR: &[u8] = b"\x65\x88idr slice data";
        let (f1, rest) = IDR.split_at(1 + 3);
        let (f2, f3) = rest.split_at(4);
        let (hdr, f1_body) = f1.split_at(1);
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
        let mut big = b"\x41\x9a".to_vec();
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
        let (hdr, body) = first.split_at(1);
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
        let pos = append_data(&mut buf, &big[1..10]);
        a.start_nal(&big[..1], &buf, pos, 10 - 1).unwrap();
        a.finish_au(&buf, &3, &mut e);
        assert_eq!(e.0, [Event::Loss]);
        assert!(a.is_idle());
    }
}
