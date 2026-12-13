// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Packetization of H.264 ([RFC 6184](https://tools.ietf.org/html/rfc6184)
//! packetization mode 1) and H.265 ([RFC 7798](https://tools.ietf.org/html/rfc7798))
//! NAL units.
//!
//! The two formats have the same structure: single NAL unit packets,
//! aggregation packets (H.264 STAP-A; H.265 AP), and fragmentation units
//! (H.264 FU-A; H.265 FU). They differ only in header layouts, which
//! [`Codec`] describes.

use bytes::Bytes;

use super::{KeyedSet, SetKey, SetKind, SetTable};

use crate::codec::Error;
use crate::codec::packetize::{PayloadLimits, serialize_extensions};
use crate::codec::{
    ParameterSetInsertion, Payload, PayloadFormat, PayloadSink, Position, VideoFrameInfo,
    VideoPacketizerOptions, VideoParameters,
};

/// Codec-specific parts of packetization.
pub(crate) trait Codec {
    /// A NAL header: `[u8; 1]` for H.264, `[u8; 2]` for H.265.
    type Header: Copy + Default + std::fmt::Debug + AsRef<[u8]> + AsMut<[u8]>;

    /// A fragmentation unit's headers: the payload header (H.264's FU
    /// indicator), then the FU header.
    type FuHeader: AsRef<[u8]>;

    /// Returns whether sets of this kind which differ only in trailing data
    /// are equivalent; see [`super::set_matches`].
    fn tolerates_trailing_data(kind: SetKind) -> bool;

    /// Returns true if `parameters` are for this codec.
    fn accepts(parameters: &VideoParameters) -> bool;

    /// Returns parameters for the given parameter sets, in insertion order:
    /// (for H.265) a VPS, an SPS, and the PPSs referring to it.
    fn parameters(sets: &[&[u8]]) -> Result<VideoParameters, crate::codec::Error>;

    /// Returns a description of the stream.
    fn payload_format(parameters: &VideoParameters) -> PayloadFormat;

    /// Returns the kind of parameter set a NAL with the given header is, if
    /// it's one Retina tracks.
    fn set_kind(hdr: Self::Header) -> Option<SetKind>;

    /// Returns a parameter set's key and the id of the set it refers to.
    fn set_key(nal: &[u8]) -> Result<(SetKey, u32), String>;

    /// Returns why a NAL with the given header can't be packetized, if it
    /// can't, for reasons other than its F bit; see
    /// [`Packetizer::invalid_header`].
    ///
    /// NAL types which are unspecified by the codec and used by the RTP
    /// payload format for aggregation and fragmentation packets are invalid;
    /// the packetizer rejects or discards these rather than send ambiguous
    /// packets.
    fn invalid_header(hdr: Self::Header) -> Option<&'static str>;

    /// Returns the payload header for an aggregation packet containing NALs
    /// with the headers `a` and `b`, either of which may itself be an
    /// aggregation packet's payload header.
    fn aggregation_header(a: Self::Header, b: Self::Header) -> Self::Header;

    /// Returns the headers of a fragment of a NAL with header `hdr`.
    fn fu_header(hdr: Self::Header, start: bool, end: bool) -> Self::FuHeader;

    /// Returns true if a NAL with the given header is a VCL NAL.
    fn is_vcl(hdr: Self::Header) -> bool;

    /// Returns true if a NAL with the given header is an access unit
    /// delimiter, which must be first in its access unit.
    fn is_access_unit_delimiter(hdr: Self::Header) -> bool;

    /// Returns true if a NAL with the given header is filler data.
    fn is_filler(hdr: Self::Header) -> bool;

    /// Returns true if a NAL with the given header is an end of sequence or
    /// end of stream NAL, which can be followed by nothing else in its access
    /// unit (except an end of stream NAL).
    fn ends_sequence(hdr: Self::Header) -> bool;

    /// Returns the header of a filler data NAL for an access unit whose most
    /// recent VCL NAL had header `vcl`, if any.
    fn filler_header(vcl: Option<Self::Header>) -> Self::Header;
}

/// The body of a minimal filler data NAL: no `0xff` bytes, just
/// `rbsp_trailing_bits`. This is the same for H.264 and H.265.
const FILLER_BODY: [u8; 1] = [0x80];

/// Packetizes NAL units. See [`crate::codec::VideoPacketizer`].
///
/// To set the marker bit, the most recent payload is held back until the next
/// input shows it isn't the last of its frame, or until the caller flushes
/// it. Held payloads are copied into `held`; other payloads (all but the last
/// fragment of each fragmented NAL) are delivered with data referring directly
/// to the input, except for a remainder of less than one payload at the end of
/// each input chunk.
#[derive(Debug)]
pub(crate) struct Packetizer<C: Codec> {
    /// The current frame's payload size limits, from the sink at its start.
    limits: PayloadLimits,

    /// The current frame's encoded header extension block, for its first
    /// payload.
    encoded_extensions: Vec<u8>,

    aggregate: bool,
    parameter_set_insertion: ParameterSetInsertion,

    parameters: VideoParameters,

    /// True if the current frame has reached neither its insertion point nor
    /// a congestion drop. See "Parameter sets" on
    /// [`crate::codec::VideoPacketizer`].
    insertion_pending: bool,

    /// Parameter sets supplied in-band but not yet applied, in order.
    ///
    /// Parameters change only at random access points, so these accumulate
    /// across other frames: see "Parameter sets" on
    /// [`crate::codec::VideoPacketizer`].
    new_sets: Vec<Vec<u8>>,

    /// Empty buffers from `new_sets` which turned out not to change the
    /// parameters, for reuse by later in-band sets. Cameras typically repeat
    /// unchanged sets at every random access point.
    spare_set_bufs: Vec<Vec<u8>>,

    /// In-band parameter sets which couldn't be parsed, to pass through as-is
    /// at the next insertion point.
    unparsed_sets: Vec<Vec<u8>>,

    /// True if the current frame has passed through a changed parameter set
    /// after its insertion point.
    late_sets_delivered: bool,

    /// True if a mid-GOP parameter change has been logged since the last
    /// random access point, so it's logged once rather than per frame.
    logged_mid_gop_change: bool,

    /// The in-band parameter set currently being supplied, if any: its kind
    /// and its data so far, header included.
    set_unit: Option<(SetKind, Vec<u8>)>,

    /// True if in-band parameter sets couldn't be parsed, so as to log only
    /// once.
    seen_unparsed_sets: bool,

    frame: Option<VideoFrameInfo>,

    /// True if no payload of `frame` has been delivered yet, so the next
    /// payload delivered is its first, which carries `encoded_extensions`.
    frame_start_pending: bool,

    /// The NAL currently being supplied, if any.
    nal: Option<PacketizerNal<C::Header>>,

    /// A complete payload which hasn't been delivered yet, or empty.
    held: Vec<u8>,
    held_kind: HeldKind,

    /// The header of the last NAL in `held`, if `held_kind` isn't `None`.
    held_last_hdr: C::Header,

    /// True if the most recently delivered payload was released unmarked by
    /// `flush`, so the frame's end needs a filler NAL to carry the marker bit.
    flushed: bool,

    /// The header of the current frame's most recent VCL NAL, if any.
    frame_vcl_hdr: Option<C::Header>,

    /// True if a VCL NAL of the current frame has ended, so `held` (if
    /// anything) includes it or a later NAL.
    frame_vcl_ended: bool,

    /// An empty buffer to reuse for the next `PacketizerNal::buffered`.
    spare: Vec<u8>,

    /// True if the rest of the current unit is being discarded; see
    /// [`Codec::invalid_header`].
    discarding_unit: bool,

    /// True if a unit has been discarded, so as to log only once.
    seen_invalid_nal: bool,

    /// True if the caller has misused `push_unit` or `end_frame`, so as to
    /// log only once.
    seen_misuse: bool,

    /// True if the rest of the current frame is being dropped due to congestion.
    dropping_frame: bool,

    /// True if frames without deps are being dropped until the next random
    /// access point, because a frame others may depend on was dropped or
    /// data was lost. Frames with deps use `tracker` instead.
    awaiting_rap: bool,

    /// True if all frames are being dropped until the next random access
    /// point, because parameters changed mid-GOP.
    awaiting_rap_for_parameters: bool,

    /// The receiver's decoder, as frames with deps describe it.
    tracker: crate::codec::deps::DecodeTracker,
}

#[derive(Debug)]
struct PacketizerNal<H> {
    hdr: H,

    /// Body bytes (excluding the header) which haven't been delivered yet.
    buffered: Vec<u8>,

    /// True if a start fragment has been delivered.
    fragmenting: bool,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum HeldKind {
    None,

    /// A single NAL unit packet, which may still become part of an aggregation packet.
    Single,

    /// An aggregation packet which may be extended.
    Aggregation,

    /// The final fragment of a fragmented NAL.
    FuEnd,

    /// The final payload of a NAL truncated due to congestion.
    Truncated,
}

impl<C: Codec> Packetizer<C> {
    const HDR_LEN: usize = size_of::<C::Header>();
    const FU_HDR_LEN: usize = size_of::<C::FuHeader>();

    pub(crate) fn new(
        parameters: &VideoParameters,
        options: VideoPacketizerOptions,
    ) -> Result<Self, Error> {
        if !C::accepts(parameters) {
            return Err(Error::invalid(format!(
                "parameters are for a different codec: {}",
                parameters.rfc6381_codec()
            )));
        }
        Ok(Self {
            limits: PayloadLimits::default(),
            encoded_extensions: Vec::new(),
            aggregate: options.aggregate,
            parameter_set_insertion: options.parameter_set_insertion,
            parameters: parameters.clone(),
            insertion_pending: false,
            new_sets: Vec::new(),
            spare_set_bufs: Vec::new(),
            unparsed_sets: Vec::new(),
            late_sets_delivered: false,
            logged_mid_gop_change: false,
            set_unit: None,
            seen_unparsed_sets: false,
            frame: None,
            frame_start_pending: false,
            nal: None,
            held: Vec::new(),
            held_kind: HeldKind::None,
            held_last_hdr: C::Header::default(),
            flushed: false,
            frame_vcl_hdr: None,
            frame_vcl_ended: false,
            spare: Vec::new(),
            discarding_unit: false,
            seen_invalid_nal: false,
            seen_misuse: false,
            dropping_frame: false,
            awaiting_rap: false,
            awaiting_rap_for_parameters: false,
            tracker: Default::default(),
        })
    }

    pub(crate) fn parameters(&self) -> &VideoParameters {
        &self.parameters
    }

    pub(crate) fn decode_tracker(&self) -> &crate::codec::deps::DecodeTracker {
        &self.tracker
    }

    pub(crate) fn payload_format(&self) -> PayloadFormat {
        C::payload_format(&self.parameters)
    }

    /// Returns the payload format for `parameters`, or `None` if they're for
    /// a different codec.
    pub(crate) fn payload_format_for(parameters: &VideoParameters) -> Option<PayloadFormat> {
        C::accepts(parameters).then(|| C::payload_format(parameters))
    }

    pub(crate) fn set_parameters(&mut self, parameters: &VideoParameters) -> Result<(), Error> {
        if *parameters == self.parameters {
            return Ok(());
        }
        if !C::accepts(parameters) {
            return Err(Error::invalid(format!(
                "parameters are for a different codec: {}",
                parameters.rfc6381_codec()
            )));
        }
        self.parameters = parameters.clone();
        Ok(())
    }

    pub(crate) fn start_frame(&mut self, frame: VideoFrameInfo, sink: &mut impl PayloadSink) {
        if self.frame.is_some() {
            self.end_frame(sink);
        }
        serialize_extensions(sink, &frame.extensions, &mut self.encoded_extensions);
        // The minimum makes progress with fragments.
        self.limits = PayloadLimits::new(sink, &self.encoded_extensions, Self::FU_HDR_LEN + 1);
        self.frame = Some(frame);
        self.frame_start_pending = true;
        self.frame_vcl_hdr = None;
        self.frame_vcl_ended = false;
        self.late_sets_delivered = false;
        if let Some(d) = &frame.deps
            && self.tracker.last_delivered().is_some_and(|l| d.seq() <= l)
        {
            // The numbering restarted: a new depacketizer without
            // `with_first_seq`. The receiver's references can't be matched
            // to the new numbering, so start over, as for a new receiver.
            tracing::debug!("frame deps numbering restarted at {}", d.seq());
            self.tracker = Default::default();
        }
        let undecodable = match &frame.deps {
            Some(d) => !self.tracker.can_use(d),
            None => self.awaiting_rap && !frame.is_random_access_point,
        } || (self.awaiting_rap_for_parameters && !frame.is_random_access_point);
        if undecodable || sink.congested() {
            tracing::trace!("dropping frame {frame:?}");
            self.drop_rest_of_frame();
            return;
        }
        self.awaiting_rap = false;
        self.awaiting_rap_for_parameters = false;
        self.insertion_pending = true;
    }

    /// Handles the frame's insertion point: at a random access point, applies
    /// the in-band parameter sets supplied so far and inserts parameter sets
    /// as the option specifies. Elsewhere, drops the frame if those sets
    /// change the parameters.
    ///
    /// `has_data` is false if the frame has ended with no units other than
    /// parameter sets and access unit delimiters, so there's nothing to drop.
    fn insert_parameter_sets(&mut self, has_data: bool, sink: &mut impl PayloadSink) {
        if !std::mem::take(&mut self.insertion_pending) {
            return;
        }
        let frame = self.frame.as_ref().expect("insertion within frame");
        if !frame.is_random_access_point {
            if has_data && self.new_sets_change_parameters() {
                self.drop_for_mid_gop_change();
            }
            return;
        }
        self.apply_new_sets(true);
        self.logged_mid_gop_change = false;
        if self.parameter_set_insertion == ParameterSetInsertion::EachKeyFrame {
            let parameters = self.parameters.clone(); // cheap; see `VideoParameters`.
            for set in parameters.parameter_sets() {
                self.push_nal(Position::Complete, &[set], sink);
            }
        }
        for set in std::mem::take(&mut self.unparsed_sets) {
            self.push_nal(Position::Complete, &[&set], sink);
        }
    }

    /// Drops the current frame, and following frames until the next random
    /// access point, because in-band parameter sets changed the parameters
    /// mid-GOP.
    fn drop_for_mid_gop_change(&mut self) {
        if !self.logged_mid_gop_change {
            tracing::warn!(
                "parameters changed in-band at a frame which isn't a random access point; \
                 dropping frames until the next random access point"
            );
            self.logged_mid_gop_change = true;
        }
        if self.frame_start_pending {
            // Nothing of this frame has been delivered, so anything held (such
            // as an access unit delimiter) is this frame's.
            self.held.clear();
            self.held_kind = HeldKind::None;
        }
        self.drop_rest_of_frame();
        self.awaiting_rap_for_parameters = true;
    }

    /// At a random access point not being dropped, applies the parameter sets
    /// after its insertion point and before its first VCL NAL (or its end).
    /// Those passed through needn't be again; others which can't be parsed
    /// are passed through at the next insertion point.
    fn apply_rap_late_sets(&mut self) {
        let frame = self.frame.as_ref().expect("within frame");
        if frame.is_random_access_point && !self.dropping_frame && !self.new_sets.is_empty() {
            let delivered = self.late_sets_delivered;
            self.apply_new_sets(!delivered);
        }
    }

    /// Returns the parameter set with key `key` in effect after the in-band
    /// sets supplied so far, if any.
    fn current_set(&self, key: SetKey) -> Option<&[u8]> {
        let has_key = |s: &&[u8]| C::set_key(s).is_ok_and(|(k, _)| k == key);
        self.new_sets
            .iter()
            .rev()
            .map(|s| &s[..])
            .find(has_key)
            .or_else(|| self.parameters.parameter_sets().find(has_key))
    }

    /// Returns true if `set` matches the set with the same key in effect.
    fn set_unchanged(&self, set: &[u8]) -> bool {
        let Ok((key, _)) = C::set_key(set) else {
            return false;
        };
        self.current_set(key)
            .is_some_and(|cur| super::set_matches(cur, C::tolerates_trailing_data(key.kind), [set]))
    }

    /// Returns parameters for the current sets updated by `new_sets`.
    ///
    /// A set replaces the one with the same key, as in a decoder. Without
    /// parsing slices to learn which SPS each picture's PPS chooses, an SPS
    /// with a new id is assumed to be the active one: the stream has moved
    /// to it, so the previous SPS (and VPS) and their PPSs are dropped.
    fn merge_sets(&self, new_sets: &[Vec<u8>]) -> Result<VideoParameters, Error> {
        let keyed = |nal: &[u8]| -> Result<KeyedSet, Error> {
            let (key, refers_to) = C::set_key(nal).map_err(Error::invalid)?;
            Ok(KeyedSet {
                key,
                refers_to,
                nal: Bytes::copy_from_slice(nal),
            })
        };
        let mut table = SetTable::default();
        let mut active_sps = None;
        for set in self.parameters.parameter_sets() {
            let set = keyed(set)?;
            if set.key.kind == SetKind::Sps {
                active_sps = Some(set.key.id);
            }
            table.insert(set);
        }
        for set in new_sets {
            let set = keyed(set)?;
            if set.key.kind == SetKind::Sps {
                active_sps = Some(set.key.id);
            }
            table.insert(set);
        }
        let active_sps = active_sps.ok_or_else(|| Error::invalid("no SPS"))?;
        let sps = table
            .get(SetKey {
                kind: SetKind::Sps,
                id: active_sps,
            })
            .expect("active SPS is in the table");
        let vps = table.get(SetKey {
            kind: SetKind::Vps,
            id: sps.refers_to,
        });
        let sets: Vec<&[u8]> = vps
            .into_iter()
            .chain([sps])
            .chain(table.ppss_of(active_sps))
            .map(|s| &s.nal[..])
            .collect();
        C::parameters(&sets)
    }

    /// Returns true if the in-band parameter sets not yet applied differ from
    /// the parameters: any is new, has new content, or can't be parsed.
    fn new_sets_change_parameters(&self) -> bool {
        let new_sets = &self.new_sets;
        new_sets.iter().enumerate().any(|(i, set)| {
            // Compare against what's in effect before this set: the current
            // parameters, updated by the sets before it.
            let Ok((key, _)) = C::set_key(set) else {
                return true;
            };
            let before = new_sets[..i]
                .iter()
                .rev()
                .map(|s| &s[..])
                .find(|s| C::set_key(s).is_ok_and(|(k, _)| k == key))
                .or_else(|| {
                    self.parameters
                        .parameter_sets()
                        .find(|s| C::set_key(s).is_ok_and(|(k, _)| k == key))
                });
            !before.is_some_and(|b| {
                super::set_matches(b, C::tolerates_trailing_data(key.kind), [&set[..]])
            })
        })
    }

    /// Applies the in-band parameter sets not yet applied.
    ///
    /// If they can't be parsed, the parameters are unchanged, and (if
    /// `pass_through`) the sets are passed through at the next insertion
    /// point, so receivers still get them.
    fn apply_new_sets(&mut self, pass_through: bool) {
        if !self.new_sets_change_parameters() {
            // Reversed, so `pop` returns them in the order the sets were
            // supplied, which they'll likely be again.
            self.spare_set_bufs
                .extend(self.new_sets.drain(..).rev().map(|mut set| {
                    set.clear();
                    set
                }));
            return;
        }
        let new_sets = std::mem::take(&mut self.new_sets);
        match self.merge_sets(&new_sets) {
            Ok(p) => self
                .set_parameters(&p)
                .expect("parameters from parameter sets are for the same codec"),
            Err(e) => {
                if !self.seen_unparsed_sets {
                    tracing::warn!(
                        error = %e,
                        "Passing through in-band parameter sets which can't be parsed; \
                         will not log about this again for this stream"
                    );
                    self.seen_unparsed_sets = true;
                }
                if pass_through {
                    self.unparsed_sets.extend(new_sets);
                }
            }
        }
    }

    /// Ends the in-band parameter set in progress.
    ///
    /// Before the insertion point, the set waits to be applied there. After
    /// it but before the frame's first VCL NAL, the set is for this frame:
    ///
    /// *   At a random access point, it's passed through as-is if it changes
    ///     the parameters (unless the option is [`ParameterSetInsertion::Never`]),
    ///     as it can't be moved before the NALs already delivered. It's
    ///     applied at the first VCL NAL.
    /// *   Elsewhere, a change drops the frame.
    ///
    /// After the first VCL NAL, a set is for the next frame, and waits.
    fn end_set_unit(&mut self, sink: &mut impl PayloadSink) {
        let (_, set) = self.set_unit.take().expect("set unit in progress");
        let late = !self.insertion_pending && !self.dropping_frame && self.frame_vcl_hdr.is_none();
        let changed = late && !self.set_unchanged(&set);
        self.new_sets.push(set);
        if !changed {
            return;
        }
        let frame = self.frame.as_ref().expect("set unit within frame");
        if !frame.is_random_access_point {
            self.drop_for_mid_gop_change();
        } else if self.parameter_set_insertion != ParameterSetInsertion::Never {
            let set = self.new_sets.last().expect("just pushed").clone();
            self.push_nal(Position::Complete, &[&set], sink);
            self.late_sets_delivered = true;
        }
    }

    /// Returns why a NAL with the given header can't be packetized, if it
    /// can't.
    ///
    /// The F bit (H.264 and H.265 `forbidden_zero_bit`) marks a damaged NAL.
    /// Receivers including Retina's own depacketizer reject these, so rather
    /// than pass damage through, callers should report lost data via
    /// `discontinuity`. (The packetizer itself sets the F bit on NALs it
    /// truncates for congestion.)
    fn invalid_header(hdr: C::Header) -> Option<&'static str> {
        if hdr.as_ref()[0] & 0b1000_0000 != 0 {
            return Some("F bit set");
        }
        C::invalid_header(hdr)
    }

    /// Returns the header at the start of `data`, if it's long enough.
    fn header(data: &[&[u8]]) -> Option<C::Header> {
        let mut hdr = C::Header::default();
        let mut filled = 0;
        for d in data {
            let n = d.len().min(Self::HDR_LEN - filled);
            hdr.as_mut()[filled..filled + n].copy_from_slice(&d[..n]);
            filled += n;
            if filled == Self::HDR_LEN {
                return Some(hdr);
            }
        }
        None
    }

    /// Notes misuse by the caller, logging only the first time.
    fn misuse(&mut self, what: &str) {
        if !self.seen_misuse {
            tracing::warn!("{what}; will not log about misuse again for this stream");
            self.seen_misuse = true;
        }
    }

    pub(crate) fn push_unit(
        &mut self,
        position: Position,
        data: &[&[u8]],
        sink: &mut impl PayloadSink,
    ) {
        if self.frame.is_none() {
            self.misuse("codec unit data supplied outside a frame; discarding");
            return;
        }
        if position.is_first() {
            if self.set_unit.is_some() {
                self.misuse("codec unit started while another is in progress; ending the other");
                self.end_set_unit(sink);
            }
            let hdr = Self::header(data);
            if let Some(kind) = hdr
                .filter(|&h| Self::invalid_header(h).is_none())
                .and_then(C::set_kind)
            {
                if self.nal.is_some() {
                    self.misuse(
                        "codec unit started while another is in progress; ending the other",
                    );
                    self.end_nal(sink);
                }
                self.discarding_unit = false;
                let mut set = self.spare_set_bufs.pop().unwrap_or_default();
                for d in data {
                    set.extend_from_slice(d);
                }
                self.set_unit = Some((kind, set));
                if position.is_last() {
                    self.end_set_unit(sink);
                }
                return;
            }
            if !hdr.is_some_and(|h| C::is_access_unit_delimiter(h) || C::is_filler(h)) {
                self.insert_parameter_sets(true, sink);
            }
        } else if let Some((_, set)) = &mut self.set_unit {
            for d in data {
                set.extend_from_slice(d);
            }
            if position.is_last() {
                self.end_set_unit(sink);
            }
            return;
        }
        self.push_nal(position, data, sink);
    }

    /// Supplies a chunk of a NAL other than an in-band parameter set.
    fn push_nal(&mut self, position: Position, data: &[&[u8]], sink: &mut impl PayloadSink) {
        if self.dropping_frame {
            return;
        }
        let mut data = data.iter().copied().filter(|d| !d.is_empty());
        if position.is_first() {
            if self.nal.is_some() {
                self.misuse("codec unit started while another is in progress; ending the other");
                self.end_nal(sink);
            }
            self.discarding_unit = false;

            // Gather the header, which may span chunks.
            let mut hdr = C::Header::default();
            let mut filled = 0;
            let mut rest: &[u8] = &[];
            while filled < Self::HDR_LEN {
                let Some(d) = data.next() else {
                    break;
                };
                let n = d.len().min(Self::HDR_LEN - filled);
                hdr.as_mut()[filled..filled + n].copy_from_slice(&d[..n]);
                filled += n;
                rest = &d[n..];
            }
            let invalid = if filled == 0 {
                Some("no data")
            } else if filled < Self::HDR_LEN {
                Some("truncated header")
            } else {
                Self::invalid_header(hdr)
            };
            if let Some(reason) = invalid {
                if !self.seen_invalid_nal {
                    tracing::warn!(
                        nal_header = format_args!("{:02x?}", &hdr.as_ref()[..filled]),
                        reason,
                        "Discarding invalid NAL; will not log about this again for this stream",
                    );
                    self.seen_invalid_nal = true;
                }
                self.discarding_unit = !position.is_last();
                return;
            }
            if C::is_filler(hdr) {
                // Filler has no effect on decoding, so don't spend bandwidth
                // on it. If the frame's marker bit needs a NAL to carry it,
                // `end_frame` creates a minimal one.
                self.discarding_unit = !position.is_last();
                return;
            }
            if sink.congested() {
                // Truncate this NAL to just its header.
                self.flush_held(false, sink);
                self.held.clear();
                self.held.extend_from_slice(damaged(hdr).as_ref());
                self.held_kind = HeldKind::Truncated;
                self.drop_rest_of_frame();
                return;
            }
            if C::is_vcl(hdr) {
                if self.frame_vcl_hdr.is_none() {
                    self.apply_rap_late_sets();
                }
                self.frame_vcl_hdr = Some(hdr);
            }
            self.nal = Some(PacketizerNal {
                hdr,
                buffered: std::mem::take(&mut self.spare),
                fragmenting: false,
            });
            self.feed(rest, sink);
        } else if self.discarding_unit {
            self.discarding_unit = !position.is_last();
            return;
        } else if self.nal.is_none() {
            self.misuse("codec unit continued without being started; discarding");
            return;
        }
        for d in data {
            if self.dropping_frame {
                return;
            }
            self.feed(d, sink);
        }
        if self.dropping_frame {
            return;
        }
        if position.is_last() {
            self.end_nal(sink);
        }
    }

    /// Returns the size limit of the held payload, or (if nothing is held)
    /// the payload which will be held next.
    fn held_limit(&self) -> usize {
        self.limits.get(self.frame_start_pending)
    }

    /// Returns the size limit of the next payload after the held one, if any.
    fn next_limit(&self) -> usize {
        self.limits
            .get(self.frame_start_pending && self.held_kind == HeldKind::None)
    }

    /// Supplies body bytes of the current NAL, delivering any fragments
    /// which are known not to be its last.
    fn feed(&mut self, mut input: &[u8], sink: &mut impl PayloadSink) {
        loop {
            // The NAL's next payload follows any held one, which `flush_held`
            // below delivers first.
            let max = self.next_limit();
            let nal = self.nal.as_mut().expect("feed with NAL in progress");

            // Body bytes which fit in the current packet type: a fragment
            // (after its headers) or a single NAL unit packet (after the NAL
            // header).
            let limit = max
                - if nal.fragmenting {
                    Self::FU_HDR_LEN
                } else {
                    Self::HDR_LEN
                };
            let total = nal.buffered.len() + input.len();
            if total <= limit {
                nal.buffered.extend_from_slice(input);
                return;
            }

            if sink.congested() {
                self.truncate(input, sink);
                return;
            }
            let nal = self.nal.as_mut().expect("feed with NAL in progress");

            // This NAL must be fragmented, and there's more than a fragment's worth
            // of data, so the next fragment isn't the last.
            let header = C::fu_header(nal.hdr, !nal.fragmenting, false);
            nal.fragmenting = true;
            let body_len = max - Self::FU_HDR_LEN;
            let from_buffered = nal.buffered.len().min(body_len);
            let from_input = body_len - from_buffered;
            let mut buffered = std::mem::take(&mut nal.buffered);
            self.flush_held(false, sink);
            self.deliver(
                &[
                    header.as_ref(),
                    &buffered[..from_buffered],
                    &input[..from_input],
                ],
                false,
                sink,
            );
            buffered.drain(..from_buffered);
            input = &input[from_input..];
            self.nal.as_mut().unwrap().buffered = buffered;
        }
    }

    /// Truncates the current NAL, of which `nal.buffered` and `input` are the
    /// next body bytes, then drops the rest of the frame.
    ///
    /// The NAL's final payload is the one which would otherwise have been
    /// delivered next, but with the F bit set (and, if fragmenting, the end
    /// bit). It's held so that `end_frame` delivers it with the marker bit.
    fn truncate(&mut self, input: &[u8], sink: &mut impl PayloadSink) {
        let mut nal = self.nal.take().expect("truncate with NAL in progress");
        tracing::trace!(
            nal_header = format_args!("{:02x?}", nal.hdr),
            "truncating NAL"
        );
        self.flush_held(false, sink);
        self.held.clear();
        let hdr = damaged(nal.hdr);
        if nal.fragmenting {
            self.held
                .extend_from_slice(C::fu_header(hdr, false, true).as_ref());
        } else {
            self.held.extend_from_slice(hdr.as_ref());
        }
        let body_limit = self.held_limit() - self.held.len();
        let from_buffered = nal.buffered.len().min(body_limit);
        let from_input = input.len().min(body_limit - from_buffered);
        self.held.extend_from_slice(&nal.buffered[..from_buffered]);
        self.held.extend_from_slice(&input[..from_input]);
        self.held_kind = HeldKind::Truncated;
        nal.buffered.clear();
        self.spare = nal.buffered;
        self.drop_rest_of_frame();
    }

    /// Drops the rest of the current frame. Unless it's disposable, later
    /// frames which depend on it are dropped too: those `tracker` says
    /// are undecodable without it, or (without deps) those until the next
    /// random access point.
    fn drop_rest_of_frame(&mut self) {
        let frame = self
            .frame
            .as_ref()
            .expect("drop_rest_of_frame within frame");
        self.dropping_frame = true;
        self.insertion_pending = false;
        self.awaiting_rap |= !frame.is_disposable;
        self.nal = None;
        self.discarding_unit = false;
    }

    /// Ends the current NAL.
    fn end_nal(&mut self, sink: &mut impl PayloadSink) {
        let mut nal = self.nal.take().expect("end_nal with NAL in progress");
        self.end_nal_inner(&nal, sink);
        nal.buffered.clear();
        self.spare = nal.buffered;
    }

    fn end_nal_inner(&mut self, nal: &PacketizerNal<C::Header>, sink: &mut impl PayloadSink) {
        // `flush_held` below doesn't look at these, so it's fine to set early.
        self.held_last_hdr = nal.hdr;
        self.frame_vcl_ended |= C::is_vcl(nal.hdr);
        if nal.fragmenting {
            // `feed` always leaves at least one byte for the end fragment.
            debug_assert!(!nal.buffered.is_empty());
            self.flush_held(false, sink);
            self.held.clear();
            self.held
                .extend_from_slice(C::fu_header(nal.hdr, false, true).as_ref());
            self.held.extend_from_slice(&nal.buffered);
            self.held_kind = HeldKind::FuEnd;
            return;
        }
        let len = Self::HDR_LEN + nal.buffered.len();
        debug_assert!(len <= self.next_limit());
        match self.held_kind {
            HeldKind::Single
                if self.aggregate
                    && Self::HDR_LEN + 2 + self.held.len() + 2 + len <= self.held_limit() =>
            {
                // Convert the held single NAL unit packet into an aggregation packet.
                let held_len = u16::try_from(self.held.len()).expect("payload fits in u16");
                let hdr = C::aggregation_header(self.held_header(), nal.hdr);
                self.held.splice(
                    0..0,
                    hdr.as_ref().iter().copied().chain(held_len.to_be_bytes()),
                );
                self.append_to_aggregation(nal);
                return;
            }
            HeldKind::Aggregation
                if self.aggregate && self.held.len() + 2 + len <= self.held_limit() =>
            {
                let hdr = C::aggregation_header(self.held_header(), nal.hdr);
                self.held[..Self::HDR_LEN].copy_from_slice(hdr.as_ref());
                self.append_to_aggregation(nal);
                return;
            }
            _ => {}
        }
        self.flush_held(false, sink);
        self.held.clear();
        self.held.extend_from_slice(nal.hdr.as_ref());
        self.held.extend_from_slice(&nal.buffered);
        self.held_kind = HeldKind::Single;
    }

    /// Returns the header at the start of the held payload: a NAL header or
    /// an aggregation packet's payload header.
    fn held_header(&self) -> C::Header {
        let mut hdr = C::Header::default();
        hdr.as_mut().copy_from_slice(&self.held[..Self::HDR_LEN]);
        hdr
    }

    fn append_to_aggregation(&mut self, nal: &PacketizerNal<C::Header>) {
        let len = u16::try_from(Self::HDR_LEN + nal.buffered.len()).expect("NAL fits in u16");
        self.held.extend_from_slice(&len.to_be_bytes());
        self.held.extend_from_slice(nal.hdr.as_ref());
        self.held.extend_from_slice(&nal.buffered);
        self.held_kind = HeldKind::Aggregation;
    }

    /// Delivers the held payload, if any.
    fn flush_held(&mut self, mark: bool, sink: &mut impl PayloadSink) {
        if self.held_kind == HeldKind::None {
            return;
        }
        let held = std::mem::take(&mut self.held);
        self.deliver(&[&held], mark, sink);
        self.held = held;
        self.held.clear();
        self.held_kind = HeldKind::None;
    }

    fn deliver(&mut self, data: &[&[u8]], mark: bool, sink: &mut impl PayloadSink) {
        let frame = self.frame.as_ref().expect("deliver within frame");
        let first = std::mem::take(&mut self.frame_start_pending);
        self.flushed = false;
        sink.payload(&Payload {
            timestamp: frame.timestamp,
            position: Position::new(first, mark),
            data,
            is_random_access_point: frame.is_random_access_point,
            is_disposable: frame.is_disposable,
            encoded_extensions: if first { &self.encoded_extensions } else { &[] },
        });
    }

    /// Delivers the held payload now, unless it must carry the marker bit.
    ///
    /// The held payload is made of complete NALs (or a NAL's final fragment);
    /// data of a NAL still in progress waits for the rest of that NAL. NALs
    /// before the frame's first VCL NAL also wait, as a VCL NAL must follow
    /// them, and they may be aggregated with it.
    pub(crate) fn flush(&mut self, sink: &mut impl PayloadSink) {
        match self.held_kind {
            HeldKind::None => {}
            _ if !self.frame_vcl_ended => {}

            // A truncated NAL ends its frame, so it can be marked now.
            HeldKind::Truncated => self.flush_held(true, sink),

            // Nothing can follow this NAL to carry the marker bit.
            _ if C::ends_sequence(self.held_last_hdr) => {}

            _ => {
                self.flush_held(false, sink);
                self.flushed = true;
            }
        }
    }

    pub(crate) fn end_frame(&mut self, sink: &mut impl PayloadSink) {
        if self.frame.is_none() {
            return;
        }
        if self.nal.is_some() || self.set_unit.is_some() {
            self.misuse("frame ended with a codec unit in progress; ending the unit");
        }
        if self.nal.is_some() {
            self.end_nal(sink);
        }
        if self.set_unit.is_some() {
            self.end_set_unit(sink);
        }

        // A frame of nothing but parameter sets (and perhaps an access unit
        // delimiter) still gets its insertion.
        self.insert_parameter_sets(false, sink);
        if self.frame_vcl_hdr.is_none() {
            self.apply_rap_late_sets();
        }
        self.late_sets_delivered = false;
        self.discarding_unit = false;
        if !std::mem::take(&mut self.dropping_frame)
            && let Some(deps) = self.frame.as_ref().and_then(|f| f.deps.as_ref())
        {
            self.tracker.delivered(deps);
        }
        if self.held_kind != HeldKind::None {
            self.flush_held(true, sink);
        } else if self.flushed {
            let hdr = C::filler_header(self.frame_vcl_hdr);
            self.deliver(&[hdr.as_ref(), &FILLER_BODY], true, sink);
        }
        self.frame = None;
    }

    pub(crate) fn push_frame(
        &mut self,
        frame: VideoFrameInfo,
        framing: super::Framing,
        data: &[u8],
        sink: &mut impl PayloadSink,
    ) -> Result<(), Error> {
        let nals = super::NalUnits::new(framing, data).map_err(Error::invalid)?;

        // Validate everything first, so as to deliver nothing on error.
        for (_, body) in nals.clone() {
            let nal = &data[body];
            let Some(hdr) = Self::header(&[nal]) else {
                return Err(Error::invalid(format!(
                    "NAL {nal:02x?} is shorter than a NAL header"
                )));
            };
            if let Some(reason) = Self::invalid_header(hdr) {
                return Err(Error::invalid(format!(
                    "NAL header {hdr:02x?} has {reason}"
                )));
            }
        }
        self.start_frame(frame, sink);
        for (_, body) in nals {
            self.push_unit(Position::Complete, &[&data[body]], sink);
        }
        self.end_frame(sink);
        Ok(())
    }

    pub(crate) fn discontinuity(&mut self, sink: &mut impl PayloadSink) {
        self.frame = None;
        self.nal = None;
        self.discarding_unit = false;
        self.dropping_frame = false;

        // Parameter sets already supplied in full are kept, to apply at the
        // next insertion point.
        self.set_unit = None;
        self.insertion_pending = false;
        self.late_sets_delivered = false;

        // The lost data may have been depended on, so frames before the next
        // random access point may be undecodable.
        self.awaiting_rap = true;
        self.tracker.forget_references();
        self.held.clear();
        self.held_kind = HeldKind::None;
        self.flushed = false;
        sink.discontinuity();
    }
}

/// Returns `hdr` with its F bit set, marking the NAL as damaged.
///
/// This is the H.264 `forbidden_zero_bit`, which RFC 6184 section 5.8 allows
/// setting on a NAL with bit errors or syntax violations; and the H.265
/// `forbidden_zero_bit`, which RFC 7798 section 1.1.4 allows setting on a NAL
/// missing its last fragment.
fn damaged<H: AsMut<[u8]>>(mut hdr: H) -> H {
    hdr.as_mut()[0] |= 0b1000_0000;
    hdr
}
