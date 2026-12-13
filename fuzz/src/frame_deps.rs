// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Frame dependencies, checked against the stream's true references.
//!
//! The input directs an encoder which produces a valid H.264 or H.265 stream
//! (as far as Retina parses it) and knows which frames each one references:
//! IDR pictures, open GOPs with leading pictures, splices (H.265 BLA pictures,
//! CRA pictures after an end of sequence, and H.264 broken links), temporal sub-layers, and
//! long-term references. Some frames are lost, or missing their first slice,
//! on the way to Retina's analyzer, which may also be replaced mid-stream.
//!
//! The analyzer's `FrameDeps` then drive three destinations, each with a model
//! of its decoder that knows the true references:
//!
//! *   one sent every frame;
//! *   one sent what its own `DecodeTracker` and `CatchupIndex` plans allow, less
//!     some frames, plus some undecodable ones;
//! *   one sent frames by a `VideoPacketizer` given the deps, with congestion,
//!     and plans, whose payloads go through a second depacketizer.
//!
//! Checks that:
//!
//! *   a frame a tracker says is decodable is: the destination has decoded
//!     every frame it references. That includes each frame of a plan;
//! *   the converse, where Retina reads references from the bitstream (H.265)
//!     and nothing was lost since the latest random access point;
//! *   the packetizer sends exactly the frames its tracker allows, less those
//!     dropped or truncated for congestion, and its tracker records exactly
//!     those that arrive whole;
//! *   a plan from an index that has forgotten some frames is the same as from
//!     one that hasn't, if there is one; and
//! *   what [`DepsChecker`] does.
//!
//! Not covered: that an H.265 decoder may derive the wrong picture order
//! count, and so miss references, after its destination skips
//! `MaxPicOrderCntLsb / 2` or more of them.
//!
//! Input format: `[config: u8][max_payload_size: u8]`, then 11-byte records,
//! one per frame; see [`Op`]. `config` bit 0 selects H.265, bits 1–2 its
//! `MaxPicOrderCntLsb`, bit 3 aggregation, and bit 4 in-band parameter sets.

use std::collections::{BTreeMap, HashSet};
use std::num::NonZeroU32;
use std::sync::OnceLock;

use retina::buf::MarkBuf;
use retina::codec::h26x::NalAnalyzer;
use retina::codec::{
    Accumulate, CatchupIndex, DecodeTracker, FrameDeps, FrameFormat, Loss, ParameterSetInsertion,
    Payload, PayloadSink, Position, VideoData, VideoDepacketizer, VideoFrameEnd, VideoFrameInfo,
    VideoFrameStart, VideoHandler, VideoPacketizer, VideoPacketizerOptions, VideoParameters,
};
use retina::rtp::{Continuity, ReceivedPacketMeta, ReceivedPacketRef};

use crate::cursor::Cursor;
use crate::deps::{DepsChecker, MAX_FRAMES};
use crate::h26x::Codec;

/// An RBSP under construction.
#[derive(Default)]
struct Bits(Vec<bool>);

impl Bits {
    fn u(&mut self, n: u32, v: u64) -> &mut Self {
        self.0.extend((0..n).rev().map(|i| (v >> i) & 1 == 1));
        self
    }

    fn ue(&mut self, v: u64) -> &mut Self {
        let n = 64 - (v + 1).leading_zeros();
        self.u(n - 1, 0).u(n, v + 1)
    }

    /// Returns a NAL unit: `header`, these bits, a stop bit, and `body`, with
    /// emulation prevention. (`body` is just filler in a slice, where the
    /// stop bit isn't one.)
    fn nal(&mut self, header: &[u8], body: &[u8]) -> Vec<u8> {
        self.u(1, 1);
        while !self.0.len().is_multiple_of(8) {
            self.u(1, 0);
        }
        let bytes = self
            .0
            .chunks(8)
            .map(|c| c.iter().fold(0u8, |a, &bit| a << 1 | u8::from(bit)));
        let mut out = header.to_vec();
        for b in bytes.chain(body.iter().copied()) {
            if b <= 3 && out.ends_with(&[0, 0]) {
                out.push(3);
            }
            out.push(b);
        }
        out
    }
}

#[derive(Copy, Clone)]
struct StreamConfig {
    codec: Codec,
    log2_max_poc_lsb: u32,
}

const H265_LOG2_MAX_POC_LSB: [u32; 4] = [4, 5, 8, 16];
const H264_LOG2_MAX_POC_LSB: u32 = 8;

/// The number of H.265 temporal sub-layers.
const SUB_LAYERS: u8 = 3;

impl StreamConfig {
    fn parameter_sets(&self) -> Vec<Vec<u8>> {
        let mut sps = Bits::default();
        let mut pps = Bits::default();
        match self.codec {
            Codec::H264 => {
                sps.u(8, 66).u(8, 0).u(8, 30); // Baseline profile, level 3.
                sps.ue(0).ue(0).ue(0); // id, log2_max_frame_num_minus4, pic_order_cnt_type.
                sps.ue(u64::from(self.log2_max_poc_lsb) - 4);
                sps.ue(4).u(1, 0).ue(10).ue(8); // max_num_ref_frames, no gaps, 176x144.
                sps.u(1, 1).u(1, 1).u(1, 0).u(1, 0); // frames only, no cropping or VUI.
                pps.ue(0).ue(0).u(1, 0).u(1, 0).ue(0); // ids, CAVLC, no slice groups.
                pps.ue(0).ue(0).u(1, 0).u(2, 0).ue(0).ue(0).ue(0);
                pps.u(1, 1).u(1, 0).u(1, 0); // deblocking_filter_control_present_flag.
                vec![sps.nal(&[0x67], &[]), pps.nal(&[0x68], &[])]
            }
            Codec::H265 => {
                const VPS: &[u8] = b"\x40\x01\x0c\x01\xff\xff\x01\x60\x00\x00\x03\x00\x90\
                                     \x00\x00\x03\x00\x00\x03\x00\x3f\x2c\x0c\x00\x02\x00\
                                     \x00\x03\x00\x28\x00\x02\x00\x02\x00\x02\x80";
                sps.u(4, 0).u(3, u64::from(SUB_LAYERS) - 1).u(1, 0);
                // profile_tier_level: Main profile, level 3.1, no sub-layer info.
                sps.u(2, 0).u(1, 0).u(5, 1).u(32, 0x6000_0000);
                sps.u(4, 0b1001).u(44, 0).u(8, 93).u(16, 0);
                sps.ue(0).ue(1).ue(64).ue(64).u(1, 0); // id, 4:2:0, 64x64, no cropping.
                sps.ue(0).ue(0).ue(u64::from(self.log2_max_poc_lsb) - 4);
                sps.u(1, 0).ue(15).ue(0).ue(0); // sps_max_dec_pic_buffering_minus1.
                sps.ue(0).ue(3).ue(0).ue(3).ue(0).ue(0); // block sizes.
                sps.u(4, 0).ue(0); // no short-term RPS candidates.
                sps.u(1, 1).ue(0); // long-term references, no candidates.
                sps.u(2, 0).u(1, 0).u(1, 0); // no VUI or extension.
                pps.ue(0).ue(0).u(1, 0).u(1, 0).u(3, 0); // ids, no extra slice header bits.
                pps.u(2, 0).ue(0).ue(0).ue(0).u(2, 0).u(1, 0);
                pps.ue(0).ue(0).u(4, 0).u(2, 0); // no tiles or WPP.
                pps.u(1, 0).u(1, 0).u(1, 0).u(1, 0).ue(0).u(1, 0).u(1, 0);
                vec![
                    VPS.to_vec(),
                    sps.nal(&[0x42, 0x01], &[]),
                    pps.nal(&[0x44, 0x01], &[]),
                ]
            }
        }
    }

    fn parameters(&self) -> VideoParameters {
        let mut a = match self.codec {
            Codec::H264 => Box::new(retina::codec::h264::Analyzer::<usize>::new())
                as Box<dyn NalAnalyzer<usize>>,
            Codec::H265 => Box::new(retina::codec::h265::Analyzer::<usize>::new()),
        };
        // They take effect with the first picture.
        let mut nals = self.parameter_sets();
        let op = Op::new(&mut Cursor(&[]));
        nals.extend(Encoder::new(*self).encode(0, &op).unwrap().nals);
        let mut checker = DepsChecker::default();
        let mut recorder = Recorder::new(&mut checker, 0);
        analyze(&mut *a, &nals, false, 0, &mut recorder);
        a.parameters().expect("complete parameter sets").clone()
    }

    fn analyzer(
        &self,
        parameters: &VideoParameters,
        first_seq: Option<u64>,
    ) -> Box<dyn NalAnalyzer<usize>> {
        match self.codec {
            Codec::H264 => {
                let a = retina::codec::h264::Analyzer::with_parameters(parameters).unwrap();
                Box::new(match first_seq {
                    Some(s) => a.with_first_seq(s),
                    None => a,
                })
            }
            Codec::H265 => {
                let a = retina::codec::h265::Analyzer::with_parameters(parameters).unwrap();
                Box::new(match first_seq {
                    Some(s) => a.with_first_seq(s),
                    None => a,
                })
            }
        }
    }
}

/// An input record: a frame to encode, and what becomes of it.
struct Op {
    /// `% 8` picks the frame's [`Kind`].
    kind: u8,

    /// Bits 0–1: H.265 sub-layer. 2: not a (sub-layer) reference. 3: prefer
    /// long-term references. 4: always send `delta_poc_msb_cycle_lt`. 5: two
    /// slices. 6: fill a gap in the picture order. 7: stream the frame's NALs in
    /// pieces.
    flags: u8,

    /// Picks the picture order count.
    poc: u8,

    /// Bit `i`, inverted for the first, says to reference the `i`th newest
    /// picture held, if allowed.
    refs: u16,

    /// Bit `i` says to discard the `i`th newest picture held.
    discard: u16,

    /// Picks the frame's [`Fate`].
    fate: u8,

    /// What to do for the tracker's destination.
    dest: u8,

    /// What to do for the packetizer's: bit 7 to plan, bit 6 to flush, bit 5
    /// for congestion after the number of payloads in bits 0–4.
    packetizer: u8,

    /// The size of each slice's body.
    body: u8,
}

impl Op {
    fn new(c: &mut Cursor<'_>) -> Self {
        Op {
            kind: c.u8(),
            flags: c.u8(),
            poc: c.u8(),
            refs: c.u16() ^ 1,
            discard: c.u16(),
            fate: c.u8(),
            dest: c.u8(),
            packetizer: c.u8(),
            body: c.u8(),
        }
    }

    fn flag(&self, bit: u8) -> bool {
        self.flags >> bit & 1 != 0
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Kind {
    /// An IDR picture.
    Idr {
        radl: bool,
    },

    /// A CRA picture, or for H.264 an I picture with a recovery point SEI.
    Open,

    /// A CRA picture after an end of sequence NAL unit (H.265 only).
    OpenAfterEos,

    /// A BLA picture, or for H.264 as `Open` but with `broken_link_flag`.
    Bla,

    /// A leading picture that may reference the previous GOP (H.265 RASL).
    Rasl,

    /// A leading picture that doesn't (H.265 RADL).
    Radl,
    Trailing,
}

impl Kind {
    fn is_random_access_point(self) -> bool {
        matches!(self, Kind::Idr { .. }) || self.is_open()
    }

    fn is_open(self) -> bool {
        matches!(self, Kind::Open | Kind::OpenAfterEos | Kind::Bla)
    }

    /// Returns true if the RASL pictures that follow can't be decoded
    /// correctly. (H.265 decoders discard them, and restart the picture order
    /// count.)
    fn is_splice(self) -> bool {
        matches!(self, Kind::OpenAfterEos | Kind::Bla)
    }

    fn is_leading(self) -> bool {
        matches!(self, Kind::Rasl | Kind::Radl)
    }
}

/// A frame as encoded.
struct Frame {
    kind: Kind,
    nals: Vec<Vec<u8>>,

    /// True unless it reached Retina without its first slice.
    whole: bool,

    /// True if it can't be decoded, whatever was sent: a RASL picture of a
    /// splice or (H.265) of the first picture Retina sees.
    discarded: bool,

    /// The frames it references, as indices.
    refs: Vec<usize>,

    /// What Retina made of it, if it wasn't lost.
    seen: Option<Seen>,

    /// True if Retina should know this frame's references exactly, and
    /// likewise for each of those.
    clean: bool,
}

#[derive(Copy, Clone)]
struct Seen {
    deps: FrameDeps,
    is_random_access_point: bool,
    is_disposable: bool,
    is_usable: bool,
}

impl Frame {
    fn bytes(&self) -> usize {
        self.nals.iter().map(|n| n.len() + 4).sum()
    }

    /// Returns the frame as 4-byte length-prefixed NAL units.
    fn mp4(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.bytes());
        for n in &self.nals {
            out.extend_from_slice(&u32::try_from(n.len()).unwrap().to_be_bytes());
            out.extend_from_slice(n);
        }
        out
    }
}

/// A picture the encoder holds.
#[derive(Copy, Clone, Debug)]
struct Pic {
    frame: usize,
    poc: i32,
    kind: Kind,
    temporal_id: u8,
    sub_layer_non_ref: bool,
    long_term: bool,
}

/// A held picture's use by the current one.
struct Entry {
    pic: Pic,
    used: bool,

    /// `DeltaPocMsbCycleLt`, for a long-term reference.
    cycle: i32,
}

struct Encoder {
    config: StreamConfig,

    /// Pictures later ones may reference, newest first.
    held: Vec<Pic>,

    /// The latest random access point.
    rap: Option<Pic>,

    /// The picture order count of the last picture before `rap` in output order.
    rap_floor: i32,

    /// True if no trailing picture has followed `rap`.
    leading_allowed: bool,

    max_poc: i32,

    /// Picture order counts used since `rap`, inclusive.
    used_pocs: HashSet<i32>,

    /// The picture order count `slice_pic_order_cnt_lsb` is relative to: that
    /// of `prevTid0Pic` (H.265) or the previous reference picture (H.264).
    anchor_poc: i32,

    /// `setOfPrevPocVals` (H.265 section 7.4.7.1), which decides when
    /// long-term references need `delta_poc_msb_cycle_lt`.
    recent_pocs: Vec<i32>,
}

impl Encoder {
    fn new(config: StreamConfig) -> Self {
        Self {
            config,
            held: Vec::new(),
            rap: None,
            rap_floor: 0,
            leading_allowed: false,
            max_poc: 0,
            used_pocs: HashSet::new(),
            anchor_poc: 0,
            recent_pocs: Vec::new(),
        }
    }

    fn max_lsb(&self) -> i32 {
        1 << self.config.log2_max_poc_lsb
    }

    /// Encodes frame `frame`, or returns `None` if its POC can't be coded.
    fn encode(&mut self, frame: usize, op: &Op) -> Option<Frame> {
        let h265 = matches!(self.config.codec, Codec::H265);
        let mut kind = match (op.kind % 8, self.rap) {
            (_, None) | (0, _) => Kind::Idr {
                radl: h265 && op.kind & 8 != 0,
            },
            (1, _) => match op.kind >> 4 & 3 {
                1 => Kind::Bla,
                2 if h265 => Kind::OpenAfterEos,
                _ => Kind::Open,
            },
            (2 | 3, Some(rap)) if self.leading_allowed && rap.kind.is_open() => {
                if h265 && op.kind & 8 != 0 {
                    Kind::Radl
                } else {
                    Kind::Rasl
                }
            }
            (2 | 3, _) if self.leading_allowed => Kind::Radl,
            _ => Kind::Trailing,
        };
        let mut poc = 0;
        if kind.is_leading() {
            let rap = self.rap.expect("leading_allowed implies rap");
            let free: Vec<i32> = (self.rap_floor + 1..rap.poc)
                .filter(|p| !self.used_pocs.contains(p))
                .collect();
            match free.len() {
                0 => kind = Kind::Trailing,
                n => poc = free[usize::from(op.poc) % n],
            }
        }
        match kind {
            Kind::Idr { .. } | Kind::Rasl | Kind::Radl => {}
            Kind::Open | Kind::OpenAfterEos | Kind::Bla => {
                poc = self.max_poc + 1 + i32::from(op.poc % 8);
            }
            Kind::Trailing => {
                let rap = self.rap.expect("trailing implies rap");
                poc = (rap.poc + 1..self.max_poc)
                    .rev()
                    .find(|p| op.flag(6) && !self.used_pocs.contains(p))
                    .unwrap_or(self.max_poc + 1 + i32::from(op.poc % 4));
            }
        }
        let max_lsb = self.max_lsb();
        let lsb = poc & (max_lsb - 1);
        if h265 && kind.is_splice() {
            // Renumber the pictures before it, as its RASL pictures' slice
            // segment headers do.
            for p in self.held.iter_mut().chain(&mut self.rap) {
                p.poc -= poc - lsb;
            }
            self.max_poc -= poc - lsb;
            poc = lsb;
        } else if !matches!(kind, Kind::Idr { .. }) && (poc - self.anchor_poc).abs() >= max_lsb / 2
        {
            return None;
        }
        let temporal_id = if h265 && !kind.is_random_access_point() {
            op.flags % 4 % SUB_LAYERS
        } else {
            0
        };
        let non_ref = !kind.is_random_access_point() && op.flag(2);

        // Discard pictures no later one may reference.
        match (kind, self.rap) {
            (Kind::Idr { .. }, _) => self.held.clear(),
            // At an open GOP's start, leading pictures may still reference the
            // previous GOP; at its first trailing picture, none may.
            (k, Some(rap)) if !k.is_leading() => self
                .held
                .retain(|p| p.frame >= rap.frame && p.poc >= rap.poc),
            _ => {}
        }
        let mut num_used = 0;
        let mut entries = Vec::new();
        for (i, pic) in std::mem::take(&mut self.held).into_iter().enumerate() {
            if op.discard >> i & 1 != 0 {
                continue;
            }
            let allowed = !kind.is_random_access_point()
                && pic.temporal_id <= temporal_id
                && !(pic.sub_layer_non_ref && pic.temporal_id == temporal_id)
                && match kind {
                    Kind::Radl => {
                        pic.kind == Kind::Radl || Some(pic.frame) == self.rap.map(|r| r.frame)
                    }
                    _ => true,
                };
            let used = allowed && op.refs >> i & 1 != 0 && num_used < 8;
            let mut e = Entry {
                pic,
                used,
                cycle: ((poc - lsb) - (pic.poc & !(max_lsb - 1))) / max_lsb,
            };
            if h265 && (pic.long_term || (op.flag(3) && i % 2 == 0)) {
                e.pic.long_term = e.cycle >= 0;
                if pic.long_term && !e.pic.long_term {
                    continue; // it can't be short-term again.
                }
            }
            num_used += usize::from(used);
            entries.push(e);
        }

        let nals = self.write(kind, poc, temporal_id, non_ref, &entries, op, frame);

        // Update state.
        self.held = entries.iter().map(|e| e.pic).collect();
        let pic = Pic {
            frame,
            poc,
            kind,
            temporal_id,
            sub_layer_non_ref: non_ref,
            long_term: false,
        };
        let is_anchor = temporal_id == 0 && !non_ref && !(h265 && kind.is_leading());
        if is_anchor {
            self.anchor_poc = poc;
            self.recent_pocs = entries.iter().map(|e| e.pic.poc).collect();
        }
        self.recent_pocs.push(poc);
        match kind {
            Kind::Idr { .. } | Kind::Open | Kind::OpenAfterEos | Kind::Bla => {
                self.rap_floor = if kind.is_open() { self.max_poc } else { -6 };
                self.leading_allowed = kind != Kind::Idr { radl: false };
                self.max_poc = poc;
                self.rap = Some(pic);
                self.used_pocs.clear();
            }
            Kind::Trailing => {
                self.leading_allowed = false;
                self.max_poc = self.max_poc.max(poc);
            }
            Kind::Rasl | Kind::Radl => {}
        }
        self.used_pocs.insert(poc);
        if !non_ref || (h265 && temporal_id < SUB_LAYERS - 1) {
            self.held.insert(0, pic);
        }
        self.held.truncate(if h265 { 15 } else { 4 });
        Some(Frame {
            kind,
            nals,
            whole: true,
            discarded: false,
            refs: entries
                .iter()
                .filter(|e| e.used)
                .map(|e| e.pic.frame)
                .collect(),
            seen: None,
            clean: false,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn write(
        &self,
        kind: Kind,
        poc: i32,
        temporal_id: u8,
        non_ref: bool,
        entries: &[Entry],
        op: &Op,
        frame: usize,
    ) -> Vec<Vec<u8>> {
        // Nothing here needs emulation prevention, so sizes are predictable.
        let mut body: Vec<u8> = (0..4)
            .map(|i| 0x10 | (frame >> (4 * i) & 0xf) as u8)
            .collect();
        body.resize(4 + usize::from(op.body), 0x55);
        let lsb = (poc & (self.max_lsb() - 1)) as u64;
        let slices = 1 + usize::from(op.flag(5));
        let mut nals = Vec::new();
        match self.config.codec {
            Codec::H264 => {
                if kind.is_open() {
                    // Recovery point SEI: recovery_frame_cnt 0, exact_match_flag,
                    // and perhaps broken_link_flag.
                    let flags = if kind.is_splice() { 0xe4 } else { 0xc4 };
                    nals.push(vec![0x06, 0x06, 0x01, flags, 0x80]);
                }
                let is_idr = matches!(kind, Kind::Idr { .. });
                let header = match (is_idr, non_ref) {
                    (true, _) => 0x65,
                    (false, false) => 0x41,
                    (false, true) => 0x01,
                };
                for s in 0..slices {
                    let mut b = Bits::default();
                    // `slice_type` I keeps the header simple; Retina doesn't
                    // take references from it.
                    b.ue(s as u64).ue(7).ue(0).u(4, 0);
                    if is_idr {
                        b.ue(frame as u64 % 2); // idr_pic_id.
                    }
                    b.u(self.config.log2_max_poc_lsb, lsb);
                    if is_idr {
                        b.u(2, 0);
                    } else if !non_ref {
                        b.u(1, 0); // adaptive_ref_pic_marking_mode_flag.
                    }
                    b.ue(0).ue(1); // slice_qp_delta, disable_deblocking_filter_idc.
                    nals.push(b.nal(&[header], &body));
                }
            }
            Codec::H265 => {
                let unit_type = match kind {
                    Kind::Idr { radl: true } => 19,
                    Kind::Idr { radl: false } => 20,
                    Kind::Open | Kind::OpenAfterEos => 21,
                    Kind::Bla => 16, // BLA_W_LP.
                    Kind::Trailing => u8::from(!non_ref),
                    Kind::Radl => 6 + u8::from(!non_ref),
                    Kind::Rasl => 8 + u8::from(!non_ref),
                };
                if kind == Kind::OpenAfterEos {
                    nals.push(vec![36 << 1, 1]);
                }
                for s in 0..slices {
                    let mut b = Bits::default();
                    b.u(1, u64::from(s == 0));
                    if kind.is_random_access_point() {
                        b.u(1, 0); // no_output_of_prior_pics_flag.
                    }
                    b.ue(0);
                    if s == 0 {
                        b.ue(1); // slice_type: P.
                        if !matches!(kind, Kind::Idr { .. }) {
                            self.write_rps(&mut b, poc, lsb, entries, op);
                        }
                    }
                    nals.push(b.nal(&[unit_type << 1, temporal_id + 1], &body));
                }
            }
        }
        nals
    }

    /// Writes an H.265 slice segment header's picture order count and
    /// reference picture set.
    fn write_rps(&self, b: &mut Bits, poc: i32, lsb: u64, entries: &[Entry], op: &Op) {
        b.u(self.config.log2_max_poc_lsb, lsb);
        b.u(1, 0); // short_term_ref_pic_set_sps_flag.
        let mut before: Vec<(i32, bool)> = Vec::new();
        let mut after = Vec::new();
        let mut long_term = Vec::new();
        for e in entries {
            match e.pic.poc - poc {
                _ if e.pic.long_term => long_term.push(e),
                d if d < 0 => before.push((-d, e.used)),
                d => after.push((d, e.used)),
            }
        }
        before.sort_unstable();
        after.sort_unstable();
        b.ue(before.len() as u64).ue(after.len() as u64);
        for set in [&before, &after] {
            let mut prev = 0;
            for &(d, used) in set {
                b.ue((d - prev - 1) as u64).u(1, u64::from(used));
                prev = d;
            }
        }
        long_term.sort_by_key(|e| e.cycle);
        b.ue(long_term.len() as u64);
        let mask = self.max_lsb() - 1;
        let mut cycle = 0;
        for e in long_term {
            let same_lsb = |p: &&i32| **p & mask == e.pic.poc & mask;
            let needs_msb = self.recent_pocs.iter().filter(same_lsb).count() > 1
                || entries.iter().filter(|o| same_lsb(&&o.pic.poc)).count() > 1;
            b.u(self.config.log2_max_poc_lsb, (e.pic.poc & mask) as u64);
            b.u(1, u64::from(e.used));
            if needs_msb || op.flag(4) {
                b.u(1, 1).ue((e.cycle - cycle) as u64);
                cycle = e.cycle;
            } else {
                b.u(1, 0);
            }
        }
    }
}

/// Records the analyzer's events for one access unit.
struct Recorder<'a> {
    checker: &'a mut DepsChecker,
    frame: usize,
    started: Option<FrameDeps>,
    ended: Option<Seen>,
    losses: usize,
}

impl<'a> Recorder<'a> {
    fn new(checker: &'a mut DepsChecker, frame: usize) -> Self {
        Recorder {
            checker,
            frame,
            started: None,
            ended: None,
            losses: 0,
        }
    }
}

impl VideoHandler<usize> for Recorder<'_> {
    fn frame_start(&mut self, fs: &mut VideoFrameStart<'_, usize>) -> Accumulate {
        assert_eq!(*fs.ctx(), self.frame);
        self.checker.frame_start(fs.deps());
        self.started = Some(*fs.deps());
        Accumulate::No
    }

    fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, usize>) {
        assert_eq!(*fe.start_ctx(), self.frame);
        assert_eq!(self.started, Some(*fe.deps()), "deps changed during frame");
        assert!(self.ended.is_none());
        self.ended = Some(Seen {
            deps: *fe.deps(),
            is_random_access_point: fe.is_random_access_point(),
            is_disposable: fe.is_disposable(),
            is_usable: fe.is_usable(),
        });
    }

    fn loss(&mut self, _: &Loss<'_, usize>) {
        self.checker.loss();
        self.losses += 1;
    }
}

/// A destination's decoder: the frames it has decoded correctly.
#[derive(Default)]
struct Decoder(HashSet<usize>);

impl Decoder {
    /// Returns true if `frame` would decode correctly.
    fn can_decode(&self, frame: &Frame) -> bool {
        frame.whole && !frame.discarded && frame.refs.iter().all(|r| self.0.contains(r))
    }

    fn decode(&mut self, i: usize, frame: &Frame) {
        if self.can_decode(frame) {
            self.0.insert(i);
        }
    }
}

/// A destination with its own tracker.
#[derive(Default)]
struct Dest {
    tracker: DecodeTracker,
    decoder: Decoder,
}

impl Dest {
    fn deliver(&mut self, i: usize, frame: &Frame) {
        let deps = &frame.seen.as_ref().unwrap().deps;
        if self.tracker.can_use(deps) {
            assert!(
                self.decoder.can_decode(frame),
                "frame {i} ({:?}, refs {:?}) isn't decodable: {deps:?} {:?}",
                frame.kind,
                frame.refs,
                self.tracker
            );
        }
        self.tracker.delivered(deps);
        self.decoder.decode(i, frame);
    }

    fn forget_references(&mut self) {
        self.tracker.forget_references();
        self.decoder.0.clear();
    }
}

/// Collects a packetizer's payloads, with congestion after `room` of them.
struct Sink {
    payloads: Vec<(i64, bool, Vec<u8>)>,
    room: usize,
    max_payload_size: u16,
    lost: bool,
}

impl PayloadSink for Sink {
    fn payload(&mut self, p: &Payload<'_>) {
        self.room = self.room.saturating_sub(1);
        self.payloads
            .push((p.timestamp().timestamp(), p.mark(), p.data().concat()));
    }

    fn discontinuity(&mut self) {
        self.lost = true;
    }

    fn congested(&self) -> bool {
        self.room == 0
    }

    fn max_payload_size(&self) -> u16 {
        self.max_payload_size
    }
}

/// Collects a receiver's frames, by timestamp.
#[derive(Default)]
struct Receiver {
    cur: Option<(i64, Vec<Vec<u8>>)>,
    frames: Vec<(i64, Vec<Vec<u8>>)>,
}

impl VideoHandler<()> for Receiver {
    fn frame_start(&mut self, fs: &mut VideoFrameStart<'_, ()>) -> Accumulate {
        self.cur = Some((fs.timestamp().timestamp(), Vec::new()));
        Accumulate::No
    }

    fn data(&mut self, data: &VideoData<'_>) {
        let nals = &mut self.cur.as_mut().unwrap().1;
        if data.position.is_first() {
            nals.push(Vec::new());
        }
        for d in data.data {
            nals.last_mut().unwrap().extend_from_slice(d);
        }
    }

    fn frame_end(&mut self, _: &mut VideoFrameEnd<'_, ()>) {
        self.frames.extend(self.cur.take());
    }

    fn loss(&mut self, _: &Loss<'_, ()>) {
        self.cur = None;
    }
}

/// A destination sent frames through a packetizer.
struct PacketizerDest {
    packetizer: VideoPacketizer,
    sink: Sink,
    dest: Dest, // its tracker should match the packetizer's.
    depacketizer: VideoDepacketizer<()>,
    receiver: Receiver,
    buf: MarkBuf,
    next_seq: u16,
}

impl PacketizerDest {
    /// Sends a frame, whole or in chunks, and checks what arrives.
    fn send(&mut self, i: usize, frame: &Frame, chunks: bool, flush: bool) {
        let seen = frame.seen.as_ref().unwrap();
        let expect = self.dest.tracker.can_use(&seen.deps) && !self.sink.congested();
        let info = VideoFrameInfo::new(timestamp(i))
            .with_random_access_point(seen.is_random_access_point)
            .with_disposable(seen.is_disposable)
            .with_deps(seen.deps);
        let (p, sink) = (&mut self.packetizer, &mut self.sink);
        if chunks {
            p.start_frame(info, sink);
            for nal in &frame.nals {
                // The first chunk must have the whole NAL header.
                let (a, b) = nal.split_at((nal.len() / 2).max(2));
                p.push_unit(Position::Start, &[a], sink);
                p.push_unit(Position::End, &[b], sink);
                if flush {
                    p.flush(sink);
                }
            }
            p.end_frame(sink);
        } else {
            p.push_frame(info, FrameFormat::MP4, &frame.mp4(), sink)
                .expect("valid frame");
        }
        let sent = self.packetizer.decode_tracker().last_delivered() == Some(seen.deps.seq());
        if !expect {
            assert!(!sent && self.sink.payloads.is_empty(), "frame {i} sent");
        } else if !sent {
            assert!(self.sink.congested(), "frame {i} dropped for no reason");
        }
        self.receive();
        let mut received = std::mem::take(&mut self.receiver.frames);
        for (_, nals) in &mut received {
            nals.retain(|n| !self.is_filler(n));
        }
        if sent {
            assert_eq!(received, [(i as i64 * 3000, frame.nals.clone())]);
            self.dest.deliver(i, frame);
        } else {
            assert_eq!(received, []);
        }
        assert_eq!(self.packetizer.decode_tracker(), &self.dest.tracker);
    }

    fn is_filler(&self, nal: &[u8]) -> bool {
        match self
            .packetizer
            .parameters()
            .rfc6381_codec()
            .starts_with("avc1")
        {
            true => nal[0] & 0x1f == 12,
            false => nal[0] >> 1 == 38,
        }
    }

    /// Notes that frames were lost upstream.
    fn discontinuity(&mut self) {
        self.packetizer.discontinuity(&mut self.sink);
        self.receive();
        self.dest.forget_references();
        assert_eq!(self.packetizer.decode_tracker(), &self.dest.tracker);
    }

    fn receive(&mut self) {
        for (ts, mark, data) in std::mem::take(&mut self.sink.payloads) {
            let lost = std::mem::take(&mut self.sink.lost);
            self.next_seq = self.next_seq.wrapping_add(u16::from(lost));
            let meta = ReceivedPacketMeta::new(
                (),
                retina::Timestamp::new(ts, CLOCK_RATE, 0).unwrap(),
                96,
                self.next_seq,
                0,
                mark,
                Continuity::from_loss(u16::from(lost)),
            );
            self.next_seq = self.next_seq.wrapping_add(1);
            let pos = self.buf.end();
            self.buf.extend(&data);
            self.buf.advance_unparsed(self.buf.end());
            let pkt = ReceivedPacketRef::new(meta, &self.buf, pos, data.len() as u16);
            self.depacketizer.push(&pkt, &mut self.receiver);
        }
    }
}

const CLOCK_RATE: NonZeroU32 = NonZeroU32::new(90_000).unwrap();

fn timestamp(frame: usize) -> retina::Timestamp {
    retina::Timestamp::new(frame as i64 * 3000, CLOCK_RATE, 0).unwrap()
}

/// Supplies `nals` as an access unit.
fn analyze(
    a: &mut dyn NalAnalyzer<usize>,
    nals: &[Vec<u8>],
    in_pieces: bool,
    header_len: usize,
    h: &mut Recorder<'_>,
) {
    let mut buf = MarkBuf::new(4096);
    let append = |buf: &mut MarkBuf, d: &[u8]| {
        let pos = buf.end();
        buf.extend(d);
        buf.advance_unparsed(buf.end());
        pos
    };
    a.start_au(timestamp(h.frame), h.frame);
    for nal in nals {
        if in_pieces {
            let (header, body) = nal.split_at(header_len);
            a.start_nal(header, &buf, buf.end(), 0).unwrap();
            for piece in body.chunks(3) {
                let pos = append(&mut buf, piece);
                a.extend_nal(&buf, pos, piece.len()).unwrap();
                a.stream(&buf, h);
            }
            a.finish_nal().unwrap();
        } else {
            let pos = append(&mut buf, nal);
            a.push_nal(&buf, pos, nal.len()).unwrap();
        }
    }
    a.finish_au(&buf, &h.frame.clone(), h);
}

pub fn run(data: &[u8]) {
    crate::init_logging();
    let mut c = Cursor(data);
    let config = c.u8();
    let max_payload_size = 16 + u16::from(c.u8());
    let stream = match config & 1 {
        0 => StreamConfig {
            codec: Codec::H264,
            log2_max_poc_lsb: H264_LOG2_MAX_POC_LSB,
        },
        _ => StreamConfig {
            codec: Codec::H265,
            log2_max_poc_lsb: H265_LOG2_MAX_POC_LSB[usize::from(config >> 1 & 3)],
        },
    };
    let h265 = matches!(stream.codec, Codec::H265);
    static PARAMETERS: [OnceLock<VideoParameters>; 5] = [const { OnceLock::new() }; 5];
    let parameters = PARAMETERS[if h265 {
        1 + usize::from(config >> 1 & 3)
    } else {
        0
    }]
    .get_or_init(|| stream.parameters());

    let mut encoder = Encoder::new(stream);
    let mut analyzer = stream.analyzer(parameters, None);
    let mut frames: Vec<Frame> = Vec::new();
    let mut by_seq: BTreeMap<u64, usize> = BTreeMap::new();
    let mut checker = DepsChecker::default();
    let mut forgetful = CatchupIndex::default();
    let mut full = Decoder::default();
    let mut dest = Dest::default();
    let mut pdest = PacketizerDest {
        packetizer: VideoPacketizer::new(
            parameters,
            VideoPacketizerOptions::default()
                .aggregate(config & 8 != 0)
                .parameter_set_insertion(match config & 16 {
                    0 => ParameterSetInsertion::Never,
                    _ => ParameterSetInsertion::EachKeyFrame,
                }),
        )
        .unwrap(),
        sink: Sink {
            payloads: Vec::new(),
            room: usize::MAX,
            max_payload_size,
            lost: false,
        },
        dest: Dest::default(),
        depacketizer: VideoDepacketizer::new(&parameters.payload_format().unwrap()).unwrap(),
        receiver: Receiver::default(),
        buf: MarkBuf::new(4096),
        next_seq: 0,
    };

    // The first frame since which Retina should know every reference: the
    // latest random access point, if nothing has been lost since.
    let mut clean_from = None;

    // True if the analyzer hasn't seen a picture.
    let mut first = true;

    // True if no decoder can use RASL pictures of the latest whole random
    // access point.
    let mut discard_rasl = false;

    while !c.is_empty() && frames.len() < MAX_FRAMES {
        let op = Op::new(&mut c);
        let i = frames.len();
        let Some(mut frame) = encoder.encode(i, &op) else {
            continue;
        };
        let mut recorder = Recorder::new(&mut checker, i);
        let (mut partial, mut lost) = (false, false);
        match op.fate % 16 {
            10 => {
                let eos = usize::from(frame.kind == Kind::OpenAfterEos);
                partial = frame.nals.len() > 1 + eos;
            }
            11 | 12 => lost = true,
            13 => {
                // A new depacketizer, as on reconnecting.
                let first_seq = recorder.checker.last_seq() + 1;
                analyzer = stream.analyzer(parameters, Some(first_seq));
                clean_from = None;
                first = true;

                // Until its first random access point, it can't know whether
                // the last one was a splice. That's harmless: a RASL picture
                // it calls decodable references nothing, or others like it.
                discard_rasl = false;
            }
            14 => dest.forget_references(),
            _ => {}
        }
        if partial || lost {
            analyzer.discontinuity(&i, &mut recorder);
            assert_eq!(recorder.losses, 1);
            recorder.losses = 0;
            pdest.discontinuity();
            clean_from = None;
        }
        if lost {
            frames.push(frame);
            continue;
        }
        if partial {
            frame.nals.drain(..frame.nals.len() - 1);
            frame.whole = false;
        }
        analyze(
            &mut *analyzer,
            &frame.nals,
            op.flag(7),
            if h265 { 2 } else { 1 },
            &mut recorder,
        );
        assert_eq!(recorder.losses, 0, "valid frame {i} rejected");
        let bytes = frame.bytes();
        let seen = recorder.ended.take().expect("valid frame is reported");
        let deps = seen.deps;
        frame.seen = Some(seen);
        frames.push(frame);
        by_seq.insert(deps.seq(), i);
        let frame = &frames[i];
        if frame.whole && frame.kind.is_random_access_point() {
            clean_from = Some(i);
            discard_rasl = frame.kind.is_splice() || (h265 && first);
        }
        first = false;
        frames[i].discarded = discard_rasl && frames[i].kind == Kind::Rasl;
        let frame = &frames[i];
        // True if Retina should know exactly what this frame needs. (For
        // H.264, it assumes leading pictures need the previous GOP.)
        let clean = frame.whole
            && (h265 || frame.kind != Kind::Rasl)
            && clean_from
                .is_some_and(|c| i >= c && frame.refs.iter().all(|&r| r >= c && frames[r].clean));
        frames[i].clean = clean;
        let frame = &frames[i];

        // The destination sent every frame.
        let usable = checker.full().can_use(&deps);
        assert!(!usable || full.can_decode(frame), "frame {i}: {deps:?}");
        assert!(!seen.is_usable || full.can_decode(frame), "frame {i}");
        assert!(
            usable || !clean || !full.can_decode(frame),
            "frame {i} should be decodable: {deps:?}"
        );
        full.decode(i, frame);

        // The destination with its own tracker. (Before `checker.frame_end`
        // adds this frame to the index, as a sender plans as a frame starts.)
        let plan = |t: &DecodeTracker| {
            let plan = checker.check_plan(t).map(|(p, _)| p);
            let other = forgetful.plan(t);
            assert!(other.is_none() || other == plan, "{other:?} vs {plan:?}");
            plan.map_or(Vec::new(), |p| p.seqs().iter().map(|s| by_seq[s]).collect())
        };
        let action = op.dest % 8;
        if action >= 5 {
            for j in plan(&dest.tracker) {
                assert!(dest.tracker.can_use(&frames[j].seen.unwrap().deps));
                dest.deliver(j, &frames[j]);
            }
        }
        let can_use = dest.tracker.can_use(&deps);
        if can_use {
            assert!(dest.decoder.can_decode(frame), "frame {i}: {deps:?}");
        } else if h265 && clean {
            assert!(!dest.decoder.can_decode(frame), "frame {i}: {deps:?}");
        }
        if action == 0 || (action != 1 && action != 2 && can_use) {
            dest.deliver(i, frame);
        }

        // The destination with a packetizer.
        pdest.sink.room = match op.packetizer & 0x20 {
            0 => usize::MAX,
            _ => usize::from(op.packetizer & 0x1f),
        };
        if op.packetizer & 0x80 != 0 {
            for j in plan(pdest.packetizer.decode_tracker()) {
                pdest.send(j, &frames[j], false, false);
            }
        }
        pdest.send(i, frame, op.flag(7), op.packetizer & 0x40 != 0);

        checker.frame_end(&deps, bytes);
        let _ = forgetful.push(&deps, bytes);
        if op.fate % 16 == 15 {
            let n = forgetful.retained().count();
            let s = forgetful.retained().nth(usize::from(op.fate / 16) % n);
            forgetful.forget(s.unwrap());
        }
    }
}
