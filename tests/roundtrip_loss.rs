// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Property tests of packetize → depacketize round trips, as in the
//! `roundtrip_h264` and `roundtrip_h265` fuzz targets, but of whole streams,
//! with packets lost.
//!
//! A stream of reference frames is packetized with an arbitrary maximum
//! payload size, aggregation, and parameter set insertion; arbitrary packets
//! are dropped; and the rest are depacketized. Then:
//!
//! *   Each packet following a gap in sequence numbers reports that loss
//!     before anything else.
//! *   Each frame emitted is one of the reference frames, in order, less some
//!     of its first NAL units (whose packets were lost before it). If it's
//!     reported decodable, those are all non-VCL (as with a lost SEI), and so
//!     are the units missing from each reference frame since the last random
//!     access point that isn't disposable.
//! *   Each reference frame whose packets all arrived is emitted whole. If
//!     all packets from the last random access point through it arrived, it's
//!     decodable.
//! *   Without loss, the frames emitted are exactly the reference frames,
//!     decodable from the first random access point.

#![cfg(any(feature = "h264", feature = "h265"))]

mod common;

use std::collections::HashMap;
use std::num::NonZeroU32;

use common::{Feeder, Pkt, Recorder};
use proptest::prelude::*;
use retina::codec::{
    Accumulate, FrameFormat, Loss, LossReason, ParameterSetInsertion, VideoData, VideoDepacketizer,
    VideoFrameEnd, VideoFrameInfo, VideoFrameStart, VideoHandler, VideoPacketizer,
    VideoPacketizerOptions,
};
use retina::rtp::{Sender, SenderOptions};

#[derive(Clone, Debug)]
struct RefFrame {
    rtp_timestamp: u32,
    is_random_access_point: bool,
    is_disposable: bool,
    nals: Vec<Vec<u8>>,
}

#[derive(Debug)]
enum Event {
    Frame {
        rtp_timestamp: u32,
        is_usable: bool,
        nals: Vec<Vec<u8>>,
    },
    Loss(LossReason),
}

/// Records events, assembling each frame's NAL units from streamed `data`.
#[derive(Default)]
struct Recording {
    events: Vec<Event>,
    cur: Option<(u32, Vec<Vec<u8>>)>,
}

impl VideoHandler<()> for Recording {
    fn frame_start(&mut self, fs: &mut VideoFrameStart<'_, ()>) -> Accumulate {
        assert!(self.cur.is_none());
        self.cur = Some((fs.timestamp().timestamp() as u32, Vec::new()));
        Accumulate::No
    }

    fn data(&mut self, data: &VideoData<'_>) {
        let nals = &mut self.cur.as_mut().unwrap().1;
        if data.position.is_first() {
            nals.push(Vec::new());
        }
        let nal = nals.last_mut().unwrap();
        for d in data.data {
            nal.extend_from_slice(d);
        }
    }

    fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, ()>) {
        let (rtp_timestamp, nals) = self.cur.take().unwrap();
        self.events.push(Event::Frame {
            rtp_timestamp,
            is_usable: fe.is_usable(),
            nals,
        });
    }

    fn loss(&mut self, loss: &Loss<'_, ()>) {
        self.cur = None;
        self.events.push(Event::Loss(loss.reason().clone()));
    }
}

#[derive(Debug)]
struct Options {
    max_payload_size: u16,
    aggregate: bool,
    insertion: ParameterSetInsertion,
}

fn options(min_payload_size: u16) -> impl Strategy<Value = Options> {
    (
        prop_oneof![
            1 => min_payload_size..64,
            2 => 64u16..1500,
            1 => Just(1400u16),
            1 => Just(u16::MAX - 12),
        ],
        any::<bool>(),
        prop_oneof![
            Just(ParameterSetInsertion::Never),
            Just(ParameterSetInsertion::EachKeyFrame)
        ],
    )
        .prop_map(|(max_payload_size, aggregate, insertion)| Options {
            max_payload_size,
            aggregate,
            insertion,
        })
}

/// Which packets to drop, by index; packets past the end aren't dropped.
fn drops() -> impl Strategy<Value = Vec<bool>> {
    prop_oneof![
        1 => Just(Vec::new()),
        3 => prop_oneof![Just(0.005), Just(0.03), Just(0.2)]
            .prop_flat_map(|p| prop::collection::vec(prop::bool::weighted(p), 0..1000)),
    ]
}

fn run(
    format: &retina::codec::PayloadFormat,
    is_vcl: fn(&[u8]) -> bool,
    reference: &[RefFrame],
    options: &Options,
    drops: &[bool],
) {
    let d = VideoDepacketizer::<()>::new(format).unwrap();
    let mut p = VideoPacketizer::new(
        d.parameters().unwrap(),
        VideoPacketizerOptions::default()
            .parameter_set_insertion(options.insertion)
            .aggregate(options.aggregate),
    )
    .unwrap();
    let mut sender = Sender::new(
        96,
        SenderOptions::default()
            .ssrc(1)
            .initial_sequence_number(65_000)
            .timestamp_offset(0)
            .max_payload_size(options.max_payload_size),
    );
    let mut pkts: Vec<Pkt> = Vec::new();
    let mut frame_pkts = Vec::new(); // the range of `pkts` of each frame.
    for f in reference {
        let mut data = Vec::new();
        for nal in &f.nals {
            data.extend_from_slice(&u32::try_from(nal.len()).unwrap().to_be_bytes());
            data.extend_from_slice(nal);
        }
        let start = pkts.len();
        p.push_frame(
            VideoFrameInfo::new(
                retina::Timestamp::new(
                    i64::from(f.rtp_timestamp),
                    NonZeroU32::new(90_000).unwrap(),
                    0,
                )
                .unwrap(),
            )
            .with_random_access_point(f.is_random_access_point)
            .with_disposable(f.is_disposable),
            FrameFormat::MP4,
            &data,
            &mut Recorder::new(&mut sender, &mut pkts),
        )
        .unwrap();
        frame_pkts.push(start..pkts.len());
    }

    let dropped = |i: usize| drops.get(i).copied().unwrap_or(false);
    let mut d = VideoDepacketizer::<()>::new(format).unwrap();
    let mut rec = Recording::default();
    let mut feeder = Feeder::new();
    let mut prev_seq = None;
    for (i, pkt) in pkts.iter().enumerate() {
        if dropped(i) {
            continue;
        }
        let before = rec.events.len();
        let header = feeder.push(&pkt.raw, &mut d, &mut rec);
        let lost = prev_seq.map_or(0, |s: u16| header.sequence_number().wrapping_sub(s) - 1);
        prev_seq = Some(header.sequence_number());
        if lost > 0 {
            match rec.events.get(before) {
                Some(Event::Loss(LossReason::PacketLoss { packets, .. })) => {
                    assert_eq!(*packets, lost)
                }
                e => panic!("packet {i} after {lost} lost: {e:?}"),
            }
        }
    }

    let by_ts: HashMap<u32, usize> = reference
        .iter()
        .enumerate()
        .map(|(i, f)| (f.rtp_timestamp, i))
        .collect();
    let any_dropped = (0..pkts.len()).any(dropped);

    // `emitted[i]` is the number of units of reference frame `i` emitted, if
    // any, and if the frame was reported decodable.
    let mut emitted: Vec<Option<(usize, bool)>> = vec![None; reference.len()];
    let mut last = None;
    for e in &rec.events {
        let Event::Frame {
            rtp_timestamp,
            is_usable,
            nals,
        } = e
        else {
            continue;
        };
        let i = by_ts[rtp_timestamp];
        assert!(last.is_none_or(|l| l < i), "frame {i} after {last:?}");
        last = Some(i);
        let r = &reference[i];
        assert!(
            r.nals.ends_with(nals),
            "frame {i} isn't a suffix of the reference"
        );
        let missing = &r.nals[..r.nals.len() - nals.len()];
        if *is_usable {
            assert!(
                !missing.iter().any(|n| is_vcl(n)),
                "frame {i} decodable but missing VCL units"
            );
        }
        emitted[i] = Some((nals.len(), *is_usable));
    }

    let intact = |j: usize| {
        emitted[j].is_some_and(|(n, _)| {
            let r = &reference[j];
            !r.nals[..r.nals.len() - n].iter().any(|n| is_vcl(n))
        })
    };
    let all_received = |range: std::ops::Range<usize>| !range.into_iter().any(dropped);
    let mut last_rap = None;
    for (i, r) in reference.iter().enumerate() {
        if r.is_random_access_point {
            last_rap = Some(i);
        }
        if all_received(frame_pkts[i].clone()) {
            assert_eq!(
                emitted[i].map(|e| e.0),
                Some(r.nals.len()),
                "frame {i} arrived whole"
            );
            if let Some(rap) = last_rap
                && all_received(frame_pkts[rap].start..frame_pkts[i].end)
            {
                assert_eq!(emitted[i].map(|e| e.1), Some(true), "frame {i} decodable");
            }
        }
        if emitted[i].is_some_and(|e| e.1) && !r.is_random_access_point {
            let rap = last_rap.unwrap_or_else(|| panic!("frame {i} decodable before any RAP"));
            for (j, f) in reference.iter().enumerate().take(i).skip(rap) {
                assert!(
                    f.is_disposable || intact(j),
                    "frame {i} decodable without frame {j}"
                );
            }
        }
        if !any_dropped {
            assert_eq!(
                emitted[i],
                Some((r.nals.len(), last_rap.is_some())),
                "frame {i} without loss"
            );
        }
    }
}

/// Synthetic streams: random access points, referenced pictures, and
/// disposable ones, each but the first referencing the latest referenced
/// picture. Each has an optional SEI, then one to three slices. Slice headers
/// are valid for the parameters through what the analyzers parse (just
/// whether each slice starts its picture, for H.264); the rest is random.
mod synth {
    use super::*;

    #[derive(Clone, Debug)]
    pub struct Choice {
        kind: u8,
        sei: Option<Vec<u8>>,
        slices: Vec<Vec<u8>>,
    }

    pub fn choice() -> impl Strategy<Value = Choice> {
        let body = prop_oneof![
            3 => prop::collection::vec(any::<u8>(), 4..40),
            1 => prop::collection::vec(any::<u8>(), 40..5000),
        ];
        (
            any::<u8>(),
            prop::option::weighted(0.3, prop::collection::vec(any::<u8>(), 1..40)),
            prop::collection::vec(body, 1..4),
        )
            .prop_map(|(kind, sei, slices)| Choice { kind, sei, slices })
    }

    /// Appends `v` as `ue(v)`.
    fn ue(bits: &mut Vec<bool>, v: u32) {
        let v = v + 1;
        let n = 32 - v.leading_zeros();
        bits.extend(std::iter::repeat_n(false, n as usize - 1));
        bits.extend((0..n).rev().map(|i| v >> i & 1 == 1));
    }

    /// Returns `nal` with emulation prevention bytes, and a final byte added
    /// if needed so it doesn't end with zero, as the syntax requires.
    fn escape(nal: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(nal.len() + 1);
        let mut zeros = 0;
        for &b in nal {
            if zeros >= 2 && b <= 3 {
                out.push(3);
                zeros = 0;
            }
            out.push(b);
            zeros = if b == 0 { zeros + 1 } else { 0 };
        }
        if out.last() == Some(&0) {
            out.push(0x80);
        }
        out
    }

    /// Returns a NAL with the given header, `bits`, then `body`.
    fn nal(header: &[u8], bits: &[bool], body: &[u8]) -> Vec<u8> {
        let mut nal = header.to_vec();
        nal.extend_from_slice(body);
        for (bit, &b) in (8 * header.len()..).zip(bits) {
            if bit / 8 == nal.len() {
                nal.push(0);
            }
            let mask = 0x80 >> (bit % 8);
            nal[bit / 8] = (nal[bit / 8] & !mask) | if b { mask } else { 0 };
        }
        escape(&nal)
    }

    #[derive(Copy, Clone, Eq, PartialEq)]
    #[allow(dead_code)] // with only one of the `h264` and `h265` features.
    pub enum Codec {
        H264,
        H265,
    }

    pub fn build(codec: Codec, choices: &[Choice]) -> Vec<RefFrame> {
        let mut poc = 0u32;
        let mut last_ref_poc = None;
        choices
            .iter()
            .enumerate()
            .map(|(i, c)| {
                let is_idr = c.kind % 8 == 0;
                let is_disposable = !is_idr && c.kind & 0x10 != 0;
                poc = if is_idr { 0 } else { poc + 1 };
                let mut nals = Vec::new();
                if let Some(sei) = &c.sei {
                    let header: &[u8] = match codec {
                        Codec::H264 => &[0x06],
                        Codec::H265 => &[39 << 1, 0x01], // PREFIX_SEI_NUT
                    };
                    nals.push(nal(header, &[], sei));
                }
                for (s, body) in c.slices.iter().enumerate() {
                    let mut bits = Vec::new();
                    let header = match codec {
                        Codec::H264 => {
                            // `first_mb_in_slice`, `slice_type` (I or P),
                            // `pic_parameter_set_id`.
                            ue(&mut bits, if s == 0 { 0 } else { 1 + c.kind as u32 % 4 });
                            ue(&mut bits, if is_idr { 7 } else { 5 });
                            ue(&mut bits, 0);
                            match (is_idr, is_disposable) {
                                (true, _) => vec![0x65],      // IDR, nal_ref_idc 3
                                (false, false) => vec![0x41], // non-IDR, nal_ref_idc 2
                                (false, true) => vec![0x01],  // non-IDR, nal_ref_idc 0
                            }
                        }
                        Codec::H265 => {
                            // Through the references (no extra slice header
                            // bits, 16-bit POC LSBs, no candidate short-term
                            // RPSs, long-term references).
                            bits.push(s == 0); // first_slice_segment_in_pic_flag
                            if s == 0 {
                                if is_idr {
                                    bits.push(false); // no_output_of_prior_pics_flag
                                }
                                ue(&mut bits, 0); // slice_pic_parameter_set_id
                                ue(&mut bits, 2); // slice_type: I
                                if !is_idr {
                                    bits.extend((0..16).rev().map(|b| poc >> b & 1 == 1));
                                    bits.push(false); // short_term_ref_pic_set_sps_flag
                                    if let Some(r) = last_ref_poc {
                                        ue(&mut bits, 1); // num_negative_pics
                                        ue(&mut bits, 0); // num_positive_pics
                                        ue(&mut bits, poc - r - 1); // delta_poc_s0_minus1
                                        bits.push(true); // used_by_curr_pic_s0_flag
                                    } else {
                                        ue(&mut bits, 0);
                                        ue(&mut bits, 0);
                                    }
                                    ue(&mut bits, 0); // num_long_term_pics
                                }
                            }
                            let nal_type = match (is_idr, is_disposable) {
                                (true, _) => 19,     // IDR_W_RADL
                                (false, false) => 1, // TRAIL_R
                                (false, true) => 0,  // TRAIL_N
                            };
                            vec![nal_type << 1, 0x01]
                        }
                    };
                    nals.push(nal(&header, &bits, body));
                }
                if is_idr {
                    last_ref_poc = Some(0);
                } else if !is_disposable {
                    last_ref_poc = Some(poc);
                }
                RefFrame {
                    rtp_timestamp: 3000 * i as u32,
                    is_random_access_point: is_idr,
                    is_disposable,
                    nals,
                }
            })
            .collect()
    }
}

#[cfg(feature = "h264")]
mod h264 {
    use super::*;
    use std::sync::LazyLock;

    // See `benches/depacketize.rs`. Big Buck Bunny is (c) copyright 2008,
    // Blender Foundation, licensed via Creative Commons Attribution 3.0.
    const BUNNY: &[u8] = include_bytes!("../benches/bunny.rtsp");
    const BUNNY_FMTP: &str = "packetization-mode=1;profile-level-id=42C01E;sprop-parameter-sets=Z0LAHtkDxWhAAAADAEAAAAwDxYuS,aMuMsg==";

    fn format() -> retina::codec::PayloadFormat {
        retina::codec::PayloadFormat::new("video", "h264", 90_000).with_fmtp(BUNNY_FMTP)
    }

    fn is_vcl(nal: &[u8]) -> bool {
        matches!(nal[0] & 0x1f, 1..=5)
    }

    /// The capture's frames: an SEI and IDR, then one slice per frame.
    static BUNNY_FRAMES: LazyLock<Vec<RefFrame>> = LazyLock::new(|| {
        let mut remaining = BUNNY;
        let mut d = VideoDepacketizer::new(&format()).unwrap();
        let mut c = common::Collector::default();
        let mut f = Feeder::new();
        while !remaining.is_empty() {
            assert_eq!(remaining[0], b'$');
            let channel_id = remaining[1];
            let len = u16::from_be_bytes([remaining[2], remaining[3]]);
            let (data, after) = remaining.split_at(4 + usize::from(len));
            remaining = after;
            if channel_id == 2 {
                f.push(&data[4..], &mut d, &mut c);
            }
        }
        assert_eq!(c.losses, 0);
        c.frames
            .into_iter()
            .map(|f| RefFrame {
                rtp_timestamp: f.rtp_timestamp,
                is_random_access_point: f.is_random_access_point,
                is_disposable: false,
                nals: f.nals,
            })
            .collect()
    });

    proptest! {
        /// A window of the capture.
        #[test]
        fn bunny(
            start in 0usize..1000,
            len in 1usize..40,
            options in options(3),
            drops in drops(),
        ) {
            let frames = &BUNNY_FRAMES[..];
            let start = start % frames.len();
            let end = (start + len).min(frames.len());
            run(&format(), is_vcl, &frames[start..end], &options, &drops);
        }

        /// The capture's parameters (`pic_order_cnt_type` 2, 4-bit
        /// `frame_num`) with synthetic frames.
        #[test]
        fn synthetic(
            choices in prop::collection::vec(synth::choice(), 1..40),
            options in options(3),
            drops in drops(),
        ) {
            let frames = synth::build(synth::Codec::H264, &choices);
            run(&format(), is_vcl, &frames, &options, &drops);
        }
    }
}

#[cfg(feature = "h265")]
mod h265 {
    use super::*;

    const FMTP: &str = "sprop-vps=QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA==;sprop-sps=QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE=;sprop-pps=RAHA8saNA7NA";

    fn format() -> retina::codec::PayloadFormat {
        retina::codec::PayloadFormat::new("video", "h265", 90_000).with_fmtp(FMTP)
    }

    fn is_vcl(nal: &[u8]) -> bool {
        nal[0] >> 1 & 0b11_1111 < 32
    }

    proptest! {
        #[test]
        fn synthetic(
            choices in prop::collection::vec(synth::choice(), 1..40),
            options in options(4),
            drops in drops(),
        ) {
            let frames = synth::build(synth::Codec::H265, &choices);
            run(&format(), is_vcl, &frames, &options, &drops);
        }
    }
}
