// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Which input produces which event, using only the public API: each event
//! must fire during the `push` that makes it possible, not a later one, so
//! depacketizing (and repacketizing) adds no latency of its own.
//!
//! Each test pushes RTP packets one at a time and checks the events from
//! each push separately, for both H.264 and H.265 and both
//! [`Accumulate`] modes.

#![cfg(all(feature = "h264", feature = "h265"))]

use std::num::NonZeroU32;

use retina::buf::MarkBuf;
use retina::codec::{
    Accumulate, Loss, PayloadFormat, Position, VideoData, VideoDepacketizer, VideoFrameEnd,
    VideoFrameStart, VideoHandler,
};
use retina::rtp::{Continuity, ReceivedPacketMeta, ReceivedPacketRef};

/// How a codec's RTP payload format builds packets.
struct Codec {
    encoding_name: &'static str,
    fmtp: &'static str,

    /// The NAL header of a random access point's slice (H.264 IDR; H.265
    /// `IDR_W_RADL`).
    idr: &'static [u8],

    /// The NAL header of a non-random access point's slice (H.264 non-IDR
    /// with `nal_ref_idc` 2; H.265 `TRAIL_R`).
    trail: &'static [u8],

    /// A parameter set matching `fmtp`'s, as cameras repeat before each
    /// random access point (H.264 SPS; H.265 VPS).
    parameter_set: &'static [u8],

    /// The first byte of a slice header that starts a picture: H.264
    /// `first_mb_in_slice` = 0 then I `slice_type`; H.265
    /// `first_slice_segment_in_pic_flag` then PPS 0 and I `slice_type`.
    #[cfg_attr(not(feature = "unstable-send"), allow(dead_code))]
    pic_start: &'static [u8],

    /// A filler data NAL, as Retina's packetizer sends to carry the marker
    /// bit after `flush`.
    filler: &'static [u8],

    /// Returns a fragmentation unit (H.264 FU-A; H.265 FU) of a NAL with
    /// header `hdr`.
    fu: fn(hdr: &[u8], start: bool, end: bool, body: &[u8]) -> Vec<u8>,

    /// Returns an aggregation packet (H.264 STAP-A; H.265 AP) of the given NALs.
    ap: fn(nals: &[&[u8]]) -> Vec<u8>,
}

const H264: Codec = Codec {
    encoding_name: "h264",
    fmtp: "packetization-mode=1;profile-level-id=4d002a;\
           sprop-parameter-sets=Z00AKpWoHgCJ+WEAAAMAAQAAAwAyhA==,aO48gA==",
    idr: b"\x65",
    trail: b"\x41",
    pic_start: b"\x88",
    parameter_set:
        b"\x67\x4d\x00\x2a\x95\xa8\x1e\x00\x89\xf9\x61\x00\x00\x03\x00\x01\x00\x00\x03\x00\x32\x84",
    filler: b"\x0c\xff\x80",
    fu: |hdr, start, end, body| {
        let mut out = vec![
            (hdr[0] & 0xe0) | 28,
            (u8::from(start) << 7) | (u8::from(end) << 6) | (hdr[0] & 0x1f),
        ];
        out.extend_from_slice(body);
        out
    },
    ap: |nals| aggregate(&[0x78], nals),
};

const H265: Codec = Codec {
    encoding_name: "h265",
    fmtp: "sprop-vps=QAEMAf//AWAAAAMAsAAAAwAAAwBarAwAAAMABAAAAwAyqA==;\
           sprop-sps=QgEBAWAAAAMAsAAAAwAAAwBaoAWCAeFja5JFL83BQYFBAAADAAEAAAMADKE=;\
           sprop-pps=RAHA8saNA7NA",
    idr: b"\x26\x01",
    trail: b"\x02\x01",
    pic_start: b"\xac",
    // `sprop-vps`.
    parameter_set: b"\x40\x01\x0c\x01\xff\xff\x01\x60\x00\x00\x03\x00\xb0\x00\x00\x03\x00\x00\x03\x00\x5a\xac\x0c\x00\x00\x03\x00\x04\x00\x00\x03\x00\x32\xa8",
    filler: b"\x4c\x01\xff\x80",
    fu: |hdr, start, end, body| {
        let mut out = vec![
            (hdr[0] & 0x81) | (49 << 1),
            hdr[1],
            (u8::from(start) << 7) | (u8::from(end) << 6) | (hdr[0] >> 1 & 0x3f),
        ];
        out.extend_from_slice(body);
        out
    },
    ap: |nals| aggregate(&[48 << 1, 0x01], nals),
};

const CODECS: [&Codec; 2] = [&H264, &H265];

/// Returns an aggregation packet with the given payload header and NALs.
fn aggregate(hdr: &[u8], nals: &[&[u8]]) -> Vec<u8> {
    let mut out = hdr.to_vec();
    for nal in nals {
        out.extend_from_slice(&u16::try_from(nal.len()).unwrap().to_be_bytes());
        out.extend_from_slice(nal);
    }
    out
}

fn cat(a: &[u8], b: &[u8]) -> Vec<u8> {
    [a, b].concat()
}

/// A recorded event.
#[derive(Debug, PartialEq, Eq)]
enum Event {
    Start { random_access_point: bool },
    Data(Position, Vec<u8>),
    End { random_access_point: bool },
    Loss,
}

use Event::{Data, End, Loss as Lost, Start};

/// A packet to push, `(mark, payload)`, with the events it should cause.
type Step<'a> = (bool, &'a [u8], Vec<Event>);

/// Records events, accumulating frames if asked to.
struct Recorder {
    accumulate: Accumulate,
    events: Vec<Event>,
}

impl Recorder {
    fn new(accumulate: Accumulate) -> Self {
        Self {
            accumulate,
            events: Vec::new(),
        }
    }
}

impl VideoHandler<()> for Recorder {
    fn frame_start(&mut self, fs: &mut VideoFrameStart<'_, ()>) -> Accumulate {
        self.events.push(Start {
            random_access_point: fs.is_random_access_point(),
        });
        self.accumulate
    }

    fn data(&mut self, data: &VideoData<'_>) {
        self.events.push(Data(data.position, data.data.concat()));
    }

    fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, ()>) {
        self.events.push(End {
            random_access_point: fe.is_random_access_point(),
        });
    }

    fn loss(&mut self, _loss: &Loss<'_, ()>) {
        self.events.push(Lost);
    }
}

/// Pushes RTP payloads into a depacketizer one at a time.
struct Feeder {
    buf: MarkBuf,
    seq: u16,
    d: VideoDepacketizer<()>,

    /// Packets to report lost before the next one pushed.
    lost: u16,

    /// Header extensions for the next packet pushed.
    #[cfg(feature = "unstable-extensions")]
    extensions: retina::rtp::Extensions,
}

impl Feeder {
    fn new(codec: &Codec) -> Self {
        Self {
            buf: MarkBuf::new(1 << 16),
            seq: 0,
            lost: 0,
            #[cfg(feature = "unstable-extensions")]
            extensions: Default::default(),
            d: VideoDepacketizer::new(
                &PayloadFormat::new("video", codec.encoding_name, 90_000).with_fmtp(codec.fmtp),
            )
            .unwrap(),
        }
    }

    /// Loses `n` packets: skips their sequence numbers, so the next push
    /// reports the loss.
    fn lose(&mut self, n: u16) {
        self.seq = self.seq.wrapping_add(n);
        self.lost += n;
    }

    /// Pushes a packet, returning the events it caused.
    fn push(&mut self, timestamp: i64, mark: bool, payload: &[u8], h: &mut impl VideoHandler<()>) {
        let meta = ReceivedPacketMeta::new(
            (),
            retina::Timestamp::new(timestamp, NonZeroU32::new(90_000).unwrap(), 0).unwrap(),
            96,
            self.seq,
            0x1234,
            mark,
            Continuity::from_loss(std::mem::take(&mut self.lost)),
        );
        #[cfg(feature = "unstable-extensions")]
        let meta = meta.with_extensions(std::mem::take(&mut self.extensions));
        self.seq = self.seq.wrapping_add(1);
        let pos = self.buf.end();
        self.buf.extend(payload);
        self.buf.advance_unparsed(self.buf.end());
        self.d.push(
            &ReceivedPacketRef::new(meta, &self.buf, pos, u16::try_from(payload.len()).unwrap()),
            h,
        );
    }

    /// Pushes a packet into a [`Recorder`], returning the events it caused.
    fn events(
        &mut self,
        timestamp: i64,
        mark: bool,
        payload: &[u8],
        h: &mut Recorder,
    ) -> Vec<Event> {
        self.push(timestamp, mark, payload, h);
        std::mem::take(&mut h.events)
    }
}

/// `frame_end` fires during the push of the packet with the RTP marker bit,
/// however that packet is packetized, rather than waiting for the next
/// access unit's first packet.
#[test]
fn frame_end_on_marker() {
    for codec in CODECS {
        for accumulate in [Accumulate::Yes, Accumulate::No] {
            let ctx = format!("{} {accumulate:?}", codec.encoding_name);
            let slice1 = cat(codec.idr, b"slice 1");
            let slice2 = cat(codec.idr, b"slice 2");
            let slice2_start = cat(codec.idr, b"sli");

            // Each case: the frame's packets after its first, with the
            // events each should cause.
            let fu_start = (codec.fu)(codec.idr, true, false, b"sli");
            let fu_end = (codec.fu)(codec.idr, false, true, b"ce 2");
            let ap = (codec.ap)(&[&slice2]);
            let cases: [(&str, Vec<Step>); 4] = [
                (
                    "single NAL unit",
                    vec![(
                        true,
                        &slice2,
                        vec![
                            Data(Position::Complete, slice2.clone()),
                            End {
                                random_access_point: true,
                            },
                        ],
                    )],
                ),
                (
                    "fragmentation unit",
                    vec![
                        (
                            false,
                            &fu_start,
                            vec![Data(Position::Start, slice2_start.clone())],
                        ),
                        (
                            true,
                            &fu_end,
                            vec![
                                Data(Position::End, b"ce 2".to_vec()),
                                End {
                                    random_access_point: true,
                                },
                            ],
                        ),
                    ],
                ),
                (
                    "aggregation packet",
                    vec![(
                        true,
                        &ap,
                        vec![
                            Data(Position::Complete, slice2.clone()),
                            End {
                                random_access_point: true,
                            },
                        ],
                    )],
                ),
                (
                    "trailing filler",
                    vec![
                        (
                            false,
                            &slice2,
                            vec![Data(Position::Complete, slice2.clone())],
                        ),
                        (
                            true,
                            codec.filler,
                            vec![End {
                                random_access_point: true,
                            }],
                        ),
                    ],
                ),
            ];
            for (name, pkts) in cases {
                let ctx = format!("{ctx}, {name}");
                let mut f = Feeder::new(codec);
                let mut h = Recorder::new(accumulate);
                assert_eq!(
                    f.events(0, false, &slice1, &mut h),
                    [
                        Start {
                            random_access_point: true
                        },
                        Data(Position::Complete, slice1.clone()),
                    ],
                    "{ctx}"
                );
                for (i, (mark, payload, expected)) in pkts.into_iter().enumerate() {
                    assert_eq!(
                        f.events(0, mark, payload, &mut h),
                        expected,
                        "{ctx}, packet {i}"
                    );
                }

                // The next frame starts afresh: nothing of the last is left
                // to deliver.
                let next = cat(codec.trail, b"p");
                assert_eq!(
                    f.events(3000, true, &next, &mut h),
                    [
                        Start {
                            random_access_point: false
                        },
                        Data(Position::Complete, next.clone()),
                        End {
                            random_access_point: false
                        },
                    ],
                    "{ctx}, next frame"
                );
            }
        }
    }
}

/// Without the marker bit, a frame ends when the next access unit's first
/// packet arrives, and only then, even if that packet holds no slice (so the
/// next frame itself can't start yet).
#[test]
fn frame_end_without_marker() {
    for codec in CODECS {
        for accumulate in [Accumulate::Yes, Accumulate::No] {
            let ctx = format!("{} {accumulate:?}", codec.encoding_name);
            let mut f = Feeder::new(codec);
            let mut h = Recorder::new(accumulate);
            let slice1 = cat(codec.idr, b"slice 1");
            let slice2 = cat(codec.idr, b"slice 2");
            assert_eq!(
                f.events(0, false, &slice1, &mut h),
                [
                    Start {
                        random_access_point: true
                    },
                    Data(Position::Complete, slice1.clone()),
                ],
                "{ctx}"
            );
            assert_eq!(
                f.events(0, false, &slice2, &mut h),
                [Data(Position::Complete, slice2.clone())],
                "{ctx}"
            );

            // The next access unit begins with a parameter set: the frame
            // ends now, before the next one's first slice.
            assert_eq!(
                f.events(3000, false, codec.parameter_set, &mut h),
                [End {
                    random_access_point: true
                }],
                "{ctx}"
            );
            let slice3 = cat(codec.idr, b"slice 3");
            assert_eq!(
                f.events(3000, false, &slice3, &mut h),
                [
                    Start {
                        random_access_point: true
                    },
                    Data(Position::Complete, slice3.clone()),
                ],
                "{ctx}"
            );

            // The next access unit begins with a slice's first fragment.
            let fu_start = (codec.fu)(codec.trail, true, false, b"p");
            assert_eq!(
                f.events(6000, false, &fu_start, &mut h),
                [
                    End {
                        random_access_point: true
                    },
                    Start {
                        random_access_point: false
                    },
                    Data(Position::Start, cat(codec.trail, b"p")),
                ],
                "{ctx}"
            );
        }
    }
}

/// With [`Accumulate::No`] (or [`Accumulate::Yes`], which still streams),
/// data events arrive as each packet does: one per fragmentation unit
/// packet, one per NAL of an aggregation packet, not batched at the frame's
/// end.
#[test]
fn cut_through() {
    for codec in CODECS {
        for accumulate in [Accumulate::No, Accumulate::Yes] {
            let ctx = format!("{} {accumulate:?}", codec.encoding_name);
            let mut f = Feeder::new(codec);
            let mut h = Recorder::new(accumulate);
            assert_eq!(
                f.events(
                    0,
                    false,
                    &(codec.fu)(codec.idr, true, false, b"start"),
                    &mut h
                ),
                [
                    Start {
                        random_access_point: true
                    },
                    Data(Position::Start, cat(codec.idr, b"start")),
                ],
                "{ctx}"
            );
            for i in 0..3 {
                let body = format!(" middle {i}");
                assert_eq!(
                    f.events(
                        0,
                        false,
                        &(codec.fu)(codec.idr, false, false, body.as_bytes()),
                        &mut h
                    ),
                    [Data(Position::Middle, body.into_bytes())],
                    "{ctx}"
                );
            }
            assert_eq!(
                f.events(
                    0,
                    false,
                    &(codec.fu)(codec.idr, false, true, b" end"),
                    &mut h
                ),
                [Data(Position::End, b" end".to_vec())],
                "{ctx}"
            );
            let slice2 = cat(codec.idr, b"slice 2");
            let slice3 = cat(codec.idr, b"slice 3");
            assert_eq!(
                f.events(0, false, &(codec.ap)(&[&slice2, &slice3]), &mut h),
                [
                    Data(Position::Complete, slice2),
                    Data(Position::Complete, slice3),
                ],
                "{ctx}"
            );

            // Empty fragments: the start's header goes out at once; an empty
            // middle has nothing to send.
            assert_eq!(
                f.events(0, false, &(codec.fu)(codec.idr, true, false, b""), &mut h),
                [Data(Position::Start, codec.idr.to_vec())],
                "{ctx}"
            );
            assert_eq!(
                f.events(0, false, &(codec.fu)(codec.idr, false, false, b""), &mut h),
                [],
                "{ctx}"
            );
            assert_eq!(
                f.events(0, false, &(codec.fu)(codec.idr, false, true, b"x"), &mut h),
                [Data(Position::End, b"x".to_vec())],
                "{ctx}"
            );
            let slice4 = cat(codec.idr, b"slice 4");
            assert_eq!(
                f.events(0, true, &slice4, &mut h),
                [
                    Data(Position::Complete, slice4),
                    End {
                        random_access_point: true
                    },
                ],
                "{ctx}"
            );
        }
    }
}

/// Repacketizing (as a proxy does, from a depacketizer's events) adds no
/// latency either.
#[cfg(feature = "unstable-send")]
mod repacketize {
    use super::*;
    use retina::codec::{
        Payload, PayloadSink, VideoFrameInfo, VideoPacketizer, VideoPacketizerOptions,
    };

    /// An output payload: `(timestamp, mark, first payload of its frame, data)`.
    type Out = (i64, bool, bool, Vec<u8>);

    #[derive(Default)]
    struct Sink {
        out: Vec<Out>,
        max_payload_size: u16,
    }

    impl PayloadSink for Sink {
        fn payload(&mut self, p: &Payload<'_>) {
            self.out.push((
                p.timestamp().timestamp(),
                p.mark(),
                p.position() == Position::Start || p.position() == Position::Complete,
                p.data().concat(),
            ));
        }

        fn max_payload_size(&self) -> u16 {
            self.max_payload_size
        }
    }

    /// Feeds a depacketizer's events to a packetizer, as in the example on
    /// [`VideoPacketizer`].
    struct Proxy {
        p: VideoPacketizer,
        sink: Sink,
    }

    impl VideoHandler<()> for Proxy {
        fn frame_start(&mut self, fs: &mut VideoFrameStart<'_, ()>) -> Accumulate {
            self.p
                .start_frame(VideoFrameInfo::from(&*fs), &mut self.sink);
            Accumulate::No
        }

        fn data(&mut self, data: &VideoData<'_>) {
            self.p.push_unit(data.position, data.data, &mut self.sink);
        }

        fn frame_end(&mut self, _: &mut VideoFrameEnd<'_, ()>) {
            self.p.end_frame(&mut self.sink);
        }

        fn loss(&mut self, _: &Loss<'_, ()>) {
            self.p.discontinuity(&mut self.sink);
        }
    }

    fn proxy(codec: &Codec, max_payload_size: u16) -> (Feeder, Proxy) {
        let f = Feeder::new(codec);
        let p = VideoPacketizer::new(
            f.d.parameters().unwrap(),
            VideoPacketizerOptions::default()
                .parameter_set_insertion(retina::codec::ParameterSetInsertion::Never),
        )
        .unwrap();
        (
            f,
            Proxy {
                p,
                sink: Sink {
                    out: Vec::new(),
                    max_payload_size,
                },
            },
        )
    }

    /// When a frame streams in, its first packet goes out before the frame
    /// is complete, and the marker goes out with the input's marker.
    #[test]
    fn streams_with_marker() {
        for codec in CODECS {
            let ctx = codec.encoding_name;
            let (mut f, mut proxy) = proxy(codec, 16);
            let mut outs = Vec::new();
            let first = cat(codec.pic_start, &[b'a'; 39]);
            let pkts: [(bool, Vec<u8>); 3] = [
                (false, (codec.fu)(codec.idr, true, false, &first)),
                (false, (codec.fu)(codec.idr, false, false, &[b'b'; 40])),
                (true, (codec.fu)(codec.idr, false, true, &[b'c'; 40])),
            ];
            for (mark, payload) in &pkts {
                f.push(0, *mark, payload, &mut proxy);
                outs.push(std::mem::take(&mut proxy.sink.out));
            }
            assert!(
                !outs[0].is_empty() && outs[0][0].2,
                "{ctx}: the first input packet should produce output: {outs:#?}"
            );
            for (i, o) in outs.iter().enumerate() {
                for (j, (_, mark, ..)) in o.iter().enumerate() {
                    assert_eq!(
                        *mark,
                        i == 2 && j == o.len() - 1,
                        "{ctx}: marker only on the last output payload, during the marked \
                         input packet's push: {outs:#?}"
                    );
                }
            }
        }
    }

    /// For a source with no marker bit, flushing after each input packet
    /// sends each packet's data during its own push; the frame's marker
    /// (a filler NAL) goes out with the next access unit's first packet,
    /// the earliest the depacketizer can know the frame has ended.
    #[test]
    fn flush_without_marker() {
        for codec in CODECS {
            let ctx = codec.encoding_name;
            let (mut f, mut proxy) = proxy(codec, 1400);
            let slice1 = [codec.idr, codec.pic_start, b"slice 1"].concat();
            let slice2 = cat(codec.idr, b"slice 2");
            let mut push = |ts: i64, payload: &[u8]| {
                f.push(ts, false, payload, &mut proxy);
                proxy.p.flush(&mut proxy.sink);
                std::mem::take(&mut proxy.sink.out)
            };
            assert_eq!(
                push(0, &slice1),
                [(0, false, true, slice1.clone())],
                "{ctx}"
            );
            assert_eq!(
                push(0, &slice2),
                [(0, false, false, slice2.clone())],
                "{ctx}"
            );
            let next = cat(codec.trail, b"p");
            let out = push(3000, &next);
            assert_eq!(
                out,
                [
                    // A minimal filler NAL, with the slices' header fields.
                    (
                        0,
                        true,
                        false,
                        cat(&codec.filler[..codec.idr.len()], b"\x80")
                    ),
                    (3000, false, true, next.clone()),
                ],
                "{ctx}"
            );
        }
    }
}

/// [`VideoDepacketizer::with_first_seq`] numbers frames after the given seq,
/// its initial loss placeholder.
#[cfg(feature = "unstable-frame-deps")]
#[test]
fn first_seq() {
    struct Seqs(Vec<u64>);
    impl VideoHandler<()> for Seqs {
        fn frame_start(&mut self, _: &mut VideoFrameStart<'_, ()>) -> Accumulate {
            Accumulate::No
        }

        fn data(&mut self, _: &VideoData<'_>) {}

        fn frame_end(&mut self, fe: &mut VideoFrameEnd<'_, ()>) {
            self.0.push(fe.deps().seq());
        }

        fn loss(&mut self, _: &Loss<'_, ()>) {}
    }
    for codec in CODECS {
        let mut f = Feeder::new(codec);
        f.d = VideoDepacketizer::new(
            &PayloadFormat::new("video", codec.encoding_name, 90_000).with_fmtp(codec.fmtp),
        )
        .unwrap()
        .with_first_seq(100);
        let mut h = Seqs(Vec::new());
        f.push(0, true, &cat(codec.idr, b"slice 1"), &mut h);
        f.push(3000, true, &cat(codec.trail, b"p"), &mut h);
        assert_eq!(h.0, [101, 102], "{}", codec.encoding_name);
    }
}

/// [`VideoDepacketizer::set_max_frame_bytes`] allows a frame of exactly the
/// limit; a frame over it is lost, and its remaining packets dropped.
#[test]
fn max_frame_bytes() {
    for codec in CODECS {
        let ctx = codec.encoding_name;
        let slice1 = cat(codec.idr, b"slice 1");
        let slice2 = cat(codec.idr, b"slice 2");
        let mut f = Feeder::new(codec);
        f.d.set_max_frame_bytes(2 * slice1.len());
        let mut h = Recorder::new(Accumulate::Yes);
        f.events(0, false, &slice1, &mut h);
        assert_eq!(
            f.events(0, false, &slice2, &mut h),
            [Data(Position::Complete, slice2.clone())],
            "{ctx}"
        );
        assert_eq!(f.events(0, false, &slice2, &mut h), [Lost], "{ctx}");
        assert_eq!(f.events(0, true, &slice2, &mut h), [], "{ctx}");
        let next = cat(codec.idr, b"next");
        assert_eq!(
            f.events(3000, true, &next, &mut h),
            [
                Start {
                    random_access_point: true
                },
                Data(Position::Complete, next.clone()),
                End {
                    random_access_point: true
                },
            ],
            "{ctx}"
        );
    }
}

/// After loss within an access unit, its remaining packets are dropped
/// silently, even ones which could start a new access unit. A fragment
/// without its start is corrupt, unless its start was lost.
#[test]
fn loss_within_access_unit() {
    for codec in CODECS {
        let ctx = codec.encoding_name;
        let slice = cat(codec.idr, b"slice");
        let fu_start = (codec.fu)(codec.idr, true, false, b"sli");
        let fu_end = (codec.fu)(codec.idr, false, true, b"ce");
        let mut f = Feeder::new(codec);
        let mut h = Recorder::new(Accumulate::Yes);
        f.events(0, false, &fu_start, &mut h);
        f.lose(1);
        assert_eq!(f.events(0, false, &fu_end, &mut h), [Lost], "{ctx}");
        assert_eq!(f.events(0, true, &slice, &mut h), [], "{ctx}");

        // A fragment without its start, with no loss: corrupt.
        f.events(3000, false, &slice, &mut h);
        assert_eq!(f.events(3000, true, &fu_end, &mut h), [Lost], "{ctx}");

        // ...but after loss, the loss was already reported.
        f.events(6000, false, &slice, &mut h);
        f.lose(1);
        assert_eq!(f.events(9000, true, &fu_end, &mut h), [Lost], "{ctx}");
        assert_eq!(
            f.events(12000, true, &slice, &mut h),
            [
                Start {
                    random_access_point: true
                },
                Data(Position::Complete, slice.clone()),
                End {
                    random_access_point: true
                },
            ],
            "{ctx}"
        );
    }
}

/// An aggregation packet's last NAL may be just a NAL header; a trailing
/// byte too short for a length is an error.
#[test]
fn aggregation_packet_lengths() {
    for codec in CODECS {
        let ctx = codec.encoding_name;
        let slice = cat(codec.idr, b"slice");
        let mut f = Feeder::new(codec);
        let mut h = Recorder::new(Accumulate::Yes);
        // An end of sequence NAL: just a header.
        let eos: &[u8] = match codec.idr.len() {
            1 => b"\x0b",
            _ => b"\x48\x01",
        };
        let ap = (codec.ap)(&[&slice, eos]);
        let events = f.events(0, true, &ap, &mut h);
        assert!(!events.contains(&Lost), "{ctx}: {events:?}");
        let mut ap = (codec.ap)(&[&slice]);
        ap.push(0);
        assert_eq!(f.events(3000, true, &ap, &mut h), [Lost], "{ctx}");
        let ap = (codec.ap)(&[&slice, b""]);
        assert_eq!(f.events(6000, true, &ap, &mut h), [Lost], "{ctx}");
    }
}

/// A payload too short for a NAL header is corrupt; one of just a NAL
/// header isn't.
#[test]
fn short_payloads() {
    for codec in CODECS {
        let ctx = codec.encoding_name;
        let mut f = Feeder::new(codec);
        let mut h = Recorder::new(Accumulate::Yes);
        let short = &codec.idr[..codec.idr.len() - 1];
        assert_eq!(f.events(0, true, short, &mut h), [Lost], "{ctx}");

        // A fragmentation unit without its FU header.
        let fu = (codec.fu)(codec.idr, true, true, b"");
        let short = &fu[..fu.len() - 1];
        assert_eq!(f.events(1000, true, short, &mut h), [Lost], "{ctx}");

        // An end of sequence NAL: just a header.
        let eos: &[u8] = match codec.idr.len() {
            1 => b"\x0b",
            _ => b"\x48\x01",
        };
        let events = f.events(3000, true, eos, &mut h);
        assert!(!events.contains(&Lost), "{ctx}: {events:?}");
    }
}

/// A packet's header extensions reach the frame it's part of.
#[cfg(feature = "unstable-extensions")]
#[test]
fn extensions() {
    use retina::rtp::{AbsCaptureTime, Extensions};
    struct Check(Option<AbsCaptureTime>);
    impl VideoHandler<()> for Check {
        fn frame_start(&mut self, fs: &mut VideoFrameStart<'_, ()>) -> Accumulate {
            self.0 = fs.extensions().get::<AbsCaptureTime>().cloned();
            Accumulate::No
        }
    }
    let t = AbsCaptureTime {
        capture_time: retina::NtpTimestamp(1 << 32),
        estimated_capture_clock_offset: None,
    };
    for codec in CODECS {
        let mut f = Feeder::new(codec);
        let mut h = Check(None);
        f.extensions = Extensions::default().with(t);
        f.push(0, true, &cat(codec.idr, b"slice"), &mut h);
        assert_eq!(h.0, Some(t), "{}", codec.encoding_name);
    }
}

/// A (prefix) SEI NAL with an incorrect mark doesn't end the access unit:
/// it must precede the picture's slices, so they're still to come.
#[test]
fn sei_with_mark() {
    for codec in CODECS {
        let sei: &[u8] = match codec.idr.len() {
            1 => b"\x06\xe5\x01\xa7\x80",
            _ => b"\x4e\x01\xe5\x01\xa7\x80",
        };
        let slice = cat(codec.idr, b"slice");
        let mut f = Feeder::new(codec);
        let mut h = Recorder::new(Accumulate::Yes);
        let mut events = f.events(0, true, sei, &mut h);
        events.extend(f.events(0, true, &slice, &mut h));
        assert_eq!(
            events,
            [
                Start {
                    random_access_point: true
                },
                Data(Position::Complete, sei.to_vec()),
                Data(Position::Complete, slice),
                End {
                    random_access_point: true
                },
            ],
            "{}",
            codec.encoding_name
        );
    }
}

/// A timestamp change after a (prefix) SEI doesn't end the access unit, as
/// an SEI can't be its last NAL unit. The access unit takes the new
/// timestamp.
#[test]
fn timestamp_change_after_sei() {
    struct Timestamps(Vec<i64>);
    impl VideoHandler<()> for Timestamps {
        fn frame_start(&mut self, fs: &mut VideoFrameStart<'_, ()>) -> Accumulate {
            self.0.push(fs.timestamp().timestamp());
            Accumulate::No
        }

        fn data(&mut self, _: &VideoData<'_>) {}

        fn frame_end(&mut self, _: &mut VideoFrameEnd<'_, ()>) {}

        fn loss(&mut self, _: &Loss<'_, ()>) {}
    }
    for codec in CODECS {
        let sei: &[u8] = match codec.idr.len() {
            1 => b"\x06\xe5\x01\xa7\x80",
            _ => b"\x4e\x01\xe5\x01\xa7\x80",
        };
        let mut f = Feeder::new(codec);
        let mut h = Timestamps(Vec::new());
        f.push(0, false, sei, &mut h);
        f.push(3000, true, &cat(codec.idr, b"slice"), &mut h);
        assert_eq!(h.0, [3000], "{}", codec.encoding_name);
    }
}
