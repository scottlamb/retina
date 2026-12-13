// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Allocations of the send side, per GOP: `VideoPacketizer` and
//! `AudioPacketizer` feeding an `rtp::Sender` whose packets are written into
//! a reused buffer, as a server fanning out to a downstream (e.g. liveview's
//! RTSP server) does. Once warmed up, this makes no allocations.

mod alloc_harness;

use std::num::NonZeroU32;

use alloc_harness::Counts;
use alloc_harness::media::Codec;
use retina::codec::{
    AudioPacketizer, AudioPacketizerOptions, AudioParameters, FrameFormat, ParameterSetInsertion,
    PayloadFormat, Position, VideoDepacketizer, VideoFrameInfo, VideoPacketizer,
    VideoPacketizerOptions,
};
use retina::rtp::{Sender, SenderOptions};

const GOPS: usize = 6;
const GOP_LEN: usize = 30;

/// How the caller supplies each frame.
#[derive(Copy, Clone, Debug)]
enum Input {
    /// Whole frames via `push_frame`, in MP4 (length-prefixed) format.
    Frame,

    /// Via `start_frame`, `push_unit` with each NAL unit in chunks of up to
    /// 1000 bytes (as from a depacketizer's streamed `data` events), `flush`
    /// after each chunk (as when repacketizing a packet at a time), and
    /// `end_frame`.
    Units,
}

/// A frame's NAL units: the parameter sets before each IDR (as many cameras
/// send them), then one slice of varying size.
fn frames(codec: Codec) -> Vec<(bool, Vec<Vec<u8>>)> {
    (0..GOPS * GOP_LEN)
        .map(|i| {
            let i_in_gop = i % GOP_LEN;
            let is_idr = i_in_gop == 0;
            let mut nals = if is_idr {
                codec.parameter_sets()
            } else {
                Vec::new()
            };
            let len = if is_idr {
                60_000
            } else {
                1_500 + (i_in_gop * 7919) % 3_000
            };
            nals.push(codec.slice(i_in_gop, len));
            (is_idr, nals)
        })
        .collect()
}

fn timestamp(ticks: usize, clock_rate: u32) -> retina::Timestamp {
    retina::Timestamp::new(
        i64::try_from(ticks).unwrap(),
        NonZeroU32::new(clock_rate).unwrap(),
        0,
    )
    .unwrap()
}

/// Packetizes `GOPS` GOPs of video, returning the allocations per GOP.
fn video(codec: Codec, options: VideoPacketizerOptions, input: Input) -> Vec<Counts> {
    let encoding_name = match codec {
        Codec::H264 => "h264",
        Codec::H265 => "h265",
    };
    let parameters = VideoDepacketizer::<()>::new(
        &PayloadFormat::new("video", encoding_name, 90_000).with_fmtp(codec.fmtp()),
    )
    .unwrap()
    .parameters()
    .unwrap()
    .clone();
    let mut packetizer = VideoPacketizer::new(&parameters, options).unwrap();
    let sender_options = SenderOptions::default().ssrc(1);
    #[cfg(feature = "unstable-extensions")]
    let sender_options = sender_options.extension_ids(
        retina::rtp::ExtensionIds::default()
            .with::<retina::rtp::AbsCaptureTime>(std::num::NonZeroU8::new(1).unwrap()),
    );
    let mut sender = Sender::new(96, sender_options);
    let frames = frames(codec);
    let mp4: Vec<Vec<u8>> = frames
        .iter()
        .map(|(_, nals)| {
            let mut f = Vec::new();
            for nal in nals {
                f.extend_from_slice(&u32::try_from(nal.len()).unwrap().to_be_bytes());
                f.extend_from_slice(nal);
            }
            f
        })
        .collect();
    let mut out = Vec::with_capacity(2048);
    let mut packets = 0;
    let mut per_gop = Vec::with_capacity(GOPS);
    let mut prev = Counts::now();
    for (i, (is_idr, nals)) in frames.iter().enumerate() {
        let info =
            VideoFrameInfo::new(timestamp(i * 3000, 90_000)).with_random_access_point(*is_idr);

        // An `abs-capture-time` header extension on each frame, as liveview
        // sends.
        #[cfg(feature = "unstable-extensions")]
        let info = info.with_extensions(retina::rtp::Extensions::default().with(
            retina::rtp::AbsCaptureTime::new(retina::NtpTimestamp(
                (0xeb00_0000u64 << 32) + u64::try_from(i).unwrap() * 143_165_576,
            )),
        ));
        let mut sink = sender.sink(|pkt| {
            out.clear();
            pkt.write_to(&mut out);
            packets += 1;
        });
        match input {
            Input::Frame => packetizer
                .push_frame(info, FrameFormat::MP4, &mp4[i], &mut sink)
                .unwrap(),
            Input::Units => {
                packetizer.start_frame(info, &mut sink);
                for nal in nals {
                    let n = nal.len().div_ceil(1000);
                    for (j, chunk) in nal.chunks(1000).enumerate() {
                        let position = match (j == 0, j == n - 1) {
                            (true, true) => Position::Complete,
                            (true, false) => Position::Start,
                            (false, false) => Position::Middle,
                            (false, true) => Position::End,
                        };
                        packetizer.push_unit(position, &[chunk], &mut sink);
                        packetizer.flush(&mut sink);
                    }
                }
                packetizer.end_frame(&mut sink);
            }
        }
        if (i + 1) % GOP_LEN == 0 {
            let now = Counts::now();
            per_gop.push(now.since(prev));
            prev = now;
        }
    }
    assert!(packets > GOPS * GOP_LEN);
    per_gop
}

#[track_caller]
fn assert_zero_after_first(name: &str, per_gop: &[Counts]) {
    let allocs: Vec<u64> = per_gop.iter().map(|c| c.allocs).collect();
    let live: Vec<i64> = per_gop.iter().map(|c| c.live - per_gop[0].live).collect();
    eprintln!("{name}: allocs per GOP: {allocs:?}; live bytes relative to first: {live:?}");
    assert!(allocs[1..].iter().all(|&a| a == 0), "{name}: {allocs:?}");
    assert!(live.iter().all(|&l| l == 0), "{name}: {live:?}");
}

fn video_variants(codec: Codec) {
    for (options_name, options) in [
        ("default options", VideoPacketizerOptions::default()),
        (
            "no aggregation or parameter set insertion",
            VideoPacketizerOptions::default()
                .aggregate(false)
                .parameter_set_insertion(ParameterSetInsertion::Never),
        ),
    ] {
        for input in [Input::Frame, Input::Units] {
            assert_zero_after_first(
                &format!("{codec:?} {input:?} with {options_name}"),
                &video(codec, options, input),
            );
        }
    }
}

#[test]
fn h264() {
    video_variants(Codec::H264);
}

#[cfg(feature = "h265")]
#[test]
fn h265() {
    video_variants(Codec::H265);
}

#[test]
fn aac() {
    // AAC-LC, 48 kHz mono.
    let parameters = AudioParameters::from_aac_config(&[0x11, 0x88]).unwrap();
    let mut packetizer =
        AudioPacketizer::new(&parameters, AudioPacketizerOptions::default()).unwrap();
    let mut sender = Sender::new(97, SenderOptions::default().ssrc(2));
    let frame = vec![0x21; 200];
    let mut out = Vec::with_capacity(2048);
    let mut per_gop = Vec::with_capacity(GOPS);
    let mut prev = Counts::now();
    for i in 0..GOPS * GOP_LEN {
        let mut sink = sender.sink(|pkt| {
            out.clear();
            pkt.write_to(&mut out);
        });
        packetizer
            .push_frame(timestamp(i * 1024, 48_000), &frame, &mut sink)
            .unwrap();
        if (i + 1) % GOP_LEN == 0 {
            let now = Counts::now();
            per_gop.push(now.since(prev));
            prev = now;
        }
    }
    assert_zero_after_first("AAC", &per_gop);
}

/// A sender report is returned as a `Vec`: one allocation per report, a
/// per-period cost (about every 5 seconds per stream).
#[test]
fn sender_report() {
    let sender = Sender::new(96, SenderOptions::default().ssrc(1));
    let cname = retina::rtcp::random_cname();
    for i in 0..3 {
        let (report, c) = alloc_harness::count(|| {
            sender.sender_report(retina::NtpTimestamp(i << 32), timestamp(0, 90_000), &cname)
        });
        assert!(!report.is_empty());
        assert_eq!(c.allocs, 1);
    }
}
