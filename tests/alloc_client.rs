// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Allocations of a client session, per GOP.
//!
//! The claim: once warmed up, a client session that depacketizes H.26x makes
//! no allocations per packet or per frame. Amortized growth (the receive
//! buffer, `Vec`s of pieces, parameter sets, sources) happens during the
//! first GOP or when the high-water mark rises (e.g. a larger frame), never
//! in proportion to traffic. Costs which recur do so per period (keepalives,
//! RTCP reports), not per packet.
//!
//! Each test runs a real `Session` against a canned server; see
//! `alloc_harness/client.rs`. Run with `-- --nocapture` to see the numbers.

mod alloc_harness;

use alloc_harness::client::{LossPattern, Report, Scenario, Style, run};
use alloc_harness::media::Codec;

/// Asserts that every GOP after the first `warmup` makes no allocations, and
/// that live bytes stay flat from the end of the warm-up on.
#[track_caller]
fn assert_zero_after(r: &Report, warmup: usize) {
    let allocs = r.allocs();
    assert!(
        allocs[warmup..].iter().all(|&a| a == 0),
        "allocations per GOP after {warmup} warm-up GOP(s) should be 0: {allocs:?}"
    );
    let live = r.live();
    assert!(
        live[warmup - 1..].windows(2).all(|w| w[0] == w[1]),
        "live bytes should stay flat after warm-up: {live:?}"
    );
}

#[track_caller]
fn assert_all_frames(s: &Scenario, r: &Report) {
    assert_eq!(r.frames, s.gops * s.gop_len);
    assert_eq!(r.decodable_frames, r.frames);
    assert_eq!(r.losses, 0);
}

/// Checks one handler style over TCP: zero allocations after the first GOP,
/// except `complete_frame`'s documented `Vec` per frame.
fn handler_style(codec: Codec, style: Style) {
    let mut s = Scenario::new(codec);
    s.style = style;
    let r = run(&s);
    r.print(&format!("{codec:?} {style:?}"));
    assert_all_frames(&s, &r);
    match style {
        Style::Streaming | Style::VisitFrameData => assert_zero_after(&r, 1),
        Style::CompleteFrame => {
            assert!(
                r.complete_frame_allocs.iter().all(|&a| a == 1),
                "complete_frame should allocate exactly once: {:?}",
                r.complete_frame_allocs
            );
            let allocs = r.allocs();
            let expected = u64::try_from(s.gop_len).unwrap();
            assert!(
                allocs[1..].iter().all(|&a| a == expected),
                "after warm-up, each GOP should make one allocation per frame: {allocs:?}"
            );
            let live = r.live();
            assert!(live.windows(2).all(|w| w[0] == w[1]), "{live:?}");
        }
    }
}

#[test]
fn h264_streaming() {
    handler_style(Codec::H264, Style::Streaming);
}

#[test]
fn h264_visit_frame_data() {
    handler_style(Codec::H264, Style::VisitFrameData);
}

#[test]
fn h264_complete_frame() {
    handler_style(Codec::H264, Style::CompleteFrame);
}

#[cfg(feature = "h265")]
#[test]
fn h265_streaming() {
    handler_style(Codec::H265, Style::Streaming);
}

#[cfg(feature = "h265")]
#[test]
fn h265_visit_frame_data() {
    handler_style(Codec::H265, Style::VisitFrameData);
}

#[cfg(feature = "h265")]
#[test]
fn h265_complete_frame() {
    handler_style(Codec::H265, Style::CompleteFrame);
}

/// The most reallocations a new high-water mark may cost: a few buffers
/// each growing by doubling, for an IDR 4 times as large as any before.
const MAX_ALLOCS_FOR_LARGER_IDR: u64 = 8;

/// Partway through, an IDR 4 times as large as any before costs at most a few
/// (amortized, doubling) reallocations, after which GOPs are back to zero and
/// live bytes stay flat at the new high-water mark.
fn larger_idr(codec: Codec, style: Style) {
    const BIG: usize = 3;
    let mut s = Scenario::new(codec);
    s.style = style;
    s.big_idr_gop = Some(BIG);
    s.big_idr_factor = 4;
    let r = run(&s);
    r.print(&format!(
        "{codec:?} {style:?} with a larger IDR in GOP {BIG}"
    ));
    assert_all_frames(&s, &r);
    let allocs = r.allocs();
    assert!(allocs[1..BIG].iter().all(|&a| a == 0), "{allocs:?}");
    assert!(allocs[BIG] <= MAX_ALLOCS_FOR_LARGER_IDR, "{allocs:?}");
    if style == Style::Streaming {
        // Streaming retains no frame, so a larger one needs no more space.
        assert_eq!(allocs[BIG], 0, "{allocs:?}");
    }
    assert_zero_after(&r, BIG + 1);
}

#[test]
fn h264_larger_idr_streaming() {
    larger_idr(Codec::H264, Style::Streaming);
}

#[test]
fn h264_larger_idr_visit_frame_data() {
    larger_idr(Codec::H264, Style::VisitFrameData);
}

#[cfg(feature = "h265")]
#[test]
fn h265_larger_idr_visit_frame_data() {
    larger_idr(Codec::H265, Style::VisitFrameData);
}

/// UDP, with every fifth frame's first two packets swapped so the reorder
/// buffer holds one.
fn udp_reorder(codec: Codec) {
    let mut s = Scenario::new(codec);
    s.udp = true;
    s.reorder = true;
    let r = run(&s);
    r.print(&format!("{codec:?} UDP with reordering"));
    assert_all_frames(&s, &r);
    assert_zero_after(&r, 1);
}

#[test]
fn h264_udp_reorder() {
    udp_reorder(Codec::H264);
}

#[cfg(feature = "h265")]
#[test]
fn h265_udp_reorder() {
    udp_reorder(Codec::H265);
}

/// An AAC stream alongside the video, one packet per video frame.
fn aac(udp: bool, abs_capture_time: bool) {
    let mut s = Scenario::new(Codec::H264);
    s.udp = udp;
    s.audio = true;
    s.abs_capture_time = abs_capture_time;
    let r = run(&s);
    r.print(&format!(
        "H.264 + AAC over {}{}",
        if udp { "UDP" } else { "TCP" },
        if abs_capture_time {
            " with abs-capture-time on every packet"
        } else {
            ""
        }
    ));
    assert_all_frames(&s, &r);
    assert_eq!(r.audio_frames, s.gops * s.gop_len);
    if abs_capture_time && cfg!(feature = "unstable-extensions") {
        assert_eq!(r.frames_with_abs_capture_time, r.frames);
    }
    assert_zero_after(&r, 1);
}

#[test]
fn aac_interleaved() {
    aac(false, false);
}

#[test]
fn aac_udp() {
    aac(true, false);
}

/// RTP header extensions on every packet of both streams, as Dahua cameras
/// send. (Without the `unstable-extensions` feature, Retina skips them.)
#[test]
fn abs_capture_time_every_packet() {
    aac(false, true);
}

/// The most allocations one loss event may cost.
const MAX_ALLOCS_PER_LOSS: u64 = 4;

/// One lost packet per GOP from GOP 2 on: each loss event may allocate a
/// bounded amount (e.g. the reorder buffer's first wait), and allocations
/// don't recur after the first loss.
fn loss(udp: bool) {
    const FIRST_LOSS_GOP: usize = 2;
    let mut s = Scenario::new(Codec::H264);
    s.udp = udp;
    s.loss = LossPattern::OnePerGop {
        from_gop: FIRST_LOSS_GOP,
    };
    let r = run(&s);
    r.print(&format!(
        "H.264 over {} with a lost packet per GOP",
        if udp { "UDP" } else { "TCP" }
    ));
    assert_eq!(r.losses, s.gops - FIRST_LOSS_GOP);
    let allocs = r.allocs();
    assert_eq!(allocs[1], 0, "{allocs:?}");
    for g in &r.gops[FIRST_LOSS_GOP..] {
        assert_eq!(g.losses, 1);
        assert!(g.counts.allocs <= MAX_ALLOCS_PER_LOSS, "{allocs:?}");
    }
    assert_zero_after(&r, FIRST_LOSS_GOP + 1);
}

#[test]
fn loss_interleaved() {
    loss(false);
}

#[test]
fn loss_udp() {
    loss(true);
}

/// The most allocations a new foreign source may cost, once: its state in
/// the receiver.
const MAX_ALLOCS_PER_FOREIGN_SOURCE: u64 = 4;

/// Before each frame, a packet from another SSRC with the stream's payload
/// type (`Pushed::Unselected`), and one with a payload type not in the SDP
/// (`Pushed::Filtered`). After warm-up, this costs the same as no foreign
/// packets: nothing.
fn foreign_ssrc(udp: bool) {
    let mut base = Scenario::new(Codec::H264);
    base.udp = udp;
    let base_r = run(&base);
    let mut s = base.clone();
    s.foreign = true;
    let r = run(&s);
    let transport = if udp { "UDP" } else { "TCP" };
    base_r.print(&format!("H.264 over {transport}"));
    r.print(&format!("H.264 over {transport} with foreign packets"));
    assert_all_frames(&s, &r);
    assert_zero_after(&base_r, 1);
    assert_zero_after(&r, 1);
    let (base_allocs, allocs) = (base_r.allocs(), r.allocs());
    assert_eq!(base_allocs[1..], allocs[1..]);
    assert!(
        allocs[0] <= base_allocs[0] + 2 * MAX_ALLOCS_PER_FOREIGN_SOURCE,
        "warm-up: {} with foreign packets vs. {} without",
        allocs[0],
        base_allocs[0]
    );
}

#[test]
fn foreign_ssrc_interleaved() {
    foreign_ssrc(false);
}

#[test]
fn foreign_ssrc_udp() {
    foreign_ssrc(true);
}

// Periodic costs, measured over 10 windows of 30 seconds of paused time each
// (the keepalive interval for the canned server's 60-second session timeout).
// Each window is one 300-frame GOP at 10 frames per second.

/// Allocations per keepalive (`GET_PARAMETER`) and its response: the
/// request's headers and URL, and the parsed response's status and headers.
const KEEPALIVE_ALLOCS: u64 = 11;

/// Allocations per received RTCP sender report: the session copies each
/// compound packet into an owned `PlayingItem::Rtcp`.
const SENDER_REPORT_ALLOCS: u64 = 1;

/// Allocations per RTCP receiver report sent: the report's `Vec` and the
/// `Bytes` it becomes.
const RECEIVER_REPORT_ALLOCS: u64 = 2;

const WINDOWS: usize = 10;

fn periodic_scenario() -> Scenario {
    let mut s = Scenario::new(Codec::H264);
    s.gops = WINDOWS;
    s.gop_len = 300;
    s.ticks_per_frame = 9_000;
    s.idr_len = 5_000;
    s.p_len = 500;
    s
}

/// Keepalives cost the same fixed amount each period; with nothing else
/// periodic, that's all a window allocates.
#[test]
fn periodic_keepalives() {
    let s = periodic_scenario();
    let r = run(&s);
    r.print("keepalives over 5 minutes");
    assert_all_frames(&s, &r);
    assert_eq!(r.requests_after_play, WINDOWS - 1); // at 30 s, 60 s, ..., 270 s.
    let allocs = r.allocs();
    assert!(
        allocs[1..].iter().all(|&a| a == KEEPALIVE_ALLOCS),
        "each window after the first should allocate only for its keepalive: {allocs:?}"
    );
    let live = r.live();
    assert!(live.windows(2).all(|w| w[0] == w[1]), "{live:?}");
}

/// Sender reports every 5 seconds add a fixed cost per report, independent
/// of the packet rate.
#[test]
fn periodic_sender_reports() {
    let mut per_window = Vec::new();
    for p_len in [500, 5_000] {
        let mut s = periodic_scenario();
        s.p_len = p_len;
        s.sender_report_every = Some(50);
        let r = run(&s);
        r.print(&format!(
            "keepalives and sender reports over 5 minutes, {p_len}-byte P frames"
        ));
        assert_all_frames(&s, &r);
        assert_eq!(r.rtcp, WINDOWS * 6);
        let allocs = r.allocs();
        assert!(
            allocs[1..]
                .iter()
                .all(|&a| a == KEEPALIVE_ALLOCS + 6 * SENDER_REPORT_ALLOCS),
            "each window after the first should allocate for its keepalive and \
             6 sender reports: {allocs:?}"
        );
        let live = r.live();
        assert!(live.windows(2).all(|w| w[0] == w[1]), "{live:?}");
        per_window.push(allocs[1..].to_vec());
    }
    assert_eq!(per_window[0], per_window[1]);
}

/// Receiver reports, at randomized intervals of about 5 seconds, add a fixed
/// cost per report.
#[test]
fn periodic_receiver_reports() {
    let mut s = periodic_scenario();
    s.receiver_reports = true;
    let r = run(&s);
    r.print("keepalives and receiver reports over 5 minutes");
    assert_all_frames(&s, &r);
    let allocs = r.allocs();
    let mut reports = 0;
    for &a in &allocs[1..] {
        let rest = a - KEEPALIVE_ALLOCS;
        assert_eq!(
            rest % RECEIVER_REPORT_ALLOCS,
            0,
            "each window after the first should allocate for its keepalive and \
             receiver reports: {allocs:?}"
        );
        // RFC 3550 intervals are 5 s × [0.5, 1.5) / (e − 3/2): 2.05–6.16 s.
        let n = rest / RECEIVER_REPORT_ALLOCS;
        assert!((4..=15).contains(&n), "{n} reports in a window: {allocs:?}");
        reports += n;
    }
    // The server counts all reports, including the first window's.
    assert!(
        reports <= r.interleaved_from_client as u64,
        "{reports} reports implied by allocations; server saw {}",
        r.interleaved_from_client
    );
    let live = r.live();
    assert!(live.windows(2).all(|w| w[0] == w[1]), "{live:?}");
}
