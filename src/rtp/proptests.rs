// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Property tests of RTP timestamp extension across 32-bit wraparound.
//!
//! Streams are generated on a 64-bit "true" timeline, starting anywhere
//! (often just before a wrap), with arbitrary jitter: frames reordered
//! (as B-frames make timestamps go backward in sequence order), small and
//! large jumps either way. Their 32-bit RTP timestamps must extend back to
//! the true timeline exactly, relative to the first one placed on the output
//! timeline, as long as consecutive timestamps (in sequence order) differ
//! by less than 2^31.

use std::num::NonZeroU32;
use std::time::{Duration, Instant};

use proptest::prelude::*;

use super::timeline::{Extender, Output};
use super::*;
use crate::Timestamp;

const RATE: NonZeroU32 = NonZeroU32::new(90_000).unwrap();

/// A first timestamp: anywhere, or just before a wrap.
fn first_timestamp() -> impl Strategy<Value = i64> {
    prop_oneof![
        any::<u32>().prop_map(i64::from),
        (0u32..100_000).prop_map(|d| i64::from(u32::MAX - d)),
    ]
}

/// A difference between consecutive timestamps in sequence order.
fn step(max_large: i64) -> impl Strategy<Value = i64> {
    prop_oneof![
        8 => Just(3000i64),
        8 => -6000i64..=9000,
        2 => -(1i64 << 20)..=(1 << 20),
        1 => -max_large..=max_large,
    ]
}

/// Returns `start` as the output timeline's 32-bit start, and its true
/// position near `t0`.
fn start(t0: i64, start: Option<i32>) -> (Option<u32>, Option<i64>) {
    match start {
        None => (None, None),
        Some(d) => {
            let t = t0 + i64::from(d);
            (Some(t as u32), Some(t))
        }
    }
}

/// Checks a timestamp on the output timeline against the true timeline: the
/// first one mapped is the anchor, at 0 or nearest the given start (modulo
/// 2^32); the rest follow it exactly.
fn check_mapped(
    anchor: &mut Option<(i64, i64)>,
    true_start: Option<i64>,
    t: i64,
    mapped: Timestamp,
) {
    let elapsed = mapped.elapsed();
    match *anchor {
        None => {
            let want =
                true_start.map_or(0, |s| i64::from((t as u32).wrapping_sub(s as u32) as i32));
            assert_eq!(elapsed, want, "anchor at {t}");
            *anchor = Some((t, elapsed));
        }
        Some((at, ae)) => assert_eq!(elapsed - ae, t - at, "at {t}, anchor at {at}"),
    }
    assert_eq!(mapped.timestamp() as u32, t as u32);
}

/// An event for [`Extender`] and [`Output`] directly.
#[derive(Clone, Debug)]
enum Ext {
    /// The next packet, this far from the previous one.
    Packet(i64),

    /// A sender report, this far from the latest packet.
    SenderReport(i32),
}

proptest! {
    /// [`Extender`] and [`Output`] directly, with any steps allowed.
    #[test]
    fn extender(
        t0 in first_timestamp(),
        start_offset in prop::option::of(-90_000i32..=90_000),
        events in prop::collection::vec(prop_oneof![
            8 => prop_oneof![
                8 => step(1 << 28),
                1 => any::<i32>().prop_map(i64::from),
                1 => Just(i64::from(i32::MAX)),
                1 => Just(i64::from(i32::MIN)),
            ].prop_map(Ext::Packet),
            1 => any::<i32>().prop_map(Ext::SenderReport),
        ], 1..300),
    ) {
        let (start, true_start) = start(t0, start_offset);
        let mut e = Extender::default();
        let mut o = Output::new(RATE, start);
        let mut anchor = None;

        // The latest packet, or the first sender report if before any packet:
        // what the extender extends from.
        let mut last = None;
        let mut ext_base = None; // (true, extended) of the first.
        for ev in events {
            let (t, ext) = match ev {
                Ext::Packet(d) => {
                    let t = last.unwrap_or(t0) + d;
                    last = Some(t);
                    (t, e.advance_to(t as u32).unwrap())
                }
                Ext::SenderReport(d) => {
                    let t = last.unwrap_or(t0) + i64::from(d);
                    last.get_or_insert(t);
                    (t, e.place(t as u32).unwrap())
                }
            };
            let &mut (bt, be) = ext_base.get_or_insert((t, ext));
            assert_eq!(ext - be, t - bt);
            check_mapped(&mut anchor, true_start, t, o.map(ext, t as u32).unwrap());
        }
    }
}

#[derive(Clone, Debug)]
struct Packet {
    /// Timestamp difference from the previous packet, in sequence order.
    step: i64,

    /// Delay in arrival, in milliseconds, beyond 10 per packet.
    jitter_ms: u64,

    lost: bool,
    duplicate: bool,

    /// If set, a sender report arrives with this packet, this far from its
    /// timestamp.
    sender_report: Option<i32>,
}

fn packet() -> impl Strategy<Value = Packet> {
    (
        step(1 << 23),
        prop_oneof![4 => Just(0u64), 1 => 0u64..300],
        prop::bool::weighted(0.05),
        prop::bool::weighted(0.03),
        prop::option::weighted(0.05, -90_000i32..=90_000),
    )
        .prop_map(|(step, jitter_ms, lost, duplicate, sender_report)| Packet {
            step,
            jitter_ms,
            lost,
            duplicate,
            sender_report,
        })
}

fn reorder_options() -> impl Strategy<Value = ReorderOptions> {
    (
        prop_oneof![
            Just(Duration::ZERO),
            Just(Duration::from_millis(50)),
            Just(Duration::from_millis(200)),
            Just(Duration::MAX),
        ],
        prop_oneof![Just(128u16), 1u16..32],
    )
        .prop_map(|(d, n)| ReorderOptions::default().max_delay(d).max_packets(n))
}

/// RFC 3550 section 6.4.1: a sender report from `ssrc` at `rtp_timestamp`,
/// with no report blocks.
fn sender_report(ssrc: u32, rtp_timestamp: u32) -> Vec<u8> {
    let mut data = b"\x80\xc8\x00\x06".to_vec();
    data.extend_from_slice(&ssrc.to_be_bytes());
    data.extend_from_slice(&[0xe4, 0x36, 0x2f, 0x99, 0xcc, 0xcc, 0xcc, 0xcc]);
    data.extend_from_slice(&rtp_timestamp.to_be_bytes());
    data.extend_from_slice(&[0; 8]); // packet and octet counts.
    data
}

const SSRC: u32 = 0x1234_5678;

proptest! {
    /// Through [`Receiver`], with packets arriving reordered, lost and
    /// duplicated, and sender reports.
    #[test]
    fn receiver(
        t0 in first_timestamp(),
        seq0: u16,
        start_offset in prop::option::of(-90_000i32..=90_000),
        reorder in reorder_options(),
        pkts in prop::collection::vec(packet(), 1..300),
    ) {
        let (start, true_start) = start(t0, start_offset);
        let mut options = ReceiverOptions::default().reorder(reorder).ssrc(SSRC);
        if let Some(s) = start {
            options = options.initial_rtptime(s);
        }
        let mut r = Receiver::<usize>::new([96].into_iter().collect(), RATE, options);
        let mut buf = MarkBuf::new(4096);
        let t_now = Instant::now();

        // True timestamps, in sequence order.
        let mut ts = Vec::with_capacity(pkts.len());
        let mut t = t0;
        for p in &pkts {
            ts.push(t);
            t += p.step;
        }

        // Arrivals: (ms, index, is a sender report).
        let mut arrivals: Vec<(u64, usize, bool)> = Vec::new();
        for (i, p) in pkts.iter().enumerate() {
            let at = 10 * i as u64 + p.jitter_ms;
            if !p.lost {
                arrivals.push((at, i, false));
                if p.duplicate {
                    arrivals.push((at + 5, i, false));
                }
            }
            if p.sender_report.is_some() {
                arrivals.push((10 * i as u64, i, true));
            }
        }
        arrivals.sort();

        let mut anchor = None;
        let mut prev: Option<usize> = None;
        let mut pop = |r: &mut Receiver<usize>, buf: &MarkBuf, now: Instant, anchor: &mut _| {
            while let Some(p) = r.pop(buf, now) {
                let i = p.item;
                assert_eq!(p.header.sequence_number(), seq0.wrapping_add(i as u16));
                if let Some(prev) = prev {
                    assert!(i > prev, "{i} after {prev}");
                    assert_eq!(p.continuity, Continuity::from_loss((i - prev - 1) as u16));
                } else {
                    assert_ne!(p.continuity, Continuity::Discontinuity);
                }
                prev = Some(i);
                check_mapped(anchor, true_start, ts[i], p.timestamp);
            }
        };
        for &(ms, i, is_sr) in &arrivals {
            let now = t_now + Duration::from_millis(ms);
            pop(&mut r, &buf, now, &mut anchor);
            if is_sr {
                let t = ts[i] + i64::from(pkts[i].sender_report.unwrap());
                let outcome = r.rtcp(&sender_report(SSRC, t as u32), now).unwrap();
                if let Some(mapped) = outcome.rtp_timestamp {
                    check_mapped(&mut anchor, true_start, t, mapped);
                }
                continue;
            }
            let raw = build_raw_rtp(seq0.wrapping_add(i as u16), ts[i] as u32, 96, SSRC, true, *b"x")
                .unwrap();
            let pos = buf.end();
            buf.extend(&raw);
            buf.advance_unparsed(buf.end());
            let header = PacketHeader::validate(&raw[..]).unwrap().header;
            r.push(&buf, header, pos, now, i);
            pop(&mut r, &buf, now, &mut anchor);
        }
        let end = arrivals.last().map_or(0, |a| a.0) + 10_000;
        pop(&mut r, &buf, t_now + Duration::from_millis(end), &mut anchor);
    }
}
