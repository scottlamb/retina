// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Fuzzes `rtp::Receiver`: SSRC selection, the per-source reorder buffer, and
//! timestamp mapping, with arbitrary sequences of packets (sequence number,
//! timestamp, SSRC, payload type), arrival times, RTCP, and reports.
//!
//! Checks that each packet returned is one pushed, returned at most once,
//! from the selected source, with its data still in the buffer; that each
//! returned packet's continuity matches its sequence number; and that once
//! due packets are popped, no timeout is already due.
//!
//! Input format (integers little-endian):
//!
//! ```text
//! [flags: u8][ssrc: u32][initial_seq: u16][initial_rtptime: u32]
//! [max_delay_ms: u16][max_packets: u16]
//! then ops: [op: u8] followed by its arguments
//! ```
//!
//! `flags` bits 0–2 set `ReceiverOptions::{ssrc, initial_sequence_number,
//! initial_rtptime}`; bit 3 sets the `ReorderOptions` (else defaults).
//!
//! Ops, by `op % 5`:
//!
//! 0.  Push a raw packet: `[dt_ms: u8][len: u16][bytes]`.
//! 1.  Push a synthetic packet relative to the previous one:
//!     `[source: u8][seq_delta: i8][ts_delta: i16][bits: u8][dt_ms: u8]`.
//!     `source % 4` picks one of 4 SSRCs; `bits` bit 0 is the marker, bit 1
//!     picks payload type 97 (else 96), bit 2 picks 72 (as RTCP misread).
//! 2.  Pop all due packets at `[dt_ms: u16]` later.
//! 3.  An RTCP compound packet: `[len: u16][bytes]`.
//! 4.  A reception report.

#![no_main]
use libfuzzer_sys::fuzz_target;
use retina::buf::MarkBuf;
use retina::rtp::{Continuity, PacketHeader, Receiver, ReceiverOptions, ReorderOptions};
use retina_fuzz::cursor::Cursor;
use std::hint::black_box;
use std::num::NonZeroU32;
use std::time::{Duration, Instant};

const SSRCS: [u32; 4] = [0x1234_5678, 0x9abc_def0, 0, 0xffff_ffff];

struct Pushed {
    pos: u64,
    bytes: Vec<u8>,
    popped: bool,
}

fuzz_target!(|data: &[u8]| {
    retina_fuzz::init_logging();
    let mut c = Cursor(data);
    let flags = c.u8();
    let ssrc = c.u32();
    let initial_seq = c.u16();
    let initial_rtptime = c.u32();
    let max_delay_ms = c.u16();
    let max_packets = c.u16();
    let mut options = ReceiverOptions::default();
    if flags & 1 != 0 {
        options = options.ssrc(ssrc);
    }
    if flags & 2 != 0 {
        options = options.initial_sequence_number(initial_seq);
    }
    if flags & 4 != 0 {
        options = options.initial_rtptime(initial_rtptime);
    }
    if flags & 8 != 0 {
        options = options.reorder(
            ReorderOptions::default()
                .max_delay(Duration::from_millis(u64::from(max_delay_ms)))
                .max_packets(max_packets),
        );
    }
    let mut r = Receiver::<usize>::new(
        [96, 97].into_iter().collect(),
        NonZeroU32::new(90_000).unwrap(),
        options,
    );
    let mut buf = MarkBuf::new(4096);
    let mut now = Instant::now();
    let mut pushed: Vec<Pushed> = Vec::new();
    let mut last_popped: Option<(u32, u16)> = None;
    let mut seq: u16 = 0;
    let mut ts: u32 = 0;

    let push = |r: &mut Receiver<usize>,
                buf: &mut MarkBuf,
                pushed: &mut Vec<Pushed>,
                now: Instant,
                pkt: &[u8]| {
        let Ok(v) = PacketHeader::validate(pkt) else {
            return;
        };
        let pos = buf.end();
        buf.extend(pkt);
        buf.advance_unparsed(buf.end());
        let outcome = r.push(buf, v.header, pos, now, pushed.len());
        black_box(outcome);
        pushed.push(Pushed {
            pos,
            bytes: pkt.to_vec(),
            popped: false,
        });
    };

    while !c.is_empty() {
        match c.u8() % 5 {
            0 => {
                now += Duration::from_millis(u64::from(c.u8()));
                let pkt = c.section();
                push(&mut r, &mut buf, &mut pushed, now, pkt);
            }
            1 => {
                let source = SSRCS[usize::from(c.u8() % 4)];
                seq = seq.wrapping_add_signed(i16::from(c.u8() as i8));
                ts = ts.wrapping_add_signed(i32::from(c.u16() as i16));
                let bits = c.u8();
                now += Duration::from_millis(u64::from(c.u8()));
                let pt = if bits & 4 != 0 {
                    72
                } else if bits & 2 != 0 {
                    97
                } else {
                    96
                };
                let mut pkt = [0u8; 13];
                pkt[0] = 2 << 6;
                pkt[1] = (u8::from(bits & 1 != 0) << 7) | pt;
                pkt[2..4].copy_from_slice(&seq.to_be_bytes());
                pkt[4..8].copy_from_slice(&ts.to_be_bytes());
                pkt[8..12].copy_from_slice(&source.to_be_bytes());
                pkt[12] = b'x';
                push(&mut r, &mut buf, &mut pushed, now, &pkt);
            }
            2 => {
                now += Duration::from_millis(u64::from(c.u16()));
                while let Some(p) = r.pop(&buf, now) {
                    let selected = r.selected_ssrc();
                    assert_eq!(Some(p.header.ssrc()), selected, "popped unselected source");
                    let entry = &mut pushed[p.item];
                    assert!(!entry.popped, "packet {} returned twice", p.item);
                    entry.popped = true;
                    let len = entry.bytes.len();
                    let data = buf.split(entry.pos, len);
                    let (a, b) = data.slices();
                    assert_eq!(
                        [a, b].concat(),
                        entry.bytes,
                        "returned packet's data changed"
                    );
                    let seq = p.header.sequence_number();
                    if let Some((last_ssrc, last_seq)) = last_popped
                        && last_ssrc == p.header.ssrc()
                    {
                        let gap = seq.wrapping_sub(last_seq).wrapping_sub(1);
                        match p.continuity {
                            Continuity::Contiguous => assert_eq!(gap, 0, "contiguous with a gap"),
                            Continuity::Lost(n) => assert_eq!(gap, n.get(), "wrong loss count"),
                            _ => {}
                        }
                    }
                    last_popped = Some((p.header.ssrc(), seq));
                    black_box(p.timestamp);
                }
                if let Some(t) = r.poll_timeout() {
                    assert!(t > now, "timeout is due after popping");
                }
            }
            3 => {
                let compound = c.section();
                let _ = black_box(r.rtcp(compound, now));
            }
            _ => {
                black_box(r.reception_report(now));
                black_box(r.counters());
            }
        }
    }
});
