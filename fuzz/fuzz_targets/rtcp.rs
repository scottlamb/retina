// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Fuzzes RTCP compound packet parsing: packet by packet via `PacketRef`, and
//! as a whole via `rtp::Receiver::rtcp`, which validates the compound packet
//! and handles sender reports and goodbyes.
//!
//! Input: `[expected_ssrc: u32 le]` then the compound packet.

#![no_main]
use libfuzzer_sys::fuzz_target;
use retina::rtcp::{PacketRef, TypedPacketRef};
use std::hint::black_box;
use std::num::NonZeroU32;
use std::time::Instant;

fuzz_target!(|data: &[u8]| {
    retina_fuzz::init_logging();
    let Some((ssrc, compound)) = data.split_first_chunk::<4>() else {
        return;
    };
    let mut rest = compound;
    let mut all_parsed = true;
    while !rest.is_empty() {
        let Ok((pkt, r)) = PacketRef::parse(rest) else {
            all_parsed = false;
            break;
        };
        assert!(r.len() < rest.len(), "parse made no progress");
        assert_eq!(pkt.raw().len() + r.len(), rest.len());
        assert_eq!(pkt.raw().len() % 4, 0);
        rest = r;
        black_box((pkt.payload_type(), pkt.count(), pkt.has_padding()));
        match pkt.as_typed() {
            Ok(Some(TypedPacketRef::SenderReport(sr))) => {
                black_box((sr.ssrc(), sr.ntp_timestamp(), sr.rtp_timestamp()));
            }
            Ok(Some(TypedPacketRef::ReceiverReport(rr))) => {
                black_box(rr.ssrc());
            }
            _ => {}
        }
        let _ = black_box(pkt.as_sender_report().map(|s| s.map(|s| s.ssrc())));
    }

    let mut receiver = retina::rtp::Receiver::<()>::new(
        [96].into_iter().collect(),
        NonZeroU32::new(90_000).unwrap(),
        retina::rtp::ReceiverOptions::default().ssrc(u32::from_le_bytes(*ssrc)),
    );
    let now = Instant::now();
    let r = receiver.rtcp(compound, now);
    if r.is_ok() {
        assert!(
            all_parsed && !compound.is_empty(),
            "receiver accepted an unparseable packet"
        );
    }
    // Again, with the state the first pass created.
    let r2 = receiver.rtcp(compound, now);
    assert_eq!(r.is_ok(), r2.is_ok());
    black_box((receiver.counters(), receiver.reception_report(now)));
});
