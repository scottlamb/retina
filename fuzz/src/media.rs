// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Audio and message (ONVIF metadata) depacketization from a fuzzed payload
//! format and packet sequence.
//!
//! Input format:
//!
//! ```text
//! [name_len: u8][encoding name][clock_rate: u32][channels: u8, 0 = none]
//! [fmtp_len: u16][fmtp, empty = none]
//! then records: [flags: u8][ts_delta: u16][len: u16][payload]
//! ```
//!
//! Integers are little-endian. Record flags: bit 0 is the RTP marker; bits
//! 1–2 are how many packets were lost before this one; bit 3 makes the
//! timestamp step backward by `ts_delta` rather than forward; bit 4 marks a
//! discontinuity (a sender restart) instead.

use std::num::{NonZeroU16, NonZeroU32};

use retina::buf::MarkBuf;
use retina::codec::{
    AudioDepacketizer, AudioFrameRef, AudioHandler, FrameFormat, Loss, MessageDepacketizer,
    MessageFrameRef, MessageHandler, PayloadFormat,
};
use retina::rtp::{Continuity, ReceivedPacketMeta, ReceivedPacketRef};

use crate::cursor::Cursor;

/// Bounds the bytes of a message, as a caller with a memory budget would.
pub const MAX_MESSAGE_BYTES: usize = 1 << 20;

/// An [`AudioHandler`] which checks each frame's data is readable.
#[derive(Default)]
pub struct AudioChecker {
    pub frames: usize,
    pub losses: usize,
}

impl<Ctx> AudioHandler<Ctx> for AudioChecker {
    fn audio_frame(&mut self, frame: &AudioFrameRef<'_, Ctx>) {
        self.frames += 1;
        let raw = frame
            .data(FrameFormat::MP4)
            .expect("raw audio frame data is always available");
        std::hint::black_box(&raw[..]);
        if let Ok(framed) = frame.data(FrameFormat::SIMPLE) {
            assert!(framed.len() >= raw.len());
            assert!(
                framed.ends_with(&raw),
                "framing should only prepend a header"
            );
        }
        std::hint::black_box((frame.timestamp(), frame.frame_length()));
    }

    fn loss(&mut self, loss: &Loss<'_, Ctx>) {
        self.losses += 1;
        std::hint::black_box(loss.reason());
    }
}

/// A [`MessageHandler`] which checks each message is within bounds.
#[derive(Default)]
pub struct MessageChecker {
    pub max_message_bytes: Option<usize>,
    pub messages: usize,
    pub losses: usize,
}

impl<Ctx> MessageHandler<Ctx> for MessageChecker {
    fn message_frame(&mut self, frame: &MessageFrameRef<'_, Ctx>) {
        self.messages += 1;
        if let Some(max) = self.max_message_bytes {
            assert!(
                frame.data().len() <= max,
                "message of {} bytes exceeds max_message_bytes {max}",
                frame.data().len()
            );
        }
        std::hint::black_box((frame.timestamp(), frame.data()));
    }

    fn loss(&mut self, loss: &Loss<'_, Ctx>) {
        self.losses += 1;
        std::hint::black_box(loss.reason());
    }
}

#[derive(Copy, Clone)]
pub enum Kind {
    Audio,
    Message,
}

enum Depacketizer {
    Audio(AudioDepacketizer<u64>, AudioChecker),
    Message(MessageDepacketizer<u64>, MessageChecker),
}

pub fn run(kind: Kind, data: &[u8]) {
    crate::init_logging();
    let mut c = Cursor(data);
    let name_len = usize::from(c.u8());
    let Ok(name) = std::str::from_utf8(c.bytes(name_len)) else {
        return;
    };
    let Some(clock_rate) = NonZeroU32::new(c.u32()) else {
        return;
    };
    let channels = NonZeroU16::new(u16::from(c.u8()));
    let Ok(fmtp) = std::str::from_utf8(c.section()) else {
        return;
    };
    let media = match kind {
        Kind::Audio => "audio",
        Kind::Message => "application",
    };
    let mut format = PayloadFormat::new(media, name.to_owned(), clock_rate.get());
    if let Some(ch) = channels {
        format = format.with_channels(ch);
    }
    if !fmtp.is_empty() {
        format = format.with_fmtp(fmtp);
    }
    let mut d = match kind {
        Kind::Audio => match AudioDepacketizer::new(&format) {
            Ok(d) => {
                let p = d.parameters();
                std::hint::black_box((p.rfc6381_codec(), p.frame_length(), p.clock_rate()));
                std::hint::black_box(p.extra_data(FrameFormat::MP4));
                let _ = p.mp4_sample_entry().build();
                Depacketizer::Audio(d, AudioChecker::default())
            }
            Err(_) => return,
        },
        Kind::Message => match MessageDepacketizer::new(&format) {
            Ok(mut d) => {
                d.set_max_message_bytes(MAX_MESSAGE_BYTES);
                Depacketizer::Message(
                    d,
                    MessageChecker {
                        max_message_bytes: Some(MAX_MESSAGE_BYTES),
                        ..Default::default()
                    },
                )
            }
            Err(_) => return,
        },
    };

    let mut buf = MarkBuf::new(4096);
    let mut ts: i64 = 0;
    let mut seq: u16 = 0;
    let mut i = 0u64;
    while !c.is_empty() {
        let flags = c.u8();
        let ts_delta = i64::from(c.u16());
        let payload = c.section();
        let lost = u16::from((flags >> 1) & 0b11);
        seq = seq.wrapping_add(lost);
        ts = if flags & 0b1000 != 0 {
            ts - ts_delta
        } else {
            ts + ts_delta
        };
        let Some(timestamp) = retina::Timestamp::new(ts, clock_rate, 0) else {
            return;
        };
        let continuity = if flags & 0b1_0000 != 0 {
            Continuity::Discontinuity
        } else {
            Continuity::from_loss(lost)
        };
        let meta = ReceivedPacketMeta::new(i, timestamp, 96, seq, 0, flags & 1 != 0, continuity);
        let pos = buf.end();
        buf.extend(payload);
        buf.advance_unparsed(buf.end());
        let len = u16::try_from(payload.len()).expect("section fits in u16");
        let pkt = ReceivedPacketRef::new(meta, &buf, pos, len);
        match &mut d {
            Depacketizer::Audio(d, h) => d.push(&pkt, h),
            Depacketizer::Message(d, h) => d.push(&pkt, h),
        }
        seq = seq.wrapping_add(1);
        i += 1;
    }
}
