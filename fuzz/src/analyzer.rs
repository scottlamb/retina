// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! The H.264 and H.265 analyzers (`NalAnalyzer`), fed NAL units directly, as a
//! non-RTP transport such as FLV does.
//!
//! Three analyzers run side by side on the same calls: one accumulating and
//! one streaming, both given every `stream` call, and one accumulating that's
//! never given `stream` calls (it's optional). Their events must agree, and
//! [`CheckingHandler`] checks each frame's streamed data against its
//! accumulated form.
//!
//! Input format: `[flags: u8]`, then records `[op: u8][len: u16 le][bytes]`.
//! Flag bit 0 starts the analyzers with the parameters of a fixed SPS/PPS
//! (as from an out-of-band decoder configuration record). The low nibble of
//! `op` selects the call; the harness inserts the calls the API's
//! preconditions need (e.g. `start_au` before a NAL), so every input is a
//! valid call sequence:
//!
//! | op | call |
//! |----|------|
//! | 0 | `push_nal(bytes)` |
//! | 1 | `start_nal(header, body)`, the header being the first 1 (H.264) or 2 (H.265) bytes |
//! | 2 | `extend_nal(bytes)` |
//! | 3 | `finish_nal` |
//! | 4 | `start_au`, with the timestamp advanced by `op >> 4` × 3000 |
//! | 5 | `finish_au` |
//! | 6 | `stream` |
//! | 7 | `discontinuity` |
//! | 8 | `push_parameter_set(bytes)` |
//! | other | ignored |

use std::num::NonZeroU32;

use retina::buf::MarkBuf;
use retina::codec::Accumulate;
use retina::codec::h26x::NalAnalyzer;

use crate::CheckingHandler;
use crate::cursor::Cursor;
use crate::h26x::Codec;

struct Lane {
    analyzer: Box<dyn NalAnalyzer<u64>>,
    handler: CheckingHandler,
    streams: bool,
}

// Some of the macros' assignments are dead at some expansion sites.
#[allow(unused_assignments)]
pub fn run(codec: Codec, data: &[u8]) {
    crate::init_logging();
    let mut c = Cursor(data);
    let flags = c.u8();
    let params = (flags & 1 != 0).then(|| {
        let (encoding, fmtp) = crate::h26x::default_fmtp(codec);
        retina::codec::VideoDepacketizer::<u64>::new(
            &retina::codec::PayloadFormat::new("video", encoding, 90_000).with_fmtp(fmtp),
        )
        .unwrap()
        .parameters()
        .unwrap()
        .clone()
    });
    let new = || -> Box<dyn NalAnalyzer<u64>> {
        match (codec, &params) {
            (Codec::H264, None) => Box::new(retina::codec::h264::Analyzer::new()),
            (Codec::H264, Some(p)) => {
                Box::new(retina::codec::h264::Analyzer::with_parameters(p).unwrap())
            }
            (Codec::H265, None) => Box::new(retina::codec::h265::Analyzer::new()),
            (Codec::H265, Some(p)) => {
                Box::new(retina::codec::h265::Analyzer::with_parameters(p).unwrap())
            }
        }
    };
    let mut lanes = [
        Lane {
            analyzer: new(),
            handler: CheckingHandler::new(Accumulate::Yes, true),
            streams: true,
        },
        Lane {
            analyzer: new(),
            handler: CheckingHandler::new(Accumulate::No, true),
            streams: true,
        },
        Lane {
            analyzer: new(),
            handler: CheckingHandler::new(Accumulate::Yes, true),
            streams: false,
        },
    ];
    let hdr_len = match codec {
        Codec::H264 => 1,
        Codec::H265 => 2,
    };
    let clock_rate = NonZeroU32::new(90_000).unwrap();
    let mut buf = MarkBuf::new(4096);
    let mut ts: i64 = 0;
    // These track the API's preconditions.
    let mut in_au = false;
    let mut in_nal = false;
    let mut i = 0u64;

    // Appends `bytes` to `buf`, returning their position.
    let append = |buf: &mut MarkBuf, bytes: &[u8]| -> u64 {
        let pos = buf.end();
        buf.extend(bytes);
        buf.advance_unparsed(buf.end());
        pos
    };

    macro_rules! each {
        (|$a:ident, $h:ident| $body:expr) => {
            for lane in &mut lanes {
                let $a = &mut *lane.analyzer;
                let $h = &mut lane.handler;
                let _ = &$h;
                $body;
            }
        };
    }
    macro_rules! finish_nal {
        () => {
            if in_nal {
                each!(|a, _h| a.finish_nal().unwrap());
                in_nal = false;
            }
        };
    }
    macro_rules! start_au {
        () => {
            if !in_au {
                let timestamp = retina::Timestamp::new(ts, clock_rate, 0).unwrap();
                each!(|a, _h| a.start_au(timestamp, i));
                in_au = true;
            }
        };
    }
    macro_rules! finish_au {
        () => {
            if in_au {
                each!(|a, h| a.finish_au(&buf, &i, h));
                in_au = false;
                in_nal = false;
            }
        };
    }

    while let Some((op, bytes)) = c.record() {
        i += 1;
        match op & 0xf {
            0 => {
                finish_nal!();
                start_au!();
                let pos = append(&mut buf, bytes);
                let mut results = Vec::new();
                each!(|a, _h| results.push(a.push_nal(&buf, pos, bytes.len()).is_ok()));
                assert!(results.windows(2).all(|w| w[0] == w[1]));
            }
            1 => {
                finish_nal!();
                start_au!();
                let (header, body) = bytes.split_at(hdr_len.min(bytes.len()));
                let pos = append(&mut buf, body);
                let mut results = Vec::new();
                each!(|a, _h| results.push(a.start_nal(header, &buf, pos, body.len()).is_ok()));
                assert!(results.windows(2).all(|w| w[0] == w[1]));
                in_nal = results[0];
            }
            2 if in_nal => {
                let pos = append(&mut buf, bytes);
                let mut results = Vec::new();
                each!(|a, _h| results.push(a.extend_nal(&buf, pos, bytes.len()).is_ok()));
                assert!(results.windows(2).all(|w| w[0] == w[1]));
            }
            3 => finish_nal!(),
            4 => {
                finish_au!();
                ts += i64::from(op >> 4) * 3000;
                start_au!();
            }
            5 => finish_au!(),
            6 => {
                for lane in lanes.iter_mut().filter(|l| l.streams) {
                    lane.analyzer.stream(&buf, &mut lane.handler);
                }
            }
            7 => {
                each!(|a, h| a.discontinuity(&i, h));
                in_au = false;
                in_nal = false;
            }
            8 => {
                finish_au!();
                let mut results = Vec::new();
                each!(|a, _h| results.push(a.push_parameter_set(bytes).is_ok()));
                assert!(results.windows(2).all(|w| w[0] == w[1]));
            }
            _ => {}
        }
        for lane in &lanes {
            assert_eq!(
                lane.analyzer.parameters(),
                lanes[0].analyzer.parameters(),
                "analyzers disagree on parameters"
            );
        }
    }
    finish_au!();
    let [a, b, c] = &lanes;
    assert_eq!(
        a.handler.events, b.handler.events,
        "streaming changed events"
    );
    assert_eq!(
        a.handler.events, c.handler.events,
        "stream calls changed events"
    );
    assert_eq!(a.handler.frames, c.handler.frames);
    // Unlike the depacketizers' output, these frames needn't pass
    // `validate_avcc_frame`: the analyzer passes NAL units through as the
    // transport supplies them, trailing zeros and Annex B sequences included.
    // They're still well-formed length-prefixed NAL units.
    for f in &a.handler.frames {
        let mut rest = &f[..];
        while !rest.is_empty() {
            let (len, r) = rest.split_first_chunk::<4>().expect("length prefix");
            let len = u32::from_be_bytes(*len) as usize;
            assert!(len > 0, "empty NAL in {f:02x?}");
            rest = &r[len..];
        }
    }
}
