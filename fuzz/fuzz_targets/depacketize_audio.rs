// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Fuzzes audio depacketization (AAC per RFC 3640, simple audio, G.723, Opus)
//! with a fuzzed payload format; see `retina_fuzz::media` for the input format.

#![no_main]
use libfuzzer_sys::fuzz_target;
use retina_fuzz::media::Kind;

fuzz_target!(|data: &[u8]| retina_fuzz::media::run(Kind::Audio, data));
