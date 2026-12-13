// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Fuzzes ONVIF metadata depacketization with a fuzzed payload format; see
//! `retina_fuzz::media` for the input format.

#![no_main]
use libfuzzer_sys::fuzz_target;
use retina_fuzz::media::Kind;

fuzz_target!(|data: &[u8]| retina_fuzz::media::run(Kind::Message, data));
