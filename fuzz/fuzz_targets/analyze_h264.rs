// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Fuzzes the H264 analyzer with NAL units supplied directly, as a non-RTP
//! transport (FLV) does; see `retina_fuzz::analyzer` for the input format.

#![no_main]
use libfuzzer_sys::fuzz_target;
use retina_fuzz::h26x::Codec;

fuzz_target!(|data: &[u8]| retina_fuzz::analyzer::run(Codec::H264, data));
