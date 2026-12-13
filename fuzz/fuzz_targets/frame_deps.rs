// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Fuzzes frame dependencies (`DecodeTracker`, `CatchupIndex`, and
//! `VideoFrameInfo::with_deps`) against streams whose true references are
//! known; see `retina_fuzz::frame_deps` for the checks and the input format.

#![no_main]
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| retina_fuzz::frame_deps::run(data));
