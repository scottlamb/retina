// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Fuzzes the server's sans-I/O `ConnectionCore` with fuzzed client bytes; see
//! `retina_fuzz::server` for the input format.

#![no_main]
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| retina_fuzz::server::run(data));
