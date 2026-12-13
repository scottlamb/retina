// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Fuzzes the client's sans-I/O `SessionCore` against a fuzzed server; see
//! `retina_fuzz::client` for the input format.

#![no_main]
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| retina_fuzz::client::run(data));
