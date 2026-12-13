// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! A byte cursor for the simple record formats of the stateful targets.
//!
//! Those targets take plain bytes rather than [`arbitrary`] structures so that
//! seeds can be converted from captures by a short script (see each target's
//! doc comment for its format). Reads past the end yield zeros or short
//! slices, so every input is valid.

/// Reads little-endian integers and length-prefixed sections from a slice.
#[derive(Clone, Copy)]
pub struct Cursor<'a>(pub &'a [u8]);

impl<'a> Cursor<'a> {
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn u8(&mut self) -> u8 {
        match self.0.split_first() {
            Some((&b, rest)) => {
                self.0 = rest;
                b
            }
            None => 0,
        }
    }

    pub fn u16(&mut self) -> u16 {
        u16::from_le_bytes([self.u8(), self.u8()])
    }

    pub fn u32(&mut self) -> u32 {
        u32::from_le_bytes([self.u8(), self.u8(), self.u8(), self.u8()])
    }

    /// Returns the next `n` bytes, or as many as remain.
    pub fn bytes(&mut self, n: usize) -> &'a [u8] {
        let (a, b) = self.0.split_at(n.min(self.0.len()));
        self.0 = b;
        a
    }

    /// Returns a section: a `u16` length, then that many bytes.
    pub fn section(&mut self) -> &'a [u8] {
        let n = usize::from(self.u16());
        self.bytes(n)
    }

    /// Returns a record: a tag byte and a section, or `None` at the end.
    pub fn record(&mut self) -> Option<(u8, &'a [u8])> {
        if self.is_empty() {
            return None;
        }
        let tag = self.u8();
        Some((tag, self.section()))
    }

    pub fn rest(self) -> &'a [u8] {
        self.0
    }
}
