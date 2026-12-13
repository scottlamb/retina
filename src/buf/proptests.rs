// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Property tests of [`MarkBuf`] against a model: the buffered bytes as a
//! `VecDeque`, and each mark's position and whether it's been revoked.
//!
//! The model follows `MarkBuf`'s documented retention rules. Space is
//! reclaimed only when the buffer is filled, up to the oldest mark (or
//! `unparsed()` if none). If that retains more than
//! [`MarkBuf::set_max_retained`] bytes before `unparsed()`, only that many
//! are kept, and the marks before them are revoked. So, after every
//! operation:
//!
//! *   the buffer's start, end and unparsed position match the model's, and
//!     every byte from the start on reads back as written;
//! *   no fill discards unparsed bytes, or bytes after a mark that isn't
//!     revoked;
//! *   a mark is revoked exactly when the model says so, and never
//!     un-revoked.

use std::collections::VecDeque;

use proptest::prelude::*;

use super::*;

#[derive(Clone, Debug)]
enum Op {
    /// [`MarkBuf::extend`] with this many bytes.
    Extend(usize),

    /// [`MarkBuf::spare_capacity`] with `reserve`, then writes up to `write`
    /// bytes, as much as fits.
    Fill {
        reserve: usize,
        write: usize,
    },

    /// Advances `unparsed()` by up to this many bytes.
    Parse(usize),

    /// Adds a mark at an offset (modulo the range allowed) from the start.
    AddMark(usize),

    /// Drops a mark, by index (modulo the number held).
    DropMark(usize),

    /// Moves a mark, by index, forward by up to an offset (modulo the range
    /// allowed). A no-op on a revoked mark.
    MoveMark(usize, usize),

    SetMaxRetained(usize),
}

fn op() -> impl Strategy<Value = Op> {
    prop_oneof![
        4 => (0usize..300).prop_map(Op::Extend),
        2 => (0usize..300, 0usize..600).prop_map(|(reserve, write)| Op::Fill { reserve, write }),
        4 => (0usize..300).prop_map(Op::Parse),
        3 => any::<usize>().prop_map(Op::AddMark),
        2 => any::<usize>().prop_map(Op::DropMark),
        2 => (any::<usize>(), any::<usize>()).prop_map(|(i, o)| Op::MoveMark(i, o)),
        1 => prop_oneof![Just(usize::MAX), 0usize..400].prop_map(Op::SetMaxRetained),
    ]
}

/// The byte written at stream position `pos`, distinct across the ring's
/// sizes so misplaced bytes show.
fn byte_at(pos: u64) -> u8 {
    (pos ^ (pos >> 7) ^ (pos >> 13)) as u8
}

#[derive(Debug)]
struct ModelMark {
    pos: u64,
    revoked: bool,
}

#[derive(Debug, Default)]
struct Model {
    /// Bytes from `start` to the end.
    data: VecDeque<u8>,
    start: u64,
    unparsed: u64,
    max_retained: Option<u64>,
    marks: Vec<ModelMark>,
}

impl Model {
    fn end(&self) -> u64 {
        self.start + self.data.len() as u64
    }

    /// Reclaims space, as each fill does first.
    fn reclaim(&mut self) {
        let mut floor = self
            .marks
            .iter()
            .filter(|m| !m.revoked)
            .map(|m| m.pos)
            .min()
            .unwrap_or(self.unparsed);
        if let Some(max) = self.max_retained {
            let min_floor = self.unparsed.saturating_sub(max);
            if floor < min_floor {
                for m in &mut self.marks {
                    m.revoked |= m.pos < min_floor;
                }
                floor = min_floor;
            }
        }
        assert!(floor >= self.start && floor <= self.unparsed);
        self.data.drain(..(floor - self.start) as usize);
        self.start = floor;
    }

    fn write(&mut self, n: usize) {
        let end = self.end();
        self.data.extend((end..end + n as u64).map(byte_at));
    }
}

fn check(buf: &MarkBuf, marks: &[Mark], model: &Model) {
    assert_eq!(buf.start(), model.start);
    assert_eq!(buf.end(), model.end());
    assert_eq!(buf.unparsed(), model.unparsed);
    assert_eq!(buf.unparsed_len(), (model.end() - model.unparsed) as usize);
    let all = buf.split(model.start, model.data.len()).to_vec();
    assert!(all.iter().eq(model.data.iter()), "buffered bytes differ");
    let unparsed = buf.unparsed_split().to_vec();
    assert!(
        unparsed
            .iter()
            .eq(model.data.range((model.unparsed - model.start) as usize..)),
        "unparsed bytes differ"
    );
    assert_eq!(marks.len(), model.marks.len());
    for (m, mm) in marks.iter().zip(&model.marks) {
        assert_eq!(m.pos(), mm.pos);
        assert_eq!(m.is_revoked(), mm.revoked, "{m:?}");
        assert!(m.belongs_to(buf));
        if !mm.revoked {
            assert!(m.pos() >= buf.start());
        }
    }
}

fn run(initial_capacity: usize, ops: &[Op]) {
    let mut buf = MarkBuf::new(initial_capacity);
    let mut marks: Vec<Mark> = Vec::new();
    let mut model = Model::default();
    for op in ops {
        match *op {
            Op::Extend(n) => {
                model.reclaim();
                let data: Vec<u8> = (buf.end()..buf.end() + n as u64).map(byte_at).collect();
                buf.extend(&data);
                model.write(n);
            }
            Op::Fill { reserve, write } => {
                model.reclaim();
                let end = buf.end();
                let (s1, s2) = buf.spare_capacity(reserve);
                assert!(s1.len() + s2.len() >= reserve);
                let n = write.min(s1.len() + s2.len());
                for (i, b) in s1.iter_mut().chain(s2.iter_mut()).take(n).enumerate() {
                    *b = byte_at(end + i as u64);
                }
                buf.advance_end(n);
                model.write(n);
            }
            Op::Parse(n) => {
                let to = (model.unparsed + n as u64).min(model.end());
                buf.advance_unparsed(to);
                model.unparsed = to;
            }
            Op::AddMark(o) => {
                let range = model.unparsed - model.start + 1;
                let pos = model.start + o as u64 % range;
                marks.push(buf.add_mark_at(pos));
                model.marks.push(ModelMark {
                    pos,
                    revoked: false,
                });
            }
            Op::DropMark(i) => {
                if !marks.is_empty() {
                    let i = i % marks.len();
                    marks.remove(i);
                    model.marks.remove(i);
                }
            }
            Op::MoveMark(i, o) => {
                if !marks.is_empty() {
                    let i = i % marks.len();
                    let mm = &mut model.marks[i];
                    if !mm.revoked {
                        let range = model.unparsed - mm.pos + 1;
                        mm.pos += o as u64 % range;
                        marks[i].move_forward(mm.pos);
                    }
                }
            }
            Op::SetMaxRetained(n) => {
                buf.set_max_retained(n);
                model.max_retained = (n != usize::MAX).then_some(n as u64);
            }
        }
        check(&buf, &marks, &model);
    }

    // Dropping the marks in any order (revoked or not) leaves none behind.
    drop(marks);
    buf.extend(b"");
    model.marks.clear();
    model.reclaim();
    assert_eq!(buf.start(), buf.unparsed());
    check(&buf, &[], &model);
}

proptest! {
    #[test]
    fn mark_buf(
        initial_capacity in 0usize..64,
        ops in prop::collection::vec(op(), 0..200),
    ) {
        run(initial_capacity, &ops);
    }
}
