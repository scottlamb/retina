// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Shared harness for the allocation tests (`tests/alloc_*.rs`).
//!
//! Each test binary that includes this module gets [`Counting`] as its global
//! allocator. It counts allocations made by the *calling thread* only, so a
//! test must do all the work it measures on one thread (e.g. a current-thread
//! tokio runtime) and anything it doesn't (e.g. a canned server) on others.
//! Tests within a binary run on separate threads, so they don't disturb each
//! other's counts.
//!
//! These tests run without a tracing subscriber, as an enabled subscriber may
//! allocate; `tests/alloc_logging.rs` checks that the hot path doesn't log at
//! `info` or above.

#![allow(dead_code)] // not every test binary uses every helper.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

#[cfg(feature = "tokio")]
pub mod client;
pub mod media;
#[cfg(feature = "tokio")]
pub mod server;

/// A global allocator which counts the calling thread's allocations.
pub struct Counting;

thread_local! {
    static ALLOCS: Cell<u64> = const { Cell::new(0) };
    static BYTES: Cell<u64> = const { Cell::new(0) };
    static LIVE: Cell<i64> = const { Cell::new(0) };
}

thread_local! {
    static BACKTRACES: Cell<u32> = const { Cell::new(0) };
    static IN_BACKTRACE: Cell<bool> = const { Cell::new(false) };
}

/// Prints (to stderr) the Retina frames of the backtraces of the calling
/// thread's next `n` allocations. A debugging aid for when a test fails:
/// call it at the start of the GOP in question.
pub fn print_backtraces_of_next(n: u32) {
    BACKTRACES.with(|b| b.set(n));
}

fn note(allocs: u64, bytes: usize, live_delta: isize) {
    if allocs > 0
        && BACKTRACES.try_with(Cell::get).unwrap_or(0) > 0
        && !IN_BACKTRACE.with(|i| i.replace(true))
    {
        BACKTRACES.with(|b| b.set(b.get() - 1));
        let bt = std::backtrace::Backtrace::force_capture().to_string();
        let frames: Vec<&str> = bt
            .lines()
            .map(str::trim)
            .filter(|l| l.contains("retina::") && !l.contains("alloc_harness"))
            .take(8)
            .collect();
        eprintln!("allocation of {bytes} bytes: {}", frames.join(" <- "));
        IN_BACKTRACE.with(|i| i.set(false));
    }
    // `try_with` because the allocator may be called during thread teardown.
    let _ = ALLOCS.try_with(|c| c.set(c.get() + allocs));
    let _ = BYTES.try_with(|c| c.set(c.get() + bytes as u64));
    let _ = LIVE.try_with(|c| c.set(c.get() + live_delta as i64));
}

// SAFETY: defers to `System`.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        note(1, l.size(), l.size() as isize);
        unsafe { System.alloc(l) }
    }

    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        note(1, l.size(), l.size() as isize);
        unsafe { System.alloc_zeroed(l) }
    }

    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        note(0, 0, -(l.size() as isize));
        unsafe { System.dealloc(p, l) }
    }

    unsafe fn realloc(&self, p: *mut u8, l: Layout, new_size: usize) -> *mut u8 {
        note(1, new_size, new_size as isize - l.size() as isize);
        unsafe { System.realloc(p, l, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// A snapshot of the calling thread's allocation counters.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Allocations, including reallocations.
    pub allocs: u64,

    /// Bytes requested by those allocations (the new size, for reallocations).
    pub bytes: u64,

    /// Bytes allocated and not yet freed, by this thread. (Memory allocated on
    /// one thread and freed on another skews this; the tests avoid that.)
    pub live: i64,
}

impl Counts {
    #[inline]
    pub fn now() -> Self {
        Counts {
            allocs: ALLOCS.with(Cell::get),
            bytes: BYTES.with(Cell::get),
            live: LIVE.with(Cell::get),
        }
    }

    /// Returns the allocations and bytes since `earlier`, and the live bytes now.
    #[inline]
    pub fn since(self, earlier: Counts) -> Counts {
        Counts {
            allocs: self.allocs - earlier.allocs,
            bytes: self.bytes - earlier.bytes,
            live: self.live,
        }
    }
}

/// Runs `f`, returning its result and the allocations it made.
pub fn count<R>(f: impl FnOnce() -> R) -> (R, Counts) {
    let before = Counts::now();
    let r = f();
    (r, Counts::now().since(before))
}
