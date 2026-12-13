// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! Checks [`FrameDeps`], [`DecodeTracker`], and [`CatchupIndex`] for
//! self-consistency, on any stream. See [`crate::frame_deps`] for checks
//! against the stream's true references.

use std::collections::{BTreeMap, HashMap, HashSet};

use retina::codec::{Catchup, CatchupIndex, DecodeTracker, FrameDeps};

/// The most frames per input for which to check plans, as the time is
/// quadratic.
pub const MAX_FRAMES: usize = 256;

/// Follows one depacketizer's frames.
#[derive(Default)]
pub struct DepsChecker {
    /// The frame in progress.
    started: Option<FrameDeps>,
    last_seq: u64,

    /// Every frame, by `seq`, with its size.
    history: HashMap<u64, (FrameDeps, usize)>,

    /// A destination sent every frame.
    full: DecodeTracker,

    /// A destination which joined via a plan after the last frame.
    joiner: Option<DecodeTracker>,

    index: CatchupIndex,

    /// What `index` should retain.
    retained: BTreeMap<u64, usize>,
}

impl DepsChecker {
    pub fn frame_start(&mut self, deps: &FrameDeps) {
        self.check_deps(deps);
        self.started = Some(*deps);
    }

    /// Notes that the frame in progress, if any, was abandoned.
    pub fn loss(&mut self) {
        if let Some(d) = self.started.take() {
            self.last_seq = d.seq();
        }
    }

    pub fn frame_end(&mut self, deps: &FrameDeps, bytes: usize) {
        let started = self.started.take().expect("frame started");
        assert_eq!(started.seq(), deps.seq(), "seq changed during frame");
        self.check_deps(deps);
        self.last_seq = deps.seq();

        // `CatchupIndex` promises that after a plan, the next frame is
        // decodable, unless it wasn't anyway or needs the previous GOP.
        if let Some(j) = &self.joiner
            && self.full.can_use(deps)
            && self.within_gop(deps)
        {
            assert!(j.can_use(deps), "{deps:?} undecodable after plan: {j:?}");
        }
        self.full.delivered(deps);
        if self.history.len() == MAX_FRAMES {
            self.joiner = None;
            return;
        }

        self.history.insert(deps.seq(), (*deps, bytes));
        self.retained.insert(deps.seq(), bytes);
        let mut prev = 0;
        for s in self.index.push(deps, bytes) {
            assert!(s > prev, "evicted seqs out of order");
            prev = s;
            assert!(self.retained.remove(&s).is_some(), "evicted {s} again");
        }
        assert!(self.index.retained().eq(self.retained.keys().copied()));
        assert_eq!(
            self.index.retained_bytes(),
            self.retained.values().sum::<usize>()
        );
        assert!(self.retained.contains_key(&deps.seq()));
        if deps.rap_seq() == 0 {
            // There may never be a random access point.
            assert_eq!(self.retained.len(), 1, "index grows without bound");
        }
        self.joiner = self.check_plan(&DecodeTracker::default()).map(|(_, t)| t);

        // There's a plan if everything it needs was seen.
        let seen = |s| {
            self.history
                .get(&s)
                .is_some_and(|(d, _)| self.within_gop(d))
        };
        if deps.rap_seq() != 0
            && self.within_gop(deps)
            && deps.live().all(|s| s < deps.rap_seq() || seen(s))
        {
            assert!(self.joiner.is_some(), "no plan to {deps:?}");
        }
    }

    pub fn index(&self) -> &CatchupIndex {
        &self.index
    }

    /// Returns a tracker of a destination sent every frame.
    pub fn full(&self) -> &DecodeTracker {
        &self.full
    }

    /// Returns the highest `seq` seen.
    pub fn last_seq(&self) -> u64 {
        self.last_seq
    }

    /// Plans for `dest`, returning the plan and `dest` after following it.
    ///
    /// Checks that the plan is what one made with every frame buffered would
    /// be, and that each frame is decodable in turn.
    pub fn check_plan(&self, dest: &DecodeTracker) -> Option<(Catchup, DecodeTracker)> {
        let plan = self.index.plan(dest);
        let newest = &self.history.get(&self.last_seq)?.0;
        let all = Catchup::plan_with(newest, dest, |s| self.history.get(&s).copied());
        if plan.is_none() && all.is_some() && self.target_keeps_evicted_rasl(newest) {
            return None;
        }
        assert_eq!(plan, all, "index's plan for {dest:?} at {newest:?}");
        let plan = plan?;
        let mut dest = dest.clone();
        let mut bytes = 0;
        for s in plan.seqs() {
            let (d, b) = &self.history[s];
            assert!(self.retained.contains_key(s), "planned {s} isn't retained");
            assert!(dest.can_use(d), "planned {d:?} undecodable: {dest:?}");
            dest.delivered(d);
            bytes += b;
        }
        assert_eq!(plan.bytes(), bytes);
        Some((plan, dest))
    }

    /// Returns true if a plan's target keeps as a reference a picture the index
    /// evicted because it needs the previous GOP.
    ///
    /// The index evicts such pictures while they're the newest frames, and
    /// then can't tell that a plan needn't include them, so it has no plan. The
    /// destination waits for the next random access point.
    fn target_keeps_evicted_rasl(&self, newest: &FrameDeps) -> bool {
        let rap_seq = newest.rap_seq();
        let target = (rap_seq..=newest.seq())
            .rev()
            .filter_map(|s| self.history.get(&s))
            .find(|(d, _)| d.refs().all(|r| r >= rap_seq));
        target.is_some_and(|(t, _)| {
            t.live().any(|s| {
                s >= rap_seq
                    && !self.retained.contains_key(&s)
                    && self
                        .history
                        .get(&s)
                        .is_some_and(|(d, _)| !self.within_gop(d))
            })
        })
    }

    /// Returns true if everything `deps` needs, transitively, is known and no
    /// earlier than its random access point.
    pub fn within_gop(&self, deps: &FrameDeps) -> bool {
        let mut seen = HashSet::new();
        let mut stack: Vec<u64> = deps.refs().collect();
        while let Some(s) = stack.pop() {
            if s < deps.rap_seq() {
                return false;
            }
            if seen.insert(s) {
                let Some((d, _)) = self.history.get(&s) else {
                    return false;
                };
                stack.extend(d.refs());
            }
        }
        true
    }

    fn check_deps(&self, deps: &FrameDeps) {
        let seq = deps.seq();
        assert!(seq > self.last_seq, "{deps:?} after {}", self.last_seq);
        assert!(deps.rap_seq() <= seq);
        let distinct = |mut v: Vec<u64>| {
            let len = v.len();
            v.sort_unstable();
            v.dedup();
            v.len() == len
        };
        assert!(deps.refs().all(|r| 0 < r && r < seq), "{deps:?}");
        assert!(deps.live().all(|r| 0 < r && r <= seq), "{deps:?}");
        assert!(distinct(deps.refs().collect()), "{deps:?}");
        assert!(distinct(deps.live().collect()), "{deps:?}");
    }
}
