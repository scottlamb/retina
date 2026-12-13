// Copyright (C) The Retina Authors
// SPDX-License-Identifier: MIT OR Apache-2.0

//! As in `alloc_client.rs`, with a tracing subscriber at `info`, to show the
//! hot path logs nothing (and so costs nothing more) at that level once
//! warmed up. Separate from `alloc_client.rs` because a subscriber changes
//! every callsite's interest process-wide.

mod alloc_harness;

use std::cell::{Cell, RefCell};

use alloc_harness::client::{LossPattern, Report, Scenario, run};
use alloc_harness::media::Codec;
use tracing::Metadata;
use tracing_subscriber::layer::SubscriberExt as _;

thread_local! {
    static EVENTS: Cell<u64> = const { Cell::new(0) };

    /// The first few events' metadata, kept without allocating.
    static FIRST_EVENTS: RefCell<[Option<&'static Metadata<'static>>; 16]> =
        const { RefCell::new([None; 16]) };
}

/// Counts events (that pass the subscriber's filter) on the calling thread.
struct CountEvents;

impl<S: tracing::Subscriber> tracing_subscriber::Layer<S> for CountEvents {
    fn on_event(&self, event: &tracing::Event<'_>, _: tracing_subscriber::layer::Context<'_, S>) {
        let n = EVENTS.with(|e| {
            let n = e.get();
            e.set(n + 1);
            n
        });
        FIRST_EVENTS.with(|f| {
            if let Some(slot) = f.borrow_mut().get_mut(n as usize) {
                *slot = Some(event.metadata());
            }
        });
    }
}

fn events() -> u64 {
    EVENTS.with(Cell::get)
}

fn first_events() -> Vec<String> {
    FIRST_EVENTS.with(|f| {
        f.borrow()
            .iter()
            .flatten()
            .map(|m| format!("{} {} {}", m.level(), m.target(), m.name()))
            .collect()
    })
}

/// H.264 with AAC over TCP, foreign packets, a lost packet per window from
/// the second on, sender reports, and keepalives: 4 windows of 30 seconds.
fn scenario() -> Scenario {
    let mut s = Scenario::new(Codec::H264);
    s.gops = 4;
    s.gop_len = 300;
    s.ticks_per_frame = 9_000;
    s.idr_len = 5_000;
    s.audio = true;
    s.foreign = true;
    s.loss = LossPattern::OnePerGop { from_gop: 1 };
    s.sender_report_every = Some(50);
    s.probe = Some(events);
    s
}

fn run_logged(s: &Scenario) -> Report {
    let subscriber = tracing_subscriber::registry()
        .with(tracing_subscriber::filter::LevelFilter::INFO)
        .with(tracing_subscriber::fmt::layer().with_writer(std::io::sink))
        .with(CountEvents);
    let _guard = tracing::subscriber::set_default(subscriber);
    run(s)
}

#[test]
fn hot_path_logs_nothing_at_info() {
    let s = scenario();
    let baseline = run(&s);
    let r = run_logged(&s);
    baseline.print("without a subscriber");
    r.print("with a subscriber at info");
    let per_window: Vec<u64> = r.gops.iter().map(|g| g.probe).collect();
    eprintln!(
        "events per window: {per_window:?}; first: {:?}",
        first_events()
    );
    assert!(
        per_window[1..].iter().all(|&e| e == 0),
        "events after the first window: {per_window:?}; first events: {:?}",
        first_events()
    );
    assert_eq!(baseline.allocs()[1..], r.allocs()[1..]);
}

#[test]
fn receiver_reports_log_nothing_at_info() {
    let mut s = scenario();
    s.receiver_reports = true;
    let r = run_logged(&s);
    r.print("with receiver reports and a subscriber at info");
    let per_window: Vec<u64> = r.gops.iter().map(|g| g.probe).collect();
    assert!(r.interleaved_from_client > 0);
    assert!(
        per_window[1..].iter().all(|&e| e == 0),
        "events after the first window: {per_window:?}; first events: {:?}",
        first_events()
    );
}
