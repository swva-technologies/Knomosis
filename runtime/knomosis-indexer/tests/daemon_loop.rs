// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The daemon's loop against a host that says what the test makes it say.

use std::net::TcpListener;
use std::thread;

use knomosis_amount::Amount;
use knomosis_event_stream::{EventStream, Frame, Opening, Scope, StreamError, Subscribe};
use knomosis_indexer::balance::BalanceView;
use knomosis_indexer::daemon::{follow, FollowError};
use knomosis_indexer::decoder::encode_event;
use knomosis_indexer::event::Event;
use knomosis_indexer::indexer::{Indexer, IndexerError};
use knomosis_storage::sqlite::SqliteStorage;

/// Follow a stream of `frames`; why it ended.
fn run(indexer: &mut Indexer<'_, SqliteStorage>, frames: Vec<Frame>) -> FollowError {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let wanted = Subscribe {
        scope: Scope::Final,
        from: indexer.cursor(),
    };
    let host = thread::spawn(move || {
        let (mut peer, _) = listener.accept().unwrap();
        assert_eq!(
            Opening::read(&mut peer).unwrap(),
            Opening::Subscribe(wanted)
        );
        for frame in frames {
            frame.write(&mut peer).unwrap();
        }
    });
    let mut stream = EventStream::connect(addr, wanted).unwrap();
    let ended = follow(indexer, &mut stream);
    host.join().unwrap();
    ended
}

/// Entry `seq`, which leaves actor 1 with `balance` of resource 0.
fn entry(seq: u64, balance: u64) -> Frame {
    let changed = Event::BalanceChanged {
        resource: 0,
        actor: 1,
        old_value: Amount::from_u64(0),
        new_value: Amount::from_u64(balance),
    };
    // The kernel reports the cause of a change after the change.
    let deposit = Event::DepositCredited {
        resource: 0,
        recipient: 1,
        amount: Amount::from_u64(balance),
        deposit_id: seq,
    };
    Frame::Entry {
        seq,
        events: vec![encode_event(&changed), encode_event(&deposit)],
    }
}

/// Entries are applied as they come, each whole, and the next stream goes on
/// after the last.
#[test]
fn entries_are_applied_and_followed_on() {
    let storage = SqliteStorage::open_in_memory().unwrap();
    let mut indexer = Indexer::open(&storage).unwrap();
    let balance = || BalanceView::new(&storage).get(1, 0).unwrap();
    let nothing = Frame::Entry {
        seq: 9,
        events: Vec::new(),
    };
    for (frames, cursor, held) in [
        (vec![entry(1, 10), entry(4, 20)], 4, 20),
        (vec![Frame::Final { seq: 3 }, entry(5, 30), nothing], 9, 30),
    ] {
        let ended = run(&mut indexer, frames);
        assert!(matches!(ended, FollowError::Stream(StreamError::Io(_))));
        assert_eq!(indexer.cursor(), cursor);
        assert_eq!(balance(), Amount::from_u64(held));
    }
}

/// What a stream of final entries never says stops the loop, and the entry
/// it says it about changes nothing.
#[test]
fn a_wrong_stream_is_refused() {
    let storage = SqliteStorage::open_in_memory().unwrap();
    let mut indexer = Indexer::open(&storage).unwrap();
    assert!(matches!(
        run(&mut indexer, vec![entry(2, 10), entry(2, 20)]),
        FollowError::Indexer(IndexerError::StaleEvent { seq: 2, cursor: 2 })
    ));
    assert!(matches!(
        run(&mut indexer, vec![Frame::Back { seq: 1 }]),
        FollowError::Stream(StreamError::Protocol(_))
    ));
    let Frame::Entry { mut events, .. } = entry(3, 20) else {
        unreachable!();
    };
    events[1].pop();
    assert!(matches!(
        run(&mut indexer, vec![Frame::Entry { seq: 3, events }]),
        FollowError::Indexer(IndexerError::Decode { seq: 3, .. })
    ));
    assert_eq!(indexer.cursor(), 2);
    assert_eq!(
        BalanceView::new(&storage).get(1, 0).unwrap(),
        Amount::from_u64(10)
    );
}
