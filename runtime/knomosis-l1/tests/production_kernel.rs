// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! From L1's logs and a client's signature to the ledger, with the real
//! binary.
//!
//! `knomosis-host` runs `knomosis serve`, built with the production verifier
//! and hash, and [`follow`] tells it what a stand-in for an L1 node has.
//! No key is there at the start.  An L1 account queues one for itself, pays
//! for budget with a deposit, and signs actions; then it queues the empty
//! key, which ends its signatures and not its queued actions.  A subscriber of
//! the host's events sees each of them at once.  The signed ones are never
//! posted to L1, so it is told in the end to forget them.

#![cfg(unix)]

mod common;
#[allow(dead_code)] // `live_l1.rs` has the nodes that ask one another
mod host;

use std::net::SocketAddr;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use common::{Chain, Log, ADDRESS};
use host::{production_binary, replace_key, revoke, start, submit, submit_when_open, ACCOUNT};
use knomosis_action::key::ActionKey;
use knomosis_event_stream::{EventStream, Frame, Scope, Subscribe};
use knomosis_host::events::EventListener;
use knomosis_kernel_process::Query;
use knomosis_l1::follower::follow;
use knomosis_l1::inbox::{word, TOPICS, TURN_BLOCKS};
use knomosis_l1::poster::Poster;

/// Slots in a turn.
const TURN_SLOTS: u64 = 3272;

/// The log of a one-slot entry in `turn`, made as early as it can be.
fn log(is_deposit: bool, turn: u64, first: u64, account: u64, action: &[u8]) -> Log {
    let length = action.len();
    let head = [
        word(turn),
        word(first),
        word(1),
        word(account),
        [0; 32], // the content's hash, which nobody here checks
        word(6 * 32),
        word(length.try_into().unwrap()),
    ];
    let mut data = head.concat();
    data.extend_from_slice(action);
    data.resize(data.len().next_multiple_of(32), 0);
    Log {
        emitter: ADDRESS,
        block: 0,
        topics: vec![TOPICS[usize::from(is_deposit)], word(turn), word(account)],
        data,
    }
}

/// What a subscriber of the host's events has.
struct Reader {
    stream: EventStream,
    /// The numbers of the entries it has not been told to forget.
    entries: Vec<u64>,
    /// How often it was told to forget some.
    backs: usize,
}

impl Reader {
    fn new(host: SocketAddr, scope: Scope) -> Self {
        Self {
            stream: EventStream::connect(host, Subscribe { scope, from: 0 }).unwrap(),
            entries: Vec::new(),
            backs: 0,
        }
    }

    /// Read until the last frame, or the entry it stands for, is `done`.
    fn until(&mut self, done: impl Fn(&Frame, &[u64]) -> bool) {
        let deadline = Instant::now() + Duration::from_mins(1);
        loop {
            assert!(Instant::now() < deadline, "the events do not get there");
            let frame = self.stream.next_frame().unwrap();
            match &frame {
                Frame::Entry { seq, events, cells } => {
                    assert!(!events.is_empty() && !cells.is_empty());
                    self.entries.push(*seq);
                }
                Frame::Back { seq } => {
                    self.entries.retain(|entry| entry <= seq);
                    self.backs += 1;
                }
                Frame::Final { .. }
                | Frame::Turn { .. }
                | Frame::Withdrawal { .. }
                | Frame::Outlook { .. } => {}
            }
            if done(&frame, &self.entries) {
                return;
            }
        }
    }
}

#[test]
fn keys_and_budget_come_from_l1() {
    let Some(binary) = production_binary() else {
        return;
    };
    let dir = tempfile::tempdir().unwrap();
    let socket = dir.path().join("l1.sock");
    let node = start(&binary, dir.path(), &[]);
    let (process, addr) = (node.process, node.clients);
    let events = EventListener::bind("127.0.0.1:0".parse().unwrap()).unwrap();
    let events_addr = events.local_addr().unwrap();
    let kernel = Arc::clone(&process);
    let told = Arc::clone(&node.told);
    std::thread::spawn(move || events.serve(&kernel, &told));
    let mut live = Reader::new(events_addr, Scope::Live);

    let key = ActionKey::from_private_bytes(&[0x42; 32]).unwrap();
    let revoking = |key, nonce| revoke(key, ACCOUNT, nonce, &[]);
    // `depositWithFee` for the account: 9 units of ETH for it, three gwei for
    // three units of budget, deposit 0, no seed.
    let deposit = [19, 1, 4, 1, 9, 4, 0x00, 0x5E, 0xD0, 0xB2, 0, 0];
    // `transfer` of 5 of them to account 7.
    let transfer = [0, 0, 1, 4, 1, 7, 1, 5];
    let seat = ActionKey::from_private_bytes(&[0x44; 32]).unwrap();
    let chain = Arc::new(Mutex::new(Chain {
        head: 2 * TURN_BLOCKS,
        holder: seat.address(),
        drawn: true,
        slots: TURN_SLOTS,
        logs: vec![
            log(
                false,
                3,
                0,
                ACCOUNT,
                &replace_key(ACCOUNT, &key.public_key_compressed()),
            ),
            log(true, 4, 0, 0, &deposit),
            log(false, 5, 0, ACCOUNT, &replace_key(ACCOUNT, &[])),
            log(false, 5, 1, ACCOUNT, &transfer),
        ],
        ..Chain::default()
    }));

    // Nothing is open before L1 says so.
    assert_eq!(
        submit(addr, &revoking(&key, 0)),
        (3, "NoTurnOpen".to_owned())
    );
    let source = common::serve(&chain, dir.path());
    let poster = Poster::new(seat);
    std::thread::spawn(move || follow(&source, &socket, Duration::from_millis(50), Some(poster)));
    let refused = |reason: &str| (1, reason.to_owned());
    let (no_key, no_budget) = (refused("NotAdmissible"), refused("InsufficientBudget"));
    let root = |position| process.query(Query::StateRoot { position }).unwrap().text;
    // Open a turn, and wait until its entries are in the log.
    let open = |turn: u64| {
        chain.lock().unwrap().head = turn * TURN_BLOCKS;
        let first = turn * TURN_SLOTS;
        let deadline = Instant::now() + Duration::from_mins(1);
        while root(first) == root(first + 1) {
            assert!(Instant::now() < deadline, "turn {turn} does not open");
            std::thread::sleep(Duration::from_millis(20));
        }
    };

    assert_eq!(submit_when_open(addr, &revoking(&key, 0)), no_key);
    open(3);
    assert_eq!(submit_when_open(addr, &revoking(&key, 0)), no_budget);
    open(4);
    // They go behind the inbox's part of the turn, into its second segment.
    for (nonce, seq) in [(0, 4 * TURN_SLOTS + 5), (1, 4 * TURN_SLOTS + 6)] {
        let accepted = (0, seq.to_string());
        assert_eq!(submit_when_open(addr, &revoking(&key, nonce)), accepted);
    }
    assert_eq!(
        submit_when_open(addr, &revoking(&key, 0)),
        refused("NonceSpent")
    );
    let other = ActionKey::from_private_bytes(&[0x43; 32]).unwrap();
    assert_eq!(submit_when_open(addr, &revoking(&other, 2)), no_key);
    // The empty key ends the account's signatures, though it has budget
    // left, and its queued transfer behind that still runs.
    open(5);
    assert_eq!(submit_when_open(addr, &revoking(&key, 2)), no_key);
    let second = 5 * TURN_SLOTS + 1;
    assert_ne!(root(second), root(second + 1));

    // The key, the deposit, two signed actions, the empty key, the transfer.
    // None is final.
    live.until(|_, entries| entries.last() == Some(&(second + 1)));
    assert_eq!((live.entries.len(), live.backs), (6, 0));
    // L1 has no posting of turn 4, and the key is gone when the ledger comes to
    // run its actions again.
    {
        let mut chain = chain.lock().unwrap();
        chain.head = 9 * TURN_BLOCKS;
        chain.finalised = chain.head;
    }
    let stays = [3 * TURN_SLOTS, 4 * TURN_SLOTS, 5 * TURN_SLOTS, second].map(|slot| slot + 1);
    let all_final =
        |frame: &Frame, _: &[u64]| matches!(frame, Frame::Final { seq } if stays[3] <= *seq);
    live.until(all_final);
    assert_eq!((live.entries.as_slice(), live.backs), (stays.as_slice(), 1));
    assert!(0 < live.backs);
    let mut later = Reader::new(events_addr, Scope::Final);
    later.until(all_final);
    assert_eq!(
        (later.entries.as_slice(), later.backs),
        (stays.as_slice(), 0)
    );
}
