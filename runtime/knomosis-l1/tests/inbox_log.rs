// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! From L1's logs to the request that runs them, against Lean's corpus
//! `inbox_log.json` (`LegalKernel/Test/Bridge/CrossCheck/InboxLog.lean`).
//! `solidity/test/CrossCheck/InboxLog.t.sol` holds the contract to the same
//! logs.

#![cfg(unix)]

mod common;

use std::os::unix::net::UnixListener;
use std::path::Path;
use std::sync::mpsc::channel;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use common::{Chain, Log, ADDRESS};
use knomosis_action::key::ActionKey;
use knomosis_kernel_process::wire::{read_request, write_reply, Reply, Status};
use knomosis_l1::follower::follow;
use knomosis_l1::inbox::{follow_request, Entry, Word, TURN_BLOCKS};
use knomosis_l1::poster::Poster;
use proptest::prelude::*;
use serde_json::Value;

/// The logs of every call, and the request for each turn.
struct Corpus {
    logs: Vec<Log>,
    requests: Vec<Vec<u8>>,
}

fn corpus() -> Corpus {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../solidity/test/CrossCheck/fixtures/inbox_log.json");
    let json: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    assert_eq!(json["identifier"], "knomosis-inbox/log/v1");
    let column = |name: &str| -> Vec<Vec<u8>> {
        let rows = json[name].as_array().unwrap().iter();
        rows.map(|row| hex::decode(row.as_str().unwrap().trim_start_matches("0x")).unwrap())
            .collect()
    };
    let logs = column("calls")
        .iter()
        .zip(column("topics"))
        .zip(column("data"))
        .map(|((call, topics), data)| Log {
            emitter: ADDRESS,
            block: u64::from_be_bytes(call[24..32].try_into().unwrap()),
            topics: topics
                .chunks(32)
                .map(|topic| Word::try_from(topic).unwrap())
                .collect(),
            data,
        })
        .collect();
    Corpus {
        logs,
        requests: column("requests"),
    }
}

/// How long the corpus leaves a turn open.
const LEASE: u32 = 60;

/// Every log reads as an entry, and a turn's entries make Lean's request.
#[test]
fn logs_make_leans_requests() {
    let Corpus { logs, requests } = corpus();
    let entries: Vec<Entry> = logs
        .iter()
        .map(|log| Entry::decode(&log.topics, &log.data).unwrap())
        .collect();
    assert!(entries.len() > 100 && requests.len() > 3);
    for (turn, request) in (0..).zip(&requests) {
        let mut of_turn: Vec<Entry> = entries.clone();
        of_turn.retain(|entry| entry.turn == turn);
        assert_eq!(
            hex::encode(
                follow_request(turn, LEASE, of_turn.clone())
                    .unwrap()
                    .payload()
            ),
            hex::encode(request),
            "turn {turn}"
        );
        // The order of the logs says nothing, and one that is missing shows
        // if another comes after it in its part of the turn.
        of_turn.reverse();
        assert_eq!(
            follow_request(turn, LEASE, of_turn.clone())
                .unwrap()
                .payload(),
            *request
        );
        for kind in [false, true] {
            let is_first = |entry: &Entry| entry.is_deposit == kind && entry.first == 0;
            let same = of_turn.iter().filter(|entry| entry.is_deposit == kind);
            if same.count() > 1 {
                let mut cut = of_turn.clone();
                cut.retain(|entry| !is_first(entry));
                assert!(follow_request(turn, LEASE, cut).is_err(), "turn {turn}");
            }
        }
    }
    assert!(follow_request(u64::MAX, LEASE, entries).is_err());
}

/// The follower catches up from the turn the kernel wants, stops at the open
/// one, says it again, and goes on when the next opens or the host is new.
/// The open turn takes actions only while the node's seat holds it.
#[test]
fn the_follower_sends_every_turn_in_order() {
    let Corpus { logs, requests } = corpus();
    let last = u64::try_from(requests.len()).unwrap() - 1;
    let seat = ActionKey::from_private_bytes(&[0x42; 32]).unwrap();
    let chain = Arc::new(Mutex::new(Chain {
        head: (last - 1) * TURN_BLOCKS,
        holder: seat.address(),
        logs,
        drawn: true,
        // Every turn is posted.
        slots: 3272,
        ..Chain::default()
    }));
    let inbox = common::serve(&chain);
    let dir = tempfile::tempdir().unwrap();
    let socket = dir.path().join("l1.sock");
    let host = UnixListener::bind(&socket).unwrap();
    let poster = Poster::new(&inbox, seat).unwrap();
    std::thread::spawn(move || follow(&inbox, &socket, Duration::from_millis(20), Some(poster)));

    // A kernel that wants turn 2 at first.  It answers as `Serve.follow`
    // does.
    let (send, turns) = channel();
    let expected = requests.clone();
    std::thread::spawn(move || {
        let mut wanted = 2;
        let mut broken = false;
        for client in host.incoming() {
            let mut client = client.unwrap();
            while let Ok(request) = read_request(&mut client) {
                let turn = u64::from_be_bytes(request[1..9].try_into().unwrap());
                let expected = &expected[usize::try_from(turn).unwrap()];
                let lease = u32::from_be_bytes(request[13..17].try_into().unwrap());
                assert_eq!(request[..13], expected[..13]);
                assert_eq!(request[17..], expected[17..]);
                send.send((turn, lease)).unwrap();
                // The connection breaks once, before an answer.
                if turn == 2 && !std::mem::replace(&mut broken, true) {
                    break;
                }
                if turn <= wanted {
                    wanted = wanted.max(turn + 1);
                }
                let reply = Reply {
                    status: Status::Ok,
                    text: format!("{wanted} 0"),
                };
                write_reply(&mut client, &reply).unwrap();
            }
        }
    });
    let next = || turns.recv_timeout(Duration::from_secs(20)).unwrap();
    let open = last - 1;
    // Each connection begins with the open turn, to learn which is wanted.
    let mut expected = vec![open, 2, open];
    expected.extend(2..=open);
    expected.extend([open, open]);
    let seen: Vec<(u64, u32)> = expected.iter().map(|_| next()).collect();
    let expected: Vec<(u64, u32)> = expected.iter().map(|turn| (*turn, LEASE)).collect();
    assert_eq!(seen, expected);
    chain.lock().unwrap().head = last * TURN_BLOCKS;
    while next() != (last, LEASE) {}
    assert_eq!(next(), (last, LEASE));
    // L1 gives the seat to another.
    chain.lock().unwrap().holder = [0; 20];
    while next() != (last, 0) {}
    assert_eq!(next(), (last, 0));
}

/// A node that ignores the filter's address cannot give a deposit that the
/// bridge never took.
#[test]
fn logs_of_another_contract_are_refused() {
    let Corpus { logs, .. } = corpus();
    let chain = Arc::new(Mutex::new(Chain {
        logs,
        ..Chain::default()
    }));
    let inbox = common::serve(&chain);
    let turn = u64::from_be_bytes(
        chain.lock().unwrap().logs[0].topics[1][24..]
            .try_into()
            .unwrap(),
    );
    chain.lock().unwrap().head = turn * TURN_BLOCKS;
    assert!(!inbox.entries(turn).unwrap().is_empty());
    chain.lock().unwrap().logs[0].emitter = [0xA2; 20];
    assert!(inbox.entries(turn).is_err());
}

proptest! {
    /// Whatever a node sends, reading it ends without a panic.
    #[test]
    fn any_log_is_read_or_refused(
        event in 0..3usize,
        words in proptest::collection::vec((0..4u8, any::<[u8; 32]>()), 0..12),
        cut in 0..32usize,
    ) {
        // Mostly small numbers, so that the later words are looked at.
        let words: Vec<Word> = words
            .into_iter()
            .map(|(kind, random)| match kind {
                0 => random,
                1 => word(192),
                _ => word(random[0] % 40),
            })
            .collect();
        let mut data = words.concat();
        data.truncate(data.len().saturating_sub(cut));
        let mut topics = vec![word(1); 3];
        if let Some(topic) = knomosis_l1::inbox::TOPICS.get(event) {
            topics[0] = *topic;
        }
        if let Some(entry) = Entry::decode(&topics, &data) {
            prop_assert!(entry.action.len() <= data.len());
            let _ = follow_request(1, LEASE, vec![entry]);
        }
    }
}

/// A small number as a word.
fn word(n: u8) -> Word {
    let mut word = [0; 32];
    word[31] = n;
    word
}
