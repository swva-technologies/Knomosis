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
use std::sync::mpsc::{channel, Sender};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use common::{Chain, Log, ADDRESS};
use knomosis_action::key::ActionKey;
use knomosis_blob::{BlobProver, BLOB_BYTES};
use knomosis_kernel_process::peers::HolderRequest;
use knomosis_kernel_process::wire::{
    read_request, write_reply, ConfirmedRequest, PostingFees, PostingRequest, Reply, Status,
    MAX_REQUEST_BYTES,
};
use knomosis_l1::follower::follow;
use knomosis_l1::inbox::{
    follow_request, word, Draws, Entry, Posting, Relay, Word, DRAWN, PERIOD_TURNS, POSTED, RELAYED,
    TOPICS, TURN_BLOCKS,
};
use knomosis_l1::poster::Poster;
use proptest::prelude::*;
use serde_json::Value;
use sha3::{Digest, Keccak256};

/// The logs of every call, and the request for each turn.
struct Corpus {
    logs: Vec<Log>,
    /// What each call sent along: an action, a batch's field elements, or
    /// nothing.
    sent: Vec<Vec<u8>>,
    requests: Vec<Vec<u8>>,
}

fn corpus() -> Corpus {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../solidity/test/CrossCheck/fixtures/inbox_log.json");
    let json: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    assert_eq!(json["identifier"], "knomosis-inbox/log/v4");
    let column = |name: &str| -> Vec<Vec<u8>> {
        let rows = json[name].as_array().unwrap().iter();
        rows.map(|row| hex::decode(row.as_str().unwrap().trim_start_matches("0x")).unwrap())
            .collect()
    };
    let topics_of = |topics: Vec<u8>| -> Vec<Word> {
        let topics = topics.chunks(32);
        topics.map(|topic| topic.try_into().unwrap()).collect()
    };
    let logs = column("calls")
        .iter()
        .zip(column("topics"))
        .zip(column("data"))
        .map(|((call, topics), data)| Log {
            emitter: ADDRESS,
            block: u64::from_be_bytes(call[24..32].try_into().unwrap()),
            topics: topics_of(topics),
            data,
        })
        .collect();
    Corpus {
        logs,
        sent: column("actions"),
        requests: column("requests"),
    }
}

/// The last 8 bytes of a word.
fn low(word: &[u8]) -> u64 {
    u64::from_be_bytes(word[24..].try_into().unwrap())
}

/// A turn's entries, and its batches with their field elements.
type OfTurn = (Vec<Entry>, Vec<(Relay, Vec<u8>)>);

impl Corpus {
    /// What the logs of a turn say.
    fn of_turn(&self, turn: u64) -> OfTurn {
        let (mut entries, mut relays) = (Vec::new(), Vec::new());
        for (log, sent) in self.logs.iter().zip(&self.sent) {
            if let Some(entry) = Entry::decode(&log.topics, &log.data) {
                entries.push(entry);
            } else if log.topics[0] != *DRAWN {
                let relay = Relay::decode(&log.topics, &log.data).unwrap();
                // In the corpus this hash stands in for the blob's.
                assert_eq!(relay.blob, <Word>::from(Keccak256::digest(sent)));
                relays.push((relay, sent.clone()));
            }
        }
        entries.retain(|entry| entry.turn == turn);
        relays.retain(|(relay, _)| relay.turn == turn);
        (entries, relays)
    }

    /// The logs of the draws.
    fn drawn(&self) -> impl Iterator<Item = &Log> {
        self.logs.iter().filter(|log| log.topics[0] == *DRAWN)
    }

    /// The draws that a ballot in a turn may name.
    fn draws_of(&self, turn: u64) -> Vec<(u64, u64)> {
        let period = turn / PERIOD_TURNS;
        let draws = self
            .drawn()
            .map(|log| (low(&log.topics[1]), low(&log.data)));
        draws
            .filter(|(p, _)| (p + 1..p + 49).contains(&(period + 1)))
            .collect()
    }

    /// The logs with the hashes of real blobs, and those with their blocks.
    fn with_blobs(self) -> (Vec<Log>, Vec<(u64, Vec<u8>)>) {
        let (mut logs, mut blobs) = (self.logs, Vec::new());
        for (log, sent) in logs.iter_mut().zip(self.sent) {
            if log.topics[0] == *RELAYED {
                let mut blob = sent;
                blob.resize(BLOB_BYTES, 0);
                log.data[4 * 32..5 * 32].copy_from_slice(&versioned_hash(&blob));
                blobs.push((log.block, blob));
            }
        }
        (logs, blobs)
    }
}

/// How long the corpus leaves a turn open.
const LEASE: u32 = 60;

/// The fees that every request of the corpus names.
const FEES: PostingFees = PostingFees {
    slots: 7,
    poster: 5,
    gas: 80_000,
    base_fee: 3_000_000_000,
    blob_base_fee: 2,
};

/// Every log reads as an entry, and a turn's entries make Lean's request.
#[test]
fn logs_make_leans_requests() {
    let corpus = corpus();
    assert!(corpus.logs.len() > 100 && corpus.requests.len() > 3);
    let follow = |turn, (entries, relays): OfTurn| {
        follow_request(turn, LEASE, FEES, corpus.draws_of(turn), entries, relays)
            .map(|request| request.payload())
    };
    for (turn, request) in (0..).zip(&corpus.requests) {
        let (mut of_turn, mut relays) = corpus.of_turn(turn);
        assert_eq!(
            hex::encode(follow(turn, (of_turn.clone(), relays.clone())).unwrap()),
            hex::encode(request),
            "turn {turn}"
        );
        // The order of the logs says nothing, and one that is missing shows
        // if another comes after it in its part of the turn.
        of_turn.reverse();
        relays.reverse();
        assert_eq!(
            follow(turn, (of_turn.clone(), relays.clone())).unwrap(),
            *request
        );
        for kind in [false, true] {
            let is_first = |entry: &Entry| entry.is_deposit == kind && entry.first == 0;
            let same = of_turn.iter().filter(|entry| entry.is_deposit == kind);
            if same.count() > 1 {
                let mut cut = of_turn.clone();
                cut.retain(|entry| !is_first(entry));
                assert!(follow(turn, (cut, relays.clone())).is_err(), "turn {turn}");
            }
        }
        if relays.len() > 1 {
            relays.retain(|(relay, _)| relay.first != 0);
            assert!(follow(turn, (of_turn, relays)).is_err(), "turn {turn}");
        }
    }
    let (entries, relays) = corpus.of_turn(3);
    assert!(!entries.is_empty() && !relays.is_empty());
    assert!(follow(u64::MAX, (entries, Vec::new())).is_err());
    assert!(follow(u64::MAX, (Vec::new(), relays)).is_err());
}

/// The logs of the draws say what the ballots of a turn may name, in whatever
/// order the turns are asked for and whether or not the blocks are final.
#[test]
fn logs_say_what_was_drawn() {
    let corpus = corpus();
    let turns = u64::try_from(corpus.requests.len()).unwrap();
    let last = corpus.drawn().map(|log| log.block).max().unwrap() / TURN_BLOCKS;
    let chain = Arc::new(Mutex::new(Chain {
        head: (last + 100 * PERIOD_TURNS) * TURN_BLOCKS,
        logs: corpus.drawn().cloned().collect(),
        ..Chain::default()
    }));
    let dir = tempfile::tempdir().unwrap();
    let inbox = common::serve(&chain, dir.path()).inbox;
    let mut draws = Draws::default();
    let later = (0..60).map(|periods| turns + periods * PERIOD_TURNS);
    let forth: Vec<u64> = (0..turns).step_by(20).chain(later).collect();
    let mut seen = 0;
    for turn in forth.iter().chain(forth.iter().rev()) {
        let expected = corpus.draws_of(*turn);
        seen += expected.len();
        for settled in [0, *turn * TURN_BLOCKS] {
            let found = draws.of_turn(&inbox, *turn, settled).unwrap();
            assert_eq!(found, expected, "turn {turn}");
        }
    }
    assert!(seen > 100);
    // What is final is not read again.
    draws.of_turn(&inbox, turns, u64::MAX).unwrap();
    chain.lock().unwrap().logs.clear();
    let found = draws.of_turn(&inbox, turns, 0).unwrap();
    assert_eq!(found, corpus.draws_of(turns));
}

/// The log of a posting in a block.
fn posted(block: u64, posting: &Posting) -> Log {
    let count = u64::try_from(posting.blobs.len()).unwrap();
    let mut words = vec![
        word(32),
        word(posting.turn),
        word(posting.first.into()),
        word(posting.fees.slots.into()),
        word(posting.fees.poster),
        word(9 * 32),
        word(posting.fees.gas),
        word(posting.fees.base_fee),
        word(posting.fees.blob_base_fee),
        [0; 32], // the opening's hash says nothing here
        word(count),
    ];
    words.extend(&posting.blobs);
    Log {
        emitter: ADDRESS,
        block,
        topics: vec![*POSTED, word(posting.turn)],
        data: words.concat(),
    }
}

/// The hash of a blob.
fn versioned_hash(blob: &[u8]) -> Word {
    BlobProver::new(blob).unwrap().versioned_hash()
}

/// What the stand-in kernel was told.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Told {
    /// To follow a turn: its number, whether that speaks of the whole turn,
    /// the lease, the fees, and what is posted.
    Turn(u64, bool, u32, Vec<u8>, Vec<u8>),
    /// That the turns before this one are settled.
    Settled(u64),
}

/// The part of a request that names the fees.
fn header(fees: PostingFees) -> Vec<u8> {
    let mut header = fees.slots.to_be_bytes().to_vec();
    for number in [fees.poster, fees.gas, fees.base_fee, fees.blob_base_fee] {
        header.extend(number.to_be_bytes());
    }
    header
}

/// The same while a turn's holder can still post: the fees of the block that
/// opened the turn.
fn opened(turn: u64) -> Vec<u8> {
    header(PostingFees {
        slots: 0,
        poster: common::ACCOUNT,
        gas: 165_000,
        base_fee: common::base_fee(turn * TURN_BLOCKS),
        blob_base_fee: 7,
    })
}

/// Play the host with a kernel that keeps no log, so there is nothing to
/// promise: it answers as `Serve` does, from `standing`, the turn wanted next and the first not settled.
/// The connection breaks once, before the answer to `breaks_at`.
fn play_host(
    host: &UnixListener,
    entries_of: &[Vec<u8>],
    standing: &Mutex<(u64, u64)>,
    breaks_at: u64,
    told: &Sender<Told>,
) {
    let mut broken = false;
    for client in host.incoming() {
        let mut client = client.unwrap();
        while let Ok(request) = read_request(&mut client, MAX_REQUEST_BYTES) {
            if matches!(request[0], PostingRequest::KIND | HolderRequest::KIND) {
                let text = String::new();
                let status = Status::Ok;
                write_reply(&mut client, &Reply { status, text }).unwrap();
                continue;
            }
            let turn = u64::from_be_bytes(request[1..9].try_into().unwrap());
            let mut standing = standing.lock().unwrap();
            if request[0] == 4 {
                standing.1 = standing.1.max(turn.min(standing.0));
                if turn > 0 {
                    told.send(Told::Settled(turn)).unwrap();
                }
            } else if request[0] == ConfirmedRequest::KIND {
                assert_eq!(turn, 0, "no claims have settled");
            } else {
                // Lean's request for the turn's entries, and what comes
                // behind them.
                let expected = &entries_of[usize::try_from(turn).unwrap()];
                let whole = request[9..13] == 3272u32.to_be_bytes();
                assert!(whole || request[9..13] == expected[9..13]);
                let lease = u32::from_be_bytes(request[13..17].try_into().unwrap());
                let behind = request[53..].strip_prefix(&expected[53..]).unwrap();
                let fees = request[17..53].to_vec();
                told.send(Told::Turn(turn, whole, lease, fees, behind.to_vec()))
                    .unwrap();
                if turn == breaks_at && !std::mem::replace(&mut broken, true) {
                    break;
                }
                if turn <= standing.0 {
                    standing.0 = standing.0.max(turn + 1);
                }
            }
            let reply = Reply {
                status: Status::Ok,
                text: format!("{} {} 0", standing.0, standing.1),
            };
            write_reply(&mut client, &reply).unwrap();
        }
    }
}

/// The follower catches up from the first turn that is not settled, settles
/// what is final, and tells the kernel of a turn again when L1 has something
/// else of it.  The open turn takes actions only while the node's seat holds
/// it.
#[test]
#[allow(clippy::too_many_lines)] // one story, told in its order
fn the_follower_keeps_the_log_a_copy() {
    let corpus = corpus();
    let requests = corpus.requests.clone();
    let (logs, relayed) = corpus.with_blobs();
    let open = 9;
    let seat = ActionKey::from_private_bytes(&[0x42; 32]).unwrap();
    let chain = Arc::new(Mutex::new(Chain {
        head: open * TURN_BLOCKS + 3,
        // Turn 2 closed in this block, and turn 3 later.
        finalised: 2 * TURN_BLOCKS + 55,
        holder: seat.address(),
        logs,
        blobs: relayed,
        drawn: true,
        // Every turn is posted.
        slots: 3272,
        ..Chain::default()
    }));
    let dir = tempfile::tempdir().unwrap();
    let source = common::serve(&chain, dir.path());
    let socket = dir.path().join("l1.sock");
    let host = UnixListener::bind(&socket).unwrap();
    let poster = Poster::new(seat);
    let standing = Arc::new(Mutex::new((2, 1)));
    let (send, seen) = channel();
    let (kernel, entries_of) = (Arc::clone(&standing), requests.clone());
    std::thread::spawn(move || play_host(&host, &entries_of, &kernel, 4, &send));
    std::thread::spawn(move || follow(&source, &socket, Duration::from_millis(20), Some(poster)));

    let next = || seen.recv_timeout(Duration::from_secs(20)).unwrap();
    let the_open = |lease| Told::Turn(open, false, lease, opened(open), Vec::new());
    // The next word that is not about the open turn.
    let news = || std::iter::repeat_with(next).find(|told| *told != the_open(LEASE));
    // Nothing can be posted any more in a turn before the one before the
    // open one.
    let whole = |turn| Told::Turn(turn, true, 0, header(PostingFees::default()), Vec::new());
    let guess = |turn| Told::Turn(turn, false, 0, opened(turn), Vec::new());
    let first: Vec<Told> = std::iter::repeat_with(next).take(13).collect();
    let mut expected = vec![whole(1), Told::Settled(2), whole(2), Told::Settled(3)];
    expected.extend([whole(3), whole(4)]);
    // Then the connection breaks, and nothing it was told counts any more.
    expected.extend([3, 4, 5, 6, 7].map(whole));
    expected.extend([guess(8), the_open(LEASE)]);
    assert_eq!(first, expected);
    // Every new block renews the lease.
    chain.lock().unwrap().head += 1;
    assert_eq!(next(), the_open(LEASE));

    // The posting of the turn before the open one lands: two blobs, of which
    // one has eleven slots of the turn.
    let first = u32::from_be_bytes(requests[8][9..13].try_into().unwrap());
    let blobs = [7, 8].map(|byte| {
        let mut blob = vec![0; BLOB_BYTES];
        blob[31] = byte;
        blob
    });
    let posting = Posting {
        turn: 8,
        first,
        fees: PostingFees {
            slots: 1024 + 11,
            ..FEES
        },
        blobs: blobs.iter().map(|blob| versioned_hash(blob)).collect(),
        record: Vec::new(),
    };
    let block = open * TURN_BLOCKS + 2;
    {
        let mut chain = chain.lock().unwrap();
        // The block has them in its own order.
        let own_order = blobs.iter().rev().map(|b| (block, b.clone()));
        chain.blobs.extend(own_order);
        chain.logs.push(posted(block, &posting));
        chain.head += 1;
    }
    let slots = posting.fees.slots;
    let mut behind = vec![0];
    behind.extend(u64::from(first).to_be_bytes());
    behind.extend(slots.to_be_bytes());
    behind.extend(&blobs[0]);
    behind.extend(&blobs[1][..11 * 128]);
    assert_eq!(
        news(),
        Some(Told::Turn(8, true, 0, header(posting.fees), behind))
    );
    // L1 drops the block again.
    {
        let mut chain = chain.lock().unwrap();
        chain.logs.pop();
        chain.head += 1;
    }
    assert_eq!(news(), Some(guess(8)));
    // A kernel that has started again wants an earlier turn.
    standing.lock().unwrap().0 = 7;
    chain.lock().unwrap().head += 1;
    assert_eq!(news(), Some(whole(7)));
    assert_eq!(news(), Some(guess(8)));

    // The next turn opens, and the one before is not posted in time.
    {
        let mut chain = chain.lock().unwrap();
        chain.finalised += TURN_BLOCKS;
        chain.head += 1;
    }
    assert_eq!(news(), Some(Told::Settled(4)));
    chain.lock().unwrap().head += TURN_BLOCKS;
    let the_next = |lease| Told::Turn(10, false, lease, opened(10), Vec::new());
    let mut to_come = vec![whole(8), the_next(LEASE)];
    while !to_come.is_empty() {
        let told = next();
        to_come.retain(|expected| *expected != told);
    }
    // L1 gives the seat to another.
    {
        let mut chain = chain.lock().unwrap();
        chain.holder = [0; 20];
        chain.head += 1;
    }
    let nobodys = Told::Turn(10, false, 0, header(PostingFees::default()), Vec::new());
    while next() != nobodys {}
}

/// Before a batch is on L1, its gas is taken for the most that one took lately.
#[test]
fn gas_is_what_others_took() {
    let posting = |block: u64, gas| {
        let posting = Posting {
            turn: block / TURN_BLOCKS,
            first: 0,
            fees: PostingFees { gas, ..FEES },
            blobs: vec![[7; 32]],
            record: Vec::new(),
        };
        posted(block, &posting)
    };
    let chain = Arc::new(Mutex::new(Chain {
        head: 9000,
        logs: vec![
            posting(6000, 900_000),
            posting(7000, 70_000),
            posting(7500, 60_000),
            posting(8001, 800_000),
        ],
        ..Chain::default()
    }));
    let dir = tempfile::tempdir().unwrap();
    let inbox = common::serve(&chain, dir.path()).inbox;
    let gas = |block, event| inbox.fees_at(block, &[1; 20], event).unwrap().gas;
    assert_eq!(gas(8000, *POSTED), 70_000);
    assert_eq!(gas(8001, *POSTED), 800_000);
    assert_eq!(gas(5000, *POSTED), 165_000);
    assert_eq!(gas(8000, *RELAYED), 280_000);
}

/// A blob counts only if its hash is the one L1 has, whatever else the node
/// sends.
#[test]
fn a_blob_is_checked_against_l1() {
    let blob = vec![0; BLOB_BYTES];
    let chain = Arc::new(Mutex::new(Chain {
        head: 9,
        blobs: vec![(4, blob.clone())],
        ..Chain::default()
    }));
    let dir = tempfile::tempdir().unwrap();
    let source = common::serve(&chain, dir.path());
    let hash = versioned_hash(&blob);
    let root = source.inbox.beacon_root(4).unwrap();
    let found = source.blobs.blob(&root, &hash).unwrap();
    assert_eq!(found.blob(), blob);
    let mut other = hash;
    other[31] ^= 1;
    assert!(source.blobs.blob(&root, &other).is_err());
    // The newest block has none behind it that names its beacon block.
    assert!(source.inbox.beacon_root(9).is_err());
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
    let dir = tempfile::tempdir().unwrap();
    let inbox = common::serve(&chain, dir.path()).inbox;
    let (index, turn) = {
        let logs = &chain.lock().unwrap().logs;
        let index = logs.iter().position(|log| TOPICS.contains(&log.topics[0]));
        let turn = logs[index.unwrap()].topics[1][24..].try_into().unwrap();
        (index.unwrap(), u64::from_be_bytes(turn))
    };
    chain.lock().unwrap().head = turn * TURN_BLOCKS;
    assert!(!inbox.entries(turn).unwrap().is_empty());
    chain.lock().unwrap().logs[index].emitter = [0xA2; 20];
    assert!(inbox.entries(turn).is_err());
}

proptest! {
    /// Whatever a node sends, reading it ends without a panic.
    #[test]
    fn any_log_is_read_or_refused(
        event in 0..5usize,
        words in proptest::collection::vec((0..4u8, any::<[u8; 32]>()), 0..12),
        cut in 0..32usize,
    ) {
        // Mostly small numbers, so that the later words are looked at.
        let words: Vec<Word> = words
            .into_iter()
            .map(|(kind, random)| match kind {
                0 => random,
                1 => word(192),
                _ => word(u64::from(random[0] % 40)),
            })
            .collect();
        let mut data = words.concat();
        data.truncate(data.len().saturating_sub(cut));
        let mut topics = vec![word(1); 3];
        if let Some(topic) = TOPICS.iter().chain([&*POSTED, &*RELAYED]).nth(event) {
            topics[0] = *topic;
        }
        if let Some(posting) = Posting::decode(&topics[..2], &data) {
            prop_assert!(32 * posting.blobs.len() <= data.len());
        }
        if let Some(entry) = Entry::decode(&topics, &data) {
            prop_assert!(entry.action.len() <= data.len());
            let _ = follow_request(1, LEASE, FEES, Vec::new(), vec![entry], Vec::new());
        }
        if let Some(relay) = Relay::decode(&topics[..2], &data) {
            let _ = follow_request(1, LEASE, FEES, Vec::new(), Vec::new(), vec![(relay, data)]);
        }
    }
}
