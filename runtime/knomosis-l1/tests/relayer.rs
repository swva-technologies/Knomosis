// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! What a relayer sends to L1, against a stand-in for a node and one for the
//! host.  `tests/live_l1.rs` has the real ones.

#![cfg(unix)]

mod common;

use std::os::unix::net::UnixListener;
use std::sync::mpsc::{channel, Receiver, Sender};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use common::{base_fee, Chain, ACCOUNT, ADDRESS};
use knomosis_action::key::ActionKey;
use knomosis_blob::{BlobProver, BLOB_BYTES};
use knomosis_kernel_process::peers::WaitingRequest;
use knomosis_kernel_process::wire::{
    read_request, write_reply, ConfirmedRequest, FollowRequest, PostingFees, RelayRequest, Reply,
    SettleRequest, Status, MAX_REQUEST_BYTES, SLOT_BYTES,
};
use knomosis_l1::follower::follow;
use knomosis_l1::inbox::{call_data, word, DRAW_BLOCK, TURN_BLOCKS};
use knomosis_l1::poster::Poster;
use knomosis_l1::transaction::{Fees, Transaction};

/// The open turn at the start.  By then every key that posts draws for the next
/// period if nobody did.
const TURN: u64 = DRAW_BLOCK / TURN_BLOCKS + 16;

/// What a segment's place costs.
const PLACE_FEE: u64 = 1_000_000;

/// The relayer's key, which holds no seat.
fn key() -> ActionKey {
    ActionKey::from_private_bytes(&[0x42; 32]).unwrap()
}

/// Play the host: hand over what waits, once, and pick the first action that is
/// offered and the odd ones, one slot for each.  `asked` hears what the kernel is
/// asked.
fn play_host(host: &UnixListener, waiting: &Mutex<Vec<Vec<u8>>>, asked: &Sender<Vec<u8>>) {
    let mut wanted = TURN;
    for client in host.incoming() {
        let mut client = client.unwrap();
        while let Ok(request) = read_request(&mut client, MAX_REQUEST_BYTES) {
            let text = match request[0] {
                WaitingRequest::KIND => {
                    WaitingRequest::answer(&std::mem::take(&mut *waiting.lock().unwrap()))
                }
                RelayRequest::KIND => {
                    asked.send(request.clone()).unwrap();
                    let offered = hex::encode(&request[41..]);
                    let offered = WaitingRequest::read_answer(&offered).unwrap();
                    let picked = |i: &usize| *i == 0 || offered[*i][0] % 2 == 1;
                    let chosen: Vec<usize> = (0..offered.len()).filter(picked).collect();
                    let slots = chosen.iter().flat_map(|i| [offered[*i][0]; SLOT_BYTES]);
                    let slots = hex::encode(slots.collect::<Vec<u8>>());
                    let mut words: Vec<String> = chosen.iter().map(usize::to_string).collect();
                    words.push(slots);
                    words.join(" ")
                }
                FollowRequest::KIND => {
                    wanted = u64::from_be_bytes(request[1..9].try_into().unwrap()) + 1;
                    format!("{wanted} {TURN} 0")
                }
                SettleRequest::KIND | ConfirmedRequest::KIND => format!("{wanted} {TURN} 0"),
                _ => String::new(),
            };
            let status = Status::Ok;
            write_reply(&mut client, &Reply { status, text }).unwrap();
        }
    }
}

/// The transaction that relays these slots.
fn expected(nonce: u64, marks: &[u8], latest: u64, segments: u64, doublings: u32) -> String {
    let mut blob: Vec<u8> = marks.iter().flat_map(|mark| [*mark; SLOT_BYTES]).collect();
    blob.resize(BLOB_BYTES, 0);
    let slots = marks.len().try_into().unwrap();
    let transaction = Transaction {
        chain_id: 1,
        nonce,
        fees: Fees {
            tip: 3 << doublings,
            gas: 203 << doublings,
            blob_gas: 14 << doublings,
        },
        gas_limit: 500_000,
        to: ADDRESS,
        value: u128::from(3 * segments * PLACE_FEE) << doublings,
        data: call_data("relay(uint256,uint256)", &[word(slots), word(latest)]),
    };
    let blobs = [BlobProver::new(&blob).unwrap()];
    format!(
        "0x{}",
        hex::encode(transaction.signed(&key(), &blobs).unwrap())
    )
}

/// A relayer that runs, and what is around it.
struct Relaying {
    chain: Arc<Mutex<Chain>>,
    /// What the kernel is asked.
    asked: Receiver<Vec<u8>>,
    /// What waits at the host.
    waiting: Arc<Mutex<Vec<Vec<u8>>>>,
    _dir: tempfile::TempDir,
}

impl Relaying {
    /// Three actions wait.
    fn start() -> Self {
        let chain = Arc::new(Mutex::new(Chain {
            head: TURN * TURN_BLOCKS + 5,
            drawn: true,
            place: (TURN + 4, PLACE_FEE),
            ..Chain::default()
        }));
        let dir = tempfile::tempdir().unwrap();
        let source = common::serve(&chain, dir.path());
        let socket = dir.path().join("l1.sock");
        let host = UnixListener::bind(&socket).unwrap();
        let waiting = Arc::new(Mutex::new(vec![vec![1; 90], vec![2; 80], vec![3; 70]]));
        let (tell, asked) = channel();
        let handed = Arc::clone(&waiting);
        std::thread::spawn(move || play_host(&host, &handed, &tell));
        let poster = Some(Poster::new(key()).relaying());
        std::thread::spawn(move || follow(&source, &socket, Duration::from_millis(20), poster));
        let relaying = Self {
            chain,
            asked,
            waiting,
            _dir: dir,
        };
        relaying.collected();
        relaying
    }

    /// Wait until the relayer has taken what waits.
    fn collected(&self) {
        let deadline = Instant::now() + WAIT;
        while !self.waiting.lock().unwrap().is_empty() {
            assert!(Instant::now() < deadline, "nothing is taken");
            std::thread::sleep(Duration::from_millis(5));
        }
    }

    /// The next transaction.
    fn sent(&self) -> String {
        let deadline = Instant::now() + WAIT;
        loop {
            if let Some(sent) = self.chain.lock().unwrap().sent.pop() {
                return sent;
            }
            assert!(Instant::now() < deadline, "nothing sent");
            std::thread::sleep(Duration::from_millis(5));
        }
    }

    fn mine(&self, blocks: u64) {
        self.chain.lock().unwrap().head += blocks;
    }
}

/// How long something may take.
const WAIT: Duration = Duration::from_secs(20);

/// Actions wait until the next turn opens.  What the kernel picks goes out in
/// one blob, again at twice the fees if it does not land, and not once it has.
/// The rest is offered again.
#[test]
fn a_relayer_brings_what_waited_a_turn() {
    let relayer = Relaying::start();
    assert!(relayer.asked.try_recv().is_err(), "the turn is not over");
    relayer.mine(TURN_BLOCKS);
    let head = (TURN + 1) * TURN_BLOCKS + 5;
    // The first turn with time enough is TURN + 4, but the batch may get the
    // next one.
    let room = |fee: u64| fee + fee.div_ceil(4);
    let request = RelayRequest {
        turn: TURN + 4,
        waits: 0,
        fees: PostingFees {
            slots: 0,
            poster: ACCOUNT,
            gas: 280_000,
            base_fee: room(base_fee(head)),
            blob_base_fee: room(7),
        },
        actions: vec![&[1; 90], &[2; 80], &[3; 70]],
    };
    assert_eq!(relayer.asked.recv_timeout(WAIT).unwrap(), request.payload());
    let request = RelayRequest {
        turn: TURN + 5,
        waits: 1,
        actions: vec![&[1; 90], &[3; 70]],
        ..request
    };
    assert_eq!(relayer.asked.recv_timeout(WAIT).unwrap(), request.payload());
    assert_eq!(relayer.sent(), expected(0, &[1, 3], TURN + 5, 1, 0));
    relayer.mine(3);
    assert_eq!(relayer.sent(), expected(0, &[1, 3], TURN + 5, 1, 1));

    // It lands, and what is left goes out next.
    relayer.chain.lock().unwrap().nonce = 1;
    let deadline = Instant::now() + WAIT;
    let request = loop {
        assert!(Instant::now() < deadline, "nothing is offered again");
        relayer.mine(1);
        if let Ok(request) = relayer.asked.recv_timeout(Duration::from_millis(200)) {
            break request;
        }
    };
    assert_eq!(request[41..], [&[0, 0, 0, 80], &[2; 80][..]].concat());
    let again = relayer.asked.recv_timeout(WAIT).unwrap();
    assert_eq!((&again[41..], again[8]), (&request[41..], request[8] + 1));
    assert_eq!(relayer.sent(), expected(1, &[2], TURN + 5, 1, 0));
    assert!(relayer.asked.try_recv().is_err(), "a batch is on its way");
}

/// A batch that landed is not sent again after the same key has sent
/// something else, here the call that draws.
#[test]
fn a_batch_goes_out_once() {
    let relayer = Relaying::start();
    relayer.mine(2 * TURN_BLOCKS - 6);
    assert_eq!(relayer.sent(), expected(0, &[1, 3], TURN + 6, 1, 0));
    {
        let mut chain = relayer.chain.lock().unwrap();
        chain.head += 1;
        chain.nonce = 1;
        chain.drawn = false;
    }
    relayer.sent();
    {
        let mut chain = relayer.chain.lock().unwrap();
        chain.head += 1;
        chain.nonce = 2;
        chain.drawn = true;
    }
    assert_eq!(relayer.sent(), expected(2, &[2], TURN + 6, 1, 0));
}

/// Actions are taken from the host also while the key has a draw to make: the
/// host forgets them if nobody asks.
#[test]
fn actions_are_taken_while_a_draw_waits() {
    let relayer = Relaying::start();
    {
        let mut chain = relayer.chain.lock().unwrap();
        chain.drawn = false;
        chain.head = (TURN + 2) * TURN_BLOCKS + 5;
    }
    relayer.sent();
    relayer.waiting.lock().unwrap().push(vec![4; 60]);
    relayer.mine(1);
    relayer.collected();
    assert!(relayer.asked.try_recv().is_err(), "the draw goes first");
}
