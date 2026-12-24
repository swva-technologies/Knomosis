// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! A sequencer's seat on real contracts.
//!
//! A local L1 node has the whole suite, deployed as on Sepolia.  An address
//! buys a seat, and `knomosis-l1` does the rest: it draws for the period in
//! which the seat has every turn, tells the ledger what L1 users queued and
//! deposited, and posts what the ledger took from clients.  A second node
//! then reaches the same ledger from L1 alone.
//!
//! `scripts/verify_posting.sh` starts the node and runs this test.  Without
//! `KNOMOSIS_L1_MANIFEST`, the deployment's manifest, it reports SKIPPED.

#![cfg(unix)]

mod host;

use std::io::{BufRead, BufReader, Write};
use std::net::TcpListener;
use std::time::{Duration, Instant};

use host::{freeze, production_binary, replace_key, start, submit_when_open, ACCOUNT};
use knomosis_action::key::ActionKey;
use knomosis_kernel_process::{KernelProcess, Query};
use knomosis_l1::follower::{follow, Source};
use knomosis_l1::inbox::{call_data, word, Address, Inbox, PERIOD_TURNS, TURN_BLOCKS, TURN_SLOTS};
use knomosis_l1::poster::Poster;
use knomosis_l1::rpc::{Beacon, L1Error, Rpc};
use serde_json::{json, Value};

/// The local node.
const NODE: &str = "http://127.0.0.1:8545";

/// One ether, in wei.
const ETHER: u128 = 1_000_000_000_000_000_000;

fn hex(bytes: &[u8]) -> String {
    format!("0x{}", hex::encode(bytes))
}

/// Tell the node something.  It answers `null`, which [`Rpc`] does not take
/// for a result.
fn tell(node: &Rpc, method: &'static str, params: &Value) {
    let answer = node.call(method, params);
    assert!(
        matches!(answer, Err(L1Error::Answer("a result"))),
        "{method}: {answer:?}"
    );
}

/// Call a contract with ether, as `from`, which the node lets anybody be.
fn send(node: &Rpc, from: Address, to: &Value, data: &[u8], ether: u128) {
    let who = hex(&from);
    let balance = format!("{:#x}", 100 * ETHER);
    let call = json!({
        "from": who, "to": to, "data": hex(data), "value": format!("{:#x}", ether * ETHER),
    });
    tell(node, "anvil_setBalance", &json!([who, balance]));
    tell(node, "anvil_impersonateAccount", &json!([who]));
    let hash = node.call("eth_sendTransaction", &json!([call])).unwrap();
    let receipt = || node.call("eth_getTransactionReceipt", &json!([hash]));
    wait_for("the call is not mined", || receipt().is_ok());
    let receipt = receipt().unwrap();
    assert_eq!(receipt["status"], "0x1", "{receipt}");
}

/// A beacon node for the local one, which keeps blobs but knows no beacon
/// blocks: it goes by the hash alone.
fn beacon() -> Beacon {
    let server = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", server.local_addr().unwrap());
    std::thread::spawn(move || {
        let node = Rpc::new(NODE).unwrap();
        for client in server.incoming() {
            let mut lines = BufReader::new(client.unwrap());
            let mut request = String::new();
            lines.read_line(&mut request).unwrap();
            let target = request.split(' ').nth(1).unwrap().to_owned();
            while request != "\r\n" {
                request.clear();
                lines.read_line(&mut request).unwrap();
            }
            let (_, hash) = target.split_once("?versioned_hashes=").unwrap();
            let blob = node.call("anvil_getBlobByHash", &json!([hash])).unwrap();
            let answer = json!({"data": [blob]});
            write!(lines.get_mut(), "HTTP/1.1 200 OK\r\n\r\n{answer}").unwrap();
        }
    });
    Beacon::new(&url).unwrap()
}

/// Wait until something holds.
fn wait_for(what: &str, holds: impl Fn() -> bool) {
    let deadline = Instant::now() + Duration::from_mins(1);
    while !holds() {
        assert!(Instant::now() < deadline, "{what}");
        std::thread::sleep(Duration::from_millis(50));
    }
}

#[test]
fn a_seat_posts_its_turns() {
    let (Some(binary), Some(manifest)) = (
        production_binary(),
        std::env::var_os("KNOMOSIS_L1_MANIFEST"),
    ) else {
        eprintln!("SKIPPED: scripts/verify_posting.sh runs this test");
        return;
    };
    let manifest: Value = serde_json::from_slice(&std::fs::read(manifest).unwrap()).unwrap();
    let contract = |name: &str| &manifest["contracts"][name];
    let at = contract("KnomosisInbox").as_str().unwrap();
    let address: Address = hex::decode(&at[2..]).unwrap().try_into().unwrap();
    let open = || Inbox::open(Rpc::new(NODE).unwrap(), address).unwrap();
    let (node, inbox) = (Rpc::new(NODE).unwrap(), open());
    // A turn at a time, because the node answers only when it is done.  Every
    // transaction has mined a block too.
    let mine_to = |block: u64| {
        let mut more = block.saturating_sub(inbox.head().unwrap());
        while more > 0 {
            let some = more.min(TURN_BLOCKS);
            tell(&node, "anvil_mine", &json!([format!("{some:#x}")]));
            more -= some;
        }
    };

    // A seat has no turns before the second period after it was taken.
    let seat = ActionKey::from_private_bytes(&[0x42; 32]).unwrap();
    let enter = call_data("enter(uint256)", &[word(0)]);
    send(
        &node,
        seat.address(),
        contract("KnomosisSequencerBond"),
        &enter,
        4,
    );
    let first_turn = 2 * PERIOD_TURNS;

    let dir = tempfile::tempdir().unwrap();
    let socket = dir.path().join("l1.sock");
    let (process, ledger) = start(&binary, dir.path(), &socket);
    let beacon = beacon();
    let source = || Source {
        inbox: open(),
        beacon: beacon.clone(),
    };
    let poll = Duration::from_millis(50);
    let (followed, poster) = (source(), Poster::new(&inbox, seat).unwrap());
    std::thread::spawn(move || follow(&followed, &socket, poll, Some(poster)));

    // Half of the period before is over, and nobody has drawn.
    mine_to((first_turn - PERIOD_TURNS / 2) * TURN_BLOCKS);
    wait_for("nobody drew", || inbox.draw(2).unwrap() != [0; 32]);

    // An L1 user queues a key and pays for budget.
    let user = [0xB7; 20];
    let key = ActionKey::from_private_bytes(&[0x43; 32]).unwrap();
    let mut action = replace_key(&key.public_key_compressed());
    let length = u64::try_from(action.len()).unwrap();
    action.resize(action.len().next_multiple_of(32), 0);
    let mut enqueue = call_data(
        "enqueue(bytes,uint256)",
        &[word(64), word(first_turn), word(length)],
    );
    enqueue.extend(action);
    send(&node, user, contract("KnomosisInbox"), &enqueue, 1);
    let mut account = [0; 32];
    account[12..].copy_from_slice(&user);
    let account_of = call_data("accountOf(address)", &[account]);
    let call = json!([{"to": at, "data": hex(&account_of)}, "latest"]);
    assert_eq!(node.call("eth_call", &call).unwrap(), hex(&word(ACCOUNT)));
    let half = u64::try_from(ETHER / 2).unwrap();
    let deposit = call_data(
        "depositETHWithFee(uint256,uint16)",
        &[word(half), word(5000)],
    );
    send(&node, user, contract("KnomosisBridge"), &deposit, 1);

    // The user acts on the ledger in two turns of the seat, and both reach
    // L1: an action takes one slot, and a posting whole segments of 8.
    for (nonce, turn) in (0..).zip(first_turn..first_turn + 2) {
        mine_to(turn * TURN_BLOCKS);
        let answer = submit_when_open(ledger, &freeze(&key, nonce));
        let first = turn * u64::from(TURN_SLOTS) + 1;
        assert_eq!(answer, (0, first.to_string()), "turn {turn}");
        assert_eq!(inbox.slots(turn).unwrap(), 0, "turn {turn} has no entries");
        mine_to((turn + 1) * TURN_BLOCKS);
        wait_for("the turn is not posted", || inbox.slots(turn).unwrap() != 0);
        assert_eq!(inbox.slots(turn).unwrap(), 8);
    }

    // A node that starts now, with no seat and no word from the first, has
    // the same ledger once both turns are closed.
    mine_to((first_turn + 3) * TURN_BLOCKS);
    let other = tempfile::tempdir().unwrap();
    let socket = other.path().join("l1.sock");
    let (reader, _) = start(&binary, other.path(), &socket);
    let followed = source();
    std::thread::spawn(move || follow(&followed, &socket, poll, None));
    let root = |node: &KernelProcess, turn: u64| {
        let position = turn * u64::from(TURN_SLOTS);
        node.query(Query::StateRoot { position }).unwrap().text
    };
    for turn in first_turn..first_turn + 2 {
        let after = root(&process, turn + 1);
        assert_ne!(after, root(&process, turn), "turn {turn} did something");
        wait_for("the nodes differ", || root(&reader, turn + 1) == after);
    }
}
