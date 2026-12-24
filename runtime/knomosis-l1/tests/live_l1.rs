// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Sequencers' seats on real contracts.
//!
//! A local L1 node has the whole suite, deployed as on Sepolia.  Two addresses
//! buy a seat each, and `knomosis-l1` does the rest for both: it draws for the
//! period in which they have every turn, tells the ledgers what L1 users
//! queued and deposited, and posts what clients sent.  Clients send everything
//! to one of the nodes, whoever holds the turn, and both nodes show it before
//! it is on L1.  Whoever posted a turn is paid for it.  L1 then drops blocks,
//! and another node, with no seat, reaches the same ledger from what is left.
//! At last both sequencers fail, and that node brings a client's action to L1
//! itself, for which it is paid.
//!
//! `scripts/verify_posting.sh` starts the node and runs this test.  Without
//! `KNOMOSIS_L1_MANIFEST`, the deployment's manifest, it reports SKIPPED.

#![cfg(unix)]

mod host;

use std::io::{BufRead, BufReader, Write};
use std::net::TcpListener;
use std::path::Path;
use std::time::{Duration, Instant};

use host::{freeze, production_binary, replace_key, start, submit_when_open, Node, ACCOUNT};
use knomosis_action::key::ActionKey;
use knomosis_kernel_process::peers::Promise;
use knomosis_kernel_process::wire::{EventsRequest, SLOT_BYTES};
use knomosis_kernel_process::Query;
use knomosis_l1::follower::{follow, Source};
use knomosis_l1::inbox::{call_data, word, Address, Inbox, PERIOD_TURNS, TURN_BLOCKS, TURN_SLOTS};
use knomosis_l1::poster::Poster;
use knomosis_l1::promises::Store;
use knomosis_l1::rpc::{Beacon, L1Error, Rpc};
use serde_json::{json, Value};
use sha3::{Digest, Keccak256};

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
#[allow(clippy::too_many_lines)] // one story, told in its order
fn sequencers_take_turns() {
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

    // Two seats.  They have no turns before the second period after they were
    // taken.
    let dirs = [(); 2].map(|()| tempfile::tempdir().unwrap());
    let bond = contract("KnomosisSequencerBond");
    let poll = Duration::from_millis(50);
    let beacon = beacon();
    let source = |dir: &Path| Source {
        inbox: open(),
        beacon: beacon.clone(),
        promises: Store::open(dir.join("promises")).unwrap(),
        local_nodes: true,
    };
    let seats = [0x42, 0x44].map(|byte| ActionKey::from_private_bytes(&[byte; 32]).unwrap());
    let owners = seats.each_ref().map(ActionKey::address);
    let keys = seats.each_ref().map(ActionKey::public_key_compressed);
    let mut seats = seats.into_iter();
    let nodes = [0, 1].map(|i| {
        let enter = call_data("enter(uint256)", &[word(i)]);
        let i = usize::try_from(i).unwrap();
        let (seat, dir) = (seats.next().unwrap(), dirs[i].path());
        send(&node, owners[i], bond, &enter, 4);
        let socket = dir.join("l1.sock");
        let started = start(&binary, dir, &socket);
        let at = started.peers.to_string();
        let mut announce = call_data(
            "announce(string)",
            &[word(32), word(at.len().try_into().unwrap())],
        );
        announce.extend(at.as_bytes());
        announce.resize(4 + 3 * 32, 0);
        send(&node, owners[i], bond, &announce, 0);
        let followed = source(dir);
        std::thread::spawn(move || follow(&followed, &socket, poll, Some(Poster::new(seat))));
        started
    });
    let first_turn = 2 * PERIOD_TURNS;
    let stranger = ActionKey::from_private_bytes(&[0x45; 32]).unwrap();

    // Half of the period before is over, and nobody has drawn.
    mine_to((first_turn - PERIOD_TURNS / 2) * TURN_BLOCKS);
    wait_for("nobody drew", || inbox.draw(2).unwrap() != [0; 32]);

    // An L1 user queues a key and pays for budget.  The seats' owners queue
    // theirs, which gives them the accounts to be paid into.
    let queue = |caller: Address, account: u64, key: &[u8]| {
        let mut action = replace_key(account, key);
        let length = u64::try_from(action.len()).unwrap();
        action.resize(action.len().next_multiple_of(32), 0);
        let mut enqueue = call_data(
            "enqueue(bytes,uint256)",
            &[word(64), word(first_turn), word(length)],
        );
        enqueue.extend(action);
        send(&node, caller, contract("KnomosisInbox"), &enqueue, 1);
        assert_eq!(inbox.account(&caller).unwrap(), account);
    };
    let user = [0xB7; 20];
    let key = ActionKey::from_private_bytes(&[0x43; 32]).unwrap();
    queue(user, ACCOUNT, &key.public_key_compressed());
    let accounts = [ACCOUNT + 1, ACCOUNT + 2];
    for (i, key) in keys.iter().enumerate() {
        queue(owners[i], accounts[i], key);
    }
    let (address, relayer_account) = (stranger.address(), ACCOUNT + 3);
    queue(address, relayer_account, &stranger.public_key_compressed());
    let half = u64::try_from(ETHER / 2).unwrap();
    let deposit = call_data(
        "depositETHWithFee(uint256,uint16)",
        &[word(half), word(5000)],
    );
    send(&node, user, contract("KnomosisBridge"), &deposit, 1);

    // What the holder signs is what the contract reads.
    let promise = Promise {
        opening: [5; 32],
        first: 3,
        signature: [0; 65],
        elements: vec![7; SLOT_BYTES],
    };
    let hash = |bytes: &[u8]| <[u8; 32]>::from(Keccak256::digest(bytes));
    let asked = call_data(
        "promiseHash((uint256,bytes32,uint32,uint32,bytes32))",
        &[word(9), [5; 32], word(3), word(1), hash(&promise.elements)],
    );
    let call = json!([{"to": bond, "data": hex(&asked)}, "latest"]);
    let signed = hash(&inbox.promise_message(9, &promise));
    assert_eq!(node.call("eth_call", &call).unwrap(), hex(&signed));

    // The user acts on the ledger in one turn after the other, always through
    // the first node.  Both nodes have run each action before it is on L1.
    // An action takes one slot, and so does its posting.
    let root = |node: &Node, position: u64| {
        let answer = node.process.query(Query::StateRoot { position });
        answer.unwrap().text
    };
    let start_of = |turn: u64| turn * u64::from(TURN_SLOTS);
    let act = |nonce: u128, turn: u64| {
        let first = start_of(turn);
        let answer = submit_when_open(nodes[0].clients, &freeze(&key, nonce));
        assert_eq!(answer, (0, (first + 1).to_string()), "turn {turn}");
        assert_eq!(inbox.slots(turn).unwrap(), 0, "turn {turn} is not posted");
        for node in &nodes {
            wait_for("a node does not know what the turn costs", || {
                let open = node.told.open_turn();
                open.is_some_and(|(open, charge)| open == turn && 0 < charge)
            });
            wait_for("a node does not show an action", || {
                root(node, first + 1) != root(node, first)
            });
        }
        assert_eq!(root(&nodes[0], first + 1), root(&nodes[1], first + 1));
    };
    let next_base_fee = |gwei: u64| {
        let fee = format!("{:#x}", gwei * 1_000_000_000);
        tell(&node, "anvil_setNextBlockBaseFeePerGas", &json!([fee]));
    };
    let posted = |turn: u64, since: u64| {
        mine_to((turn + 1) * TURN_BLOCKS + since);
        wait_for("the turn is not posted", || inbox.slots(turn).unwrap() != 0);
        assert_eq!(inbox.slots(turn).unwrap(), 1);
    };
    let mut held = [0; 2];
    let mut posters = Vec::new();
    let mut turn = first_turn;
    let mut nonce = 0;
    while held.contains(&0) {
        mine_to(turn * TURN_BLOCKS);
        let holder = inbox.holder(turn).unwrap();
        let seat = owners.iter().position(|owner| *owner == holder).unwrap();
        held[seat] += 1;
        posters.push(accounts[seat]);
        act(nonce, turn);
        // Empty blocks have brought the base fee down to nothing.  From here
        // it falls to some 20 gwei until the posting.
        next_base_fee(1000);
        posted(turn, 0);
        (turn, nonce) = (turn + 1, nonce + 1);
    }

    // L1 drops the block that a turn was posted in, and then the one that
    // opened a turn, with all that was promised in it.
    let dropped = |blocks: u64| tell(&node, "anvil_rollback", &json!([blocks]));
    mine_to(turn * TURN_BLOCKS);
    act(nonce, turn);
    posted(turn, 0);
    let after = inbox.head().unwrap() - (turn + 1) * TURN_BLOCKS;
    dropped(after + 1);
    assert_eq!(inbox.slots(turn).unwrap(), 0);
    // The transaction went with the block, and goes out again after three.
    posted(turn, 3);
    (turn, nonce) = (turn + 1, nonce + 1);
    mine_to(turn * TURN_BLOCKS);
    act(nonce, turn);
    dropped(inbox.head().unwrap() - turn * TURN_BLOCKS + 2);
    // The turn before was posted after it.
    posted(turn - 1, 0);
    posted(turn, 0);

    // A node that starts now, with no seat and no word from the others, has
    // the same ledger once the turns are closed.  It relays.
    mine_to((turn + 2) * TURN_BLOCKS + 25);
    let dir = tempfile::tempdir().unwrap();
    let socket = dir.path().join("l1.sock");
    let reader = start(&binary, dir.path(), &socket);
    let followed = source(dir.path());
    let relays = Poster::new(stranger).relaying();
    std::thread::spawn(move || follow(&followed, &socket, poll, Some(relays)));
    for turn in first_turn..=turn {
        let after = root(&nodes[0], start_of(turn + 1));
        assert_ne!(after, root(&nodes[0], start_of(turn)), "turn {turn}");
        for node in [&nodes[1], &reader] {
            wait_for("the nodes differ", || {
                root(node, start_of(turn + 1)) == after
            });
        }
    }

    // The sequencers take what clients send and can no longer post it.  The
    // relayer does, once their turn has closed.
    let (silent, nonce) = (turn + 4, nonce + 1);
    mine_to(silent * TURN_BLOCKS);
    for owner in &owners {
        tell(&node, "anvil_setBalance", &json!([hex(owner), "0x0"]));
    }
    for node in [&nodes[0], &nodes[1], &reader] {
        wait_for("a node does not know the open turn", || {
            node.told
                .open_turn()
                .is_some_and(|(open, _)| open == silent)
        });
    }
    let answer = submit_when_open(reader.clients, &freeze(&key, nonce));
    assert_eq!(answer, (0, (start_of(silent) + 1).to_string()));
    mine_to((silent + 1) * TURN_BLOCKS + 24);
    next_base_fee(20);
    mine_to((silent + 1) * TURN_BLOCKS + 25);
    let later = silent + 1..silent + 8;
    let landed = || later.clone().find(|turn| inbox.slots(*turn).unwrap() != 0);
    wait_for("nobody relays the action", || landed().is_some());
    let relayed = landed().unwrap();
    assert_eq!(inbox.slots(silent).unwrap(), 0);
    mine_to((relayed + 1) * TURN_BLOCKS + 25);
    let first = start_of(relayed);
    for node in [&nodes[0], &nodes[1], &reader] {
        wait_for("the relayed action does not run", || {
            root(node, first + 1) != root(node, first)
        });
        assert_eq!(root(node, first + 1), root(&reader, first + 1));
    }

    // Each of those batches paid the account of whoever brought it: an event
    // of tag 31, the account and the units.
    posters.push(relayer_account);
    let read = |start| reader.process.events(EventsRequest::Start(start));
    let mut entries = read(start_of(first_turn)).unwrap().entries;
    entries.truncate(posters.len() - 1);
    entries.extend(read(first).unwrap().entries);
    let number = |n: u64| [&[0], &n.to_le_bytes()[..]].concat();
    for (entry, poster) in entries.iter().zip(&posters) {
        let paid = [number(31), number(*poster)].concat();
        let paid = |event: &Vec<u8>| event.starts_with(&paid) && event[19..] != [0; 8];
        assert!(entry.events.iter().any(paid), "{entry:?}");
    }
    assert_eq!(entries.len(), posters.len());
}
