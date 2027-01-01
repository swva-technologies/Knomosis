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
//! `scripts/e2e.sh` starts the node and runs this test.  Without
//! `KNOMOSIS_L1_MANIFEST`, the deployment's manifest, it reports SKIPPED.

#![cfg(unix)]

mod host;
#[allow(dead_code)] // the other tests need the rest
mod live;

use host::{production_binary, revoke, start, submit_when_open, Node, ACCOUNT};
use knomosis_action::key::ActionKey;
use knomosis_kernel_process::peers::Promise;
use knomosis_kernel_process::wire::{EventsRequest, SLOT_BYTES};
use knomosis_kernel_process::Query;
use knomosis_l1::inbox::{call_data, word, PERIOD_TURNS, TURN_BLOCKS};
use knomosis_l1::poster::Poster;
use live::{archive, hex, number, start_of, wait_for, L1};
use serde_json::json;
use sha3::{Digest, Keccak256};
use std::net::TcpListener;

#[test]
#[allow(clippy::too_many_lines)] // one story, told in its order
fn sequencers_take_turns() {
    let (Some(binary), Some(l1)) = (production_binary(), L1::open()) else {
        return;
    };
    let inbox = &l1.inbox;

    // Two seats.  They have no turns before the second period after they were
    // taken.
    let dirs = [(); 2].map(|()| tempfile::tempdir().unwrap());
    let seat = |i: usize| ActionKey::from_private_bytes(&[[0x42, 0x44][i]; 32]).unwrap();
    let owners = [0, 1].map(|i| seat(i).address());
    let nodes = [0, 1].map(|i: usize| {
        let dir = dirs[i].path();
        l1.enter(owners[i], i.try_into().unwrap());
        let started = start(&binary, dir, &l1.deployment);
        l1.announce(owners[i], &started.peers.to_string());
        l1.follow(dir, Some(Poster::new(seat(i))));
        started
    });
    let first_turn = 2 * PERIOD_TURNS;
    let stranger = ActionKey::from_private_bytes(&[0x45; 32]).unwrap();

    // Half of the period before is over, and nobody has drawn.
    l1.mine_to((first_turn - PERIOD_TURNS / 2) * TURN_BLOCKS);
    wait_for("nobody drew", || inbox.draw(2).unwrap() != [0; 32]);

    // An L1 user queues a key and pays for budget.  The seats' owners queue
    // theirs, which gives them the accounts to be paid into.
    let user = [0xB7; 20];
    let key = ActionKey::from_private_bytes(&[0x43; 32]).unwrap();
    l1.join(user, ACCOUNT, &key, first_turn);
    let accounts = [ACCOUNT + 1, ACCOUNT + 2];
    for i in 0..2 {
        l1.join(owners[i], accounts[i], &seat(i), first_turn);
    }
    let (address, relayer_account) = (stranger.address(), ACCOUNT + 3);
    l1.join(address, relayer_account, &stranger, first_turn);
    l1.deposit(user);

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
    let call = json!([{"to": l1.contract("KnomosisSequencerBond"), "data": hex(&asked)}, "latest"]);
    let signed = hash(&inbox.promise_message(9, &promise));
    assert_eq!(l1.node.call("eth_call", &call).unwrap(), hex(&signed));

    // The user acts on the ledger in one turn after the other, always through
    // the first node.  Both nodes have run each action before it is on L1.
    // An action takes one slot, and so does its posting.
    let root = |node: &Node, position: u64| {
        let answer = node.process.query(Query::StateRoot { position });
        answer.unwrap().text
    };
    let act = |nonce: u128, turn: u64| {
        let first = start_of(turn);
        let answer = submit_when_open(
            nodes[0].clients,
            &revoke(&key, ACCOUNT, nonce, &l1.deployment),
        );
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
    let posted = |turn: u64, since: u64| {
        l1.mine_to((turn + 1) * TURN_BLOCKS + since);
        wait_for("the turn's one slot is not posted", || {
            inbox.slots(turn).unwrap() == 1
        });
    };
    let mut held = [0; 2];
    let mut posters = Vec::new();
    let mut turn = first_turn;
    let mut nonce = 0;
    while held.contains(&0) {
        l1.mine_to(turn * TURN_BLOCKS);
        let holder = inbox.holder(turn).unwrap();
        let seat = owners.iter().position(|owner| *owner == holder).unwrap();
        held[seat] += 1;
        posters.push(accounts[seat]);
        act(nonce, turn);
        // Empty blocks have brought the base fee down to nothing.  From here
        // it falls to some 20 gwei until the posting.
        l1.next_base_fee(1000);
        posted(turn, 0);
        (turn, nonce) = (turn + 1, nonce + 1);
    }

    // L1 drops the block that a turn was posted in, and then the one that
    // opened a turn, with all that was promised in it.
    let dropped = |blocks: u64| l1.tell("anvil_rollback", &json!([blocks]));
    l1.mine_to(turn * TURN_BLOCKS);
    act(nonce, turn);
    posted(turn, 0);
    let after = inbox.head().unwrap() - (turn + 1) * TURN_BLOCKS;
    dropped(after + 1);
    assert_eq!(inbox.slots(turn).unwrap(), 0);
    // The transaction went with the block, and goes out again after three.
    posted(turn, 3);
    (turn, nonce) = (turn + 1, nonce + 1);
    l1.mine_to(turn * TURN_BLOCKS);
    act(nonce, turn);
    dropped(inbox.head().unwrap() - turn * TURN_BLOCKS + 2);
    // The turn before was posted after it.
    posted(turn - 1, 0);
    posted(turn, 0);

    // A node that starts now, with no seat and no word from the others, has
    // the same ledger once the turns are closed.  Beacon nodes have dropped
    // the blobs, so it has them from the first node's archive.  It relays.
    l1.mine_to((turn + 2) * TURN_BLOCKS + 25);
    let dir = tempfile::tempdir().unwrap();
    let reader = start(&binary, dir.path(), &l1.deployment);
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    archive(dirs[0].path()).serve(listener);
    l1.follow_with(dir.path(), &url, Some(Poster::new(stranger).relaying()));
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
    l1.mine_to(silent * TURN_BLOCKS);
    for owner in &owners {
        l1.impoverish(owner);
    }
    for node in [&nodes[0], &nodes[1], &reader] {
        wait_for("a node does not know the open turn", || {
            node.told
                .open_turn()
                .is_some_and(|(open, _)| open == silent)
        });
    }
    let answer = submit_when_open(
        reader.clients,
        &revoke(&key, ACCOUNT, nonce, &l1.deployment),
    );
    assert_eq!(answer, (0, (start_of(silent) + 1).to_string()));
    // The relayer offers an action from the turn after the one it hears of it in.
    l1.mine_to(l1.inbox.head().unwrap() + 1);
    wait_for("the relayer does not ask", || !reader.told.has_waiting());
    l1.mine_to((silent + 1) * TURN_BLOCKS + 24);
    l1.next_base_fee(20);
    l1.mine_to((silent + 1) * TURN_BLOCKS + 25);
    let later = silent + 1..silent + 8;
    let landed = || later.clone().find(|turn| inbox.slots(*turn).unwrap() != 0);
    wait_for("nobody relays the action", || landed().is_some());
    let relayed = landed().unwrap();
    assert_eq!(inbox.slots(silent).unwrap(), 0);
    l1.mine_to((relayed + 1) * TURN_BLOCKS + 25);
    let first = start_of(relayed);
    for node in [&nodes[0], &nodes[1], &reader] {
        wait_for("the relayed action does not run", || {
            let after = root(node, first + 1);
            after != root(node, first) && after == root(&reader, first + 1)
        });
    }

    // Each of those batches paid the account of whoever brought it: an event
    // of tag 31, the account and the units.
    posters.push(relayer_account);
    let read = |start| reader.process.events(EventsRequest::Start(start));
    let mut entries = read(start_of(first_turn)).unwrap().entries;
    entries.truncate(posters.len() - 1);
    entries.extend(read(first).unwrap().entries);
    for (entry, poster) in entries.iter().zip(&posters) {
        let paid = [number(31), number(*poster)].concat();
        let paid = |event: &Vec<u8>| event.starts_with(&paid) && event[19..] != [0; 8];
        assert!(entry.events.iter().any(paid), "{entry:?}");
    }
    assert_eq!(entries.len(), posters.len());

    // Whoever watches can show L1 all that ran.  Its contract reaches the
    // ledger's roots, and refutes any other.
    let turns = first_turn - PERIOD_TURNS / 2..=relayed;
    let filled = turns.filter(|turn| inbox.slots(*turn).unwrap() != 0);
    let judged = filled.map(|turn| l1.judge(&reader.process, turn));
    let judged: usize = judged.sum();
    // Four keys and a deposit, an action in each turn, and the relayed one.
    let acted = usize::try_from(turn + 1 - first_turn).unwrap();
    assert_eq!(judged, 4 + 1 + acted + 1);
}
