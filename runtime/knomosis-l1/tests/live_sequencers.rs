// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Three sequencers, and none is honest: one is silent, one leaves people out,
//! and one promises and never posts.  Then all of them stop.
//!
//! In every turn an L1 user queues an action, and two users sign one each and
//! give it to an honest node, which has no seat and relays.  Whatever the
//! sequencers do, each of these runs within the time that
//! `docs/planning/open_sequencing_design.md` §7 gives.

#![cfg(unix)]

#[allow(dead_code)] // the other tests wait for a turn to open
mod host;
mod live;

use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::Duration;

use host::{production_binary, replace_key, revoke, start, submit, Node, ACCOUNT};
use knomosis_action::key::ActionKey;
use knomosis_kernel_process::peers::{Promise, PromisesRequest};
use knomosis_kernel_process::wire::{
    read_reply, read_request, write_reply, write_request, EventsRequest, LoggedEvents, Reply,
    RootsRequest, Status, SUBMIT,
};
use knomosis_kernel_process::Query;
use knomosis_l1::inbox::{
    call_data, word, Address, CLOSING_BLOCKS, PERIOD_TURNS, RELAYED, TURN_BLOCKS, TURN_SLOTS,
};
use knomosis_l1::poster::Poster;
use knomosis_l1::terms::Purse;
use live::{hex, number, start_of, wait_for, L1};
use serde_json::json;
use sha3::{Digest, Keccak256};

/// The longest that a queued action waits for its turn: 64 blocks, and then
/// for the next turn to open.
const QUEUE_BLOCKS: u64 = 64 + TURN_BLOCKS - 1;

/// How many people sign actions.  One in every pair is somebody whom the
/// second sequencer leaves out.
const PAIRS: usize = 7;

/// For how many turns the sequencers are stopped.
const STOPPED_TURNS: u64 = 6;

/// What a turn's holder does.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Conduct {
    /// Nothing, and its node cannot be reached.
    Silent,
    /// It runs and posts everything but some people's actions.
    LeavesOut,
    /// It promises, and never posts.
    Breaks,
    /// It is stopped, or nobody has the seat.
    Gone,
}

impl Conduct {
    /// After how many turns a signed action has run at the latest, if this
    /// holder was asked first.  A relayer learns of a missed turn when the
    /// next one opens, and of a broken promise when the turn closes.
    fn turns(self) -> u64 {
        let known = match self {
            Self::Breaks => CLOSING_BLOCKS,
            _ => TURN_BLOCKS,
        };
        // A block for the batch to land.
        (known + 1 + QUEUE_BLOCKS) / TURN_BLOCKS
    }
}

/// Somebody who signs actions.
struct User {
    deployment: Vec<u8>,
    account: u64,
    key: ActionKey,
    nonce: u64,
    /// Who held the turn in which the last one was handed in, if it has not
    /// run.
    waits: Option<(u64, Conduct)>,
}

impl User {
    /// The action it signs next.
    fn action(&self) -> Vec<u8> {
        revoke(&self.key, self.account, self.nonce.into(), &self.deployment)
    }
}

/// Pass on what other nodes ask of `node`, but refuse the actions that begin
/// with one of `refused`, until it is `stopped`.
fn leave_out(node: SocketAddr, refused: Vec<Vec<u8>>, stopped: Arc<AtomicBool>) -> SocketAddr {
    let front = TcpListener::bind("127.0.0.1:0").unwrap();
    let address = front.local_addr().unwrap();
    std::thread::spawn(move || {
        for client in front.incoming() {
            let mut client = client.unwrap();
            let (refused, stopped) = (refused.clone(), Arc::clone(&stopped));
            std::thread::spawn(move || {
                let mut behind = TcpStream::connect(node).unwrap();
                while let Ok(request) = read_request(&mut client, 1 << 20) {
                    if stopped.load(Ordering::Relaxed) {
                        return;
                    }
                    let is_refused = |start: &Vec<u8>| request[1..].starts_with(start);
                    let reply = if request[0] == SUBMIT && refused.iter().any(is_refused) {
                        Reply {
                            status: Status::Busy,
                            text: "NotYours".to_owned(),
                        }
                    } else {
                        write_request(&mut behind, &request).unwrap();
                        read_reply(&mut behind).unwrap()
                    };
                    if write_reply(&mut client, &reply).is_err() {
                        return;
                    }
                }
            });
        }
    });
    address
}

/// The entries that a node's ledger has from a turn on.
fn entries(node: &Node, turn: u64) -> Vec<LoggedEvents> {
    let mut entries = Vec::new();
    let mut request = EventsRequest::Start(start_of(turn));
    loop {
        let more = node.process.events(request).unwrap();
        if more.entries.is_empty() {
            return entries;
        }
        request = EventsRequest::Behind(more.end());
        entries.extend(more.entries);
    }
}

/// The turn in which something ran, that one of its events begins like this.
fn turn_of(entries: &[LoggedEvents], event: &[Vec<u8>]) -> Option<u64> {
    let event = event.concat();
    let has = |entry: &&LoggedEvents| entry.events.iter().any(|e| e.starts_with(&event));
    let entry = entries.iter().find(has)?;
    Some(entry.position / u64::from(TURN_SLOTS))
}

/// Burn the bond of whoever broke a promise in `turn`, which has closed
/// without a posting.
fn slash(l1: &L1, node: &Node, turn: u64) {
    let holder = || {
        let draw = l1.inbox.draw(turn / PERIOD_TURNS).unwrap();
        let ask = call_data("holder(uint256,uint256)", &[word(turn), draw]);
        let call =
            json!([{"to": l1.contract("KnomosisSequencerBond"), "data": hex(&ask)}, "latest"]);
        l1.node.call("eth_call", &call).unwrap()
    };
    let mut asked = TcpStream::connect(node.peers).unwrap();
    let ask = PromisesRequest { turn, from: 0 };
    write_request(&mut asked, &ask.payload()).unwrap();
    let bytes = hex::decode(read_reply(&mut asked).unwrap().text).unwrap();
    let promise = &Promise::read_exact(&bytes).unwrap()[0];
    let content = Keccak256::digest(&promise.elements).into();
    // Behind the promise are where the signature, the batch's record and the
    // proof begin, and then each with its length.  The last two are empty.
    let mut slash = call_data(
        "slash((uint256,bytes32,uint32,uint32,bytes32),bytes,bytes,bytes)",
        &[
            word(turn),
            promise.opening,
            word(promise.first.into()),
            word(promise.slots().into()),
            content,
            word(8 * 32),
            word(12 * 32),
            word(12 * 32),
            word(65),
        ],
    );
    slash.extend(promise.signature);
    slash.resize(4 + 13 * 32, 0);
    assert_ne!(holder(), hex(&[0; 32]));
    l1.send([0xC1; 20], "KnomosisSequencerBond", &slash, 0);
    assert_eq!(holder(), hex(&[0; 32]));
}

/// Wait until something was relayed since the block `since`.
fn relayed(l1: &L1, since: u64) {
    let behind = l1.inbox.head().unwrap() - since;
    let newest = l1.node.call("eth_blockNumber", &json!([])).unwrap();
    let newest = newest.as_str().unwrap().trim_start_matches("0x");
    let first = u64::from_str_radix(newest, 16).unwrap() - behind;
    let relays = json!([{
        "address": l1.contract("KnomosisInbox"),
        "topics": [hex(&*RELAYED)],
        "fromBlock": format!("{first:#x}"),
        "toBlock": "latest",
    }]);
    wait_for("nothing is relayed", || {
        let relays = l1.node.call("eth_getLogs", &relays).unwrap();
        !relays.as_array().unwrap().is_empty()
    });
}

#[test]
#[allow(clippy::too_many_lines)] // one story, told in its order
fn no_sequencer_keeps_an_action_out() {
    let (Some(binary), Some(l1)) = (production_binary(), L1::open()) else {
        return;
    };
    let inbox = &l1.inbox;
    let key = |byte: u8| ActionKey::from_private_bytes(&[byte; 32]).unwrap();
    let conducts = [Conduct::Silent, Conduct::LeavesOut, Conduct::Breaks];
    let owners: [Address; 3] = [0x41, 0x42, 0x44].map(|byte| key(byte).address());
    let mut accounts = ACCOUNT..;
    let mut users: Vec<User> = (0..2 * PAIRS)
        .map(|i| User {
            deployment: l1.deployment.clone(),
            account: accounts.next().unwrap(),
            key: key(0x50 + u8::try_from(i).unwrap()),
            nonce: 0,
            waits: None,
        })
        .collect();

    // The first sequencer names a node that nobody runs.  The second goes by
    // who signed: behind the action's kind and its one field, each of nine
    // bytes like this one.
    let dirs = [(); 3].map(|()| tempfile::tempdir().unwrap());
    let nodes = [0, 1, 2].map(|i: usize| start(&binary, dirs[i].path(), &l1.deployment));
    let [honest, partial, breaker] = &nodes;
    let stopped = Arc::new(AtomicBool::new(false));
    let left_out = users.iter().step_by(2);
    let left_out = left_out
        .map(|user| user.action()[..3 * 9].to_vec())
        .collect();
    let front = leave_out(partial.peers, left_out, Arc::clone(&stopped));
    let announced = [
        "127.0.0.1:1".to_owned(),
        front.to_string(),
        breaker.peers.to_string(),
    ];
    for (i, owner) in owners.iter().enumerate() {
        l1.enter(*owner, i.try_into().unwrap());
        l1.announce(*owner, &announced[i]);
    }
    l1.follow(dirs[1].path(), Some(Poster::new(key(0x42))));
    l1.follow(dirs[2].path(), Some(Poster::new(key(0x44))));
    let relayer = key(0x45);
    let relayer_address = relayer.address();
    l1.follow(dirs[0].path(), Some(Poster::new(relayer).relaying()));

    let first_turn = 2 * PERIOD_TURNS;
    l1.mine_to((first_turn - PERIOD_TURNS / 2) * TURN_BLOCKS);
    wait_for("nobody drew", || inbox.draw(2).unwrap() != [0; 32]);
    for user in &users {
        let address = [u8::try_from(user.account).unwrap(); 20];
        l1.join(address, user.account, &user.key, first_turn);
        l1.deposit(address);
    }
    // They pay by the queue, so the key that posts for a seat has an account.
    let [paid, relays, joined] = [(); 3].map(|()| accounts.next().unwrap());
    let (caller, latest) = ([0xB7; 20], first_turn);
    l1.join(owners[1], paid, &key(0x42), latest);
    l1.join(relayer_address, relays, &key(0x45), latest);
    l1.join(caller, joined, &key(0x46), latest);
    // The third could post for nothing if it had ether.
    l1.impoverish(&owners[2]);

    let posted = |turn: u64| {
        let head = inbox.head().unwrap();
        inbox.posting(turn, head + 1).unwrap().is_some()
    };
    // What was queued: the turn it runs in, and the key it brings.
    let mut queued: Vec<(u64, Vec<u8>)> = Vec::new();
    let mut seen = Vec::new();
    let mut before = Conduct::Gone;
    let mut stop_at = None;
    let mut turn = first_turn;
    loop {
        let over = stop_at.is_some_and(|stop| stop + STOPPED_TURNS <= turn);
        let waiting = users.iter().any(|user| user.waits.is_some());
        if over && !waiting && queued.is_empty() {
            break;
        }

        let opened = turn * TURN_BLOCKS;
        l1.next_base_fee(20);
        l1.mine_to(opened);
        let holder = inbox.holder(turn).unwrap();
        // The third takes actions for as long as it has its seat.
        let conduct = match owners.iter().position(|owner| *owner == holder) {
            Some(i) if stop_at.is_none() || conducts[i] == Conduct::Breaks => conducts[i],
            _ => Conduct::Gone,
        };
        seen.push(conduct);
        wait_for("the honest node does not follow", || {
            let open = honest.told.open_turn();
            open.is_some_and(|(open, charge)| open == turn && (charge != 0) == (holder != [0; 20]))
        });

        // A holder that had the turn before as well takes actions into that one
        // until its node has seen L1's new block.
        for (node, takes) in [(partial, Conduct::LeavesOut), (breaker, Conduct::Breaks)] {
            let roots = RootsRequest { turn }.payload();
            wait_for("the holder's node does not follow", || {
                conduct != takes || node.process.follow(&roots).unwrap().status == Status::Ok
            });
        }

        // The turn before was posted, or what it left out is relayed.
        if before == Conduct::LeavesOut {
            wait_for("the turn is not posted", || posted(turn - 1));
        }
        let missed = |user: &User| user.waits.is_some_and(|(since, _)| since + 1 == turn);
        if before != Conduct::Breaks && users.iter().any(missed) {
            relayed(&l1, opened);
        }

        if !over {
            for i in 0..2 {
                let idle = users.iter_mut().skip(i).step_by(2);
                let user = idle.into_iter().find(|user| user.waits.is_none()).unwrap();
                let takes = conduct == Conduct::Breaks || (conduct, i) == (Conduct::LeavesOut, 1);
                let (code, reason) = submit(honest.clients, &user.action());
                assert_eq!(code, if takes { 0 } else { 3 }, "{conduct:?}: {reason}");
                user.waits = Some((turn, conduct));
                // The relayer brings what was promised once it is broken, but
                // what it did not hear of by the next turn at once.
                if conduct == Conduct::Breaks {
                    let event = [number(1), number(user.account), number(user.nonce)];
                    wait_for("the promise does not come", || {
                        turn_of(&entries(honest, turn), &event) == Some(turn)
                    });
                }
            }
            let new = key(0x60 + u8::try_from(turn % 2).unwrap()).public_key_compressed();
            // Turns that have not opened have what is queued and relayed.
            let into = |turn: u64| inbox.slots(turn).unwrap();
            let slots: Vec<u64> = (turn + 1..turn + 6).map(into).collect();
            l1.queue(caller, replace_key(joined, &new), turn + 5);
            let runs = (turn + 1..turn + 6)
                .zip(slots)
                .find(|(turn, n)| into(*turn) != *n);
            let (runs, _) = runs.unwrap();
            assert!(runs * TURN_BLOCKS <= inbox.head().unwrap() + QUEUE_BLOCKS);
            queued.push((runs, new.to_vec()));
        }
        // Every node looks at L1 between two blocks.  The relayer offers an
        // action from the turn after the one it hears of it in.
        std::thread::sleep(Duration::from_secs(1));
        wait_for("the relayer does not ask", || !honest.told.has_waiting());

        // The turn before closes.  What it promised and does not hold is
        // relayed, and costs the holder its bond.
        l1.mine_to(opened + CLOSING_BLOCKS - TURN_BLOCKS);
        if before == Conduct::Breaks {
            assert!(!posted(turn - 1));
            relayed(&l1, opened + CLOSING_BLOCKS - TURN_BLOCKS);
            // It may have had the turn before that too, and lost its bond.
            if inbox.holder(turn - 1).unwrap() != [0; 20] {
                let owner = owners[2];
                let found = l1.problems(dirs[2].path(), vec![Purse { owner, least: 0 }]);
                let of_turn = format!("in turn {}", turn - 1);
                assert!(
                    found.iter().any(|line| line.ends_with(&of_turn)),
                    "{found:?}"
                );
                slash(&l1, breaker, turn - 1);
            }
        }
        let root = |node: &Node| {
            let position = start_of(turn);
            node.process
                .query(Query::StateRoot { position })
                .unwrap()
                .text
        };
        for node in [partial, breaker] {
            wait_for("the nodes differ", || root(node) == root(honest));
        }

        // What had to run before this turn has.
        let mut ran = entries(honest, turn.saturating_sub(8).max(first_turn));
        ran.retain(|entry| entry.position < start_of(turn));
        queued.retain(|(runs, new)| {
            let mut of_turn = ran.clone();
            of_turn.retain(|entry| entry.position >= start_of(*runs));
            let event = [number(2), number(joined)];
            let is_new = |event: &Vec<u8>| event.ends_with(new);
            let has = turn_of(&of_turn, &event) == Some(*runs)
                && of_turn.iter().any(|entry| entry.events.iter().any(is_new));
            assert!(
                has || turn <= *runs,
                "queued for {runs}, not run before {turn}"
            );
            !has
        });
        for user in &mut users {
            let Some((since, holder)) = user.waits else {
                continue;
            };
            let event = [number(1), number(user.account), number(user.nonce)];
            if let Some(runs) = turn_of(&ran, &event) {
                assert!(
                    runs <= since + holder.turns(),
                    "{holder:?}: {since} to {runs}"
                );
                eprintln!("{holder:?}: signed in turn {since}, ran in {runs}");
                (user.nonce, user.waits) = (user.nonce + 1, None);
            } else {
                assert!(
                    turn <= since + holder.turns(),
                    "{holder:?}: {since}, not run"
                );
            }
        }
        (before, turn) = (conduct, turn + 1);
        // They stop, but the second posts its turn first.
        let is_seen = |conduct| seen.contains(conduct);
        if stop_at.is_none() && before != Conduct::LeavesOut && conducts.iter().all(is_seen) {
            stopped.store(true, Ordering::Relaxed);
            l1.impoverish(&owners[1]);
            stop_at = Some(turn);
        }
    }
    // Its contract reaches the honest node's roots, over what was relayed, what
    // was left out and what a stopped sequencer never posted.
    for closed in first_turn..turn - 2 {
        l1.judge(&honest.process, closed);
    }
}
