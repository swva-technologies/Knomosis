// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! What a seat's holder sends to L1, and when.

#![cfg(unix)]

mod common;

use std::collections::BTreeSet;
use std::sync::{Arc, Mutex};

use common::{Chain, ADDRESS};
use knomosis_action::key::signer;
use knomosis_action::key::ActionKey;
use knomosis_blob::{BlobProver, BLOB_BYTES};
use knomosis_kernel_process::wire::SLOT_BYTES;
use knomosis_l1::inbox::{call_data, promise_message, word, DRAW_BLOCK, PERIOD_TURNS, TURN_BLOCKS};
use knomosis_l1::poster::Poster;
use knomosis_l1::transaction::{Fees, Transaction};

/// The seat's key.
fn seat() -> ActionKey {
    ActionKey::from_private_bytes(&[0x42; 32]).unwrap()
}

/// The raw transaction with the fees that the stand-in node asks for,
/// doubled so often.
fn expected(nonce: u64, data: Vec<u8>, blobs: &[BlobProver], doublings: u32) -> String {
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
        value: 0,
        data,
    };
    format!(
        "0x{}",
        hex::encode(transaction.signed(&seat(), blobs).unwrap())
    )
}

/// The turn before the open one goes out once, again at twice the fees when
/// it has not landed after three blocks, and not when it is in or refused, too
/// late, or not this node's.
#[test]
fn a_turn_is_posted_until_it_lands() {
    let turn = 4;
    let chain = Arc::new(Mutex::new(Chain {
        head: turn * TURN_BLOCKS,
        holder: seat().address(),
        drawn: true,
        ..Chain::default()
    }));
    let dir = tempfile::tempdir().unwrap();
    let source = common::serve(&chain, dir.path());
    let inbox = &source.inbox;
    let mut poster = Poster::new(seat());
    // Nine slots were promised for the turn, an action in
    // the first, and one in the last two.
    let mut elements = vec![0; 9 * SLOT_BYTES];
    elements[1] = 1;
    elements[7 * SLOT_BYTES + 1] = 2;
    let opened = inbox.opening(turn).unwrap();
    let promises = poster.promises(inbox, turn, opened, 0, &elements);
    let places: Vec<_> = promises.iter().map(|p| (p.first, p.slots())).collect();
    assert_eq!(places, [(0, 1), (7, 2)]);
    let mut kept = source.promises.turn(turn, opened, 0).unwrap();
    assert_eq!(kept.append(promises.clone()).unwrap(), promises);
    assert_eq!(kept.elements(), elements);
    let opening = (turn + 1) * TURN_BLOCKS;
    let mut sent_at = |since: u64| {
        poster.tend(inbox, Some(&kept), opening + since).unwrap();
        std::mem::take(&mut chain.lock().unwrap().sent)
    };
    let mut blob = elements;
    blob.resize(BLOB_BYTES, 0);
    let blobs = [BlobProver::new(&blob).unwrap()];
    let call = call_data("post(uint256,uint256)", &[word(turn), word(9)]);
    assert_eq!(sent_at(0), [expected(0, call.clone(), &blobs, 0)]);
    assert!(sent_at(2).is_empty());
    assert_eq!(sent_at(3), [expected(0, call, &blobs, 1)]);
    // It landed, and the contract refused it.
    chain.lock().unwrap().nonce = 1;
    assert!(sent_at(6).is_empty());
    chain.lock().unwrap().nonce = 0;
    // Too late: the turn closes 25 blocks into the next.
    assert!(sent_at(24).is_empty());
    chain.lock().unwrap().slots = 16;
    assert!(sent_at(6).is_empty());
    chain.lock().unwrap().slots = 0;
    // The seat has nothing left to do only when nothing is due.
    assert!(poster.tend(inbox, None, opening + 9).unwrap());
    assert!(chain.lock().unwrap().sent.is_empty());
    assert!(!poster.tend(inbox, Some(&kept), opening + 9).unwrap());
}

/// A promise is signed as `KnomosisSequencerBond` reads it.
/// `tests/live_l1.rs` asks the contract for the same.
#[test]
fn the_signed_form() {
    let bond = [0xC3; 20];
    let chain = Arc::new(Mutex::new(Chain::default()));
    let dir = tempfile::tempdir().unwrap();
    let inbox = common::serve(&chain, dir.path()).inbox;
    let mut slot = vec![0; SLOT_BYTES];
    slot[1] = 1;
    let promises = Poster::new(seat()).promises(&inbox, 7, [5; 32], 3, &slot);
    let message = promise_message(1, &bond, 7, &promises[0]);
    assert_eq!(message, inbox.promise_message(7, &promises[0]));
    assert_eq!(
        signer(&message, &promises[0].signature),
        Some(seat().address())
    );
}

/// A turn after the block that draws the poster shows its header, and again
/// every hour until it lands.
#[test]
fn a_poster_draws_for_the_next_period() {
    let chain = Arc::new(Mutex::new(Chain::default()));
    let dir = tempfile::tempdir().unwrap();
    let inbox = common::serve(&chain, dir.path()).inbox;
    let mut poster = Poster::new(seat());
    let period = PERIOD_TURNS * TURN_BLOCKS;
    let [first, second] = [1, 2].map(|next| poster.draws_at(next));
    // The seats do not all draw at once, and nobody before L1 has settled on
    // the block.
    let at = |key: u8| {
        let key = ActionKey::from_private_bytes(&[key; 32]).unwrap();
        Poster::new(key).draws_at(1)
    };
    let all: BTreeSet<_> = (1..100).map(at).collect();
    let turns = (1..17).map(|turn| DRAW_BLOCK + turn * TURN_BLOCKS);
    assert_eq!(all, turns.collect());
    let doublings = |late: u64| u32::try_from(late / 300).unwrap();
    let mut sent_at = |head: u64| {
        chain.lock().unwrap().head = head;
        poster.tend(&inbox, None, head).unwrap();
        std::mem::take(&mut chain.lock().unwrap().sent)
    };
    assert!(sent_at(first - 1).is_empty());
    let header = include_str!("../../../solidity/test/CrossCheck/fixtures/l1_header.txt");
    let mut header = hex::decode(&header.trim()[2..]).unwrap();
    let length = u64::try_from(header.len()).unwrap();
    header.resize(header.len().next_multiple_of(32), 0);
    let mut call = call_data("draw(bytes)", &[word(32), word(length)]);
    call.extend(header);
    let draw = |nonce, doublings| expected(nonce, call.clone(), &[], doublings);
    assert_eq!(sent_at(first), [draw(0, 0)]);
    assert!(sent_at(first + 299).is_empty());
    assert_eq!(sent_at(first + 300), [draw(0, 1)]);
    assert_eq!(
        sent_at(period - 1),
        [draw(0, doublings(period - 1 - first))]
    );
    // The same call is due again in the next period.
    chain.lock().unwrap().nonce = 1;
    assert_eq!(
        sent_at(2 * period - 1),
        [draw(1, doublings(period - 1 - second))]
    );
    chain.lock().unwrap().drawn = true;
    assert!(sent_at(3 * period - 1).is_empty());
}
