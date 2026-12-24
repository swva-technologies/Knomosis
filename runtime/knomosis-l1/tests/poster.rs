// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! What a seat's holder sends to L1, and when.

#![cfg(unix)]

mod common;

use std::os::unix::net::UnixStream;
use std::sync::{Arc, Mutex};

use common::{Chain, ADDRESS};
use knomosis_action::key::ActionKey;
use knomosis_blob::{BlobProver, BLOB_BYTES};
use knomosis_kernel_process::wire::{read_request, write_reply, PostingRequest, Reply, Status};
use knomosis_l1::inbox::{call_data, word, PERIOD_TURNS, TURN_BLOCKS};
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
        gas_limit: 250_000,
        to: ADDRESS,
        data,
    };
    format!(
        "0x{}",
        hex::encode(transaction.signed(&seat(), blobs).unwrap())
    )
}

/// The turn before the open one goes out once, again at twice the fees when
/// it has not landed after three blocks, and not when it is in or refused, too late,
/// or another's.
#[test]
fn a_turn_is_posted_until_it_lands() {
    let turn = 4;
    let chain = Arc::new(Mutex::new(Chain {
        holder: seat().address(),
        drawn: true,
        ..Chain::default()
    }));
    let inbox = common::serve(&chain).inbox;
    let mut poster = Poster::new(&inbox, seat()).unwrap();
    // The kernel has nine slots for the turn, which are two segments.
    let mut elements = vec![0; 9 * 4 * 32];
    elements[31] = 7;
    let (mut host, mut kernel) = UnixStream::pair().unwrap();
    let text = hex::encode(&elements);
    std::thread::spawn(move || {
        while let Ok(request) = read_request(&mut kernel) {
            assert_eq!(request, PostingRequest { turn, first: 0 }.payload());
            let reply = Reply {
                status: Status::Ok,
                text: text.clone(),
            };
            write_reply(&mut kernel, &reply).unwrap();
        }
    });
    let opening = (turn + 1) * TURN_BLOCKS;
    let mut sent_at = |since: u64| {
        poster.tend(&inbox, &mut host, opening + since).unwrap();
        std::mem::take(&mut chain.lock().unwrap().sent)
    };
    let mut blob = elements;
    blob.resize(BLOB_BYTES, 0);
    let blobs = [BlobProver::new(&blob).unwrap()];
    let call = call_data("post(uint256,uint256)", &[word(turn), word(2)]);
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
    chain.lock().unwrap().holder = [0; 20];
    assert!(sent_at(9).is_empty());
}

/// Nobody drew in the first half of a period, so the poster does, and again
/// every half an hour until it lands.
#[test]
fn a_poster_draws_for_the_next_period() {
    let chain = Arc::new(Mutex::new(Chain::default()));
    let inbox = common::serve(&chain).inbox;
    let mut poster = Poster::new(&inbox, seat()).unwrap();
    let (mut host, _kernel) = UnixStream::pair().unwrap();
    let half = PERIOD_TURNS * TURN_BLOCKS / 2;
    let mut sent_at = |head: u64| {
        poster.tend(&inbox, &mut host, head).unwrap();
        std::mem::take(&mut chain.lock().unwrap().sent)
    };
    assert!(sent_at(half - 1).is_empty());
    let draw = |nonce, doublings| expected(nonce, call_data("draw()", &[]), &[], doublings);
    assert_eq!(sent_at(half), [draw(0, 0)]);
    assert!(sent_at(half + 149).is_empty());
    assert_eq!(sent_at(half + 150), [draw(0, 1)]);
    assert_eq!(sent_at(2 * half - 1), [draw(0, 5)]);
    // The same call is due again in the next period.
    chain.lock().unwrap().nonce = 1;
    assert_eq!(sent_at(3 * half), [draw(1, 0)]);
    chain.lock().unwrap().drawn = true;
    assert!(sent_at(5 * half).is_empty());
}
