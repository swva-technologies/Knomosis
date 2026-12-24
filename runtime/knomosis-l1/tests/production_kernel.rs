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
//! key, which ends its signatures and not its queued actions.
//!
//! The binary's path comes from `KNOMOSIS_PRODUCTION_BINARY`;
//! `scripts/verify_secp256k1_link.sh` builds it and runs this test.  Without
//! the variable the test reports SKIPPED, unless
//! `KNOMOSIS_REQUIRE_PRODUCTION_BINARY=1`, which makes a missing binary a
//! failure (the CI lane sets it).

#![cfg(unix)]

mod common;

use std::io::{Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use common::{Chain, Log, ADDRESS};
use knomosis_action::action::Action;
use knomosis_action::encoding::encode_signed_action;
use knomosis_action::key::ActionKey;
use knomosis_action::typed_action::signing_input;
use knomosis_host::frame::encode_frame;
use knomosis_host::kernel::persistent::{KernelSettings, PersistentKernel};
use knomosis_host::l1_socket::L1Socket;
use knomosis_host::listener::tcp::TcpListener;
use knomosis_host::server::{Server, ServerConfigBuilder};
use knomosis_kernel_process::{KernelCommand, Query};
use knomosis_l1::follower::follow;
use knomosis_l1::inbox::{Word, TOPICS, TURN_BLOCKS};

/// The first account the inbox gives out.
const ACCOUNT: u64 = 4;

/// Slots in a turn.
const TURN_SLOTS: u64 = 3272;

/// The production-linked binary, or `None` (with a SKIPPED line) when absent.
fn production_binary() -> Option<PathBuf> {
    let path = std::env::var_os("KNOMOSIS_PRODUCTION_BINARY").map(PathBuf::from);
    if path.is_none() {
        assert!(
            std::env::var("KNOMOSIS_REQUIRE_PRODUCTION_BINARY").as_deref() != Ok("1"),
            "KNOMOSIS_REQUIRE_PRODUCTION_BINARY=1 but KNOMOSIS_PRODUCTION_BINARY is unset"
        );
        eprintln!("SKIPPED: set KNOMOSIS_PRODUCTION_BINARY to a production-linked knomosis binary");
    }
    path
}

/// A number as a 32-byte word.
fn word(n: u64) -> Word {
    let mut word = [0; 32];
    word[24..].copy_from_slice(&n.to_be_bytes());
    word
}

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

/// `replaceKey` of [`ACCOUNT`] in its short form.
fn replace_key(key: &[u8]) -> Vec<u8> {
    let length = u8::try_from(key.len()).unwrap();
    [&[4, 1, 4, length], key].concat()
}

/// `freezeResource 0`, which nothing but the signature and the budget can
/// stop, signed by [`ACCOUNT`].
fn freeze(key: &ActionKey, nonce: u128) -> Vec<u8> {
    let action = Action::FreezeResource { r: 0 };
    let input = signing_input(&action, ACCOUNT, nonce, &[]).unwrap();
    encode_signed_action(&action, ACCOUNT, nonce, &key.sign_keccak256(&input)).unwrap()
}

/// Submit one framed request and read `(verdict byte, reason)`.
fn submit(addr: SocketAddr, body: &[u8]) -> (u8, String) {
    let mut stream = TcpStream::connect(addr).expect("connect");
    stream
        .set_read_timeout(Some(Duration::from_mins(1)))
        .expect("timeout");
    stream
        .write_all(&encode_frame(body).expect("frame"))
        .expect("write");
    let mut head = [0u8; 5];
    stream.read_exact(&mut head).expect("response head");
    let len = u32::from_be_bytes([head[1], head[2], head[3], head[4]]) as usize;
    let mut reason = vec![0u8; len];
    stream.read_exact(&mut reason).expect("reason");
    (head[0], String::from_utf8(reason).expect("utf8 reason"))
}

/// Submit until the kernel says more than that no turn is open.
fn submit_when_open(addr: SocketAddr, body: &[u8]) -> (u8, String) {
    let deadline = Instant::now() + Duration::from_mins(1);
    loop {
        let answer = submit(addr, body);
        if answer != (3, "NoTurnOpen".to_owned()) || Instant::now() > deadline {
            return answer;
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

#[test]
fn keys_and_budget_come_from_l1() {
    let Some(binary) = production_binary() else {
        return;
    };
    let dir = tempfile::tempdir().unwrap();
    let kernel = PersistentKernel::start(
        KernelCommand::new(binary, dir.path().join("log")),
        &KernelSettings::default(),
    )
    .expect("kernel starts");
    let process = kernel.process();
    let socket = dir.path().join("l1.sock");
    let l1 = L1Socket::bind(&socket).unwrap();
    let serving = Arc::clone(&process);
    std::thread::spawn(move || l1.serve(&serving));
    let listener = TcpListener::bind("127.0.0.1:0".parse().unwrap()).unwrap();
    let addr = listener.local_addr().unwrap();
    let config = ServerConfigBuilder::new()
        .tcp(listener)
        .build(Box::new(kernel))
        .unwrap();
    let stop = Arc::new(AtomicBool::new(false));
    let server_stop = Arc::clone(&stop);
    let host = std::thread::spawn(move || Server::new(config).run(server_stop));

    let key = ActionKey::from_private_bytes(&[0x42; 32]).unwrap();
    // `depositWithFee` for the account: 9 units of ETH for it, three gwei for
    // three units of budget, deposit 0, no seed.
    let deposit = [19, 1, 4, 1, 9, 4, 0x00, 0x5E, 0xD0, 0xB2, 0, 0];
    // `transfer` of 5 of them to account 7.
    let transfer = [0, 0, 1, 4, 1, 7, 1, 5];
    let chain = Arc::new(Mutex::new(Chain {
        head: 2 * TURN_BLOCKS,
        logs: vec![
            log(
                false,
                3,
                0,
                ACCOUNT,
                &replace_key(&key.public_key_compressed()),
            ),
            log(true, 4, 0, 0, &deposit),
            log(false, 5, 0, ACCOUNT, &replace_key(&[])),
            log(false, 5, 1, ACCOUNT, &transfer),
        ],
    }));

    // Nothing is open before L1 says so.
    assert_eq!(submit(addr, &freeze(&key, 0)), (3, "NoTurnOpen".to_owned()));
    let inbox = common::serve(&chain);
    std::thread::spawn(move || follow(&inbox, &socket, Duration::from_millis(50)));
    let refused = |reason: &str| (1, reason.to_owned());
    let (no_key, no_budget) = (refused("NotAdmissible"), refused("InsufficientBudget"));
    let accepted = (0, String::new());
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

    assert_eq!(submit_when_open(addr, &freeze(&key, 0)), no_key);
    open(3);
    assert_eq!(submit_when_open(addr, &freeze(&key, 0)), no_budget);
    open(4);
    for nonce in 0..2 {
        assert_eq!(submit_when_open(addr, &freeze(&key, nonce)), accepted);
    }
    let other = ActionKey::from_private_bytes(&[0x43; 32]).unwrap();
    assert_eq!(submit_when_open(addr, &freeze(&other, 2)), no_key);
    // The empty key ends the account's signatures, though it has budget
    // left, and its queued transfer behind that still runs.
    open(5);
    assert_eq!(submit_when_open(addr, &freeze(&key, 2)), no_key);
    let second = 5 * TURN_SLOTS + 1;
    assert_ne!(root(second), root(second + 1));

    stop.store(true, Ordering::Relaxed);
    host.join().unwrap();
}
