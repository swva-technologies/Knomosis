// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The client against the real `knomosis serve`.
//!
//! Gated on `<repo>/.lake/build/bin/knomosis`: without it the tests skip,
//! and under `KNOMOSIS_REQUIRE_BINARY=1` (CI) they fail.  The binary has
//! the fallback verifier, so no action is accepted here;
//! `knomosis-l1/tests/production_kernel.rs` submits signed ones
//! to a binary with the production verifier.

use std::path::{Path, PathBuf};
use std::process::Command;

use knomosis_kernel_process::wire::{
    FollowRequest, Followed, InboxEntry, PostedSlots, PostingFees, RelayRequest, Relayable,
    RelayedSlots, SettleRequest, Status, SLOT_BYTES,
};
use knomosis_kernel_process::{KernelCommand, KernelProcess, KernelProcessError, Query};

/// The binary, if it is built.
fn binary() -> Option<PathBuf> {
    let binary = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../.lake/build/bin/knomosis");
    if binary.is_file() {
        return Some(binary);
    }
    assert!(
        std::env::var("KNOMOSIS_REQUIRE_BINARY").as_deref() != Ok("1"),
        "KNOMOSIS_REQUIRE_BINARY=1 but {} does not exist; run `lake build`",
        binary.display()
    );
    eprintln!("[SKIP] knomosis binary not found; run `lake build`");
    None
}

/// A kernel serving `log`.
fn kernel(binary: &Path, log: &Path) -> KernelProcess {
    let mut command = KernelCommand::new(binary, log);
    command.flag(["--allow-fallback-hash"]);
    KernelProcess::new(command)
}

/// The kernel answers like the one-question subcommand.
#[test]
fn answers_match_the_subcommand() {
    let Some(binary) = binary() else { return };
    let dir = tempfile::tempdir().unwrap();
    let log = dir.path().join("log");
    let kernel = kernel(&binary, &log);
    kernel.start().unwrap();
    for position in [0, 7] {
        let output = Command::new(&binary)
            .args(["--allow-fallback-hash", "replay-up-to"])
            .arg(&log)
            .arg(position.to_string())
            .output()
            .unwrap();
        assert!(output.status.success());
        let root = String::from_utf8(output.stdout).unwrap();
        let reply = kernel.query(Query::StateRoot { position }).unwrap();
        assert_eq!(
            (reply.status, reply.text.as_str()),
            (Status::Ok, root.trim())
        );
    }
    assert_eq!(kernel.submit(b"junk").unwrap().status, Status::Malformed);
}

/// The kernel reads a turn as this crate writes it, and runs what L1's inbox
/// has in it: a deposit to account 9.  What was posted behind it holds no
/// action.  Once the turn is settled it stays.
#[test]
fn a_turn_is_followed() {
    let Some(binary) = binary() else { return };
    let dir = tempfile::tempdir().unwrap();
    let kernel = kernel(&binary, &dir.path().join("log"));
    let mut turn = FollowRequest {
        turn: 0,
        stop: 3272,
        lease: 60,
        fees: PostingFees::default(),
        draws: Vec::new(),
        entries: vec![InboxEntry {
            slot: 0,
            account: 0,
            // Resource 0, account 9, amount 7, deposit 0.
            action: vec![13, 0, 1, 9, 1, 7, 0],
        }],
        relayed: vec![RelayedSlots {
            posted: PostedSlots {
                first: 8,
                elements: vec![0; SLOT_BYTES],
            },
            fees: PostingFees::default(),
            place_fee: 1 << 70,
        }],
        posted: Some(PostedSlots {
            first: 16,
            elements: vec![0; 8 * SLOT_BYTES],
        }),
    };
    let stands = |payload: &[u8]| {
        let reply = kernel.follow(payload).unwrap();
        assert_eq!(reply.status, Status::Ok);
        let followed = Followed::parse(&reply.text).unwrap();
        (followed.next, followed.settled, followed.entries)
    };
    assert_eq!(stands(&turn.payload()), (1, 0, 1));
    assert_eq!(stands(&turn.payload()), (1, 0, 1));
    turn.entries.clear();
    assert_eq!(stands(&SettleRequest { turn: 1 }.payload()), (1, 1, 1));
    assert_eq!(stands(&turn.payload()), (1, 1, 1));

    // What is no action is not relayed.
    let request = RelayRequest {
        turn: 4,
        waits: 0,
        fees: PostingFees::default(),
        actions: vec![&[1, 2, 3], &[]],
    };
    let reply = kernel.follow(&request.payload()).unwrap();
    assert_eq!(reply.status, Status::Ok);
    let batch = Relayable::parse(&reply.text).unwrap();
    assert_eq!((batch.chosen, batch.elements), (vec![], vec![]));
}

/// The kernel says what it asks of an unsigned transfer, and what is no action.
#[test]
fn an_action_is_asked_about() {
    let Some(binary) = binary() else { return };
    let dir = tempfile::tempdir().unwrap();
    let kernel = kernel(&binary, &dir.path().join("log"));
    let head = |kind, n: u64| [&[kind][..], &n.to_le_bytes()].concat();
    // 3 of resource 0 from account 9 to account 10, by 9, its action 0, for
    // no charge until turn 9, not relayed.
    let transfer = [
        [0, 0, 9, 10].map(|n| head(0, n)).concat(),
        [&[6, 3][..], &[0; 31]].concat(),
        [9, 0, 0, 9, 0].map(|n| head(0, n)).concat(),
        head(2, 65),
        vec![0; 65],
    ]
    .concat();
    // While it could not be placed there is no answer.
    assert!(kernel.outlook(&transfer).is_err());
    let open = FollowRequest {
        turn: 0,
        stop: 0,
        lease: 60,
        fees: PostingFees::default(),
        draws: Vec::new(),
        entries: Vec::new(),
        relayed: Vec::new(),
        posted: None,
    };
    assert_eq!(kernel.follow(&open.payload()).unwrap().status, Status::Ok);
    let answer = kernel.outlook(&transfer).unwrap().unwrap();
    assert!(
        answer.starts_with(r#"{"runs":false,"turn":"0","#),
        "{answer}"
    );
    assert!(answer.contains(r#"{"label":"what it has","value":"0"}"#));
    assert_eq!(kernel.outlook(b"junk").unwrap(), None);
}

/// Two writers never share a log; when the first is gone the second may
/// have it.
#[test]
fn a_log_has_one_writer() {
    let Some(binary) = binary() else { return };
    let dir = tempfile::tempdir().unwrap();
    let log = dir.path().join("log");
    let first = kernel(&binary, &log);
    first.start().unwrap();
    let second = kernel(&binary, &log);
    assert!(matches!(second.start(), Err(KernelProcessError::Ended)));
    drop(first);
    second.start().unwrap();
}
