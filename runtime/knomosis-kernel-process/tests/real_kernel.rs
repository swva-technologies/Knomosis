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
//! `knomosis-l1-ingest/tests/lean_budget_over_wire.rs` submits signed ones
//! to a binary with the production verifier.

use std::path::{Path, PathBuf};
use std::process::Command;

use knomosis_kernel_process::{KernelCommand, KernelProcess, KernelProcessError, Query, Status};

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
fn kernel(binary: &Path, log: &Path, read_only: bool) -> KernelProcess {
    let mut command = KernelCommand::new(binary, log);
    command.read_only = read_only;
    command.flag(["--allow-fallback-hash"]);
    KernelProcess::new(command)
}

/// A writer and a read-only kernel on one log answer like the one-question
/// subcommands, and refuse alike.
#[test]
fn answers_match_the_subcommands() {
    let Some(binary) = binary() else { return };
    let dir = tempfile::tempdir().unwrap();
    let log = dir.path().join("log");
    let writer = kernel(&binary, &log, false);
    writer.start().unwrap();
    let reader = kernel(&binary, &log, true);

    let output = Command::new(&binary)
        .args(["--allow-fallback-hash", "replay-up-to"])
        .arg(&log)
        .arg("0")
        .output()
        .unwrap();
    assert!(output.status.success());
    let root = String::from_utf8(output.stdout).unwrap();
    for kernel in [&writer, &reader] {
        let reply = kernel.query(Query::StateRoot { idx: 0 }).unwrap();
        assert_eq!(
            (reply.status, reply.text.as_str()),
            (Status::Ok, root.trim())
        );
        let reply = kernel.query(Query::StateRoot { idx: 1 }).unwrap();
        assert_eq!(
            (reply.status, reply.text.as_str()),
            (Status::Refused, "idx 1 > log length 0")
        );
        for batch in [None, Some((0, 1))] {
            let reply = kernel
                .query(Query::TerminateBundle { idx: 0, batch })
                .unwrap();
            assert_eq!(
                (reply.status, reply.text.as_str()),
                (Status::Refused, "idx 0 >= log length 0")
            );
        }
    }
    assert_eq!(writer.submit(b"junk").unwrap().status, Status::Malformed);
    assert_eq!(reader.submit(b"junk").unwrap().text, "ReadOnly");
}

/// Two writers never share a log; when the first is gone the second may
/// have it.
#[test]
fn a_log_has_one_writer() {
    let Some(binary) = binary() else { return };
    let dir = tempfile::tempdir().unwrap();
    let log = dir.path().join("log");
    let first = kernel(&binary, &log, false);
    first.start().unwrap();
    let second = kernel(&binary, &log, false);
    assert!(matches!(second.start(), Err(KernelProcessError::Ended)));
    drop(first);
    second.start().unwrap();
}
