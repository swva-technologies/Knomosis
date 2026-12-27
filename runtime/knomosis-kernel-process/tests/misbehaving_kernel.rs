// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! A kernel that misbehaves, played by a shell script: what the client
//! does when the child floods stderr, hangs, dies or babbles.

#![cfg(unix)]

use std::path::Path;
use std::time::Duration;

use knomosis_kernel_process::wire::{FollowRequest, PostingFees, Reply, Status, MAX_REQUEST_BYTES};
use knomosis_kernel_process::{KernelCommand, KernelProcess, KernelProcessError, Query};

/// What every script starts with: its frames, and how often it has run.
const PRELUDE: &str = r#"
zeros() { printf '\000\000\000\000\000\000\000'; }
ready() { printf '\000\000\000\021\000'; zeros; printf "\\00$1"; zeros; printf '\007'; }
request() { dd bs=1 count="$1" of=/dev/null 2>/dev/null; }
accept() { printf '\000\000\000\002\0007'; }
log=$2
runs=$(cat "$log.runs" 2>/dev/null || echo 0)
echo $((runs + 1)) > "$log.runs"
"#;

/// The frame length of the three-byte action these tests submit.
const FRAME: &str = "8";

/// A kernel played by `script`, on a log in `dir`.
fn kernel(dir: &Path, script: &str) -> KernelProcess {
    let path = dir.join("kernel.sh");
    std::fs::write(&path, format!("{PRELUDE}{script}").replace("FRAME", FRAME)).unwrap();
    let mut command = KernelCommand::new("/bin/sh", dir.join("log"));
    command.flag([path]);
    command.start_timeout = Duration::from_secs(20);
    command.request_timeout = Duration::from_secs(20);
    KernelProcess::new(command)
}

/// How often the script ran.
fn runs(dir: &Path) -> String {
    let runs = std::fs::read_to_string(dir.join("log.runs")).unwrap();
    runs.trim().to_owned()
}

/// An action's entry is number 7, whether the kernel says so in its answer or
/// when another one starts.
fn accepted() -> Reply {
    Reply {
        status: Status::Ok,
        text: "7".to_owned(),
    }
}

/// A megabyte on stderr, far past any pipe's capacity, does not keep the
/// reply from coming.
#[test]
fn a_flood_on_stderr_does_not_stall_the_reply() {
    let dir = tempfile::tempdir().unwrap();
    let kernel = kernel(
        dir.path(),
        "ready 0; request FRAME; head -c 1000000 /dev/zero >&2; accept; request 1",
    );
    assert_eq!(kernel.submit(b"abc").unwrap(), accepted());
}

/// A child that hangs is killed at the deadline, and the next request
/// gets another.
#[test]
fn a_hung_kernel_is_replaced() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("kernel.sh");
    std::fs::write(
        &path,
        format!("{PRELUDE}ready 0\n[ $runs -lt 2 ] && exec sleep 600\nrequest 13; printf '\\000\\000\\000\\002\\001x'; request 1"),
    )
    .unwrap();
    let mut command = KernelCommand::new("/bin/sh", dir.path().join("log"));
    command.flag([path]);
    command.request_timeout = Duration::from_millis(300);
    let kernel = KernelProcess::new(command);
    let question = Query::StateRoot { position: 0 };
    for _ in 0..2 {
        assert!(matches!(
            kernel.query(question),
            Err(KernelProcessError::TimedOut(_))
        ));
    }
    let reply = kernel.query(question).unwrap();
    assert_eq!((reply.status, reply.text.as_str()), (Status::Refused, "x"));
    assert_eq!(runs(dir.path()), "3");
}

/// A child that logs the action and dies before saying so: the next
/// child's entry count shows it, and the action is not sent again.
#[test]
fn an_action_logged_by_a_dying_kernel_is_accepted_once() {
    let dir = tempfile::tempdir().unwrap();
    let kernel = kernel(
        dir.path(),
        "ready $runs; request FRAME; [ $runs = 0 ] && exit 1; echo again > \"$log.again\"; accept",
    );
    assert_eq!(kernel.submit(b"abc").unwrap(), accepted());
    assert_eq!(runs(dir.path()), "2");
    drop(kernel);
    assert!(!dir.path().join("log.again").exists());
}

/// A child that dies without logging the action: the next one gets it.
#[test]
fn an_action_a_dying_kernel_did_not_log_is_sent_again() {
    let dir = tempfile::tempdir().unwrap();
    let kernel = kernel(
        dir.path(),
        "ready 0; request FRAME; [ $runs = 0 ] && exit 1; accept; request 1",
    );
    assert_eq!(kernel.submit(b"abc").unwrap(), accepted());
    assert_eq!(runs(dir.path()), "2");
}

/// An action two children die on is given up.
#[test]
fn an_action_that_keeps_killing_the_kernel_is_given_up() {
    let dir = tempfile::tempdir().unwrap();
    let kernel = kernel(dir.path(), "ready 0; request FRAME; exit 1");
    assert!(matches!(
        kernel.submit(b"abc"),
        Err(KernelProcessError::Ended)
    ));
    assert_eq!(runs(dir.path()), "2");
}

/// Following L1 can shorten the log.  The count a later death is judged by
/// is the one the kernel gave with it.
#[test]
fn an_action_after_a_followed_turn_is_counted_from_there() {
    let dir = tempfile::tempdir().unwrap();
    let kernel = kernel(
        dir.path(),
        "ready $((5 - 2 * runs)); [ $runs = 0 ] && { request 49; \
         printf '\\000\\000\\000\\006\\0001 0 2'; request FRAME; exit 1; }; request 1",
    );
    let nothing = FollowRequest {
        turn: 0,
        stop: 0,
        lease: 60,
        fees: PostingFees::default(),
        draws: Vec::new(),
        entries: Vec::new(),
        relayed: Vec::new(),
        posted: None,
    };
    assert_eq!(kernel.follow(&nothing.payload()).unwrap().text, "1 0 2");
    // The next child has three entries: two and this action.
    assert_eq!(kernel.submit(b"abc").unwrap(), accepted());
    assert_eq!(runs(dir.path()), "2");
    let not_a_turn = kernel.follow(b"abc").unwrap();
    assert_eq!(not_a_turn.status, Status::Malformed);
}

/// Anything but frames is refused, at the start and later.
#[test]
fn babble_is_a_protocol_error() {
    let dir = tempfile::tempdir().unwrap();
    for script in [
        "echo this is not a frame at all; request 1",
        "accept; request 1",
        "ready 0; request 13; printf '\\000\\000\\000\\000\\000'; request 1",
        "ready 0; request 13; printf '\\000\\000\\000\\001\\011'; request 1",
        "ready 0; request 13; printf '\\000\\000\\000\\002\\000\\377'; request 1",
    ] {
        let kernel = kernel(dir.path(), script);
        let result = kernel.query(Query::StateRoot { position: 0 });
        assert!(
            matches!(result, Err(KernelProcessError::Protocol(_))),
            "{script}: {result:?}"
        );
    }
}

/// A missing binary and a child that exits at once fail `start`.
#[test]
fn a_kernel_that_cannot_start_says_so() {
    let dir = tempfile::tempdir().unwrap();
    let missing = KernelProcess::new(KernelCommand::new(
        dir.path().join("none"),
        dir.path().join("log"),
    ));
    assert!(matches!(
        missing.start(),
        Err(KernelProcessError::Spawn { .. })
    ));
    // More bytes than any request holds never reach a kernel.
    let reply = missing.submit(&vec![0; MAX_REQUEST_BYTES]).unwrap();
    assert_eq!(reply.status, Status::Malformed);
    assert!(matches!(
        kernel(dir.path(), "exit 1").start(),
        Err(KernelProcessError::Ended)
    ));
}
