// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! CK.3: a production start of `knomosis-host` against the real
//! `knomosis` binary built by `lake build` (the FALLBACK hash and
//! verifier) exits non-zero before it listens, and the test-only
//! `--insecure-allow-fallback-crypto` flag is what lets it through.
//!
//! Gated on the Lean binary at `<repo>/.lake/build/bin/knomosis`, as
//! the other `real_knomosis_*` tests are; `KNOMOSIS_REQUIRE_BINARY=1`
//! (set by `ci-rust.yml`) turns a missing binary into a failure.  A
//! binary that passes both of its deploy gates (a release build with
//! the production adaptors linked) has nothing to refuse, so that case
//! is reported and skipped.

use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

fn locate_knomosis_binary() -> Option<PathBuf> {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo = manifest.parent()?.parent()?;
    let knomosis = repo.join(".lake/build/bin/knomosis");
    if knomosis.is_file() {
        Some(knomosis)
    } else {
        assert!(
            std::env::var("KNOMOSIS_REQUIRE_BINARY").as_deref() != Ok("1"),
            "KNOMOSIS_REQUIRE_BINARY=1 but {} does not exist; run `lake build`",
            knomosis.display()
        );
        None
    }
}

fn gate_passes(bin: &std::path::Path, gate: &str) -> bool {
    Command::new(bin)
        .arg(gate)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .expect("spawn knomosis")
        .success()
}

/// Run `knomosis-host` against `bin`; return its exit code if it exits
/// within `wait`, or `None` (after killing it) if it is still running.
fn run_host(bin: &std::path::Path, extra: &[&str], wait: Duration) -> Option<i32> {
    let dir = tempfile::tempdir().expect("temp dir");
    let mut child = Command::new(env!("CARGO_BIN_EXE_knomosis-host"))
        .arg("--listen")
        .arg("127.0.0.1:0")
        .arg("--knomosis-binary")
        .arg(bin)
        .arg("--knomosis-log")
        .arg(dir.path().join("k.log"))
        .arg("--l1-socket")
        .arg(dir.path().join("l1.sock"))
        .args(extra)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .expect("spawn knomosis-host");
    let start = Instant::now();
    while start.elapsed() < wait {
        if let Some(status) = child.try_wait().expect("wait host") {
            return Some(status.code().unwrap_or(-1));
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    let _ = child.kill();
    let _ = child.wait();
    None
}

#[test]
fn production_start_on_fallback_binary_exits_non_zero() {
    let Some(bin) = locate_knomosis_binary() else {
        eprintln!("[SKIP] knomosis binary not found; run `lake build` to enable this test.");
        return;
    };
    if gate_passes(&bin, "hash-check") && gate_passes(&bin, "verify-check") {
        eprintln!(
            "[SKIP] {} has production crypto linked; nothing to refuse.",
            bin.display()
        );
        return;
    }
    let code = run_host(&bin, &[], Duration::from_secs(20));
    assert!(
        matches!(code, Some(c) if c != 0),
        "knomosis-host must refuse a fallback-crypto kernel at start, got {code:?}"
    );
}

#[test]
fn insecure_flag_lets_fallback_binary_start() {
    let Some(bin) = locate_knomosis_binary() else {
        eprintln!("[SKIP] knomosis binary not found; run `lake build` to enable this test.");
        return;
    };
    // With the flag the host starts and keeps serving; it is still
    // running when the wait expires.
    let code = run_host(
        &bin,
        &["--insecure-allow-fallback-crypto"],
        Duration::from_secs(2),
    );
    assert_eq!(code, None, "knomosis-host exited early: {code:?}");
}
