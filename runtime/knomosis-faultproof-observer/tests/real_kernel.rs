// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The observer's oracle against the real `knomosis serve --read-only`.
//!
//! Gated on `<repo>/.lake/build/bin/knomosis`: without it the test skips,
//! and under `KNOMOSIS_REQUIRE_BINARY=1` (CI) it fails.

use std::path::Path;

use knomosis_faultproof_observer::strategy::{
    KernelOracle, TerminateBundleError, TerminateBundleOracle, TruthOracle,
};
use knomosis_kernel_process::KernelCommand;

/// The root of the genesis state is known, and nothing past the log is.
#[test]
fn the_kernel_answers_the_observer() {
    let binary = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../.lake/build/bin/knomosis");
    if !binary.is_file() {
        assert!(
            std::env::var("KNOMOSIS_REQUIRE_BINARY").as_deref() != Ok("1"),
            "KNOMOSIS_REQUIRE_BINARY=1 but {} does not exist; run `lake build`",
            binary.display()
        );
        eprintln!("[SKIP] knomosis binary not found; run `lake build`");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let log = dir.path().join("log");
    let mut command = KernelCommand::new(&binary, &log);
    command.flag(["--deployment-id", &"00".repeat(32)]);
    let oracle = KernelOracle::new(command);

    // The sequencer has not started its log yet: a miss, not a failure.
    assert_eq!(oracle.commit_at(0), None);
    std::fs::write(&log, b"").unwrap();
    let root = oracle.commit_at(0).expect("the genesis root");
    assert_ne!(root, [0; 32]);
    assert_eq!(oracle.commit_at(0), Some(root));
    assert_eq!(oracle.commit_at(1), None);
    assert!(matches!(
        oracle.terminate_bundle_at(0, Some((0, 1))),
        Err(TerminateBundleError::Missed { idx: 0 })
    ));
}
