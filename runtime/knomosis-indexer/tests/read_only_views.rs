// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Gateway G1.6a acceptance: the indexer's balance and budget views
//! read over a `SqliteStorage::open_read_only` handle while the writer
//! is live — the read-only path the gateway uses for its balance,
//! budget and pool endpoints.

use knomosis_amount::Amount;
use knomosis_indexer::balance::{balance_key, BalanceView};
use knomosis_indexer::budget_view::{budget_key, read_budget};
use knomosis_storage::sqlite::{ReadOnlyOpenOptions, SqliteStorage};
use knomosis_storage::storage::Storage;

/// Seed an on-disk WAL database with one balance cell, the
/// deployment-identity cell, and one actor's budget via the
/// write path.  Returns the LIVE writer (kept open so the
/// read-only reader can map the WAL `-shm`/`-wal` sidecars) + path.
fn seed(dir: &tempfile::TempDir) -> (SqliteStorage, std::path::PathBuf) {
    let path = dir.path().join("index.db");
    let writer = SqliteStorage::open(&path).unwrap();
    // Balance: actor 7, resource 0 (ETH) = 1_000 .
    writer
        .put(&balance_key(7, 0), &Amount::from_u64(1_000).to_be_bytes())
        .unwrap();
    // Deployment-identity cell (UTF-8; see indexer storage layout).
    writer.put(b"c/identifier", b"deployment-alpha").unwrap();
    writer
        .put(&budget_key(7), &Amount::from_u64(70).to_be_bytes())
        .unwrap();
    (writer, path)
}

/// `BalanceView` (`get` + `scan_all`) reads correct values over a
/// read-only handle.
#[test]
fn balance_view_reads_over_read_only_handle() {
    let dir = tempfile::tempdir().unwrap();
    let (writer, path) = seed(&dir);
    let ro = SqliteStorage::open_read_only(&path, &ReadOnlyOpenOptions::new()).unwrap();
    let view = BalanceView::new(&ro);
    assert_eq!(view.get(7, 0).unwrap(), Amount::from_u64(1_000));
    assert_eq!(
        view.get(7, 1).unwrap(),
        Amount::from_u64(0),
        "absent cell reads as 0"
    );
    assert_eq!(
        view.scan_all().unwrap(),
        vec![(7, 0, Amount::from_u64(1_000))]
    );
    drop(writer);
}

/// `read_budget` reads over a read-only handle.
#[test]
fn budget_view_reads_over_read_only_handle() {
    let dir = tempfile::tempdir().unwrap();
    let (writer, path) = seed(&dir);
    let ro = SqliteStorage::open_read_only(&path, &ReadOnlyOpenOptions::new()).unwrap();
    assert_eq!(read_budget(&ro, 7).unwrap(), Amount::from_u64(70));
    assert_eq!(read_budget(&ro, 999).unwrap(), Amount::ZERO);
    drop(writer);
}

/// The `required_kv` deployment-identity guard composes with the
/// indexer's `c/identifier` cell: a matching identity opens, a
/// mismatch is refused.
#[test]
fn read_only_identity_guard_matches_indexer_cell() {
    let dir = tempfile::tempdir().unwrap();
    let (writer, path) = seed(&dir);
    let ok = ReadOnlyOpenOptions::new()
        .with_required_cell(b"c/identifier".to_vec(), b"deployment-alpha".to_vec());
    assert!(SqliteStorage::open_read_only(&path, &ok).is_ok());
    let bad = ReadOnlyOpenOptions::new()
        .with_required_cell(b"c/identifier".to_vec(), b"other-deployment".to_vec());
    assert!(SqliteStorage::open_read_only(&path, &bad).is_err());
    drop(writer);
}
