// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Read endpoints: the indexer's views, rendered from the read-only
//! storage handle ([`crate::state::ReadState`]) to the OpenAPI JSON
//! contract (`docs/api/gateway.openapi.yaml`).
//!
//! Every answer is read under one snapshot together with the indexer's
//! cursor, which it carries as `seq` and as `X-Knomosis-Seq`: what an
//! answer says and the point of the log it says it about always belong
//! together (§3.6).  Numbers are decimal strings.

pub mod accounts;
pub mod balances;
pub mod budget;
pub mod pools;
pub mod rooms;

use knomosis_indexer::cursor::CURSOR_KEY;
use knomosis_storage::storage::{Storage, StorageSnapshot};
use serde_json::Value;

use crate::http::RouteOutcome;
use crate::problem::Problem;
use crate::state::ReadState;

/// Answer `200` with the object `read` builds from one snapshot and the
/// cursor in it, or with the outcome `read` fails with.
pub(crate) fn view(
    reads: &ReadState,
    read: impl FnOnce(&dyn StorageSnapshot, u64) -> Result<Value, RouteOutcome>,
) -> RouteOutcome {
    let answer = reads
        .storage
        .snapshot()
        .map_err(|e| read_failed("snapshot failed", &e))
        .and_then(|snap| {
            let seq = u64_cell(&*snap, CURSOR_KEY)?;
            Ok((read(&*snap, seq)?, seq))
        });
    match answer {
        Ok((mut body, seq)) => {
            body["seq"] = seq.to_string().into();
            RouteOutcome::json(200, body.to_string()).with_header("X-Knomosis-Seq", seq.to_string())
        }
        Err(outcome) => outcome,
    }
}

/// Read one cell.
pub(crate) fn cell(
    snap: &dyn StorageSnapshot,
    key: &[u8],
) -> Result<Option<Vec<u8>>, RouteOutcome> {
    snap.get(key).map_err(|e| read_failed("read failed", &e))
}

/// Read an 8-byte big-endian cell.  An absent one is zero, and any other
/// width is corruption.
pub(crate) fn u64_cell(snap: &dyn StorageSnapshot, key: &[u8]) -> Result<u64, RouteOutcome> {
    match cell(snap, key)? {
        None => Ok(0),
        Some(bytes) => bytes
            .try_into()
            .map(u64::from_be_bytes)
            .map_err(|_| read_failed("corrupt cell", &"value is not 8 bytes")),
    }
}

/// A `500` problem for a read-backend failure: I/O, or a corrupt cell.
pub(crate) fn read_failed(title: &str, detail: &dyn std::fmt::Display) -> RouteOutcome {
    Problem::new("read-failed", title, 500)
        .with_detail(detail.to_string())
        .into_outcome()
}

/// A `404` problem for a record that does not exist.
pub(crate) fn absent(detail: String) -> RouteOutcome {
    Problem::new("not-found", "Not Found", 404)
        .with_detail(detail)
        .into_outcome()
}

#[cfg(test)]
pub(crate) mod testing {
    use crate::http::RouteOutcome;
    use crate::state::ReadState;
    use knomosis_indexer::cursor::CURSOR_KEY;
    use knomosis_storage::sqlite::{ReadOnlyOpenOptions, SqliteStorage};
    use knomosis_storage::storage::Storage;

    /// An on-disk index with `cells` and the cursor at 42, and a
    /// read-only `ReadState` over it.  The writer stays open so that the
    /// reader can map the WAL sidecars.
    pub(crate) fn index(cells: &[(&[u8], &[u8])]) -> (tempfile::TempDir, SqliteStorage, ReadState) {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("index.db");
        let writer = SqliteStorage::open(&path).unwrap();
        for (key, value) in cells {
            writer.put(key, value).unwrap();
        }
        writer.put(CURSOR_KEY, &42u64.to_be_bytes()).unwrap();
        let storage = SqliteStorage::open_read_only(&path, &ReadOnlyOpenOptions::new()).unwrap();
        (dir, writer, ReadState { storage })
    }

    /// The JSON body of a `200` that names cursor 42 in its header.
    pub(crate) fn body(outcome: &RouteOutcome) -> serde_json::Value {
        assert_eq!(outcome.status, 200, "{}", outcome.body);
        assert_eq!(outcome.content_type, "application/json");
        assert!(outcome
            .headers
            .contains(&("X-Knomosis-Seq", "42".to_string())));
        serde_json::from_str(&outcome.body).unwrap()
    }
}
