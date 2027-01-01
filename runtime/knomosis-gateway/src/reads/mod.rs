// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Read endpoints: the indexer's views, rendered from [`crate::index`] to
//! the OpenAPI JSON contract (`docs/api/gateway.openapi.yaml`).
//!
//! Every answer is read at one moment and says how far it goes: `seq`, also
//! as `X-Knomosis-Seq`, is the last entry of the log it knows of, and
//! `finalSeq` the last one that is final (§3.6).  `confirming` says whether
//! an entry between the two wrote something it shows.  Numbers are decimal
//! strings.

pub mod accounts;
pub mod balances;
pub mod budget;
pub mod deals;
pub mod pools;
pub mod rooms;
pub mod swaps;
pub mod withdrawals;

use knomosis_storage::storage::StorageSnapshot;
use serde_json::Value;

use crate::http::RouteOutcome;
use crate::index::{Index, Marks};
use crate::ledger::turn_of;
use crate::problem::Problem;

/// Answer `200` with the object `read` builds from one view and how far that
/// goes, or with the outcome `read` fails with.
pub(crate) fn view(
    index: &Index,
    read: impl FnOnce(&dyn StorageSnapshot, Marks) -> Result<Value, RouteOutcome>,
) -> RouteOutcome {
    let answer = index
        .view()
        .map_err(|e| read_failed("snapshot failed", &e))
        .and_then(|view| {
            let marks = view.marks();
            let mut body = read(&view, marks)?;
            body["confirming"] = view.confirming().into();
            Ok((body, marks))
        });
    match answer {
        Ok((mut body, marks)) => {
            let seq = marks.seq.to_string();
            body["seq"] = seq.clone().into();
            body["finalSeq"] = marks.settled.to_string().into();
            RouteOutcome::json(200, body.to_string()).with_header("X-Knomosis-Seq", seq)
        }
        Err(outcome) => outcome,
    }
}

/// The turn the ledger's next entry falls in, once a view says how far it
/// goes.  Turns pass while nobody acts, so it is the open one, and only
/// without a live stream the one of the last entry known.
pub(crate) fn open_turn(index: &Index) -> impl Fn(Marks) -> u64 {
    let open = index.open_turn().map_or(0, |(turn, _)| turn);
    move |marks| open.max(turn_of(marks.seq + 1))
}

/// Read one cell.
pub(crate) fn cell(
    snap: &dyn StorageSnapshot,
    key: &[u8],
) -> Result<Option<Vec<u8>>, RouteOutcome> {
    snap.get(key).map_err(|e| read_failed("read failed", &e))
}

/// Read a cell of one value with `decode`.  An absent one is the value's
/// default, which is what the kernel has there.
pub(crate) fn value<T: Default>(
    snap: &dyn StorageSnapshot,
    key: &[u8],
    decode: impl FnOnce(&[u8]) -> Option<T>,
) -> Result<T, RouteOutcome> {
    let Some(bytes) = cell(snap, key)? else {
        return Ok(T::default());
    };
    decode(&bytes).ok_or_else(|| read_failed("corrupt cell", &"not the bytes of its kind"))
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
    use crate::index::Index;
    use knomosis_indexer::cursor::CURSOR_KEY;
    use knomosis_storage::sqlite::{ReadOnlyOpenOptions, SqliteStorage};
    use knomosis_storage::storage::Storage;

    /// A database with `cells` and the cursor at 42, and an [`Index`]
    /// over it.  The writer stays open so that the
    /// reader can map the WAL sidecars.
    pub(crate) fn index(cells: &[(&[u8], &[u8])]) -> (tempfile::TempDir, SqliteStorage, Index) {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("index.db");
        let writer = SqliteStorage::open(&path).unwrap();
        for (key, value) in cells {
            writer.put(key, value).unwrap();
        }
        writer.put(CURSOR_KEY, &42u64.to_be_bytes()).unwrap();
        let storage = SqliteStorage::open_read_only(&path, &ReadOnlyOpenOptions::new()).unwrap();
        (dir, writer, Index::new(storage))
    }

    /// The JSON body of a `200` that names cursor 42 in its header.
    pub(crate) fn body(outcome: &RouteOutcome) -> serde_json::Value {
        assert_eq!(outcome.status, 200);
        assert_eq!(outcome.content_type, "application/json");
        assert!(outcome
            .headers
            .contains(&("X-Knomosis-Seq", "42".to_string())));
        serde_json::from_str(&outcome.body).unwrap()
    }
}
