// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `GET /v1/actors/{actor}/budget` — the units of action budget an actor
//! has left, rendered to the OpenAPI `BudgetView` schema.
//!
//! The indexer reproduces the kernel's budget exactly (abi.md §11A.4),
//! so `remaining` is the kernel's value as of `seq`.  The cell and the
//! cursor are read under one snapshot, so the two always belong together
//! (§3.6).

use knomosis_indexer::budget_view::{budget_key, decode_budget_cell};
use knomosis_indexer::cursor::CURSOR_KEY;
use knomosis_storage::storage::Storage;
use serde::Serialize;

use crate::http::RouteOutcome;
use crate::problem::Problem;
use crate::state::ReadState;

/// The OpenAPI `BudgetView` schema: decimal strings.
#[derive(Serialize)]
struct BudgetViewDto {
    #[serde(rename = "actorId")]
    actor_id: String,
    remaining: String,
    seq: String,
}

/// `GET /v1/actors/{actor}/budget`.  An actor never credited reads `"0"`.
#[must_use]
pub fn actor_budget(reads: &ReadState, actor: u64) -> RouteOutcome {
    let snap = match reads.storage.snapshot() {
        Ok(s) => s,
        Err(e) => return read_failed("snapshot failed", &e.to_string()),
    };
    let budget_cell = match snap.get(&budget_key(actor)) {
        Ok(c) => c,
        Err(e) => return read_failed("budget read failed", &e.to_string()),
    };
    let cursor_cell = match snap.get(CURSOR_KEY) {
        Ok(c) => c,
        Err(e) => return read_failed("cursor read failed", &e.to_string()),
    };
    drop(snap); // release the read lock promptly

    let remaining = match decode_budget_cell(actor, budget_cell.as_deref()) {
        Ok(units) => units,
        Err(e) => return read_failed("corrupt budget cell", &e.to_string()),
    };
    let Some(seq) = crate::reads::decode_control_u64(cursor_cell.as_deref()) else {
        return read_failed("corrupt cursor cell", "value is not 8 bytes");
    };
    let dto = BudgetViewDto {
        actor_id: actor.to_string(),
        remaining: remaining.to_string(),
        seq: seq.to_string(),
    };
    let body = serde_json::to_string(&dto).unwrap_or_else(|_| "{}".to_string());
    RouteOutcome::json(200, body).with_header("X-Knomosis-Seq", seq.to_string())
}

/// A `500` problem for an unexpected read-backend failure.
fn read_failed(title: &str, detail: &str) -> RouteOutcome {
    Problem::new("read-failed", title, 500)
        .with_detail(detail.to_string())
        .into_outcome()
}

#[cfg(test)]
mod tests {
    use super::actor_budget;
    use crate::state::ReadState;
    use knomosis_amount::Amount;
    use knomosis_indexer::budget_view::budget_key;
    use knomosis_indexer::cursor::CURSOR_KEY;
    use knomosis_storage::sqlite::{ReadOnlyOpenOptions, SqliteStorage};
    use knomosis_storage::storage::Storage;

    /// Actor 7 with 70 units, cursor 42; the LIVE writer and a read-only
    /// `ReadState`.
    fn seeded() -> (tempfile::TempDir, SqliteStorage, ReadState) {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("index.db");
        let writer = SqliteStorage::open(&path).unwrap();
        writer
            .put(&budget_key(7), &Amount::from_u64(70).to_be_bytes())
            .unwrap();
        writer.put(CURSOR_KEY, &42u64.to_be_bytes()).unwrap();
        let storage = SqliteStorage::open_read_only(&path, &ReadOnlyOpenOptions::new()).unwrap();
        (dir, writer, ReadState { storage })
    }

    #[test]
    fn budget_view_renders_contract_shape() {
        let (_dir, _writer, reads) = seeded();
        let o = actor_budget(&reads, 7);
        assert_eq!(o.status, 200);
        assert_eq!(o.content_type, "application/json");
        let v: serde_json::Value = serde_json::from_str(&o.body).unwrap();
        assert_eq!(
            v,
            serde_json::json!({"actorId": "7", "remaining": "70", "seq": "42"})
        );
        assert!(o
            .headers
            .iter()
            .any(|(n, val)| *n == "X-Knomosis-Seq" && val == "42"));
    }

    #[test]
    fn actor_never_credited_has_no_budget() {
        let (_dir, _writer, reads) = seeded();
        let v: serde_json::Value = serde_json::from_str(&actor_budget(&reads, 999).body).unwrap();
        assert_eq!(v["remaining"], "0");
    }

    #[test]
    fn corrupt_budget_cell_is_a_read_failure() {
        let (_dir, writer, reads) = seeded();
        writer.put(&budget_key(7), &[1, 2, 3]).unwrap();
        let o = actor_budget(&reads, 7);
        assert_eq!(o.status, 500);
        assert!(o.body.contains("corrupt budget cell"));
    }
}
