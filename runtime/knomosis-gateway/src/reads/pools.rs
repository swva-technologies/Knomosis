// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `GET /v1/pools/{pool}?resource={0|1}` — the gas-pool resource view,
//! rendered to the OpenAPI `PoolView` schema.
//!
//! The balance is the pool actor's own ledger cell, maintained from the
//! kernel's `BalanceChanged` events, so it already reflects every payment
//! into and out of the pool.  It is read under one snapshot with the
//! cursor, so the balance and `seq` always belong together (§3.6).
//!
//! Pools carry exactly resource `0` (ETH) and `1` (BOLD); any other
//! selector is a `400`.

use knomosis_indexer::balance::{balance_key, decode_cell};
use knomosis_indexer::cursor::CURSOR_KEY;
use knomosis_storage::storage::Storage;
use serde::Serialize;

use crate::http::RouteOutcome;
use crate::problem::Problem;
use crate::state::ReadState;

/// The OpenAPI `PoolView` schema: decimal strings.
#[derive(Serialize)]
struct PoolViewDto {
    #[serde(rename = "poolId")]
    pool_id: String,
    resource: String,
    balance: String,
    seq: String,
}

/// `GET /v1/pools/{pool}?resource={0|1}`.  An absent cell reads as `"0"`.
#[must_use]
pub fn pool_view(reads: &ReadState, pool: u64, resource: u64) -> RouteOutcome {
    if resource > 1 {
        return Problem::new("bad-request", "Bad Request", 400)
            .with_detail(format!(
                "unsupported pool resource {resource} (expected 0 = ETH or 1 = BOLD)"
            ))
            .into_outcome();
    }

    let snap = match reads.storage.snapshot() {
        Ok(s) => s,
        Err(e) => return read_failed("snapshot failed", &e.to_string()),
    };
    let balance_cell = match snap.get(&balance_key(pool, resource)) {
        Ok(c) => c,
        Err(e) => return read_failed("pool balance read failed", &e.to_string()),
    };
    let cursor_cell = match snap.get(CURSOR_KEY) {
        Ok(c) => c,
        Err(e) => return read_failed("cursor read failed", &e.to_string()),
    };
    drop(snap); // release the read lock promptly

    let balance = match decode_cell(pool, resource, balance_cell.as_deref()) {
        Ok(b) => b,
        Err(e) => return read_failed("corrupt pool balance cell", &e.to_string()),
    };
    let Some(seq) = crate::reads::decode_control_u64(cursor_cell.as_deref()) else {
        return read_failed("corrupt cursor cell", "value is not 8 bytes");
    };
    let dto = PoolViewDto {
        pool_id: pool.to_string(),
        resource: resource.to_string(),
        balance: balance.to_string(),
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
    use super::pool_view;
    use crate::state::ReadState;
    use knomosis_amount::Amount;
    use knomosis_indexer::balance::balance_key;
    use knomosis_indexer::cursor::CURSOR_KEY;
    use knomosis_storage::sqlite::{ReadOnlyOpenOptions, SqliteStorage};
    use knomosis_storage::storage::Storage;

    /// Pool actor 1 with 650 ETH and 120 BOLD, cursor 42; the LIVE
    /// writer and a read-only `ReadState`.
    fn seeded() -> (tempfile::TempDir, SqliteStorage, ReadState) {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("index.db");
        let writer = SqliteStorage::open(&path).unwrap();
        writer.put(CURSOR_KEY, &42u64.to_be_bytes()).unwrap();
        for (resource, amount) in [(0, 650), (1, 120)] {
            writer
                .put(
                    &balance_key(1, resource),
                    &Amount::from_u64(amount).to_be_bytes(),
                )
                .unwrap();
        }
        let storage = SqliteStorage::open_read_only(&path, &ReadOnlyOpenOptions::new()).unwrap();
        (dir, writer, ReadState { storage })
    }

    #[test]
    fn pool_view_renders_contract_shape_per_resource() {
        let (_dir, _writer, reads) = seeded();
        for (resource, balance) in [(0, "650"), (1, "120")] {
            let o = pool_view(&reads, 1, resource);
            assert_eq!(o.status, 200);
            assert_eq!(o.content_type, "application/json");
            let v: serde_json::Value = serde_json::from_str(&o.body).unwrap();
            assert_eq!(
                v,
                serde_json::json!({
                    "poolId": "1",
                    "resource": resource.to_string(),
                    "balance": balance,
                    "seq": "42",
                })
            );
            assert!(o
                .headers
                .iter()
                .any(|(n, val)| *n == "X-Knomosis-Seq" && val == "42"));
        }
    }

    #[test]
    fn absent_pool_is_zero() {
        let (_dir, _writer, reads) = seeded();
        let o = pool_view(&reads, 999, 0);
        assert_eq!(o.status, 200);
        let v: serde_json::Value = serde_json::from_str(&o.body).unwrap();
        assert_eq!(v["balance"], "0");
    }

    #[test]
    fn unsupported_resource_is_bad_request() {
        let (_dir, _writer, reads) = seeded();
        let o = pool_view(&reads, 1, 2);
        assert_eq!(o.status, 400);
        assert_eq!(o.content_type, "application/problem+json");
        assert!(o.body.contains("unsupported pool resource 2"));
    }

    #[test]
    fn corrupt_pool_cell_is_a_read_failure() {
        let (_dir, writer, reads) = seeded();
        writer.put(&balance_key(1, 0), &[1, 2, 3]).unwrap();
        let o = pool_view(&reads, 1, 0);
        assert_eq!(o.status, 500);
        assert!(o.body.contains("corrupt pool balance cell"));
    }
}
