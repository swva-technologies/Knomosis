// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `GET /v1/pools/{pool}?resource={0|1}` — the gas-pool resource view.
//!
//! The balance is the pool actor's own ledger cell, maintained from the
//! kernel's `BalanceChanged` events, so it already reflects every payment
//! into and out of the pool.
//!
//! Pools carry exactly resource `0` (ETH) and `1` (BOLD); any other
//! selector is a `400`.

use knomosis_indexer::balance::{balance_key, decode_cell};
use serde_json::json;

use crate::http::RouteOutcome;
use crate::index::Index;
use crate::problem::Problem;
use crate::reads::{cell, read_failed, view};

/// `GET /v1/pools/{pool}?resource={0|1}`.  An absent cell reads as `"0"`.
#[must_use]
pub fn pool_view(index: &Index, pool: u64, resource: u64) -> RouteOutcome {
    if resource > 1 {
        return Problem::new("bad-request", "Bad Request", 400)
            .with_detail(format!(
                "unsupported pool resource {resource} (expected 0 = ETH or 1 = BOLD)"
            ))
            .into_outcome();
    }
    view(index, |snap, _| {
        let balance = cell(snap, &balance_key(pool, resource))?;
        let balance = decode_cell(pool, resource, balance.as_deref())
            .map_err(|e| read_failed("corrupt pool balance cell", &e))?;
        Ok(json!({
            "poolId": pool.to_string(),
            "resource": resource.to_string(),
            "balance": balance.to_string(),
        }))
    })
}

#[cfg(test)]
mod tests {
    use super::pool_view;
    use crate::reads::testing::{body, index};
    use knomosis_amount::Amount;
    use knomosis_indexer::balance::balance_key;
    use serde_json::json;

    #[test]
    fn pool_view_renders_contract_shape_per_resource() {
        let (_dir, _writer, reads) = index(&[
            (&balance_key(1, 0), &Amount::from_u64(650).to_be_bytes()),
            (&balance_key(1, 1), &Amount::from_u64(120).to_be_bytes()),
        ]);
        for (pool, resource, balance) in [(1, 0, "650"), (1, 1, "120"), (999, 0, "0")] {
            assert_eq!(
                body(&pool_view(&reads, pool, resource)),
                json!({
                    "poolId": pool.to_string(),
                    "resource": resource.to_string(),
                    "balance": balance,
                    "seq": "42", "finalSeq": "42", "confirming": false,
                })
            );
        }
    }

    #[test]
    fn unsupported_resource_is_bad_request() {
        let (_dir, _writer, reads) = index(&[]);
        let o = pool_view(&reads, 1, 2);
        assert_eq!(o.status, 400);
        assert_eq!(o.content_type, "application/problem+json");
        assert!(o.body.contains("unsupported pool resource 2"));
    }

    #[test]
    fn corrupt_pool_cell_is_a_read_failure() {
        let (_dir, _writer, reads) = index(&[(&balance_key(1, 0), &[1, 2, 3])]);
        let o = pool_view(&reads, 1, 0);
        assert_eq!(o.status, 500);
        assert!(o.body.contains("corrupt pool balance cell"));
    }
}
