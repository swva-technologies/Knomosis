// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `GET /v1/actors/{actor}/balances[/{resource}]` — the balance reads.
//!
//! Each carries a **weak** `ETag` of what was asked and how far the answer
//! goes.  That advances with every entry, so a validator may report a change
//! where this actor's balance has none: a missed `304`, never a stale one.

use knomosis_indexer::balance::{balance_key, decode_cell, parse_balance_key, BALANCE_KEY_PREFIX};
use serde_json::{json, Value};

use crate::http::RouteOutcome;
use crate::index::Index;
use crate::reads::{cell, read_failed, view};

/// `GET /v1/actors/{actor}/balances/{resource}` — one balance.  An absent
/// cell reads as `"0"`.
#[must_use]
pub fn actor_balance(index: &Index, actor: u64, resource: u64) -> RouteOutcome {
    let mut etag = String::new();
    let outcome = view(index, |snap, marks| {
        etag = format!("W/\"{actor}-{resource}-{marks}\"");
        let value = cell(snap, &balance_key(actor, resource))?;
        balance(actor, resource, value.as_deref(), marks.seq)
    });
    validated(outcome, etag)
}

/// `GET /v1/actors/{actor}/balances` — all of an actor's balances.
#[must_use]
pub fn actor_balances(index: &Index, actor: u64) -> RouteOutcome {
    let mut etag = String::new();
    let outcome = view(index, |snap, marks| {
        etag = format!("W/\"{actor}-{marks}\"");
        // The actor's rows share its key prefix, so this reads them alone.
        let prefix = [BALANCE_KEY_PREFIX as &[u8], &actor.to_be_bytes()].concat();
        let rows = snap
            .scan(&prefix)
            .map_err(|e| read_failed("balance scan failed", &e))?;
        let balances = rows
            .iter()
            .filter_map(|(key, value)| {
                let (_, resource) = parse_balance_key(key)?;
                Some(balance(actor, resource, Some(value), marks.seq))
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(json!({ "actorId": actor.to_string(), "balances": balances }))
    });
    validated(outcome, etag)
}

/// The OpenAPI `Balance` schema.
fn balance(
    actor: u64,
    resource: u64,
    value: Option<&[u8]>,
    seq: u64,
) -> Result<Value, RouteOutcome> {
    let amount =
        decode_cell(actor, resource, value).map_err(|e| read_failed("corrupt balance cell", &e))?;
    Ok(json!({
        "resource": resource.to_string(),
        "amount": amount.to_string(),
        "seq": seq.to_string(),
    }))
}

fn validated(outcome: RouteOutcome, etag: String) -> RouteOutcome {
    if outcome.status == 200 {
        outcome.with_etag(etag)
    } else {
        outcome
    }
}

#[cfg(test)]
mod tests {
    use super::{actor_balance, actor_balances};
    use crate::index::Index;
    use crate::reads::testing::{body, index};
    use knomosis_amount::Amount;
    use knomosis_indexer::balance::balance_key;
    use knomosis_storage::sqlite::SqliteStorage;
    use serde_json::json;

    /// Actor 7 holds resources 0 and 1, and actor 9 resource 0.
    fn seeded() -> (tempfile::TempDir, SqliteStorage, Index) {
        index(&[
            (&balance_key(7, 0), &Amount::from_u64(1_000).to_be_bytes()),
            (&balance_key(7, 1), &Amount::from_u64(250).to_be_bytes()),
            (&balance_key(9, 0), &Amount::from_u64(5).to_be_bytes()),
        ])
    }

    #[test]
    fn single_balance_renders_contract_shape() {
        let (_dir, _writer, reads) = seeded();
        for (resource, amount) in [(0, "1000"), (99, "0")] {
            assert_eq!(
                body(&actor_balance(&reads, 7, resource)),
                json!({"resource": resource.to_string(), "amount": amount, "seq": "42", "finalSeq": "42", "confirming": false})
            );
        }
    }

    #[test]
    fn balance_list_is_the_actors_own() {
        let (_dir, _writer, reads) = seeded();
        assert_eq!(
            body(&actor_balances(&reads, 7)),
            json!({
                "actorId": "7",
                "balances": [
                    {"resource": "0", "amount": "1000", "seq": "42"},
                    {"resource": "1", "amount": "250", "seq": "42"},
                ],
                "seq": "42", "finalSeq": "42", "confirming": false,
            })
        );
        assert_eq!(
            body(&actor_balances(&reads, 12345)),
            json!({"actorId": "12345", "balances": [], "seq": "42", "finalSeq": "42", "confirming": false})
        );
    }

    #[test]
    fn corrupt_balance_cell_is_a_read_failure() {
        let (_dir, _writer, reads) = index(&[(&balance_key(7, 0), &[1, 2, 3])]);
        for o in [actor_balance(&reads, 7, 0), actor_balances(&reads, 7)] {
            assert_eq!(o.status, 500);
            assert!(o.body.contains("corrupt balance cell"));
            assert!(o.headers.iter().all(|(n, _)| *n != "ETag"));
        }
    }

    #[test]
    fn balance_responses_carry_weak_etag() {
        let (_dir, _writer, reads) = seeded();
        let marks = reads.view().unwrap().marks();
        for (o, etag) in [
            (actor_balance(&reads, 7, 0), format!("W/\"7-0-{marks}\"")),
            (actor_balances(&reads, 7), format!("W/\"7-{marks}\"")),
        ] {
            assert!(o.headers.contains(&("ETag", etag)));
            // Every ETag travels with a directive that no cache may reuse
            // a balance without revalidating it.
            assert!(o
                .headers
                .contains(&("Cache-Control", "private, no-cache".to_string())));
        }
    }
}
