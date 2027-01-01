// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `GET /v1/actors/{actor}/budget` — the units of action budget an actor
//! has left: the kernel's own number as of `seq`.

use knomosis_indexer::cells::{budget_key, decode_count};
use serde_json::json;

use crate::http::RouteOutcome;
use crate::index::Index;
use crate::reads::{value, view};

/// `GET /v1/actors/{actor}/budget`.  An actor never credited reads `"0"`.
#[must_use]
pub fn actor_budget(index: &Index, actor: u64) -> RouteOutcome {
    view(index, |snap, _| {
        let remaining = value(snap, &budget_key(actor), decode_count)?;
        Ok(json!({ "actorId": actor.to_string(), "remaining": remaining.to_string() }))
    })
}

#[cfg(test)]
mod tests {
    use super::actor_budget;
    use crate::reads::testing::{body, index};
    use knomosis_indexer::cells::{budget_key, encode_count};
    use serde_json::json;

    #[test]
    fn budget_view_renders_contract_shape() {
        let (_dir, _writer, reads) = index(&[(&budget_key(7), &encode_count(70))]);
        for (actor, remaining) in [(7, "70"), (999, "0")] {
            assert_eq!(
                body(&actor_budget(&reads, actor)),
                json!({"actorId": actor.to_string(), "remaining": remaining, "seq": "42", "finalSeq": "42", "confirming": false})
            );
        }
    }

    #[test]
    fn corrupt_budget_cell_is_a_read_failure() {
        let (_dir, _writer, reads) = index(&[(&budget_key(7), &[1, 2, 3])]);
        let o = actor_budget(&reads, 7);
        assert_eq!(o.status, 500);
        assert!(o.body.contains("corrupt cell"));
    }
}
