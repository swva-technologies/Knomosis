// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `GET /v1/actors/{actor}/budget` — the units of action budget an actor
//! has left.  The indexer reproduces the kernel's budget exactly (abi.md
//! §11A.4), so `remaining` is the kernel's value as of `seq`.

use knomosis_indexer::budget_view::{budget_key, decode_budget_cell};
use serde_json::json;

use crate::http::RouteOutcome;
use crate::index::Index;
use crate::reads::{cell, read_failed, view};

/// `GET /v1/actors/{actor}/budget`.  An actor never credited reads `"0"`.
#[must_use]
pub fn actor_budget(index: &Index, actor: u64) -> RouteOutcome {
    view(index, |snap, _| {
        let remaining = decode_budget_cell(actor, cell(snap, &budget_key(actor))?.as_deref())
            .map_err(|e| read_failed("corrupt budget cell", &e))?;
        Ok(json!({ "actorId": actor.to_string(), "remaining": remaining.to_string() }))
    })
}

#[cfg(test)]
mod tests {
    use super::actor_budget;
    use crate::reads::testing::{body, index};
    use knomosis_amount::Amount;
    use knomosis_indexer::budget_view::budget_key;
    use serde_json::json;

    #[test]
    fn budget_view_renders_contract_shape() {
        let (_dir, _writer, reads) =
            index(&[(&budget_key(7), &Amount::from_u64(70).to_be_bytes())]);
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
        assert!(o.body.contains("corrupt budget cell"));
    }
}
