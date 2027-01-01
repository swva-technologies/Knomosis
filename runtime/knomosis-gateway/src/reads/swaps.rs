// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `GET /v1/swaps` and `GET /v1/actors/{actor}/orders` — the swap round
//! that takes orders now, and an account's unpaid orders with what each
//! gets.  The index has the kernel's own records.
//!
//! The answers have every number a wallet needs to sign: the running round
//! and its reserves for an order, and for a settlement the exact amount.

use crate::ledger::codec::{decode_pool, decode_round};
use crate::ledger::swap::{round_of, Pool, RESERVE_ACTOR};
use knomosis_amount::Amount;
use knomosis_indexer::cells::{
    balance_key, decode_amount, of_account, order_key, pair, round_key, SWAP_POOL_KEY,
};
use knomosis_storage::storage::StorageSnapshot;
use serde_json::json;

use crate::http::RouteOutcome;
use crate::index::Index;
use crate::reads::{cell, open_turn, read_failed, value, view};

/// `GET /v1/swaps` — the running round.  Before its first order it has the
/// reserves an order now would start it from.
#[must_use]
pub fn running_round(index: &Index) -> RouteOutcome {
    let turn = open_turn(index);
    view(index, |snap, marks| {
        let turn = turn(marks);
        let reserve = |resource| value(snap, &balance_key(RESERVE_ACTOR, resource), decode_amount);
        let last = cell(snap, &SWAP_POOL_KEY)?
            .map(|bytes| decode_pool(&bytes))
            .transpose()
            .map_err(|e| read_failed("corrupt swap pool", &e))?;
        let pool = Pool::running(last, round_of(turn), reserve(0)?, reserve(1)?)
            .ok_or_else(|| read_failed("corrupt swap pool", &"no round can follow it"))?;
        Ok(json!({
            "round": pool.number.to_string(),
            "turn": turn.to_string(),
            "ethReserve": pool.round.eth_reserve.to_string(),
            "boldReserve": pool.round.bold_reserve.to_string(),
            "ethIn": pool.round.eth_in.to_string(),
            "boldIn": pool.round.bold_in.to_string(),
        }))
    })
}

/// `GET /v1/actors/{actor}/orders` — the account's unpaid orders, oldest
/// round first.
#[must_use]
pub fn actor_orders(index: &Index, actor: u64) -> RouteOutcome {
    let turn = open_turn(index);
    view(index, |snap, marks| {
        let running = round_of(turn(marks));
        let orders = snap
            .scan(of_account(&order_key(actor, 0, 0)))
            .map_err(|e| read_failed("order scan failed", &e))?
            .iter()
            .map(|(key, value)| {
                let ((round, from_resource), amount) = pair(key)
                    .zip(decode_amount(value))
                    .ok_or_else(|| read_failed("corrupt order", &"not an amount"))?;
                Ok(json!({
                    "round": round.to_string(),
                    "fromResource": from_resource.to_string(),
                    "amountIn": amount.to_string(),
                    "amountOut": amount_out(snap, round, from_resource, amount)?.to_string(),
                    "finished": round < running,
                }))
            })
            .collect::<Result<Vec<_>, RouteOutcome>>()?;
        Ok(json!({ "actorId": actor.to_string(), "orders": orders }))
    })
}

/// What an order gets at its round's price so far.
fn amount_out(
    snap: &dyn StorageSnapshot,
    round: u64,
    from_resource: u64,
    amount: Amount,
) -> Result<Amount, RouteOutcome> {
    let corrupt = |detail: &dyn std::fmt::Display| read_failed("corrupt swap round", detail);
    let bytes = cell(snap, &round_key(round))?.ok_or_else(|| corrupt(&"an order without one"))?;
    decode_round(&bytes)
        .map_err(|e| corrupt(&e))?
        .round
        .out(from_resource, amount)
        .ok_or_else(|| corrupt(&"past 256 bits"))
}

#[cfg(test)]
mod tests {
    use super::{actor_orders, running_round};
    use crate::ledger::codec::{encode_pool, encode_round};
    use crate::ledger::swap::{Pool, Round, RoundRecord};
    use crate::reads::testing::{body, index};
    use knomosis_amount::Amount;
    use knomosis_indexer::cells::{
        balance_key, encode_amount, order_key, round_key, SWAP_POOL_KEY,
    };
    use serde_json::json;

    /// The round of the kernel's own example, one order on each side.
    fn round() -> Round {
        let n = Amount::from_u64;
        Round {
            eth_reserve: n(1_000_000),
            bold_reserve: n(2_000_000),
            eth_in: n(10_000),
            bold_in: n(20_000),
        }
    }

    #[test]
    fn a_running_round_and_its_orders_render_the_contract_shapes() {
        let pool = Pool {
            round: round(),
            ..Pool::default()
        };
        let record = RoundRecord {
            round: round(),
            orders: 2,
        };
        let (_dir, _writer, reads) = index(&[
            (&SWAP_POOL_KEY, &encode_pool(&pool)),
            (&round_key(0), &encode_round(&record)),
            (
                &order_key(7, 0, 0),
                &encode_amount(Amount::from_u64(10_000)),
            ),
            (
                &order_key(8, 0, 1),
                &encode_amount(Amount::from_u64(20_000)),
            ),
        ]);
        assert_eq!(
            body(&running_round(&reads)),
            json!({
                "round": "0", "turn": "0",
                "ethReserve": "1000000", "boldReserve": "2000000",
                "ethIn": "10000", "boldIn": "20000",
                "seq": "42", "finalSeq": "42", "confirming": false,
            })
        );
        for (actor, from, amount_in, amount_out) in
            [("7", "0", "10000", "19940"), ("8", "1", "20000", "9970")]
        {
            assert_eq!(
                body(&actor_orders(&reads, actor.parse().unwrap())),
                json!({
                    "actorId": actor,
                    "orders": [{
                        "round": "0", "fromResource": from, "amountIn": amount_in,
                        "amountOut": amount_out, "finished": false,
                    }],
                    "seq": "42", "finalSeq": "42", "confirming": false,
                })
            );
        }
        assert_eq!(body(&actor_orders(&reads, 9))["orders"], json!([]));
    }

    #[test]
    fn a_round_without_orders_starts_from_the_reserve() {
        let (_dir, _writer, reads) = index(&[
            (&balance_key(3, 0), &encode_amount(Amount::from_u64(500))),
            (&balance_key(3, 1), &encode_amount(Amount::from_u64(900))),
        ]);
        let round = body(&running_round(&reads));
        assert_eq!(
            (&round["ethReserve"], &round["boldReserve"], &round["ethIn"]),
            (&json!("500"), &json!("900"), &json!("0"))
        );
    }

    #[test]
    fn corrupt_records_are_read_failures() {
        let order = encode_amount(Amount::from_u64(1));
        let (_dir, _writer, reads) = index(&[
            (&SWAP_POOL_KEY, &[1, 2]),
            (&order_key(7, 0, 0), &order),
            (&order_key(8, 0, 0), &[1]),
        ]);
        assert_eq!(running_round(&reads).status, 500);
        assert!(actor_orders(&reads, 7)
            .body
            .contains("an order without one"));
        assert_eq!(actor_orders(&reads, 8).status, 500);
    }
}
