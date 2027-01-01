// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `GET /v1/rooms/{room}` and `GET /v1/rooms/{room}/proposals/{proposal}`
//! — a governed room's charter, rules and officers with what its votes let
//! its agent do, and a proposal with its tally.  The index has the kernel's
//! own records.
//!
//! A proposal says which turn it opened in and `turn` is the turn now, so
//! a reader can tell whether its vote is open or its effect may be
//! enacted.

use crate::ledger::agent::{Agent, Allowance, Shares};
use crate::ledger::codec::{
    decode_agent, decode_allowance, decode_proposal, decode_room, decode_shares, DecodeError,
};
use crate::ledger::room::{Outcome, TREASURY_BIT};
use knomosis_indexer::cells::{
    agent_key, allowance_key, of_room, pair, proposal_key, room_key, shares_key,
};
use knomosis_storage::storage::StorageSnapshot;
use serde_json::{json, Value};

use crate::events::decode::{allowance_terms, charter, effect, trade_limits, vote_rule};
use crate::http::RouteOutcome;
use crate::index::Index;
use crate::reads::{absent, cell, open_turn, read_failed, view};

/// `GET /v1/rooms/{room}`, or `404` where no such room was opened.
#[must_use]
pub fn room_view(index: &Index, room: u64) -> RouteOutcome {
    let turn = open_turn(index);
    view(index, |snap, marks| {
        let bytes =
            cell(snap, &room_key(room))?.ok_or_else(|| absent(format!("no room {room}")))?;
        let r = decode_room(&bytes).map_err(|e| read_failed("corrupt room", &e))?;
        let turn = turn(marks);
        Ok(json!({
            "turn": turn.to_string(),
            "agent": record(snap, &agent_key(room), decode_agent)?.as_ref().map(agent),
            "allowances": allowances(snap, room, turn)?,
            "shares": record(snap, &shares_key(room), decode_shares)?.as_ref().map(shares),
            "room": room.to_string(),
            "treasury": (TREASURY_BIT | room).to_string(),
            "registrar": r.registrar.to_string(),
            "steward": r.steward.to_string(),
            "members": r.members.to_string(),
            "charter": charter(&r.charter),
        }))
    })
}

/// Read a record that a room may not have.
fn record<T>(
    snap: &dyn StorageSnapshot,
    key: &[u8],
    decode: impl FnOnce(&[u8]) -> Result<T, DecodeError>,
) -> Result<Option<T>, RouteOutcome> {
    let bytes = cell(snap, key)?;
    let record = bytes.map(|bytes| decode(&bytes)).transpose();
    record.map_err(|e| read_failed("corrupt room", &e))
}

fn agent(agent: &Agent) -> Value {
    json!({
        "account": agent.account.to_string(),
        "paused": agent.paused,
        "trades": trade_limits(&agent.trades),
        "traded": agent.traded.to_string(),
    })
}

/// The room's budgets, by number, with what each still pays in turn `now`.
fn allowances(snap: &dyn StorageSnapshot, room: u64, now: u64) -> Result<Vec<Value>, RouteOutcome> {
    let corrupt = |detail: &dyn std::fmt::Display| read_failed("corrupt allowance", detail);
    snap.scan(of_room(&allowance_key(room, 0)))
        .map_err(|e| read_failed("allowance scan failed", &e))?
        .iter()
        .map(|(key, value)| {
            let (_, number) = pair(key).ok_or_else(|| corrupt(&"not a key"))?;
            let held: Allowance = decode_allowance(value).map_err(|e| corrupt(&e))?;
            Ok(json!({
                "allowance": number.to_string(),
                "terms": allowance_terms(&held.terms),
                "since": held.since.to_string(),
                "left": held.left(now).to_string(),
            }))
        })
        .collect()
}

fn shares(shares: &Shares) -> Value {
    json!({
        "proposal": shares.proposal.to_string(),
        "resource": shares.resource.to_string(),
        "each": shares.each.to_string(),
        "opened": shares.opened.to_string(),
        "left": shares.left.to_string(),
        "last": shares.last.to_string(),
    })
}

/// `GET /v1/rooms/{room}/proposals/{proposal}`, or `404` where no such
/// proposal was opened.
#[must_use]
pub fn proposal_view(index: &Index, room: u64, proposal: u64) -> RouteOutcome {
    let turn = open_turn(index);
    view(index, |snap, marks| {
        let bytes = cell(snap, &proposal_key(room, proposal))?
            .ok_or_else(|| absent(format!("no proposal {proposal} in room {room}")))?;
        let p = decode_proposal(&bytes).map_err(|e| read_failed("corrupt proposal", &e))?;
        Ok(json!({
            "room": room.to_string(),
            "proposal": proposal.to_string(),
            "effect": effect(&p.effect),
            "rule": vote_rule(&p.rule),
            "opened": p.opened.to_string(),
            "turn": turn(marks).to_string(),
            "electorate": p.electorate.to_string(),
            "approve": p.approve.to_string(),
            "reject": p.reject.to_string(),
            "abstain": p.abstain.to_string(),
            "outcome": match p.outcome {
                Outcome::Pending => "pending",
                Outcome::Enacted => "enacted",
                Outcome::Cancelled => "cancelled",
            },
        }))
    })
}

#[cfg(test)]
mod tests {
    use super::{proposal_view, room_view};
    use crate::index::testing::until;
    use crate::ledger::agent::{Agent, Allowance, AllowanceTerms, Shares, TradeLimits};
    use crate::ledger::codec::{
        encode_agent, encode_allowance, encode_proposal, encode_room, encode_shares,
    };
    use crate::ledger::room::{Charter, Effect, Outcome, Proposal, Room, VoteRule};
    use crate::mock_events::MockEvents;
    use crate::reads::testing::{body, index};
    use knomosis_amount::Amount;
    use knomosis_indexer::cells::{agent_key, allowance_key, proposal_key, room_key, shares_key};
    use serde_json::json;
    use std::sync::atomic::AtomicBool;
    use std::sync::Arc;

    const RULE: VoteRule = VoteRule {
        quorum_bps: 6000,
        threshold_bps: 5000,
        min_approvals: 2,
        window: 3,
        delay: 2,
        grace: 1,
    };

    #[test]
    fn a_room_and_its_proposal_render_the_contract_shapes() {
        let room = Room {
            registrar: 7,
            steward: 8,
            charter: Charter {
                charter_hash: [0xab; 32],
                exit_address: [0xcd; 20],
                charter_rule: RULE,
                payout_rule: VoteRule { grace: 9, ..RULE },
            },
            members: 4,
        };
        let proposal = Proposal {
            effect: Effect::Payout {
                resource: 1,
                recipient: 9,
                amount: Amount::from_u64(40),
            },
            rule: RULE,
            opened: 5,
            electorate: 4,
            approve: 2,
            reject: 1,
            abstain: 0,
            outcome: Outcome::Enacted,
        };
        let (_dir, _writer, reads) = index(&[
            (&room_key(1), &encode_room(&room)),
            (&proposal_key(1, 3), &encode_proposal(&proposal)),
            (&room_key(2), &[1, 2, 3]),
        ]);
        let rule = |grace: &str| {
            json!({"quorumBps": "6000", "thresholdBps": "5000", "minApprovals": "2",
                   "window": "3", "delay": "2", "grace": grace})
        };
        assert_eq!(
            body(&room_view(&reads, 1)),
            json!({
                "room": "1",
                "treasury": "9223372036854775809",
                "registrar": "7",
                "steward": "8",
                "members": "4",
                "turn": "0",
                "agent": null,
                "allowances": [],
                "shares": null,
                "charter": {
                    "charterHash": format!("0x{}", "ab".repeat(32)),
                    "exitAddress": format!("0x{}", "cd".repeat(20)),
                    "charterRule": rule("1"),
                    "payoutRule": rule("9"),
                },
                "seq": "42", "finalSeq": "42", "confirming": false,
            })
        );
        assert_eq!(
            body(&proposal_view(&reads, 1, 3)),
            json!({
                "room": "1",
                "proposal": "3",
                "effect": {"kind": "payout", "resource": "1", "recipient": "9", "amount": "40"},
                "rule": rule("1"),
                "opened": "5",
                "turn": "0",
                "electorate": "4",
                "approve": "2",
                "reject": "1",
                "abstain": "0",
                "outcome": "enacted",
                "seq": "42", "finalSeq": "42", "confirming": false,
            })
        );
        // Nobody acts, and turn 7 opens.
        let host = MockEvents::start().unwrap();
        host.settle(42).open(7, 1);
        let (reads, addr) = (Arc::new(reads), host.addr());
        let follower = Arc::clone(&reads);
        std::thread::spawn(move || follower.follow(addr, &AtomicBool::new(false)));
        until(|| reads.open_turn().is_some());
        assert_eq!(body(&proposal_view(&reads, 1, 3))["turn"], "7");
        assert_eq!(room_view(&reads, 9).status, 404);
        assert_eq!(proposal_view(&reads, 1, 4).status, 404);
        assert_eq!(room_view(&reads, 2).status, 500);
    }

    #[test]
    fn a_room_shows_what_its_votes_let_the_agent_do() {
        let n = Amount::from_u64;
        let room = Room {
            registrar: 7,
            steward: 8,
            charter: Charter {
                charter_hash: [0; 32],
                exit_address: [0; 20],
                charter_rule: RULE,
                payout_rule: RULE,
            },
            members: 4,
        };
        let agent = Agent {
            account: 5,
            paused: true,
            trades: TradeLimits {
                most_eth: n(1),
                most_bold: n(2),
                keep_eth: n(3),
                keep_bold: n(4),
                interval: 6,
            },
            traded: 9,
        };
        let allowance = |last| Allowance {
            terms: AllowanceTerms {
                resource: 1,
                recipient: 0,
                per_payment: n(5),
                per_period: n(20),
                period: 10,
                last,
            },
            since: 0,
            number: 0,
            spent: n(7),
        };
        let shares = Shares {
            proposal: 3,
            resource: 0,
            each: n(6),
            opened: 2,
            left: 4,
            last: 11,
        };
        let (_dir, _writer, reads) = index(&[
            (&room_key(1), &encode_room(&room)),
            (&agent_key(1), &encode_agent(&agent)),
            (&allowance_key(1, 0), &encode_allowance(&allowance(50))),
            (&allowance_key(1, 300), &encode_allowance(&allowance(0))),
            (&allowance_key(2, 0), &[1]),
            (&shares_key(1), &encode_shares(&shares)),
        ]);
        let view = body(&room_view(&reads, 1));
        let terms = |last: &str| {
            json!({"resource": "1", "recipient": "0", "perPayment": "5", "perPeriod": "20",
                   "period": "10", "last": last})
        };
        assert_eq!(
            [&view["agent"], &view["allowances"], &view["shares"]],
            [
                &json!({"account": "5", "paused": true, "traded": "9",
                    "trades": {"mostEth": "1", "mostBold": "2", "keepEth": "3", "keepBold": "4",
                               "interval": "6"}}),
                &json!([
                    {"allowance": "0", "terms": terms("50"), "since": "0", "left": "13"},
                    {"allowance": "300", "terms": terms("0"), "since": "0", "left": "13"},
                ]),
                &json!({"proposal": "3", "resource": "0", "each": "6", "opened": "2",
                    "left": "4", "last": "11"}),
            ]
        );
    }
}
