// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `GET /v1/rooms/{room}` and `GET /v1/rooms/{room}/proposals/{proposal}`
//! — a governed room's charter, rules and officers, and a proposal with
//! its tally.  The indexer holds the kernel's own records
//! (`knomosis_indexer::room_view`).
//!
//! A proposal says which turn it opened in and `turn` is the turn now, so
//! a reader can tell whether its vote is open or its effect may be
//! enacted.  Turns pass while nobody acts, so the turn is the open one, and
//! only without a live stream the one of the last entry known.

use knomosis_indexer::decoder::{decode_proposal, decode_room};
use knomosis_indexer::room::{Outcome, TREASURY_BIT};
use knomosis_indexer::room_view::{proposal_key, room_key, turn_of};
use serde_json::json;

use crate::events::decode::{charter, effect, vote_rule};
use crate::http::RouteOutcome;
use crate::index::Index;
use crate::reads::{absent, cell, read_failed, view};

/// `GET /v1/rooms/{room}`, or `404` where no such room was opened.
#[must_use]
pub fn room_view(index: &Index, room: u64) -> RouteOutcome {
    view(index, |snap, _| {
        let bytes =
            cell(snap, &room_key(room))?.ok_or_else(|| absent(format!("no room {room}")))?;
        let r = decode_room(&bytes).map_err(|e| read_failed("corrupt room", &e))?;
        Ok(json!({
            "room": room.to_string(),
            "treasury": (TREASURY_BIT | room).to_string(),
            "registrar": r.registrar.to_string(),
            "steward": r.steward.to_string(),
            "members": r.members.to_string(),
            "charter": charter(&r.charter),
        }))
    })
}

/// `GET /v1/rooms/{room}/proposals/{proposal}`, or `404` where no such
/// proposal was opened.
#[must_use]
pub fn proposal_view(index: &Index, room: u64, proposal: u64) -> RouteOutcome {
    let open = index.open_turn().map_or(0, |(turn, _)| turn);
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
            "turn": open.max(turn_of(marks.seq + 1)).to_string(),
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
    use crate::mock_events::MockEvents;
    use crate::reads::testing::{body, index};
    use knomosis_amount::Amount;
    use knomosis_indexer::decoder::{encode_proposal, encode_room};
    use knomosis_indexer::room::{Charter, Effect, Outcome, Proposal, Room, VoteRule};
    use knomosis_indexer::room_view::{proposal_key, room_key};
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
}
