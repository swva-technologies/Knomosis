// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! G3.2 event decode → JSON: render a CBE event payload to the §6.2 /
//! §11A.5 `Event` contract shape.
//!
//! **§6.2 value rules.**  Big integers (amounts, budget units, nonces) and
//! ids render as **decimal strings**; byte fields (keys, policies,
//! the L1 address) as **`0x`-hex**.  Payload keys are the lowerCamelCase of the event's fields;
//! the top-level `actor` / `resource` denormalise the event's subject for
//! filtering (null when it has none).

use serde::Serialize;
use serde_json::{json, Value};

use crate::ledger::agent::{AgentAction, AllowanceTerms, TradeLimits};
use crate::ledger::codec::{decode_event, DecodeError};
use crate::ledger::deal::{DealAction, DealId, Side, Terms};
use crate::ledger::event::Event;
use crate::ledger::room::{Charter, Choice, Effect, RoomAction, VoteRule};
use crate::ledger::swap::SwapAction;

/// The §6.2 `Event` JSON envelope.
#[derive(Clone, Debug, Serialize)]
pub struct EventJson {
    /// The event's log sequence number (decimal string).
    pub seq: String,
    /// 0-based position within the `seq` group.
    pub index: u32,
    /// The name of its kind, which is its Lean constructor.
    #[serde(rename = "type")]
    pub event_type: String,
    /// The subject actor, if the event has one (decimal string).
    pub actor: Option<String>,
    /// The subject resource, if the event has one (decimal string).
    pub resource: Option<String>,
    /// The event-type-specific fields.
    pub payload: Value,
}

/// The events of entry `seq` in order, or those of the given `types` alone.
///
/// # Errors
///
/// An event that cannot be decoded: nothing of its entry is rendered.
pub fn render_entry(
    seq: u64,
    events: &[Vec<u8>],
    types: &[String],
) -> Result<Vec<EventJson>, DecodeError> {
    let rendered = (0..).zip(events).map(|(index, event)| {
        let rendered = render_event(&decode_event(event)?);
        Ok(EventJson {
            seq: seq.to_string(),
            index,
            event_type: rendered.name.to_string(),
            actor: rendered.actor,
            resource: rendered.resource,
            payload: rendered.payload,
        })
    });
    let wanted = |event: &Result<EventJson, _>| {
        types.is_empty()
            || event
                .as_ref()
                .is_ok_and(|event| types.contains(&event.event_type))
            || event.is_err()
    };
    rendered.filter(wanted).collect()
}

/// An event's kind, its subject `actor` / `resource` (for the top-level
/// filter fields) and its typed `payload`.
struct Rendered {
    name: &'static str,
    actor: Option<String>,
    resource: Option<String>,
    payload: Value,
}

/// `0x`-hex encode a byte field (§6.2).
pub(crate) fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut out = String::with_capacity(2 + bytes.len() * 2);
    out.push_str("0x");
    for b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

/// Render a decoded [`Event`] to its §6.2 payload + subject fields.
#[allow(clippy::too_many_lines)] // a flat render table; splitting hurts readability
fn render_event(event: &Event) -> Rendered {
    match *event {
        Event::BalanceChanged {
            resource,
            actor,
            old_value,
            new_value,
        } => Rendered {
            name: "balanceChanged",
            actor: Some(actor.to_string()),
            resource: Some(resource.to_string()),
            payload: json!({
                "resource": resource.to_string(),
                "actor": actor.to_string(),
                "oldValue": old_value.to_string(),
                "newValue": new_value.to_string(),
            }),
        },
        Event::NonceAdvanced {
            actor,
            old_nonce,
            new_nonce,
        } => Rendered {
            name: "nonceAdvanced",
            actor: Some(actor.to_string()),
            resource: None,
            payload: json!({
                "actor": actor.to_string(),
                "oldNonce": old_nonce.to_string(),
                "newNonce": new_nonce.to_string(),
            }),
        },
        Event::IdentityRegistered { actor, ref key } => Rendered {
            name: "identityRegistered",
            actor: Some(actor.to_string()),
            resource: None,
            payload: json!({ "actor": actor.to_string(), "key": hex(key) }),
        },
        Event::IdentityRevoked { actor } | Event::LocalPolicyRevoked { actor } => Rendered {
            name: match event {
                Event::IdentityRevoked { .. } => "identityRevoked",
                _ => "localPolicyRevoked",
            },
            actor: Some(actor.to_string()),
            resource: None,
            payload: json!({ "actor": actor.to_string() }),
        },
        Event::TimeRecorded { time } => Rendered {
            name: "timeRecorded",
            actor: None,
            resource: None,
            payload: json!({ "time": time.to_string() }),
        },
        Event::WithdrawalRequested {
            resource,
            sender,
            amount,
            ref recipient_l1,
            withdrawal_id,
        } => Rendered {
            name: "withdrawalRequested",
            actor: Some(sender.to_string()),
            resource: Some(resource.to_string()),
            payload: json!({
                "resource": resource.to_string(),
                "sender": sender.to_string(),
                "amount": amount.to_string(),
                "recipientL1": hex(recipient_l1),
                "withdrawalId": withdrawal_id.to_string(),
            }),
        },
        Event::DepositCredited {
            resource,
            recipient,
            amount,
            deposit_id,
        } => Rendered {
            name: "depositCredited",
            actor: Some(recipient.to_string()),
            resource: Some(resource.to_string()),
            payload: json!({
                "resource": resource.to_string(),
                "recipient": recipient.to_string(),
                "amount": amount.to_string(),
                "depositId": deposit_id.to_string(),
            }),
        },
        Event::LocalPolicyDeclared { actor, ref policy } => Rendered {
            name: "localPolicyDeclared",
            actor: Some(actor.to_string()),
            resource: None,
            payload: json!({ "actor": actor.to_string(), "policy": hex(policy) }),
        },
        Event::DepositWithFeeCredited {
            recipient,
            user_amount,
            pool_amount,
            units,
            deposit_id,
        } => Rendered {
            name: "depositWithFeeCredited",
            actor: Some(recipient.to_string()),
            resource: Some("0".to_string()),
            payload: json!({
                "recipient": recipient.to_string(),
                "userAmount": user_amount.to_string(),
                "poolAmount": pool_amount.to_string(),
                "units": units.to_string(),
                "depositId": deposit_id.to_string(),
            }),
        },
        Event::ActionBudgetTopUp {
            recipient,
            signer,
            units,
            amount,
        } => Rendered {
            name: "actionBudgetTopUp",
            actor: Some(recipient.to_string()),
            resource: Some("0".to_string()),
            payload: json!({
                "recipient": recipient.to_string(),
                "signer": signer.to_string(),
                "units": units.to_string(),
                "amount": amount.to_string(),
            }),
        },
        Event::BudgetConsumed { actor, amount } => Rendered {
            name: "budgetConsumed",
            actor: Some(actor.to_string()),
            resource: None,
            payload: json!({ "actor": actor.to_string(), "amount": amount.to_string() }),
        },
        // Workstream SB tag 24: the seed leg's attribution event.
        Event::ReserveSeeded {
            resource,
            amount,
            reserve_actor,
            deposit_id,
        } => Rendered {
            name: "reserveSeeded",
            actor: Some(reserve_actor.to_string()),
            resource: Some(resource.to_string()),
            payload: json!({
                "resource": resource.to_string(),
                "amount": amount.to_string(),
                "reserveActor": reserve_actor.to_string(),
                "depositId": deposit_id.to_string(),
            }),
        },
        Event::PosterPaid { poster, units } => Rendered {
            name: "posterPaid",
            actor: Some(poster.to_string()),
            resource: None,
            payload: json!({ "poster": poster.to_string(), "units": units.to_string() }),
        },
        Event::BudgetSold {
            seller,
            units,
            amount,
        } => Rendered {
            name: "budgetSold",
            actor: Some(seller.to_string()),
            resource: Some("0".to_string()),
            payload: json!({
                "seller": seller.to_string(),
                "units": units.to_string(),
                "amount": amount.to_string(),
            }),
        },
        Event::Swap { signer, ref action } => {
            let mut payload = swap_action(action);
            payload["signer"] = signer.to_string().into();
            Rendered {
                name: match action {
                    SwapAction::Order { .. } => "swapOrdered",
                    SwapAction::Settle { .. } => "swapSettled",
                },
                actor: Some(signer.to_string()),
                resource: Some(action.resource().to_string()),
                payload,
            }
        }
        Event::Deal { signer, ref action } => {
            let mut payload = deal_action(action);
            payload["signer"] = signer.to_string().into();
            Rendered {
                name: match action {
                    DealAction::OpenPool { .. } => "poolOpened",
                    DealAction::SetPlace { .. } => "placeSet",
                    DealAction::Open { .. } => "dealOpened",
                    DealAction::Accept { .. } => "dealAccepted",
                    DealAction::Offer { .. } => "offerFiled",
                    DealAction::Ballot { .. } => "ballotCast",
                    DealAction::Appeal { .. } => "dealAppealed",
                    DealAction::Close { .. } => "dealClosed",
                },
                actor: Some(signer.to_string()),
                resource: action.resource().map(|r| r.to_string()),
                payload,
            }
        }
        Event::Room {
            signer,
            room,
            ref action,
        } => {
            let mut payload = room_action(action);
            payload["signer"] = signer.to_string().into();
            payload["room"] = room.to_string().into();
            Rendered {
                name: match action {
                    RoomAction::Open { .. } => "roomOpened",
                    RoomAction::SetRole { .. } => "roleSet",
                    RoomAction::Propose { .. } => "proposalOpened",
                    RoomAction::CastVote { .. } => "voteCast",
                    RoomAction::CancelProposal { .. } => "proposalCancelled",
                    RoomAction::Enact { .. } => "proposalEnacted",
                },
                actor: Some(signer.to_string()),
                resource: None,
                payload,
            }
        }
        Event::Agent {
            signer,
            room,
            ref action,
        } => {
            let mut payload = agent_action(action);
            payload["signer"] = signer.to_string().into();
            payload["room"] = room.to_string().into();
            Rendered {
                name: match action {
                    AgentAction::Spend { .. } => "budgetSpent",
                    AgentAction::Trade { .. } => "agentTraded",
                    AgentAction::Pause { .. } => "agentPaused",
                    AgentAction::PayShare { .. } => "sharePaid",
                    AgentAction::ReturnShares { .. } => "sharesReturned",
                },
                actor: Some(signer.to_string()),
                resource: action.resource().map(|r| r.to_string()),
                payload,
            }
        }
    }
}

pub(crate) fn vote_rule(rule: &VoteRule) -> Value {
    json!({
        "quorumBps": rule.quorum_bps.to_string(),
        "thresholdBps": rule.threshold_bps.to_string(),
        "minApprovals": rule.min_approvals.to_string(),
        "window": rule.window.to_string(),
        "delay": rule.delay.to_string(),
        "grace": rule.grace.to_string(),
    })
}

pub(crate) fn charter(charter: &Charter) -> Value {
    json!({
        "charterHash": hex(&charter.charter_hash),
        "exitAddress": hex(&charter.exit_address),
        "charterRule": vote_rule(&charter.charter_rule),
        "payoutRule": vote_rule(&charter.payout_rule),
    })
}

pub(crate) fn effect(effect: &Effect) -> Value {
    match effect {
        Effect::Charter(to) => json!({ "kind": "charter", "charter": charter(to) }),
        Effect::Officers { registrar, steward } => json!({
            "kind": "officers",
            "registrar": registrar.to_string(),
            "steward": steward.to_string(),
        }),
        Effect::Payout {
            resource,
            recipient,
            amount,
        } => json!({
            "kind": "payout",
            "resource": resource.to_string(),
            "recipient": recipient.to_string(),
            "amount": amount.to_string(),
        }),
        Effect::Deal(of) => json!({ "kind": "deal", "terms": terms(of) }),
        Effect::Agent { account, trades } => json!({
            "kind": "agent",
            "account": account.to_string(),
            "trades": trade_limits(trades),
        }),
        Effect::Allowance { number, terms } => json!({
            "kind": "allowance",
            "allowance": number.to_string(),
            "terms": allowance_terms(terms),
        }),
        Effect::Shares {
            resource,
            each,
            count,
            window,
        } => json!({
            "kind": "shares",
            "resource": resource.to_string(),
            "each": each.to_string(),
            "count": count.to_string(),
            "window": window.to_string(),
        }),
    }
}

pub(crate) fn trade_limits(limits: &TradeLimits) -> Value {
    json!({
        "mostEth": limits.most_eth.to_string(),
        "mostBold": limits.most_bold.to_string(),
        "keepEth": limits.keep_eth.to_string(),
        "keepBold": limits.keep_bold.to_string(),
        "interval": limits.interval.to_string(),
    })
}

pub(crate) fn allowance_terms(terms: &AllowanceTerms) -> Value {
    json!({
        "resource": terms.resource.to_string(),
        "recipient": terms.recipient.to_string(),
        "perPayment": terms.per_payment.to_string(),
        "perPeriod": terms.per_period.to_string(),
        "period": terms.period.to_string(),
        "last": terms.last.to_string(),
    })
}

/// An agent action's own payload fields, named as its signed form names them.
fn agent_action(action: &AgentAction) -> Value {
    match *action {
        AgentAction::Spend {
            allowance,
            resource,
            recipient,
            amount,
        } => json!({
            "allowance": allowance.to_string(),
            "resource": resource.to_string(),
            "recipient": recipient.to_string(),
            "amount": amount.to_string(),
        }),
        AgentAction::Trade {
            round,
            from_resource,
            amount,
            min_amount_out,
        } => json!({
            "round": round.to_string(),
            "fromResource": from_resource.to_string(),
            "amount": amount.to_string(),
            "minAmountOut": min_amount_out.to_string(),
        }),
        AgentAction::Pause { paused } => json!({ "paused": paused }),
        AgentAction::PayShare {
            member,
            resource,
            amount,
        } => json!({
            "member": member.to_string(),
            "resource": resource.to_string(),
            "amount": amount.to_string(),
        }),
        AgentAction::ReturnShares { resource, amount } => json!({
            "resource": resource.to_string(),
            "amount": amount.to_string(),
        }),
    }
}

pub(crate) fn terms(terms: &Terms) -> Value {
    json!({
        "agreement": hex(&terms.agreement),
        "resource": terms.resource.to_string(),
        "payer": terms.payer.to_string(),
        "agent": terms.agent.to_string(),
        "payee": terms.payee.to_string(),
        "pool": terms.pool.to_string(),
        "amount": terms.amount.to_string(),
        "fallbackShare": terms.fallback.to_string(),
        "contestBefore": terms.last.to_string(),
        "minJurorPay": terms.min_pay.to_string(),
    })
}

/// A side's name, as a ballot signs it.
pub(crate) const fn side(side: Side) -> &'static str {
    match side {
        Side::Payer => "payer",
        Side::Payee => "payee",
    }
}

/// A deal action's own payload fields, named as its signed form names them.
fn deal_action(action: &DealAction) -> Value {
    let about = |deal: DealId, mut fields: Value| {
        fields["payer"] = deal.0.to_string().into();
        fields["deal"] = deal.1.to_string().into();
        fields
    };
    match *action {
        DealAction::OpenPool {
            pool,
            resource,
            max_deal,
        } => json!({
            "pool": pool.to_string(),
            "resource": resource.to_string(),
            "largestDeal": max_deal.to_string(),
        }),
        DealAction::SetPlace { pool, place, juror } => json!({
            "pool": pool.to_string(),
            "place": place.to_string(),
            "juror": juror.to_string(),
        }),
        DealAction::Open {
            number,
            terms: ref of,
        } => json!({ "deal": number.to_string(), "terms": terms(of) }),
        DealAction::Accept { deal } => about(deal, json!({})),
        DealAction::Offer {
            deal,
            share,
            ref file,
            resource,
            deposit,
        } => {
            let fields = json!({
                "payeeShare": share.to_string(),
                "file": hex(file),
                "resource": resource.to_string(),
                "deposit": deposit.to_string(),
            });
            about(deal, fields)
        }
        DealAction::Ballot {
            deal,
            pool,
            on_appeal,
            seat,
            place,
            period,
            random,
            choice,
            resource,
            pay,
        } => {
            let fields = json!({
                "pool": pool.to_string(),
                "onAppeal": on_appeal,
                "seat": seat.to_string(),
                "place": place.to_string(),
                "period": period.to_string(),
                "random": random.to_string(),
                "choice": side(choice),
                "resource": resource.to_string(),
                "pay": pay.to_string(),
            });
            about(deal, fields)
        }
        DealAction::Appeal {
            deal,
            resource,
            bond,
        } => {
            let fields = json!({ "resource": resource.to_string(), "bond": bond.to_string() });
            about(deal, fields)
        }
        DealAction::Close {
            deal,
            resource,
            payee,
            appellant,
            to_payer,
            to_payee,
            to_appellant,
        } => {
            let fields = json!({
                "resource": resource.to_string(),
                "payee": payee.to_string(),
                "appellant": appellant.to_string(),
                "toPayer": to_payer.to_string(),
                "toPayee": to_payee.to_string(),
                "toAppellant": to_appellant.to_string(),
            });
            about(deal, fields)
        }
    }
}

/// A swap action's own payload fields.
fn swap_action(action: &SwapAction) -> Value {
    match action {
        SwapAction::Order {
            round,
            from_resource,
            amount,
            min_amount_out,
        } => json!({
            "round": round.to_string(),
            "fromResource": from_resource.to_string(),
            "amount": amount.to_string(),
            "minAmountOut": min_amount_out.to_string(),
        }),
        SwapAction::Settle {
            round,
            from_resource,
            account,
            amount_out,
        } => json!({
            "round": round.to_string(),
            "fromResource": from_resource.to_string(),
            "account": account.to_string(),
            "amountOut": amount_out.to_string(),
        }),
    }
}

/// A room action's own payload fields.
fn room_action(action: &RoomAction) -> Value {
    match action {
        RoomAction::Open {
            registrar,
            steward,
            charter: to,
        } => json!({
            "registrar": registrar.to_string(),
            "steward": steward.to_string(),
            "charter": charter(to),
        }),
        RoomAction::SetRole { actor, member } => {
            json!({ "actor": actor.to_string(), "member": member })
        }
        RoomAction::Propose {
            proposal,
            effect: does,
        }
        | RoomAction::Enact {
            proposal,
            effect: does,
        } => json!({ "proposal": proposal.to_string(), "effect": effect(does) }),
        RoomAction::CastVote { proposal, choice } => json!({
            "proposal": proposal.to_string(),
            "choice": match choice {
                Choice::Approve => "approve",
                Choice::Reject => "reject",
                Choice::Abstain => "abstain",
            },
        }),
        RoomAction::CancelProposal { proposal } => json!({ "proposal": proposal.to_string() }),
    }
}

#[cfg(test)]
mod tests {
    use super::{render_entry, DecodeError, EventJson};
    use crate::ledger::agent::{AgentAction, AllowanceTerms, TradeLimits};
    use crate::ledger::codec::encode_event;
    use crate::ledger::deal::{DealAction, Side, Terms};
    use crate::ledger::event::Event;
    use crate::ledger::room::{Charter, Choice, Effect, RoomAction, VoteRule};
    use crate::ledger::swap::SwapAction;
    use knomosis_amount::Amount;
    use serde_json::{json, Value};

    /// Encode an `Event`, render the bytes, and return the JSON value.
    fn render(event: &Event) -> EventJson {
        let mut events = render_entry(104_233, &[encode_event(event)], &[]).expect("renders");
        events.remove(0)
    }

    #[test]
    fn balance_changed_matches_the_contract_example() {
        let json = render(&Event::BalanceChanged {
            resource: 0,
            actor: 161,
            old_value: Amount::from_u64(1000),
            new_value: Amount::from_u64(950),
        });
        assert_eq!(json.seq, "104233");
        assert_eq!(json.index, 0);
        assert_eq!(json.event_type, "balanceChanged");
        assert_eq!(json.actor.as_deref(), Some("161"));
        assert_eq!(json.resource.as_deref(), Some("0"));
        assert_eq!(json.payload["oldValue"], "1000");
        assert_eq!(json.payload["newValue"], "950");
        assert_eq!(json.payload["resource"], "0");
        assert_eq!(json.payload["actor"], "161");
    }

    #[test]
    fn bigints_render_as_decimal_strings() {
        // Amounts are bounded `< 2^64` by the encoder's `fieldsBounded`
        // predicate (the field head is an 8-byte LE value), but a value
        // beyond JS's 2^53 safe-integer ceiling must still render
        // losslessly — which is precisely why §6.2 mandates a decimal
        // *string* (a JSON number would round-trip imprecisely in a
        // browser).
        let big: u128 = u128::from(u64::MAX); // 18_446_744_073_709_551_615
        assert!(big > (1u128 << 53), "exercises a beyond-2^53 magnitude");
        let json = render(&Event::DepositCredited {
            resource: 1,
            recipient: 7,
            amount: Amount::from(big),
            deposit_id: 0,
        });
        assert_eq!(json.payload["amount"], big.to_string());
        assert!(
            json.payload["amount"].is_string(),
            "a decimal STRING, never a lossy JSON number"
        );
        assert_eq!(json.actor.as_deref(), Some("7"));
        assert_eq!(json.resource.as_deref(), Some("1"));
    }

    #[test]
    fn byte_fields_render_as_0x_hex() {
        let json = render(&Event::IdentityRegistered {
            actor: 3,
            key: vec![0xde, 0xad, 0xbe, 0xef],
        });
        assert_eq!(json.payload["key"], "0xdeadbeef");
        // The 20-byte L1 address also renders as 0x-hex.
        let json = render(&Event::WithdrawalRequested {
            resource: 0,
            sender: 9,
            amount: Amount::from_u64(100),
            recipient_l1: [0xAB; 20],
            withdrawal_id: 4,
        });
        assert_eq!(
            json.payload["recipientL1"],
            format!("0x{}", "ab".repeat(20))
        );
        assert_eq!(json.payload["withdrawalId"], "4");
    }

    /// Golden §6.2 pin: every event tag renders to its **exact** contract
    /// envelope — the denormalised `actor` / `resource` subject *and* the
    /// full typed `payload` (key names + value formats: bigints/ids as
    /// decimal strings, byte fields as `0x`-hex).  This is the complete BFF-contract regression guard the
    /// per-field tests above only sample: a `render_known` refactor that
    /// dropped, renamed, or mistyped a payload field for **any** tag fails
    /// here.  (The type name is cross-checked against the §11A.5 registry,
    /// so it need not be re-transcribed.)
    ///
    /// NOTE: the bytes come from the Rust `encode_event` (byte-identical to
    /// the Lean `Encodable Event` authority — the shipped G3.2c pin in
    /// `tests/cross_stack_lean_event.rs` proves that equality per tag);
    /// this test owns the gateway-side §6.2 SHAPE guarantee.
    #[test]
    fn every_tag_pins_the_full_v62_envelope() {
        let samples = sample_events();
        let expected = expected_envelopes();
        assert_eq!(samples.len(), expected.len(), "one envelope per tag");
        for (event, (actor, resource, payload)) in samples.iter().zip(expected) {
            let json = render(event);
            assert_eq!(json.actor.as_deref(), actor, "{event:?} actor");
            assert_eq!(json.resource.as_deref(), resource, "{event:?} resource");
            assert_eq!(json.payload, payload, "{event:?} payload");
        }
    }

    /// A type filter leaves the numbering alone, and one broken event spoils
    /// its entry whatever is asked for.
    #[test]
    fn an_entry_renders_whole_or_filtered() {
        let mut entry: Vec<_> = sample_events().iter().take(3).map(encode_event).collect();
        let indices = |types: &[&str]| {
            let types: Vec<_> = types.iter().map(ToString::to_string).collect();
            let events = render_entry(7, &entry, &types)?;
            Ok::<_, DecodeError>(events.iter().map(|e| e.index).collect::<Vec<_>>())
        };
        assert_eq!(indices(&[]).unwrap(), [0, 1, 2]);
        assert_eq!(indices(&["identityRegistered", "voteCast"]).unwrap(), [2]);
        entry[1].pop();
        let one = ["balanceChanged".to_owned()];
        assert!(render_entry(7, &entry, &one).is_err());
    }

    /// The expected §6.2 `(actor, resource, payload)` for each tag, in tag
    /// order — paired one-to-one with [`sample_events`].  Transcribed from
    /// the contract, *independent* of `render_known`, so the two cannot
    /// drift together.
    #[allow(clippy::too_many_lines)] // a flat golden table; splitting hurts the pin
    fn expected_envelopes() -> Vec<(Option<&'static str>, Option<&'static str>, Value)> {
        let l1 = format!("0x{}", "01".repeat(20));
        vec![
            (
                Some("1"),
                Some("0"),
                json!({"resource":"0","actor":"1","oldValue":"1","newValue":"2"}),
            ),
            (
                Some("1"),
                None,
                json!({"actor":"1","oldNonce":"0","newNonce":"1"}),
            ),
            (Some("1"), None, json!({"actor":"1","key":"0x010203"})),
            (Some("1"), None, json!({"actor":"1"})),
            (None, None, json!({"time":"99"})),
            (
                Some("1"),
                Some("0"),
                json!({"resource":"0","sender":"1","amount":"5","recipientL1":l1,"withdrawalId":"1"}),
            ),
            (
                Some("1"),
                Some("0"),
                json!({"resource":"0","recipient":"1","amount":"5","depositId":"1"}),
            ),
            (Some("1"), None, json!({"actor":"1","policy":"0x09"})),
            (Some("1"), None, json!({"actor":"1"})),
            (
                Some("1"),
                Some("0"),
                json!({"recipient":"1","userAmount":"5","poolAmount":"1","units":"3","depositId":"1"}),
            ),
            (
                Some("1"),
                Some("0"),
                json!({"recipient":"1","signer":"2","units":"3","amount":"5"}),
            ),
            (Some("1"), None, json!({"actor":"1","amount":"5"})),
            (
                Some("3"),
                Some("0"),
                json!({"resource":"0","amount":"5","reserveActor":"3","depositId":"42"}),
            ),
            (
                Some("7"),
                None,
                json!({"signer":"7","room":"1","registrar":"5","steward":"6","charter":{"charterHash":"0x0707070707070707070707070707070707070707070707070707070707070707","exitAddress":"0x0101010101010101010101010101010101010101","charterRule":{"quorumBps":"2500","thresholdBps":"5000","minApprovals":"4","window":"9","delay":"3","grace":"6"},"payoutRule":{"quorumBps":"2500","thresholdBps":"5000","minApprovals":"4","window":"9","delay":"3","grace":"6"}}}),
            ),
            (
                Some("7"),
                None,
                json!({"signer":"7","room":"1","actor":"8","member":true}),
            ),
            (
                Some("7"),
                None,
                json!({"signer":"7","room":"1","proposal":"0","effect":{"kind":"charter","charter":{"charterHash":"0x0707070707070707070707070707070707070707070707070707070707070707","exitAddress":"0x0101010101010101010101010101010101010101","charterRule":{"quorumBps":"2500","thresholdBps":"5000","minApprovals":"4","window":"9","delay":"3","grace":"6"},"payoutRule":{"quorumBps":"2500","thresholdBps":"5000","minApprovals":"4","window":"9","delay":"3","grace":"6"}}}}),
            ),
            (
                Some("7"),
                None,
                json!({"signer":"7","room":"1","proposal":"0","choice":"reject"}),
            ),
            (
                Some("7"),
                None,
                json!({"signer":"7","room":"1","proposal":"0"}),
            ),
            (
                Some("7"),
                None,
                json!({"signer":"7","room":"1","proposal":"0","effect":{"kind":"payout","resource":"1","recipient":"9","amount":"40"}}),
            ),
            (Some("2"), None, json!({"poster":"2","units":"3"})),
            (
                Some("1"),
                Some("0"),
                json!({"seller":"1","units":"3","amount":"5"}),
            ),
            (
                Some("1"),
                Some("0"),
                json!({"signer":"1","round":"6","fromResource":"0","amount":"9","minAmountOut":"4"}),
            ),
            (
                Some("1"),
                Some("1"),
                json!({"signer":"1","round":"6","fromResource":"0","account":"2","amountOut":"8"}),
            ),
            (
                Some("7"),
                None,
                json!({"signer":"7","pool":"4","resource":"1","largestDeal":"100"}),
            ),
            (
                Some("7"),
                None,
                json!({"signer":"7","pool":"4","place":"2","juror":"8"}),
            ),
            (
                Some("7"),
                Some("1"),
                json!({"signer":"7","deal":"3","terms":{
                    "agreement":format!("0x{}", "09".repeat(32)),"resource":"1","payer":"7",
                    "agent":"7","payee":"5","pool":"4","amount":"60","fallbackShare":"20",
                    "contestBefore":"99","minJurorPay":"2"}}),
            ),
            (
                Some("7"),
                None,
                json!({"signer":"7","payer":"6","deal":"3"}),
            ),
            (
                Some("7"),
                Some("1"),
                json!({"signer":"7","payer":"6","deal":"3","payeeShare":"30",
                    "file":format!("0x{}", "08".repeat(32)),"resource":"1","deposit":"6"}),
            ),
            (
                Some("7"),
                Some("1"),
                json!({"signer":"7","payer":"6","deal":"3","pool":"4","onAppeal":true,"seat":"5",
                    "place":"2","period":"11","random":"12","choice":"payee","resource":"1",
                    "pay":"2"}),
            ),
            (
                Some("7"),
                Some("1"),
                json!({"signer":"7","payer":"6","deal":"3","resource":"1","bond":"14"}),
            ),
            (
                Some("7"),
                Some("1"),
                json!({"signer":"7","payer":"6","deal":"3","resource":"1","payee":"5",
                    "appellant":"6","toPayer":"31","toPayee":"41","toAppellant":"8"}),
            ),
            (
                Some("7"),
                None,
                json!({"signer":"7","room":"1","proposal":"2","effect":{"kind":"agent",
                    "account":"7","trades":{"mostEth":"1","mostBold":"2","keepEth":"3",
                    "keepBold":"4","interval":"5"}}}),
            ),
            (
                Some("7"),
                None,
                json!({"signer":"7","room":"1","proposal":"3","effect":{"kind":"allowance",
                    "allowance":"2","terms":{"resource":"1","recipient":"9","perPayment":"5",
                    "perPeriod":"6","period":"7","last":"8"}}}),
            ),
            (
                Some("7"),
                None,
                json!({"signer":"7","room":"1","proposal":"4","effect":{"kind":"shares",
                    "resource":"1","each":"6","count":"4","window":"8"}}),
            ),
            (
                Some("7"),
                Some("1"),
                json!({"signer":"7","room":"1","allowance":"2","resource":"1","recipient":"9",
                    "amount":"5"}),
            ),
            (
                Some("7"),
                Some("0"),
                json!({"signer":"7","room":"1","round":"6","fromResource":"0","amount":"9",
                    "minAmountOut":"4"}),
            ),
            (
                Some("7"),
                None,
                json!({"signer":"7","room":"1","paused":true}),
            ),
            (
                Some("7"),
                Some("1"),
                json!({"signer":"7","room":"1","member":"8","resource":"1","amount":"6"}),
            ),
            (
                Some("7"),
                Some("1"),
                json!({"signer":"7","room":"1","resource":"1","amount":"18"}),
            ),
        ]
    }

    /// One sample event per tag, in tag order.
    #[allow(clippy::too_many_lines)] // a flat fixture; splitting hurts readability
    fn sample_events() -> Vec<Event> {
        vec![
            Event::BalanceChanged {
                resource: 0,
                actor: 1,
                old_value: Amount::from_u64(1),
                new_value: Amount::from_u64(2),
            },
            Event::NonceAdvanced {
                actor: 1,
                old_nonce: 0,
                new_nonce: 1,
            },
            Event::IdentityRegistered {
                actor: 1,
                key: vec![1, 2, 3],
            },
            Event::IdentityRevoked { actor: 1 },
            Event::TimeRecorded { time: 99 },
            Event::WithdrawalRequested {
                resource: 0,
                sender: 1,
                amount: Amount::from_u64(5),
                recipient_l1: [1; 20],
                withdrawal_id: 1,
            },
            Event::DepositCredited {
                resource: 0,
                recipient: 1,
                amount: Amount::from_u64(5),
                deposit_id: 1,
            },
            Event::LocalPolicyDeclared {
                actor: 1,
                policy: vec![9],
            },
            Event::LocalPolicyRevoked { actor: 1 },
            Event::DepositWithFeeCredited {
                recipient: 1,
                user_amount: Amount::from_u64(5),
                pool_amount: Amount::from_u64(1),
                units: 3,
                deposit_id: 1,
            },
            Event::ActionBudgetTopUp {
                recipient: 1,
                signer: 2,
                units: 3,
                amount: Amount::from_u64(5),
            },
            Event::BudgetConsumed {
                actor: 1,
                amount: 5,
            },
            Event::ReserveSeeded {
                resource: 0,
                amount: Amount::from_u64(5),
                reserve_actor: 3,
                deposit_id: 42,
            },
        ]
        .into_iter()
        .chain(sample_room_events())
        .chain([
            Event::PosterPaid {
                poster: 2,
                units: 3,
            },
            Event::BudgetSold {
                seller: 1,
                units: 3,
                amount: Amount::from_u64(5),
            },
            Event::Swap {
                signer: 1,
                action: SwapAction::Order {
                    round: 6,
                    from_resource: 0,
                    amount: Amount::from_u64(9),
                    min_amount_out: Amount::from_u64(4),
                },
            },
            Event::Swap {
                signer: 1,
                action: SwapAction::Settle {
                    round: 6,
                    from_resource: 0,
                    account: 2,
                    amount_out: Amount::from_u64(8),
                },
            },
        ])
        .chain(sample_deal_events())
        .chain(sample_agent_events())
        .collect()
    }

    /// One event of each deal kind.
    fn sample_deal_events() -> impl Iterator<Item = Event> {
        let (deal, pool, resource) = ((6, 3), 4, 1);
        let n = Amount::from_u64;
        [
            DealAction::OpenPool {
                pool,
                resource,
                max_deal: 100,
            },
            DealAction::SetPlace {
                pool,
                place: 2,
                juror: 8,
            },
            DealAction::Open {
                number: 3,
                terms: Terms {
                    agreement: [9; 32],
                    resource,
                    payer: 7,
                    agent: 7,
                    payee: 5,
                    pool,
                    amount: 60,
                    fallback: 20,
                    last: 99,
                    min_pay: 2,
                },
            },
            DealAction::Accept { deal },
            DealAction::Offer {
                deal,
                share: n(30),
                file: [8; 32],
                resource,
                deposit: n(6),
            },
            DealAction::Ballot {
                deal,
                pool,
                on_appeal: true,
                seat: 5,
                place: 2,
                period: 11,
                random: 12,
                choice: Side::Payee,
                resource,
                pay: n(2),
            },
            DealAction::Appeal {
                deal,
                resource,
                bond: n(14),
            },
            DealAction::Close {
                deal,
                resource,
                payee: 5,
                appellant: 6,
                to_payer: n(31),
                to_payee: n(41),
                to_appellant: n(8),
            },
        ]
        .into_iter()
        .map(|action| Event::Deal { signer: 7, action })
    }

    /// One enactment of each effect an agent needs, and one event of each
    /// agent kind.
    fn sample_agent_events() -> impl Iterator<Item = Event> {
        let n = Amount::from_u64;
        let effects = [
            Effect::Agent {
                account: 7,
                trades: TradeLimits {
                    most_eth: n(1),
                    most_bold: n(2),
                    keep_eth: n(3),
                    keep_bold: n(4),
                    interval: 5,
                },
            },
            Effect::Allowance {
                number: 2,
                terms: AllowanceTerms {
                    resource: 1,
                    recipient: 9,
                    per_payment: n(5),
                    per_period: n(6),
                    period: 7,
                    last: 8,
                },
            },
            Effect::Shares {
                resource: 1,
                each: n(6),
                count: 4,
                window: 8,
            },
        ];
        let enacted = (2..).zip(effects).map(|(proposal, effect)| Event::Room {
            signer: 7,
            room: 1,
            action: RoomAction::Enact { proposal, effect },
        });
        let actions = [
            AgentAction::Spend {
                allowance: 2,
                resource: 1,
                recipient: 9,
                amount: n(5),
            },
            AgentAction::Trade {
                round: 6,
                from_resource: 0,
                amount: n(9),
                min_amount_out: n(4),
            },
            AgentAction::Pause { paused: true },
            AgentAction::PayShare {
                member: 8,
                resource: 1,
                amount: n(6),
            },
            AgentAction::ReturnShares {
                resource: 1,
                amount: n(18),
            },
        ];
        enacted.chain(actions.into_iter().map(|action| Event::Agent {
            signer: 7,
            room: 1,
            action,
        }))
    }

    /// One event of each room kind.
    fn sample_room_events() -> impl Iterator<Item = Event> {
        let rule = VoteRule {
            quorum_bps: 2500,
            threshold_bps: 5000,
            min_approvals: 4,
            window: 9,
            delay: 3,
            grace: 6,
        };
        let charter = Charter {
            charter_hash: [7; 32],
            exit_address: [1; 20],
            charter_rule: rule,
            payout_rule: rule,
        };
        [
            RoomAction::Open {
                registrar: 5,
                steward: 6,
                charter,
            },
            RoomAction::SetRole {
                actor: 8,
                member: true,
            },
            RoomAction::Propose {
                proposal: 0,
                effect: Effect::Charter(charter),
            },
            RoomAction::CastVote {
                proposal: 0,
                choice: Choice::Reject,
            },
            RoomAction::CancelProposal { proposal: 0 },
            RoomAction::Enact {
                proposal: 0,
                effect: Effect::Payout {
                    resource: 1,
                    recipient: 9,
                    amount: Amount::from_u64(40),
                },
            },
        ]
        .into_iter()
        .map(|action| Event::Room {
            signer: 7,
            room: 1,
            action,
        })
    }
}
