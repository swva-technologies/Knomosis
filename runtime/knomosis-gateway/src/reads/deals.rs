// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The deals between two accounts and the pools of jurors that settle a
//! dispute: `GET /v1/actors/{actor}/deals`, `/v1/deals/{payer}/{deal}`,
//! `/v1/deals/{payer}/{deal}/jury`, `/v1/juries/{pool}` and
//! `/v1/juries/{pool}/places/{place}`.  The indexer holds the kernel's own
//! records (`knomosis_indexer::deal_view`).
//!
//! The answers have every number a wallet needs to sign: the deposit of an
//! offer, the bond of an appeal, a juror's seat, place, draw and pay, and
//! what closing the deal pays.  A closed deal has no record.

use knomosis_indexer::deal::{jury_size, Deal, DealId, JuryRound, Outcome, Side, DRAW_TURNS};
use knomosis_indexer::deal_view::{
    ballot_key, deal_count_key, deal_key, deals_prefix, jury_pool_key, parse_party_key, place_key,
};
use knomosis_indexer::decoder::{
    decode_count, decode_deal, decode_jury_pool, decode_place, decode_side,
};
use knomosis_l1::inbox::InboxReader;
use knomosis_storage::storage::StorageSnapshot;
use serde_json::{json, Value};

use crate::events::decode::{side, terms};
use crate::http::RouteOutcome;
use crate::index::Index;
use crate::problem::Problem;
use crate::reads::{absent, cell, open_turn, read_failed, view};

/// `GET /v1/actors/{actor}/deals` — the open deals the account has a part
/// in, and the number that its next one takes.
#[must_use]
pub fn actor_deals(index: &Index, actor: u64) -> RouteOutcome {
    let turn = open_turn(index);
    view(index, |snap, marks| {
        let turn = turn(marks);
        let deals = snap
            .scan(&deals_prefix(actor))
            .map_err(|e| read_failed("deal scan failed", &e))?
            .iter()
            .map(|(key, _)| {
                let id = parse_party_key(key)
                    .ok_or_else(|| read_failed("corrupt deal list", &"malformed key"))?;
                Ok(deal_json(id, &deal(snap, id)?, turn))
            })
            .collect::<Result<Vec<_>, RouteOutcome>>()?;
        let opened = cell(snap, &deal_count_key(actor))?
            .map_or(Ok(0), |bytes| decode_count(&bytes))
            .map_err(|e| read_failed("corrupt deal counter", &e))?;
        Ok(json!({
            "actorId": actor.to_string(),
            "nextDeal": opened.to_string(),
            "turn": turn.to_string(),
            "deals": deals,
        }))
    })
}

/// `GET /v1/deals/{payer}/{deal}`, or `404` where there is no such deal or
/// it is closed.
#[must_use]
pub fn deal_view(index: &Index, id: DealId) -> RouteOutcome {
    let turn = open_turn(index);
    view(index, |snap, marks| {
        let turn = turn(marks);
        let mut answer = deal_json(id, &deal(snap, id)?, turn);
        answer["turn"] = turn.to_string().into();
        Ok(answer)
    })
}

/// `GET /v1/deals/{payer}/{deal}/jury` — the open seats of the jury that
/// decides now, and who is drawn for each.  `404` where no jury sits, and
/// `503` if L1 does not say what it drew.
#[must_use]
pub fn jury_view(index: &Index, l1_inbox: Option<&InboxReader>, id: DealId) -> RouteOutcome {
    let turn = open_turn(index);
    view(index, |snap, marks| {
        let turn = turn(marks);
        let d = deal(snap, id)?;
        let (on_appeal, round) = d
            .jury()
            .filter(|(on_appeal, round)| {
                round.cast() < jury_size(*on_appeal) && d.outcome(turn).is_none()
            })
            .ok_or_else(|| absent(format!("no jury sits for deal {} of {}", id.1, id.0)))?;
        let period = round.draw_period();
        let random = if turn < period * DRAW_TURNS {
            None
        } else {
            drawn(l1_inbox, period)?
        };
        let seats = random.map_or(Ok(vec![]), |random| {
            (0..round.seats(on_appeal, turn))
                .filter_map(|seat| Some((seat, d.drawn(random, id.1, on_appeal, seat)?)))
                .map(|(seat, place)| {
                    let juror = juror(snap, &d, &round, place)?;
                    let vote = juror.map_or(Ok(None), |juror| {
                        cell(snap, &ballot_key(id, juror))?
                            .map(|bytes| decode_side(&bytes))
                            .transpose()
                            .map_err(|e| read_failed("corrupt ballot", &e))
                    })?;
                    Ok(json!({
                        "seat": seat.to_string(),
                        "place": place.to_string(),
                        "juror": juror.map(|a| a.to_string()),
                        "vote": vote.map(side),
                    }))
                })
                .collect::<Result<Vec<_>, RouteOutcome>>()
        })?;
        Ok(json!({
            "payer": id.0.to_string(),
            "deal": id.1.to_string(),
            "pool": d.terms.pool.to_string(),
            "turn": turn.to_string(),
            "onAppeal": on_appeal,
            "period": period.to_string(),
            "random": random.map(|r| r.to_string()),
            "resource": d.terms.resource.to_string(),
            "pay": d.juror_pay(on_appeal).to_string(),
            "seats": seats,
        }))
    })
}

/// `GET /v1/juries/{pool}`, or `404` where no such pool was opened.
#[must_use]
pub fn jury_pool_view(index: &Index, pool: u64) -> RouteOutcome {
    view(index, |snap, _| {
        let bytes = cell(snap, &jury_pool_key(pool))?
            .ok_or_else(|| absent(format!("no jury pool {pool}")))?;
        let p = decode_jury_pool(&bytes).map_err(|e| read_failed("corrupt jury pool", &e))?;
        Ok(json!({
            "pool": pool.to_string(),
            "keeper": p.keeper.to_string(),
            "places": p.places.to_string(),
            "resource": p.resource.to_string(),
            "largestDeal": p.max_deal.to_string(),
        }))
    })
}

/// `GET /v1/juries/{pool}/places/{place}`, or `404` where nobody ever had
/// the place.
#[must_use]
pub fn place_view(index: &Index, pool: u64, place: u64) -> RouteOutcome {
    view(index, |snap, _| {
        let bytes = cell(snap, &place_key(pool, place))?
            .ok_or_else(|| absent(format!("no place {place} in jury pool {pool}")))?;
        let p = decode_place(&bytes).map_err(|e| read_failed("corrupt place", &e))?;
        Ok(json!({
            "pool": pool.to_string(),
            "place": place.to_string(),
            "juror": p.actor.to_string(),
            "since": p.since.to_string(),
            "left": p.left.map(|t| t.to_string()),
            "removed": p.removed.map(|t| t.to_string()),
        }))
    })
}

/// What L1 drew for a period, if it has.
fn drawn(l1_inbox: Option<&InboxReader>, period: u64) -> Result<Option<u64>, RouteOutcome> {
    let unavailable = |detail: &str| {
        Problem::new("draws-unavailable", "Draws Unavailable", 503)
            .with_detail(detail)
            .into_outcome()
    };
    let l1_inbox = l1_inbox
        .ok_or_else(|| unavailable("the gateway was started without --l1-rpc and --inbox"))?;
    l1_inbox.draw(period).map_err(|e| {
        tracing::warn!(error = %e, "L1 does not say what it drew");
        unavailable("the L1 node does not answer")
    })
}

fn deal(snap: &dyn StorageSnapshot, id: DealId) -> Result<Deal, RouteOutcome> {
    let bytes = cell(snap, &deal_key(id))?
        .ok_or_else(|| absent(format!("no open deal {} of {}", id.1, id.0)))?;
    decode_deal(&bytes).map_err(|e| read_failed("corrupt deal", &e))
}

/// Who has the place, if that account may sit in this round.
fn juror(
    snap: &dyn StorageSnapshot,
    d: &Deal,
    round: &JuryRound,
    place: u64,
) -> Result<Option<u64>, RouteOutcome> {
    let place = cell(snap, &place_key(d.terms.pool, place))?
        .map(|bytes| decode_place(&bytes))
        .transpose()
        .map_err(|e| read_failed("corrupt place", &e))?;
    let neutral = |a: u64| d.side_of(a).is_none() && a != d.terms.payer;
    Ok(place
        .filter(|p| p.sits(d.opened, round.start) && neutral(p.actor))
        .map(|p| p.actor))
}

/// The OpenAPI `Deal` schema.
fn deal_json(id: DealId, d: &Deal, turn: u64) -> Value {
    let offer = |side| d.offer(side).map(|share| share.to_string());
    let closing = |outcome: Outcome| {
        let pays = d.payout(&outcome);
        json!({
            "payeeShare": outcome.share.to_string(),
            "loser": outcome.loser.map(side),
            "toPayer": pays.to_payer.to_string(),
            "toPayee": pays.to_payee.to_string(),
            "toAppellant": pays.to_appellant.to_string(),
            "appellant": d.appellant().to_string(),
        })
    };
    // Once the result is final, closing the deal pays that and nothing else.
    let result = d.outcome(turn);
    let gives_up = |side| match &result {
        Some(_) => None,
        None => d.give_up(side).map(closing),
    };
    json!({
        "payer": id.0.to_string(),
        "deal": id.1.to_string(),
        "terms": terms(&d.terms),
        "opened": d.opened.to_string(),
        "places": d.places.to_string(),
        "accepted": d.accepted,
        "payerOffer": offer(Side::Payer),
        "payeeOffer": offer(Side::Payee),
        "offered": (d.by_payer.or(d.by_payee)).map(|_| d.offered.to_string()),
        "jury": d.first.as_ref().map(round_json),
        "appeal": d.appeal.as_ref().map(|(round, by)| {
            let mut appeal = round_json(round);
            appeal["appellant"] = by.to_string().into();
            appeal
        }),
        "deposit": d.terms.deposit().to_string(),
        "jurorPay": d.pay().to_string(),
        "bond": d.bond().to_string(),
        "payerGivesUp": gives_up(Side::Payer),
        "payeeGivesUp": gives_up(Side::Payee),
        "closing": result.map(closing),
    })
}

/// The OpenAPI `JuryRound` schema.
fn round_json(round: &JuryRound) -> Value {
    json!({
        "start": round.start.to_string(),
        "forPayer": round.for_payer.to_string(),
        "forPayee": round.for_payee.to_string(),
        "decided": round.decided.map(|(turn, winner)| {
            json!({ "turn": turn.to_string(), "winner": side(winner) })
        }),
    })
}

#[cfg(test)]
mod tests {
    use super::{actor_deals, deal_json, deal_view, jury_pool_view, jury_view, place_view};
    use crate::mock_l1::MockL1;
    use crate::reads::testing::{body, index};
    use knomosis_indexer::cursor::CURSOR_KEY;
    use knomosis_indexer::deal::{Deal, JuryPool, JuryRound, Place, Side, Terms};
    use knomosis_indexer::deal_view::{
        ballot_key, deal_count_key, deal_key, deals_prefix, jury_pool_key, place_key,
    };
    use knomosis_indexer::decoder::{
        encode_count, encode_deal, encode_jury_pool, encode_place, encode_side,
    };
    use knomosis_storage::storage::Storage;
    use serde_json::json;

    const TERMS: Terms = Terms {
        agreement: [0xab; 32],
        resource: 1,
        payer: 7,
        agent: 7,
        payee: 9,
        pool: 4,
        amount: 3000,
        fallback: 1000,
        last: 500,
        min_pay: 10,
    };

    /// A pool of one place, whose juror has long been there.
    const PLACE: Place = Place {
        actor: 5,
        since: 0,
        left: None,
        removed: None,
    };

    /// The deal 2 of account 7, with offers 2100 apart since turn 7000.
    /// It was opened when the pool had one place.
    fn disputed() -> Deal {
        Deal {
            accepted: true,
            by_payer: Some(600),
            by_payee: Some(2700),
            offered: 6900,
            first: Some(JuryRound::begin(7000)),
            ..Deal::open(TERMS, 6800, 1)
        }
    }

    #[test]
    fn a_final_result_is_the_only_way_to_close_a_deal() {
        let open = Deal {
            by_payer: Some(600),
            offered: 0,
            accepted: true,
            ..Deal::open(TERMS, 3, 1)
        };
        let ways = |turn| {
            let deal = deal_json((7, 2), &open, turn);
            ["closing", "payerGivesUp", "payeeGivesUp"]
                .map(|way| deal[way]["payeeShare"].as_str().map(str::to_owned))
        };
        assert_eq!(ways(719), [None, Some("3000".into()), Some("600".into())]);
        assert_eq!(ways(720), [Some("600".into()), None, None]);
    }

    #[test]
    fn a_deal_renders_what_each_way_to_close_it_pays() {
        let list = [
            &deals_prefix(9)[..],
            &7u64.to_be_bytes(),
            &2u64.to_be_bytes(),
        ]
        .concat();
        let open = Deal {
            by_payer: Some(600),
            offered: 0,
            accepted: true,
            ..Deal::open(TERMS, 3, 1)
        };
        let (_dir, _writer, reads) = index(&[
            (&deal_key((7, 2)), &encode_deal(&open)),
            (&deal_count_key(7), &encode_count(3)),
            (&list, &[]),
        ]);
        let deal = json!({
            "payer": "7", "deal": "2",
            "terms": {
                "agreement": format!("0x{}", "ab".repeat(32)), "resource": "1", "payer": "7",
                "agent": "7", "payee": "9", "pool": "4", "amount": "3000",
                "fallbackShare": "1000", "contestBefore": "500", "minJurorPay": "10",
            },
            "opened": "3", "places": "1", "accepted": true, "payerOffer": "600", "payeeOffer": null, "offered": "0",
            "jury": null, "appeal": null,
            "deposit": "300", "jurorPay": "10", "bond": "70",
            "closing": null,
            "payerGivesUp": {
                "payeeShare": "3000", "loser": null, "toPayer": "300", "toPayee": "3000",
                "toAppellant": "0", "appellant": "9",
            },
            "payeeGivesUp": {
                "payeeShare": "600", "loser": null, "toPayer": "2700", "toPayee": "600",
                "toAppellant": "0", "appellant": "9",
            },
        });
        assert_eq!(
            body(&actor_deals(&reads, 9)),
            json!({
                "actorId": "9", "nextDeal": "0", "turn": "0", "deals": [deal],
                "seq": "42", "finalSeq": "42", "confirming": false,
            })
        );
        assert_eq!(body(&actor_deals(&reads, 7))["nextDeal"], "3");
        let mut one = deal;
        one["turn"] = "0".into();
        one["seq"] = "42".into();
        one["finalSeq"] = "42".into();
        one["confirming"] = false.into();
        assert_eq!(body(&deal_view(&reads, (7, 2))), one);
        assert_eq!(deal_view(&reads, (7, 3)).status, 404);
        assert_eq!(jury_view(&reads, None, (7, 2)).status, 404);
    }

    #[test]
    fn a_jury_has_the_places_that_l1_drew() {
        let round = JuryRound::begin(7000);
        let l1 = MockL1::start(&[], &[(round.draw_period(), 12)]).unwrap();
        let (_dir, writer, reads) = index(&[
            (&deal_key((7, 2)), &encode_deal(&disputed())),
            (&place_key(4, 0), &encode_place(&PLACE)),
        ]);
        let jury = |turn: u64| {
            let seq = turn * 3272;
            writer.put(CURSOR_KEY, &seq.to_be_bytes()).unwrap();
            jury_view(&reads, Some(l1.reader()), (7, 2))
        };
        let seen = |turn| serde_json::from_str::<serde_json::Value>(&jury(turn).body).unwrap();
        // The draw is that of turns 7080 to 7139.
        let early = seen(7079);
        assert_eq!(
            (&early["random"], &early["seats"]),
            (&json!(null), &json!([]))
        );
        let first = seen(7080);
        assert_eq!(
            (&first["period"], &first["random"], &first["pay"]),
            (&json!("118"), &json!("12"), &json!("70"))
        );
        let seat = |n: &str, vote| json!({"seat": n, "place": "0", "juror": "5", "vote": vote});
        let none = json!(null);
        assert_eq!(
            first["seats"],
            json!([seat("0", &none), seat("1", &none), seat("2", &none)])
        );
        writer
            .put(&ballot_key((7, 2), 5), &encode_side(Side::Payee))
            .unwrap();
        assert_eq!(seen(7080)["seats"][0], seat("0", &json!("payee")));
        assert_eq!(seen(8759)["seats"].as_array().unwrap().len(), 3);
        assert_eq!(seen(8760)["seats"].as_array().unwrap().len(), 4);
        // Ten days after the case began, the fallback applies.
        assert_eq!(jury(9400).status, 404);
        assert_eq!(jury_view(&reads, None, (7, 2)).status, 404);
        // Whoever joined too late, or has a part in the deal, does not sit.
        for place in [
            Place { since: 81, ..PLACE },
            Place { actor: 9, ..PLACE },
            Place {
                removed: Some(6799),
                ..PLACE
            },
        ] {
            writer.put(&place_key(4, 0), &encode_place(&place)).unwrap();
            assert_eq!(seen(7080)["seats"][0]["juror"], none);
        }
        assert_eq!(jury_view(&reads, None, (7, 2)).status, 503);
    }

    #[test]
    fn a_pool_and_a_place_render_the_contract_shapes() {
        let pool = JuryPool {
            keeper: 7,
            places: 1,
            resource: 1,
            max_deal: 5000,
        };
        let (_dir, _writer, reads) = index(&[
            (&jury_pool_key(4), &encode_jury_pool(&pool)),
            (&jury_pool_key(5), &[1]),
            (&place_key(4, 0), &encode_place(&PLACE)),
        ]);
        assert_eq!(
            body(&jury_pool_view(&reads, 4)),
            json!({
                "pool": "4", "keeper": "7", "places": "1", "resource": "1",
                "largestDeal": "5000",
                "seq": "42", "finalSeq": "42", "confirming": false,
            })
        );
        assert_eq!(
            body(&place_view(&reads, 4, 0)),
            json!({
                "pool": "4", "place": "0", "juror": "5", "since": "0", "left": null,
                "removed": null,
                "seq": "42", "finalSeq": "42", "confirming": false,
            })
        );
        assert_eq!(jury_pool_view(&reads, 5).status, 500);
        assert_eq!(jury_pool_view(&reads, 6).status, 404);
        assert_eq!(place_view(&reads, 4, 1).status, 404);
    }
}
