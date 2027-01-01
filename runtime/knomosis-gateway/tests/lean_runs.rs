// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The runs of the kernel in `ledger_runs.json`
//! (`LegalKernel/Test/Bridge/CrossCheck/LedgerRuns.lean`) go through the
//! index.  It holds each cell as the kernel sent it, and the gateway reads
//! every record: its own encoder gives the same bytes back.  What a view adds
//! to the records is the kernel's too: the pay, the places drawn and the
//! payouts of the deals in the run are what [`Deal`] says, and a settlement
//! pays what [`Round`] says.

use std::collections::{BTreeMap, BTreeSet};

use knomosis_gateway::ledger::codec::{
    decode_agent, decode_allowance, decode_deal, decode_event, decode_jury_pool, decode_place,
    decode_pool, decode_proposal, decode_room, decode_round, decode_shares, decode_side,
    encode_agent, encode_allowance, encode_deal, encode_jury_pool, encode_place, encode_pool,
    encode_proposal, encode_room, encode_round, encode_shares, encode_side,
};
use knomosis_gateway::ledger::deal::{Deal, DealAction, Payout};
use knomosis_gateway::ledger::event::{ActorId, Event};
use knomosis_gateway::ledger::swap::{Round, SwapAction};
use knomosis_gateway::ledger::turn_of;
use knomosis_indexer::cells::{
    deal_key, decode_amount, encode_amount, order_key, put_cell, round_key,
};
use knomosis_indexer::indexer::Indexer;
use knomosis_storage::sqlite::SqliteStorage;
use knomosis_storage::storage::Storage;
use serde::Deserialize;

/// The key and the value of each cell.
type Cells = Vec<(String, String)>;

#[derive(Deserialize)]
struct Step {
    seq: u64,
    events: Vec<String>,
    cells: Cells,
}

#[derive(Deserialize)]
struct Run {
    start: Cells,
    steps: Vec<Step>,
}

#[derive(Deserialize)]
struct Fixture {
    identifier: String,
    #[serde(flatten)]
    runs: BTreeMap<String, Run>,
}

fn bytes(hex_string: &str) -> Vec<u8> {
    hex::decode(hex_string.strip_prefix("0x").unwrap()).unwrap()
}

/// The bytes of the cells as the kernel sends them, the key first.
fn sent(cells: &Cells) -> Vec<Vec<u8>> {
    let cell = |(key, value): &(String, String)| [bytes(key), bytes(value)].concat();
    cells.iter().map(cell).collect()
}

/// Where the index has a cell: the kernel's key is a kind and two 32-byte
/// numbers, and the index's has the second one first, without their zeros.
fn place(cell: &[u8]) -> Vec<u8> {
    [b"s/", &cell[..1], &cell[57..65], &cell[17..33]].concat()
}

/// The gateway's own bytes for what it reads in a cell, or `None` for a kind
/// that is one number or that nothing shows.
fn written_again(kind: u8, value: &[u8]) -> Option<Vec<u8>> {
    Some(match kind {
        0 | 21 => encode_amount(decode_amount(value).unwrap()),
        15 => encode_room(&decode_room(value).unwrap()),
        17 => encode_proposal(&decode_proposal(value).unwrap()),
        19 => encode_pool(&decode_pool(value).unwrap()),
        20 => encode_round(&decode_round(value).unwrap()),
        22 => encode_jury_pool(&decode_jury_pool(value).unwrap()),
        23 => encode_place(&decode_place(value).unwrap()),
        25 => encode_deal(&decode_deal(value).unwrap()),
        26 => encode_side(decode_side(value).unwrap()),
        27 => encode_agent(&decode_agent(value).unwrap()),
        28 => encode_allowance(&decode_allowance(value).unwrap()),
        29 => encode_shares(&decode_shares(value).unwrap()),
        _ => return None,
    })
}

/// What the action names of the deal it is about is what our rules say.
fn follows_the_rules(
    storage: &SqliteStorage,
    now: u64,
    signer: ActorId,
    action: &DealAction,
) -> bool {
    let held =
        |deal| -> Deal { decode_deal(&storage.get(&deal_key(deal)).unwrap().unwrap()).unwrap() };
    match *action {
        DealAction::Ballot {
            deal,
            on_appeal,
            seat,
            place,
            period,
            random,
            pay,
            ..
        } => {
            let d = held(deal);
            let (sits_on_appeal, round) = d.jury().unwrap();
            assert_eq!(sits_on_appeal, on_appeal);
            assert_eq!(pay, d.juror_pay(on_appeal).into());
            assert_eq!(period, round.draw_period());
            assert!(seat < round.seats(on_appeal, now));
            assert_eq!(d.drawn(random, deal.1, on_appeal, seat), Some(place));
        }
        DealAction::Appeal { deal, bond, .. } => assert_eq!(bond, held(deal).bond().into()),
        DealAction::Close {
            deal,
            appellant,
            to_payer,
            to_payee,
            to_appellant,
            ..
        } => {
            let d = held(deal);
            assert_eq!(appellant, d.appellant());
            let gave_up = || d.side_of(signer).and_then(|side| d.give_up(side));
            let outcome = d.outcome(now).or_else(gave_up).unwrap();
            let Payout {
                to_payer: x,
                to_payee: y,
                to_appellant: z,
            } = d.payout(&outcome);
            assert_eq!(
                [to_payer, to_payee, to_appellant],
                [x, y, z].map(Into::into)
            );
        }
        _ => return false,
    }
    true
}

/// A settlement pays what the order gets at the price of its round.
fn pays_the_price(storage: &SqliteStorage, action: &SwapAction) -> bool {
    let SwapAction::Settle {
        round,
        from_resource,
        account,
        amount_out,
    } = *action
    else {
        return false;
    };
    let held = |key: &[u8]| storage.get(key).unwrap().unwrap();
    let amount = decode_amount(&held(&order_key(account, round, from_resource))).unwrap();
    let round: Round = decode_round(&held(&round_key(round))).unwrap().round;
    assert_eq!(round.out(from_resource, amount), Some(amount_out));
    true
}

#[test]
fn the_index_holds_what_the_kernel_sends_and_the_gateway_reads_it() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../solidity/test/CrossCheck/fixtures/ledger_runs.json"
    );
    let fixture: Fixture = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    assert_eq!(fixture.identifier, "knomosis/ledger-runs/v1");
    let (mut kinds, mut deals, mut settled) = (BTreeSet::new(), 0, 0);
    for (name, run) in &fixture.runs {
        let storage = SqliteStorage::open_in_memory().unwrap();
        let mut indexer = Indexer::open(&storage).unwrap();
        let mut records = BTreeMap::new();
        let mut tx = storage.transaction().unwrap();
        for cell in sent(&run.start) {
            put_cell(&mut *tx, &cell).unwrap();
            records.insert(place(&cell), cell[65..].to_vec());
        }
        tx.commit().unwrap();
        for step in &run.steps {
            let events: Vec<_> = step.events.iter().map(|event| bytes(event)).collect();
            for event in &events {
                match decode_event(event).unwrap() {
                    Event::Deal { signer, action } => {
                        let now = turn_of(step.seq);
                        deals += u32::from(follows_the_rules(&storage, now, signer, &action));
                    }
                    Event::Swap { action, .. } => {
                        settled += u32::from(pays_the_price(&storage, &action));
                    }
                    _ => {}
                }
            }
            let cells = sent(&step.cells);
            indexer.apply_entry(step.seq, &events, &cells).unwrap();
            for cell in &cells {
                records.insert(place(cell), cell[65..].to_vec());
            }
            // What this action did not change is as it was.
            for (key, expected) in &records {
                let held = storage.get(key).unwrap().unwrap_or_default();
                assert_eq!(&held, expected, "{name}, seq {}, {key:?}", step.seq);
                let again = (!held.is_empty()).then(|| written_again(key[2], &held));
                if let Some(again) = again.flatten() {
                    assert_eq!(again, held, "{name}, seq {}, {key:?}", step.seq);
                    kinds.insert(key[2]);
                }
            }
        }
    }
    let read = [0, 15, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29];
    assert!(kinds.iter().eq(&read), "records of the kinds {kinds:?}");
    assert!(deals > 10 && settled > 1, "{deals} deals, {settled} swaps");
}
