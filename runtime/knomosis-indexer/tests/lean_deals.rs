// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The indexer's deals are the kernel's: replaying the events of the run in
//! `deal_records.json`
//! (`LegalKernel/Test/Bridge/CrossCheck/DealRecords.lean`) leaves the bytes
//! the kernel holds for the jury pools, the places, the deals and the ballots
//! after every action.  And its rules are the kernel's: the pay, the places
//! drawn and the payouts in the run's actions are what [`Deal`] says.

use std::collections::HashMap;

use knomosis_indexer::deal::{Deal, DealAction, Payout};
use knomosis_indexer::deal_view::{ballot_key, deal_count_key, deal_key, jury_pool_key, place_key};
use knomosis_indexer::decoder::{decode_deal, decode_event};
use knomosis_indexer::event::{ActorId, Event};
use knomosis_indexer::indexer::Indexer;
use knomosis_indexer::room_view::turn_of;
use knomosis_storage::sqlite::SqliteStorage;
use knomosis_storage::storage::Storage;
use serde::Deserialize;

#[derive(Deserialize)]
struct Step {
    seq: u64,
    events: Vec<String>,
    /// The cells the action wrote: the kernel's key, and the bytes, which are
    /// empty where a record is gone.
    cells: Vec<(String, String)>,
}

#[derive(Deserialize)]
struct Fixture {
    identifier: String,
    steps: Vec<Step>,
}

fn bytes(hex_string: &str) -> Vec<u8> {
    hex::decode(hex_string.strip_prefix("0x").unwrap()).unwrap()
}

/// The indexer's key for the kernel's: a kind and two 32-byte numbers, of
/// which the first can be a pair.
fn key(kernel: &[u8]) -> Vec<u8> {
    let number = |at: usize| u64::from_be_bytes(kernel[at..at + 8].try_into().unwrap());
    let (high, low, second) = (number(17), number(25), number(57));
    match kernel[0] {
        22 => jury_pool_key(low).to_vec(),
        23 => place_key(high, low).to_vec(),
        24 => deal_count_key(low).to_vec(),
        25 => deal_key((high, low)).to_vec(),
        26 => ballot_key((high, low), second).to_vec(),
        kind => panic!("cell kind {kind}"),
    }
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

#[test]
fn replayed_events_leave_the_kernels_records() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../solidity/test/CrossCheck/fixtures/deal_records.json"
    );
    let fixture: Fixture = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    assert_eq!(fixture.identifier, "knomosis/deal-records/v1");

    let storage = SqliteStorage::open_in_memory().unwrap();
    let mut indexer = Indexer::open(&storage).unwrap();
    let mut records: HashMap<Vec<u8>, Vec<u8>> = HashMap::new();
    let mut checked = 0;
    for step in &fixture.steps {
        let events: Vec<_> = step
            .events
            .iter()
            .map(|event| decode_event(&bytes(event)).unwrap())
            .collect();
        for event in &events {
            if let Event::Deal { signer, action } = event {
                checked += u32::from(follows_the_rules(
                    &storage,
                    turn_of(step.seq),
                    *signer,
                    action,
                ));
            }
        }
        indexer.apply_batch(step.seq, &events).unwrap();
        for (cell, value) in &step.cells {
            records.insert(key(&bytes(cell)), bytes(value));
        }
        // What this action did not write is as it was.
        for (key, expected) in &records {
            let held = storage.get(key).unwrap().unwrap_or_default();
            assert_eq!(&held, expected, "seq {}, {key:?}", step.seq);
        }
    }
    assert!(checked > 10, "{checked} actions to check the rules on");
}
