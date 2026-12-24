// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The indexer's swap rounds are the kernel's: replaying the events of the
//! run in `swap_records.json`
//! (`LegalKernel/Test/Bridge/CrossCheck/SwapRecords.lean`) leaves the bytes
//! the kernel holds for the pool, the rounds and the orders after every
//! action.

use knomosis_indexer::decoder::decode_event;
use knomosis_indexer::indexer::Indexer;
use knomosis_indexer::swap_view::{order_key, round_key, POOL_KEY};
use knomosis_storage::sqlite::SqliteStorage;
use knomosis_storage::storage::Storage;
use serde::Deserialize;

#[derive(Deserialize)]
struct Step {
    seq: u64,
    events: Vec<String>,
    /// Empty where the kernel holds no record.
    cells: Vec<String>,
}

#[derive(Deserialize)]
struct Fixture {
    identifier: String,
    steps: Vec<Step>,
}

fn bytes(hex_string: &str) -> Vec<u8> {
    hex::decode(hex_string.strip_prefix("0x").unwrap()).unwrap()
}

#[test]
fn replayed_events_leave_the_kernels_records() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../solidity/test/CrossCheck/fixtures/swap_records.json"
    );
    let fixture: Fixture = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    assert_eq!(fixture.identifier, "knomosis/swap-records/v1");
    // The fixture's `cells`, in its order.
    let keys = [
        POOL_KEY.to_vec(),
        round_key(1).to_vec(),
        round_key(2).to_vec(),
        round_key(5).to_vec(),
        order_key(7, 1, 0).to_vec(),
        order_key(8, 1, 1).to_vec(),
        order_key(7, 2, 0).to_vec(),
        order_key(7, 5, 0).to_vec(),
    ];

    let storage = SqliteStorage::open_in_memory().unwrap();
    let mut indexer = Indexer::open(&storage).unwrap();
    for step in &fixture.steps {
        let events: Vec<_> = step
            .events
            .iter()
            .map(|event| decode_event(&bytes(event)).unwrap())
            .collect();
        indexer.apply_batch(step.seq, &events).unwrap();
        assert_eq!(step.cells.len(), keys.len());
        for (key, expected) in keys.iter().zip(&step.cells) {
            let held = storage.get(key).unwrap().unwrap_or_default();
            assert_eq!(held, bytes(expected), "seq {}, {key:?}", step.seq);
        }
    }
    assert_eq!(fixture.steps.len(), 10);
}
