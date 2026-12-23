// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The indexer's rooms are the kernel's: replaying the events of the run
//! in `room_records.json` (`LegalKernel/Test/Bridge/CrossCheck/RoomRecords.lean`)
//! leaves the bytes the kernel holds for every room and proposal.

use knomosis_indexer::decoder::{decode_event, decode_proposal, decode_room};
use knomosis_indexer::indexer::Indexer;
use knomosis_indexer::room::Outcome;
use knomosis_indexer::room_view::{proposal_key, room_key};
use knomosis_storage::sqlite::SqliteStorage;
use knomosis_storage::storage::Storage;
use serde::Deserialize;

#[derive(Deserialize)]
struct Step {
    seq: u64,
    event: String,
}

#[derive(Deserialize)]
struct Fixture {
    identifier: String,
    steps: Vec<Step>,
    rooms: Vec<String>,
    proposals: Vec<String>,
}

fn bytes(hex_string: &str) -> Vec<u8> {
    hex::decode(hex_string.strip_prefix("0x").unwrap()).unwrap()
}

#[test]
fn replayed_events_leave_the_kernels_records() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../solidity/test/CrossCheck/fixtures/room_records.json"
    );
    let fixture: Fixture = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    assert_eq!(fixture.identifier, "knomosis/room-records/v1");

    let storage = SqliteStorage::open_in_memory().unwrap();
    let mut indexer = Indexer::open(&storage).unwrap();
    for step in &fixture.steps {
        let event = decode_event(&bytes(&step.event)).unwrap();
        indexer.apply_batch(step.seq, &[event]).unwrap();
    }

    for (room, expected) in (1..).zip(&fixture.rooms) {
        let cell = storage.get(&room_key(room)).unwrap().unwrap();
        assert_eq!(
            cell,
            bytes(expected),
            "room {room}: {:?}",
            decode_room(&cell)
        );
    }
    let mut outcomes = Vec::new();
    for (proposal, expected) in (0..).zip(&fixture.proposals) {
        let cell = storage.get(&proposal_key(1, proposal)).unwrap().unwrap();
        let held = decode_proposal(&cell).unwrap();
        assert_eq!(cell, bytes(expected), "proposal {proposal}: {held:?}");
        outcomes.push(held.outcome);
    }
    assert_eq!(
        outcomes,
        [
            Outcome::Enacted,
            Outcome::Enacted,
            Outcome::Enacted,
            Outcome::Cancelled,
            Outcome::Pending
        ]
    );
}
