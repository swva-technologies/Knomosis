// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The indexer's event decoder and Lean's accept the same bytes and read the
//! same event in them.  The bytes are the events of the Lean-written corpus
//! with random damage.  The stable-toolchain twin of the
//! `event_decode_lean_differential` fuzz target.

mod lean_decoder;

use std::cell::RefCell;

use lean_decoder::{oracle_path, LeanDecoder};
use proptest::prelude::*;
use proptest::sample::Index;

/// Every event of the corpus, encoded.
fn corpus() -> Vec<Vec<u8>> {
    let fixture =
        include_str!("../../../solidity/test/CrossCheck/fixtures/event_subscribe_cbe.json");
    let fixture: serde_json::Value = serde_json::from_str(fixture).expect("the corpus is JSON");
    let entries = fixture["entries"].as_array().expect("it lists its entries");
    entries
        .iter()
        .map(|entry| {
            let bytes = entry["expectedCbe"].as_str().expect("an entry has bytes");
            hex::decode(bytes.trim_start_matches("0x")).expect("in hex")
        })
        .collect()
}

/// Damage to an encoded event.
#[derive(Clone, Debug)]
enum Damage {
    /// Set one byte.
    Set(Index, u8),
    /// Set the low byte of the constructor tag.
    SetTag(u8),
    /// Cut the bytes from here on.
    Cut(Index),
    /// Put bytes in.
    Insert(Index, Vec<u8>),
}

fn damage() -> impl Strategy<Value = Damage> {
    prop_oneof![
        3 => (any::<Index>(), any::<u8>()).prop_map(|(at, byte)| Damage::Set(at, byte)),
        1 => (0u8..33).prop_map(Damage::SetTag),
        1 => any::<Index>().prop_map(Damage::Cut),
        1 => (any::<Index>(), prop::collection::vec(any::<u8>(), 1..12))
            .prop_map(|(at, bytes)| Damage::Insert(at, bytes)),
    ]
}

fn apply(bytes: &mut Vec<u8>, damage: Damage) {
    match damage {
        Damage::Set(at, byte) if !bytes.is_empty() => {
            let at = at.index(bytes.len());
            bytes[at] = byte;
        }
        Damage::SetTag(tag) if bytes.len() > 1 => bytes[1] = tag,
        Damage::Set(..) | Damage::SetTag(_) => {}
        Damage::Cut(at) => bytes.truncate(at.index(bytes.len() + 1)),
        Damage::Insert(at, new) => {
            let at = at.index(bytes.len() + 1);
            bytes.splice(at..at, new);
        }
    }
}

#[test]
fn both_decoders_read_the_same_events() {
    let path = oracle_path();
    if !path.is_file() {
        assert!(
            std::env::var("KNOMOSIS_REQUIRE_BINARY").as_deref() != Ok("1"),
            "{} does not exist; run `lake build event_decode_oracle`",
            path.display()
        );
        eprintln!("[SKIP] run `lake build event_decode_oracle` to enable this test.");
        return;
    }
    let lean = RefCell::new(LeanDecoder::start(&path));
    let corpus = corpus();
    for event in &corpus {
        lean.borrow_mut().check(event);
    }
    let damaged = (
        prop::sample::select(corpus),
        prop::collection::vec(damage(), 1..4),
    )
        .prop_map(|(mut bytes, damages)| {
            for damage in damages {
                apply(&mut bytes, damage);
            }
            bytes
        });
    proptest!(ProptestConfig::with_cases(4096), |(bytes in damaged)| {
        lean.borrow_mut().check(&bytes);
    });
}
