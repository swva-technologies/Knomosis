// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The writer against Lean's bytes.
//!
//! `blob_slots.json` (`LegalKernel/Test/Bridge/CrossCheck/BlobSlots.lean`)
//! holds signed actions of every live kind in the kernel's encoding, the
//! short form Lean gives each, and the row of slots Lean lays them all out
//! in.

use knomosis_blob::{pack, post_signed_action, to_slots, PostError, ELEMENTS_PER_SLOT, SLOT_BYTES};
use serde::Deserialize;

const CORPUS: &str = include_str!("../../../solidity/test/CrossCheck/fixtures/blob_slots.json");

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Corpus {
    identifier: String,
    rows: Vec<Row>,
    slots_hex: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Row {
    kind: u8,
    signed_action_hex: String,
    posted_hex: String,
}

fn bytes(hex_string: &str) -> Vec<u8> {
    hex::decode(hex_string.strip_prefix("0x").expect("0x prefix")).expect("hex")
}

fn corpus() -> Corpus {
    let corpus: Corpus = serde_json::from_str(CORPUS).expect("corpus");
    assert_eq!(corpus.identifier, "knomosis-blob/slots/v1");
    corpus
}

#[test]
fn every_short_form_is_leans() {
    let corpus = corpus();
    let mut kinds: Vec<u8> = corpus.rows.iter().map(|r| r.kind).collect();
    kinds.dedup();
    assert_eq!(
        kinds,
        [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31]
    );
    for (i, row) in corpus.rows.iter().enumerate() {
        let posted = post_signed_action(&bytes(&row.signed_action_hex)).expect("short form");
        assert_eq!(posted, bytes(&row.posted_hex), "row {i}, kind {}", row.kind);
    }
}

#[test]
fn the_packed_row_is_leans() {
    let corpus = corpus();
    let actions: Vec<Vec<u8>> = corpus.rows.iter().map(|r| bytes(&r.posted_hex)).collect();
    let blobs = pack(&actions).expect("layout");
    let [blob] = &blobs[..] else {
        panic!("the corpus fits one blob")
    };
    let slots = bytes(&corpus.slots_hex);
    assert_eq!(slots.len(), blob.used * SLOT_BYTES);
    let expected: Vec<u8> = slots
        .chunks(SLOT_BYTES / ELEMENTS_PER_SLOT)
        .flat_map(|content| std::iter::once(0).chain(content.iter().copied()))
        .collect();
    let (written, empty) = blob.bytes.split_at(expected.len());
    assert_eq!(written, expected);
    assert!(empty.iter().all(|b| *b == 0));

    let mut next = 0;
    for (action, start) in actions.iter().zip(&blob.starts) {
        assert_eq!(*start, next);
        next += to_slots(action).unwrap().len();
    }
}

#[test]
fn anything_but_the_kernels_encoding_is_refused() {
    for row in corpus().rows {
        let good = bytes(&row.signed_action_hex);
        for cut in 1..=10 {
            let short = &good[..good.len() - cut];
            assert_eq!(post_signed_action(short), Err(PostError::Malformed));
        }
        // A policy runs to the trailer, so a byte before that is the policy's.
        if row.kind != 15 {
            let mut long = good.clone();
            long.insert(good.len() - 92, 0);
            assert_eq!(post_signed_action(&long), Err(PostError::Malformed));
        }
        let mut retired = good.clone();
        retired[1] = 21;
        assert_eq!(
            post_signed_action(&retired),
            Err(PostError::UnknownKind(21))
        );
    }
    assert_eq!(post_signed_action(&[]), Err(PostError::Malformed));
}
