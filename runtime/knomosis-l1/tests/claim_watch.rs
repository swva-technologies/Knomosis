// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The watcher says of every claim what Lean's `watch` does, for the claims
//! of `claim_watch.json` (`LegalKernel/Test/Bridge/CrossCheck/ClaimWatch.lean`).

#![cfg(unix)]

use std::path::Path;

use knomosis_l1::claims::{Claim, Segment};
use knomosis_l1::inbox::Word;
use knomosis_l1::watcher::{judge, Falsehood, Truth};
use serde_json::Value;

/// Field elements in a blob.
const BLOB_ELEMENTS: usize = 4096;

/// A number in hex, as a word.
fn root(value: &Value) -> Word {
    let mut word = [0; 32];
    hex::decode_to_slice(format!("{:0>64}", value.as_str().unwrap()), &mut word).unwrap();
    word
}

fn roots(value: &Value) -> Vec<Word> {
    value.as_array().unwrap().iter().map(root).collect()
}

fn number(value: &Value) -> u64 {
    value.as_u64().unwrap()
}

#[test]
fn verdicts_are_leans() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../solidity/test/CrossCheck/fixtures/claim_watch.json");
    let json: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    assert_eq!(json["identifier"], "knomosis-claim-watch/v1");
    // What a blob holds where nobody wrote a root.
    let mut blank = [0; 32];
    blank[0] = 1;
    for (i, row) in json["rows"].as_array().unwrap().iter().enumerate() {
        // The roots of each turn: the one before it and those after its
        // segments.
        let elements = roots(&row["trueElements"]);
        let mut before = root(&row["trueStart"]);
        let mut turns = Vec::new();
        for (turn, segments) in (0..).zip(row["segments"].as_array().unwrap()) {
            let segments = u32::try_from(number(segments)).unwrap();
            let after = |index| elements[Segment { turn, index }.place()];
            let of_turn: Vec<Word> = std::iter::once(before)
                .chain((0..segments).map(after))
                .collect();
            before = *of_turn.last().unwrap();
            turns.push((segments, of_turn));
        }
        let truth = Truth::new(&turns).unwrap();

        let claim = Claim {
            bond: 1,
            period: number(&row["period"]),
            start: root(&row["start"]),
            blobs: Vec::new(),
            oldest: 0,
            since: number(&row["complete"]),
            time: 0,
        };
        let written = roots(&row["elements"]);
        let length = usize::try_from(number(&row["blobs"])).unwrap() * BLOB_ELEMENTS;
        let element = |place| {
            let written = written.get(place).copied().unwrap_or(blank);
            (place < length).then_some(written)
        };
        let settled = roots(&row["settled"]).first().copied();
        let marker = number(&row["marker"]);
        let falsehood = judge(
            &claim,
            marker,
            settled,
            truth.start,
            truth.first_false(element),
        );
        let verdict = match falsehood {
            None => vec![],
            Some(Falsehood::Start) => vec![0],
            Some(Falsehood::After(at)) => vec![1, at.turn, at.index],
        };
        assert_eq!(serde_json::json!(verdict), row["verdict"], "row {i}");
    }
}
