// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Writes `blob_cells.json`, the openings that `BlobActionSource.t.sol` and
//! `ElementOpening.t.sol` check on the precompiles, and fails if the committed file is another one.
//! `KNOMOSIS_WRITE_FIXTURES=1` writes it.

use crypto_bigint::{NonZero, U256};
use knomosis_blob::{BlobProver, BLOB_BYTES};
use serde_json::{json, Value};

const PATH: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../solidity/test/CrossCheck/fixtures/blob_cells.json"
);
const ELEMENTS: usize = BLOB_BYTES / 32;

type Element = [u8; 32];

/// An element with nothing above its last 8 bytes.
fn small(value: u64) -> Element {
    let mut out = [0; 32];
    out[24..].copy_from_slice(&value.to_be_bytes());
    out
}

/// Elements that fill a scalar but for its top byte, from a small generator.
fn mixed() -> Vec<Element> {
    let mut state = 7_u64;
    (0..ELEMENTS)
        .map(|_| {
            let mut out = [0; 32];
            for byte in &mut out[1..] {
                state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
                *byte = state.to_be_bytes()[0];
            }
            out
        })
        .collect()
}

/// The blob of the polynomial `X^degree`: its value at an element is that
/// element's point to the power `degree`, and the points are the powers of
/// one root of unity.
fn monomial(degree: usize) -> Vec<Element> {
    let order = NonZero::new(U256::from_be_hex(
        "73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001",
    ))
    .unwrap();
    // The bits of an element's index, reversed, are the exponent.
    let exponent = |i: usize| i.reverse_bits() >> (usize::BITS - 12);
    let zero = BlobProver::new(&vec![0; BLOB_BYTES]).unwrap();
    let root = U256::from_be_slice(&zero.open_element(exponent(1)).unwrap().point);
    let mut powers = vec![U256::ONE];
    for i in 1..ELEMENTS {
        powers.push(powers[i - 1].mul_mod(&root, &order));
    }
    (0..ELEMENTS)
        .map(|i| {
            let value = powers[exponent(i) * degree % ELEMENTS].to_be_bytes();
            value.as_ref().try_into().unwrap()
        })
        .collect()
}

fn hex_of(bytes: &[u8]) -> String {
    format!("0x{}", hex::encode(bytes))
}

fn case(name: &str, blob: &[Element], windows: &[(usize, usize)]) -> Vec<Value> {
    let prover = BlobProver::new(&blob.concat()).unwrap();
    windows
        .iter()
        .map(|&(first, count)| {
            let opening = prover.open_cells(first, count).unwrap();
            json!({
                "name": name,
                "versionedHash": hex_of(&prover.versioned_hash()),
                "firstCell": first,
                "cells": count,
                "opening": hex_of(&opening.to_bytes()),
            })
        })
        .collect()
}

/// Single elements, as L1 takes them: without the hash and the point.
fn elements(name: &str, blob: &[Element], indices: &[usize]) -> Vec<Value> {
    let prover = BlobProver::new(&blob.concat()).unwrap();
    indices
        .iter()
        .map(|&index| {
            let opening = prover.open_element(index).unwrap();
            json!({
                "name": name,
                "versionedHash": hex_of(&prover.versioned_hash()),
                "index": index,
                "element": hex_of(&blob[index]),
                "opening": hex_of(&opening.precompile_input()[64..]),
            })
        })
        .collect()
}

/// The powers of tau below 64 in G1.  A power is the commitment to its
/// monomial, so they come out of the library without reading its file.
fn setup() -> Vec<u8> {
    let mut points = Vec::new();
    for degree in 0..64 {
        let prover = BlobProver::new(&monomial(degree).concat()).unwrap();
        points.extend(prover.open_cells(0, 1).unwrap().commitment);
    }
    points
}

#[test]
fn the_openings_l1_checks_are_these() {
    let mut cases = case(
        "mixed",
        &mixed(),
        &[(0, 1), (0, 2), (5, 2), (62, 2), (17, 4), (56, 8)],
    );
    cases.extend(case("zero", &vec![[0; 32]; ELEMENTS], &[(0, 1), (30, 2)]));
    cases.extend(case(
        "constant",
        &vec![small(9); ELEMENTS],
        &[(0, 2), (63, 1)],
    ));
    // Below degree 64 a cell's quotient is zero.  At 64 it is 1, and the
    // check compares the G1 and the G2 power of tau.
    cases.extend(case("degree 63", &monomial(63), &[(9, 2)]));
    cases.extend(case("degree 64", &monomial(64), &[(9, 2)]));
    let mut singles = elements("mixed", &mixed(), &[0, 1, 60, 2049, 4095]);
    singles.extend(elements("zero", &vec![[0; 32]; ELEMENTS], &[3]));
    let fixture = json!({
        "identifier": "knomosis-blob/cells/v1",
        "setup": hex_of(&setup()),
        "cases": cases,
        "elements": singles,
    });
    let text = serde_json::to_string_pretty(&fixture).unwrap() + "\n";
    if std::env::var_os("KNOMOSIS_WRITE_FIXTURES").is_some() {
        std::fs::write(PATH, &text).unwrap();
    }
    let committed = std::fs::read_to_string(PATH).unwrap_or_default();
    assert!(
        committed == text,
        "blob_cells.json is stale; run with KNOMOSIS_WRITE_FIXTURES=1"
    );
}
