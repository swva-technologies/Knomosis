// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The strict verifier against Project Wycheproof's published vectors.
//!
//! `runtime/tests/cross-stack/ecdsa_secp256k1_sha256_p1363_test.json` is
//! the upstream file, unchanged: ECDSA over secp256k1 with SHA-256 and
//! `r || s` signatures, chosen to catch implementation mistakes
//! (out-of-range and zero components, point-at-infinity sums, wrong
//! lengths).  Wycheproof counts a high-s signature as valid; this verifier
//! refuses it (EIP-2), as the L1 does, and that is the only difference
//! allowed.

use k256::ecdsa::{Signature, VerifyingKey};
use k256::elliptic_curve::scalar::IsHigh;
use k256::sha2::{Digest, Sha256};
use knomosis_verify_secp256k1::verify;
use serde::Deserialize;

const VECTORS: &str =
    include_str!("../../tests/cross-stack/ecdsa_secp256k1_sha256_p1363_test.json");

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Vectors {
    number_of_tests: usize,
    test_groups: Vec<Group>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Group {
    public_key: PublicKey,
    sha: String,
    tests: Vec<Case>,
}

#[derive(Deserialize)]
struct PublicKey {
    uncompressed: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Case {
    tc_id: u32,
    comment: String,
    msg: String,
    sig: String,
    result: String,
}

fn is_high_s(sig: &[u8]) -> bool {
    Signature::from_slice(sig).is_ok_and(|s| s.s().is_high().into())
}

#[test]
fn wycheproof_verdicts_match() {
    let vectors: Vectors = serde_json::from_str(VECTORS).expect("vectors");
    let (mut total, mut accepted, mut high_s) = (0, 0, 0);
    for group in &vectors.test_groups {
        assert_eq!(group.sha, "SHA-256");
        let point = hex::decode(&group.public_key.uncompressed).expect("hex");
        let key = VerifyingKey::from_sec1_bytes(&point).expect("a point on the curve");
        let pk = key.to_sec1_point(true);
        for case in &group.tests {
            let digest = Sha256::digest(hex::decode(&case.msg).expect("hex"));
            let sig = hex::decode(&case.sig).expect("hex");
            let valid = match case.result.as_str() {
                "valid" => true,
                "invalid" => false,
                other => panic!("test {}: unknown verdict {other}", case.tc_id),
            };
            let refused_as_high_s = valid && is_high_s(&sig);
            assert_eq!(
                verify(pk.as_bytes(), &digest, &sig),
                valid && !refused_as_high_s,
                "test {}: {}",
                case.tc_id,
                case.comment
            );
            total += 1;
            accepted += usize::from(valid && !refused_as_high_s);
            high_s += usize::from(refused_as_high_s);
        }
    }
    assert_eq!(total, vectors.number_of_tests);
    assert!(accepted > 0 && high_s > 0);
}
