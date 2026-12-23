// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Commitments and openings against `rust_eth_kzg`, a second prover and
//! verifier with its own copy of the trusted setup.

use knomosis_blob::{pack, BlobProver, ProofError, BLOB_BYTES};
use rust_eth_kzg::DASContext;

/// A blob with content in every element.
fn full_blob() -> Vec<u8> {
    let mut state = 1_u64;
    let actions: Vec<Vec<u8>> = (0..1024)
        .map(|_| {
            (0..123)
                .map(|_| {
                    state = state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
                    state.to_be_bytes()[0]
                })
                .collect()
        })
        .collect();
    let blobs = pack(&actions).unwrap();
    assert_eq!(blobs.len(), 1);
    blobs[0].bytes.clone()
}

/// Whether an `EIP-2537` point is the point `compressed` names, sign included.
fn same_point(point: &[u8; 128], compressed: &[u8; 48]) -> bool {
    assert_eq!(point[..16], [0; 16]);
    assert_eq!(point[64..80], [0; 16]);
    let bare = [&point[16..64], &point[80..]].concat();
    blst::min_pk::PublicKey::deserialize(&bare)
        .unwrap()
        .compress()
        == *compressed
}

fn as_blob(bytes: &[u8]) -> &[u8; BLOB_BYTES] {
    bytes.try_into().unwrap()
}

#[test]
fn two_libraries_agree_on_a_full_blob() {
    let blob = full_blob();
    let prover = BlobProver::new(&blob).unwrap();
    let other = DASContext::default();
    assert_eq!(
        prover.commitment(),
        other.blob_to_kzg_commitment(as_blob(&blob)).unwrap()
    );

    let (cells, proofs) = other.compute_cells_and_kzg_proofs(as_blob(&blob)).unwrap();
    let opening = prover.open_cells(0, 64).unwrap();
    assert!(same_point(&opening.commitment, &prover.commitment()));
    assert_eq!(opening.elements.concat(), blob);
    for cell in 0..64 {
        assert_eq!(cells[cell][..], blob[2048 * cell..2048 * (cell + 1)]);
        assert!(
            same_point(&opening.proofs[cell], &proofs[cell]),
            "cell {cell}"
        );
    }

    // A window is the same thing cut out of the whole.
    let window = prover.open_cells(5, 2).unwrap();
    assert_eq!(window.first_cell, 5);
    assert_eq!(window.elements, opening.elements[320..448]);
    assert_eq!(window.proofs, opening.proofs[5..7]);
}

#[test]
fn an_element_opens_at_its_own_place() {
    let blob = full_blob();
    let prover = BlobProver::new(&blob).unwrap();
    let other = DASContext::default();
    for index in [0, 1, 2, 63, 64, 2047, 2048, 4095] {
        let opening = prover.open_element(index).unwrap();
        assert_eq!(opening.value, blob[32 * index..32 * (index + 1)]);
        let verify = |value| {
            other.verify_kzg_proof(&opening.commitment, opening.point, value, &opening.proof)
        };
        assert!(verify(opening.value).is_ok(), "element {index}");
        let mut wrong = opening.value;
        wrong[31] ^= 1;
        assert!(
            verify(wrong).is_err(),
            "element {index} opened to another value"
        );
        assert_eq!(opening.precompile_input()[..32], prover.versioned_hash());
    }
}

/// An all-zero blob commits to the point at infinity.
#[test]
fn an_empty_blob_opens_like_any_other() {
    let prover = BlobProver::new(&vec![0; BLOB_BYTES]).unwrap();
    assert_eq!(prover.commitment()[0], 0xc0);
    assert_eq!(prover.versioned_hash()[0], 1);
    let opening = prover.open_cells(63, 1).unwrap();
    assert_eq!(opening.commitment, [0; 128]);
    assert_eq!(opening.proofs, [[0; 128]]);
    assert_eq!(prover.open_element(4095).unwrap().value, [0; 32]);
}

#[test]
fn what_is_not_data_is_refused() {
    let prover = BlobProver::new(&vec![0; BLOB_BYTES]).unwrap();
    for (first, count) in [(0, 0), (0, 65), (63, 2), (64, 1), (usize::MAX, 1)] {
        assert!(matches!(
            prover.open_cells(first, count),
            Err(ProofError::OutOfRange { .. })
        ));
    }
    assert!(prover.open_element(4096).is_err());
    assert!(matches!(
        BlobProver::new(&[0; 32]),
        Err(ProofError::BlobSize(32))
    ));
    // An element at or above the scalar order is not a blob.
    let mut blob = vec![0; BLOB_BYTES];
    blob[0] = 0x74;
    assert!(matches!(BlobProver::new(&blob), Err(ProofError::Kzg(_))));
}
