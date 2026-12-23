// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The Rust L1-event translator against Lean's `Bridge.ingest` (plan MX.4).
//!
//! `l1_ingest.json` (`LegalKernel/Test/Bridge/CrossCheck/Ingest.lean`)
//! holds runs of generated L1 events with what Lean emitted for each and
//! what its address book held afterwards.  Each run is replayed here from
//! an empty book.

use std::path::Path;

use knomosis_l1_ingest::action::EthAddress;
use knomosis_l1_ingest::address_book::AddressBook;
use knomosis_l1_ingest::encoding::encode_action;
use knomosis_l1_ingest::events::IngestedEvent;
use knomosis_l1_ingest::translation::{commit_assignment, preview_ingest, Translated};
use serde::Deserialize;

const CORPUS: &str = "../../solidity/test/CrossCheck/fixtures/l1_ingest.json";
const EXPECTED_IDENTIFIER: &str = "knomosis-l1-ingest/translation/v1";

#[derive(Deserialize)]
struct Corpus {
    identifier: String,
    runs: Vec<Run>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Run {
    start_nonce: u64,
    steps: Vec<Step>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Step {
    #[serde(flatten)]
    event: Event,
    emitted: Vec<Emitted>,
    assigned: Vec<u64>,
    next_actor_id: u64,
}

#[derive(Deserialize)]
#[serde(
    tag = "event",
    rename_all = "camelCase",
    rename_all_fields = "camelCase"
)]
enum Event {
    IdentityRegistered {
        address_hex: String,
        pubkey_hex: String,
    },
    IdentityRevoked {
        address_hex: String,
    },
    DepositInitiated {
        address_hex: String,
        resource: u64,
        amount: String,
        receipt_hash_hex: String,
    },
}

#[derive(Debug, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Emitted {
    cbe_action_hex: String,
    signer: u64,
    nonce: u64,
}

fn bytes(hex_string: &str) -> Vec<u8> {
    hex::decode(hex_string.strip_prefix("0x").expect("0x prefix")).expect("hex")
}

fn address(hex_string: &str) -> EthAddress {
    EthAddress::from_bytes(&bytes(hex_string)).expect("20-byte address")
}

/// The event as the log decoder would deliver it.  The transaction's
/// coordinates do not reach the translation.
fn event(event: &Event) -> (EthAddress, IngestedEvent) {
    let (block_number, tx_hash, log_index) = (1, [0u8; 32], 0);
    match event {
        Event::IdentityRegistered {
            address_hex,
            pubkey_hex,
        } => {
            let actor = address(address_hex);
            let event = IngestedEvent::RegisteredEcdsa {
                actor,
                pubkey: bytes(pubkey_hex),
                block_number,
                tx_hash,
                log_index,
            };
            (actor, event)
        }
        Event::IdentityRevoked { address_hex } => {
            let actor = address(address_hex);
            let event = IngestedEvent::Revoked {
                actor,
                block_number,
                tx_hash,
                log_index,
            };
            (actor, event)
        }
        Event::DepositInitiated {
            address_hex,
            resource,
            amount,
            receipt_hash_hex,
        } => {
            let depositor = address(address_hex);
            let amount: knomosis_amount::Amount = amount.parse().expect("amount");
            let event = IngestedEvent::DepositInitiated {
                depositor,
                resource_id: *resource,
                token: EthAddress::from_bytes(&[0; 20]).unwrap(),
                amount: amount.to_be_bytes(),
                depositor_nonce: 0,
                receipt_hash: bytes(receipt_hash_hex).try_into().expect("32-byte hash"),
                block_number,
                tx_hash,
                log_index,
            };
            (depositor, event)
        }
    }
}

#[test]
fn every_run_translates_as_lean_does() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(CORPUS);
    let corpus: Corpus =
        serde_json::from_str(&std::fs::read_to_string(path).expect("corpus")).expect("schema");
    assert_eq!(corpus.identifier, EXPECTED_IDENTIFIER);
    assert!(!corpus.runs.is_empty());

    for (r, run) in corpus.runs.iter().enumerate() {
        let mut book = AddressBook::new();
        let mut nonce = u128::from(run.start_nonce);
        for (i, step) in run.steps.iter().enumerate() {
            let (addr, l1_event) = event(&step.event);
            let translated = match preview_ingest(&book, &l1_event, nonce) {
                Translated::NoAction => None,
                Translated::Emit(action) => Some(action),
                Translated::EmitWithAssignment {
                    action,
                    address,
                    new_actor_id,
                } => {
                    commit_assignment(&mut book, &address, new_actor_id).unwrap();
                    Some(action)
                }
            };
            let emitted: Vec<Emitted> = translated
                .into_iter()
                .map(|u| Emitted {
                    cbe_action_hex: format!("0x{}", hex::encode(encode_action(&u.action).unwrap())),
                    signer: u.signer,
                    nonce: u.nonce.try_into().unwrap(),
                })
                .collect();
            nonce += emitted.len() as u128;
            assert_eq!(emitted, step.emitted, "run {r} step {i}: emitted action");
            assert_eq!(
                book.lookup(&addr).into_iter().collect::<Vec<_>>(),
                step.assigned,
                "run {r} step {i}: assigned actor"
            );
            assert_eq!(
                book.next_actor_id(),
                step.next_actor_id,
                "run {r} step {i}: next actor"
            );
        }
    }
}
