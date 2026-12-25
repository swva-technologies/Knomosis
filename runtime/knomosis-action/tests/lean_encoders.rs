// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The Rust encoders against the Lean-authored corpus (plan MX.4).
//!
//! `signing_input.json` (`LegalKernel/Test/Bridge/CrossCheck/SigningInput.lean`)
//! holds signed actions of every live kind, hand-written and generated
//! over the whole width of every field.  Each row is rebuilt here from
//! its packed L1 fields alone, and the CBE action, the sign-input and the
//! signed action must equal Lean's bytes.

use std::path::Path;

use knomosis_action::action::{Action, EthAddress, Limits, PublicKey};
use knomosis_action::encoding::{encode_action, encode_signed_action};
use knomosis_action::typed_action::signing_input;
use knomosis_amount::Amount;
use serde::Deserialize;

const CORPUS: &str = "../../solidity/test/CrossCheck/fixtures/signing_input.json";
const EXPECTED_IDENTIFIER: &str = "knomosis-faultproof/signing-input/v4";

/// The kinds no Rust component writes: `declareLocalPolicy`,
/// `reserveSwap`, the six room actions and `sellBudget` are signed by
/// users' own clients.
const NOT_ENCODED_HERE: [u8; 9] = [15, 25, 26, 27, 28, 29, 30, 31, 32];

#[derive(Deserialize)]
struct Corpus {
    header: Header,
    entries: Vec<Row>,
}

#[derive(Deserialize)]
struct Header {
    identifier: String,
    count: usize,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Row {
    category: String,
    kind: u8,
    signer: u64,
    nonce: u64,
    max_charge: u64,
    last_turn: u64,
    relay_only: bool,
    deployment_id_hex: String,
    sig_hex: String,
    fields_hex: String,
    /// Solidity's test builds the wallet's document from it.
    #[serde(rename = "typeString")]
    _type_string: serde::de::IgnoredAny,
    cbe_action_hex: String,
    signing_input_hex: String,
    signed_action_hex: String,
}

fn bytes(hex_string: &str) -> Vec<u8> {
    hex::decode(hex_string.strip_prefix("0x").expect("0x prefix")).expect("hex")
}

/// Reads the packed L1 field layout: identifiers and counters on 8
/// big-endian bytes, amounts on 32.
struct Fields<'a>(&'a [u8]);

impl Fields<'_> {
    fn take<const N: usize>(&mut self) -> [u8; N] {
        let (head, tail) = self.0.split_first_chunk().expect("packed fields too short");
        self.0 = tail;
        *head
    }

    fn id(&mut self) -> u64 {
        u64::from_be_bytes(self.take())
    }

    fn amount(&mut self) -> Amount {
        Amount::from_be_bytes(self.take())
    }

    fn rest(&mut self) -> Vec<u8> {
        std::mem::take(&mut self.0).to_vec()
    }
}

/// The action a row names, or `None` for a kind no Rust component writes.
fn action(kind: u8, fields: &[u8]) -> Option<Action> {
    let mut f = Fields(fields);
    let action = match kind {
        0 => Action::Transfer {
            r: f.id(),
            sender: f.id(),
            receiver: f.id(),
            amount: f.amount(),
        },
        1 => Action::Mint {
            r: f.id(),
            to: f.id(),
            amount: f.amount(),
        },
        2 => Action::Burn {
            r: f.id(),
            from_actor: f.id(),
            amount: f.amount(),
        },
        3 => Action::FreezeResource { r: f.id() },
        4 => Action::ReplaceKey {
            actor: f.id(),
            new_key: PublicKey::from_bytes(&f.rest()),
        },
        5 => Action::Reward {
            r: f.id(),
            to: f.id(),
            amount: f.amount(),
        },
        6 => Action::DistributeOthers {
            r: f.id(),
            excluded: f.id(),
            amount: f.amount(),
        },
        7 => Action::ProportionalDilute {
            r: f.id(),
            excluded: f.id(),
            total_reward: f.amount(),
        },
        12 => Action::RegisterIdentity {
            actor: f.id(),
            pk: PublicKey::from_bytes(&f.rest()),
        },
        13 => Action::Deposit {
            r: f.id(),
            recipient: f.id(),
            amount: f.amount(),
            deposit_id: f.id(),
        },
        14 => Action::Withdraw {
            r: f.id(),
            sender: f.id(),
            amount: f.amount(),
            recipient_l1: EthAddress::from_bytes(&f.take::<20>()).unwrap(),
        },
        16 => Action::RevokeLocalPolicy,
        19 => Action::DepositWithFee {
            recipient: f.id(),
            user_amount: f.amount(),
            pool_amount: f.amount(),
            deposit_id: f.id(),
            seed_amount: f.amount(),
        },
        20 => Action::TopUpActionBudget {
            recipient: f.id(),
            units: f.id(),
        },
        24 => Action::ReclaimAmmReserves {
            r: f.id(),
            amount: f.amount(),
            reserve_actor: f.id(),
            pool_actor: f.id(),
        },
        _ => return None,
    };
    assert!(f.rest().is_empty(), "kind {kind}: packed fields too long");
    Some(action)
}

#[test]
fn every_row_encodes_to_the_lean_bytes() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(CORPUS);
    let corpus: Corpus =
        serde_json::from_str(&std::fs::read_to_string(path).expect("corpus")).expect("schema");
    assert_eq!(corpus.header.identifier, EXPECTED_IDENTIFIER);
    assert_eq!(corpus.header.count, corpus.entries.len());

    let mut compared = 0;
    for row in &corpus.entries {
        let Some(action) = action(row.kind, &bytes(&row.fields_hex)) else {
            assert!(
                NOT_ENCODED_HERE.contains(&row.kind),
                "{}: kind {} has no Rust encoder",
                row.category,
                row.kind
            );
            continue;
        };
        let nonce = u128::from(row.nonce);
        let limits = Limits {
            max_charge: row.max_charge,
            last_turn: row.last_turn,
            relay_only: row.relay_only,
        };
        let sig: [u8; 65] = bytes(&row.sig_hex).try_into().expect("65-byte signature");
        assert_eq!(
            encode_action(&action).unwrap(),
            bytes(&row.cbe_action_hex),
            "{}: action",
            row.category
        );
        assert_eq!(
            signing_input(
                &action,
                row.signer,
                nonce,
                limits,
                &bytes(&row.deployment_id_hex)
            )
            .unwrap()
            .to_vec(),
            bytes(&row.signing_input_hex),
            "{}: sign-input",
            row.category
        );
        assert_eq!(
            encode_signed_action(&action, row.signer, nonce, limits, &sig).unwrap(),
            bytes(&row.signed_action_hex),
            "{}: signed action",
            row.category
        );
        compared += 1;
    }
    assert!(compared >= 100, "only {compared} rows compared");
}
