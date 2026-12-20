// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Cross-stack differential for the policy-table codec (plan PT.3).
//!
//! Loads the Lean-authored `policy_table.json`
//! (`LegalKernel/Test/Bridge/CrossCheck/PolicyTable.lean`) and checks,
//! for every canonical table, that the Rust encoder reproduces Lean's
//! bytes, that the Rust decoder reads them back to the same table, and
//! (on a keccak-linked corpus) that the hash matches; and that every
//! byte string Lean refuses, Rust refuses too.
//!
//! The corpus is hash-dependent, so it is authored by
//! `./scripts/verify_keccak_crossstack.sh`.  Absent locally, the test
//! skips; absent under CI, it fails.

use std::path::PathBuf;
use std::str::FromStr;

use knomosis_amount::Amount;
use knomosis_l1_ingest::policy_table::{
    decode, hash_encoding, KindGrant, PolicyRow, PolicyRule, PolicyTable, POLICY_TABLE_DOMAIN,
};
use serde::Deserialize;

const EXPECTED_IDENTIFIER: &str = "knomosis/policy-table/v1";

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Fixture {
    identifier: String,
    is_keccak256_linked: bool,
    #[allow(dead_code)]
    hash_identifier: String,
    domain_hex: String,
    table_count: usize,
    reject_count: usize,
    tables: Vec<TableEntry>,
    rejects: Vec<RejectEntry>,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct TableEntry {
    name: String,
    rows: Vec<RowEntry>,
    default: RuleEntry,
    fault_proof_only: bool,
    encoding_hex: String,
    hash_hex: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RowEntry {
    signer: String,
    rule: RuleEntry,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct RuleEntry {
    grants: Vec<GrantEntry>,
    other_kinds: bool,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct GrantEntry {
    kind: u64,
    resources: Option<Vec<String>>,
    self_bound: bool,
    counterparties: Option<Vec<String>>,
    amount_caps: Vec<CapEntry>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct CapEntry {
    resource: String,
    cap: String,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct RejectEntry {
    reason: String,
    bytes_hex: String,
}

fn load_fixture() -> Option<Fixture> {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let path = manifest
        .parent()?
        .parent()?
        .join("solidity/test/CrossCheck/fixtures/policy_table.json");
    if !path.exists() {
        assert!(
            std::env::var_os("CI").is_none(),
            "policy_table.json is absent under CI; regenerate it with \
             ./scripts/verify_keccak_crossstack.sh"
        );
        return None;
    }
    let bytes = std::fs::read(&path).expect("policy_table.json is readable");
    Some(serde_json::from_slice(&bytes).expect("policy_table.json matches the schema"))
}

fn hex(s: &str) -> Vec<u8> {
    hex::decode(s.strip_prefix("0x").expect("0x-prefixed")).expect("valid hex")
}

fn id(s: &str) -> u64 {
    s.parse().expect("u64 id")
}

fn ids(xs: Option<&Vec<String>>) -> Option<Vec<u64>> {
    xs.map(|xs| xs.iter().map(|x| id(x)).collect())
}

fn rule(e: &RuleEntry) -> PolicyRule {
    PolicyRule {
        grants: e
            .grants
            .iter()
            .map(|g| KindGrant {
                kind: g.kind,
                resources: ids(g.resources.as_ref()),
                self_bound: g.self_bound,
                counterparties: ids(g.counterparties.as_ref()),
                amount_caps: g
                    .amount_caps
                    .iter()
                    .map(|c| {
                        (
                            id(&c.resource),
                            Amount::from_str(&c.cap).expect("decimal cap"),
                        )
                    })
                    .collect(),
            })
            .collect(),
        other_kinds: e.other_kinds,
    }
}

fn table(e: &TableEntry) -> PolicyTable {
    PolicyTable {
        rows: e
            .rows
            .iter()
            .map(|r| PolicyRow {
                signer: id(&r.signer),
                rule: rule(&r.rule),
            })
            .collect(),
        default: rule(&e.default),
        fault_proof_only: e.fault_proof_only,
    }
}

#[test]
fn rust_matches_lean_on_every_canonical_table() {
    let Some(f) = load_fixture() else { return };
    assert_eq!(f.identifier, EXPECTED_IDENTIFIER);
    assert_eq!(hex(&f.domain_hex), POLICY_TABLE_DOMAIN);
    assert!(!f.tables.is_empty());
    assert_eq!(f.tables.len(), f.table_count);
    for e in &f.tables {
        let t = table(e);
        let lean_bytes = hex(&e.encoding_hex);
        assert!(t.is_canonical(), "{}: canonical", e.name);
        assert_eq!(t.encode(), lean_bytes, "{}: encoding", e.name);
        assert_eq!(decode(&lean_bytes).as_ref(), Ok(&t), "{}: decode", e.name);
        if f.is_keccak256_linked {
            assert_eq!(
                hash_encoding(&lean_bytes).to_vec(),
                hex(&e.hash_hex),
                "{}: hash",
                e.name
            );
        }
    }
}

#[test]
fn rust_refuses_everything_lean_refuses() {
    let Some(f) = load_fixture() else { return };
    assert!(!f.rejects.is_empty());
    assert_eq!(f.rejects.len(), f.reject_count);
    for r in &f.rejects {
        assert!(
            decode(&hex(&r.bytes_hex)).is_err(),
            "accepted a reject: {}",
            r.reason
        );
    }
}
