// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Policy-table codec and hash (remediation plan PT.3).
//!
//! Rust mirror of Lean's `LegalKernel/Encoding/PolicyTable.lean`.  A
//! deployment's authority is a `PolicyTable`; its hash goes into the
//! genesis manifest and, from DG.1, an L1 immutable.  This module
//! decodes exactly the tables Lean's `PolicyTable.decode` accepts (the
//! canonical ones), re-encodes them byte-for-byte and computes
//! `PolicyTable.hash` under keccak-256.  The `policy_table.json`
//! cross-stack corpus pins all three against Lean
//! (`tests/cross_stack_policy_table.rs`).
//!
//! Layout (fixed-width CBE heads):
//!
//! ```text
//! table := array(rows) ++ rule default ++ bool faultProofOnly
//! row   := uint signer ++ rule
//! rule  := array(grants) ++ bool otherKinds
//! grant := uint kind ++ option(array(uint resource)) ++ bool selfBound
//!          ++ option(array(uint counterparty))
//!          ++ array(uint resource ++ amount cap)
//! ```
//!
//! Canonical form: every list within its cap and strictly ascending by
//! its key (rows by signer, grants by kind, resource and counterparty
//! lists by value, caps by resource).  The decoder checks the list caps
//! as soon as it reads a count, so a hostile count costs nothing; the
//! set of accepted inputs is still exactly Lean's (structure first,
//! then `isCanonical`).

use knomosis_amount::Amount;
use sha3::{Digest, Keccak256};

use crate::encoding::{AMOUNT_HEAD_LEN, CBE_TAG_AMOUNT, CBE_TAG_UINT, HEAD_LEN};

/// CBE array head tag (Lean `cbeTagArray`).
const CBE_TAG_ARRAY: u8 = 0x04;

/// Most rows a canonical table holds (Lean `MAX_POLICY_ROWS`).
pub const MAX_POLICY_ROWS: usize = 256;
/// Most grants one rule holds (Lean `MAX_POLICY_KINDS`).
pub const MAX_POLICY_KINDS: usize = 32;
/// Most entries in a resource scope or counterparty list (Lean `MAX_POLICY_SCOPE`).
pub const MAX_POLICY_SCOPE: usize = 64;
/// Most amount caps one grant carries (Lean `MAX_POLICY_CAPS`).
pub const MAX_POLICY_CAPS: usize = 16;

/// Domain prefix of the hash pre-image (Lean `policyTableDomain`).
pub const POLICY_TABLE_DOMAIN: &[u8] = b"knomosis/policy-table/v1";

/// What a rule allows for one action kind (Lean `Authority.KindGrant`).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct KindGrant {
    /// The kind (`Action.tag`) granted.
    pub kind: u64,
    /// The resources the kind may touch; `None` places no limit.
    pub resources: Option<Vec<u64>>,
    /// The action's principal must be the signer.
    pub self_bound: bool,
    /// The allowed counterparties; `None` places no limit.
    pub counterparties: Option<Vec<u64>>,
    /// Per-resource amount caps, ascending by resource.
    pub amount_caps: Vec<(u64, Amount)>,
}

/// What a signer may sign (Lean `Authority.PolicyRule`).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct PolicyRule {
    /// One grant per allowed (and constrained) kind, ascending by kind.
    pub grants: Vec<KindGrant>,
    /// Whether a kind with no grant is allowed.
    pub other_kinds: bool,
}

/// One restricted signer (Lean `Authority.PolicyRow`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyRow {
    /// The signer this row restricts.
    pub signer: u64,
    /// What the signer may sign.
    pub rule: PolicyRule,
}

/// A deployment's authority as data (Lean `Authority.PolicyTable`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyTable {
    /// One row per restricted signer, strictly ascending by signer.
    pub rows: Vec<PolicyRow>,
    /// The rule for every signer without a row.
    pub default: PolicyRule,
    /// Whether only fault-proof-adjudicable actions are admitted.
    pub fault_proof_only: bool,
}

/// Why a byte string is not a canonical policy table.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum PolicyTableError {
    /// The input ended inside a field.
    #[error("unexpected end of input")]
    UnexpectedEof,
    /// A head carried the wrong type tag.
    #[error("expected tag {expected:#04x}, found {found:#04x}")]
    WrongTag {
        /// The tag the layout requires.
        expected: u8,
        /// The tag found.
        found: u8,
    },
    /// A boolean head carried a value other than 0 or 1.
    #[error("boolean value {0} is neither 0 nor 1")]
    BadBool(u64),
    /// An option array had a length other than 0 or 1.
    #[error("option length {0} is neither 0 nor 1")]
    BadOption(u64),
    /// A list exceeded its cap.
    #[error("{what} has {len} entries, more than {max}")]
    TooLong {
        /// Which list.
        what: &'static str,
        /// Its claimed length.
        len: u64,
        /// The cap.
        max: usize,
    },
    /// A list is not strictly ascending by its key.
    #[error("{0} are not strictly ascending")]
    NotAscending(&'static str),
    /// Bytes remained after the table.
    #[error("{0} trailing bytes")]
    TrailingBytes(usize),
}

struct Reader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], PolicyTableError> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or(PolicyTableError::UnexpectedEof)?;
        let out = self
            .buf
            .get(self.pos..end)
            .ok_or(PolicyTableError::UnexpectedEof)?;
        self.pos = end;
        Ok(out)
    }

    fn head(&mut self, tag: u8) -> Result<u64, PolicyTableError> {
        let h = self.take(HEAD_LEN)?;
        if h[0] != tag {
            return Err(PolicyTableError::WrongTag {
                expected: tag,
                found: h[0],
            });
        }
        let mut le = [0u8; 8];
        le.copy_from_slice(&h[1..]);
        Ok(u64::from_le_bytes(le))
    }

    fn uint(&mut self) -> Result<u64, PolicyTableError> {
        self.head(CBE_TAG_UINT)
    }

    fn amount(&mut self) -> Result<Amount, PolicyTableError> {
        let h = self.take(AMOUNT_HEAD_LEN)?;
        if h[0] != CBE_TAG_AMOUNT {
            return Err(PolicyTableError::WrongTag {
                expected: CBE_TAG_AMOUNT,
                found: h[0],
            });
        }
        let mut le = [0u8; 32];
        le.copy_from_slice(&h[1..]);
        Ok(Amount::from_le_bytes(le))
    }

    fn boolean(&mut self) -> Result<bool, PolicyTableError> {
        match self.uint()? {
            0 => Ok(false),
            1 => Ok(true),
            v => Err(PolicyTableError::BadBool(v)),
        }
    }

    fn count(&mut self, what: &'static str, max: usize) -> Result<usize, PolicyTableError> {
        let len = self.head(CBE_TAG_ARRAY)?;
        match usize::try_from(len) {
            Ok(n) if n <= max => Ok(n),
            _ => Err(PolicyTableError::TooLong { what, len, max }),
        }
    }

    fn uints(&mut self, what: &'static str, max: usize) -> Result<Vec<u64>, PolicyTableError> {
        let n = self.count(what, max)?;
        (0..n).map(|_| self.uint()).collect()
    }

    fn option_uints(
        &mut self,
        what: &'static str,
        max: usize,
    ) -> Result<Option<Vec<u64>>, PolicyTableError> {
        match self.head(CBE_TAG_ARRAY)? {
            0 => Ok(None),
            1 => Ok(Some(self.uints(what, max)?)),
            v => Err(PolicyTableError::BadOption(v)),
        }
    }

    fn grant(&mut self) -> Result<KindGrant, PolicyTableError> {
        let kind = self.uint()?;
        let resources = self.option_uints("resources", MAX_POLICY_SCOPE)?;
        let self_bound = self.boolean()?;
        let counterparties = self.option_uints("counterparties", MAX_POLICY_SCOPE)?;
        let n = self.count("amountCaps", MAX_POLICY_CAPS)?;
        let mut amount_caps = Vec::with_capacity(n);
        for _ in 0..n {
            let r = self.uint()?;
            let cap = self.amount()?;
            amount_caps.push((r, cap));
        }
        Ok(KindGrant {
            kind,
            resources,
            self_bound,
            counterparties,
            amount_caps,
        })
    }

    fn rule(&mut self) -> Result<PolicyRule, PolicyTableError> {
        let n = self.count("grants", MAX_POLICY_KINDS)?;
        let mut grants = Vec::with_capacity(n);
        for _ in 0..n {
            grants.push(self.grant()?);
        }
        let other_kinds = self.boolean()?;
        Ok(PolicyRule {
            grants,
            other_kinds,
        })
    }
}

/// Decode a complete byte string as a canonical policy table.
///
/// # Errors
///
/// Any [`PolicyTableError`]: the input is not the encoding of a
/// canonical table (Lean's `decodeAll` refuses it too).
pub fn decode(bytes: &[u8]) -> Result<PolicyTable, PolicyTableError> {
    let mut r = Reader { buf: bytes, pos: 0 };
    let n = r.count("rows", MAX_POLICY_ROWS)?;
    let mut rows: Vec<PolicyRow> = Vec::with_capacity(n);
    for _ in 0..n {
        let signer = r.uint()?;
        let rule = r.rule()?;
        rows.push(PolicyRow { signer, rule });
    }
    let default = r.rule()?;
    let fault_proof_only = r.boolean()?;
    if r.pos != bytes.len() {
        return Err(PolicyTableError::TrailingBytes(bytes.len() - r.pos));
    }
    let table = PolicyTable {
        rows,
        default,
        fault_proof_only,
    };
    table.check_ascending()?;
    Ok(table)
}

fn write_head(out: &mut Vec<u8>, tag: u8, n: u64) {
    out.push(tag);
    out.extend_from_slice(&n.to_le_bytes());
}

fn write_len(out: &mut Vec<u8>, n: usize) {
    // A `usize` length always fits the 8-byte head on supported targets.
    write_head(out, CBE_TAG_ARRAY, n as u64);
}

fn write_uints(out: &mut Vec<u8>, xs: &[u64]) {
    write_len(out, xs.len());
    for x in xs {
        write_head(out, CBE_TAG_UINT, *x);
    }
}

fn write_option_uints(out: &mut Vec<u8>, xs: Option<&Vec<u64>>) {
    match xs {
        None => write_len(out, 0),
        Some(xs) => {
            write_len(out, 1);
            write_uints(out, xs);
        }
    }
}

fn ascending<K: PartialOrd>(keys: impl Iterator<Item = K>) -> bool {
    let keys: Vec<K> = keys.collect();
    keys.windows(2).all(|w| w[0] < w[1])
}

fn option_ascending(xs: Option<&Vec<u64>>) -> bool {
    xs.is_none_or(|xs| ascending(xs.iter()))
}

impl KindGrant {
    fn check_ascending(&self) -> Result<(), PolicyTableError> {
        if !option_ascending(self.resources.as_ref()) {
            return Err(PolicyTableError::NotAscending("resources"));
        }
        if !option_ascending(self.counterparties.as_ref()) {
            return Err(PolicyTableError::NotAscending("counterparties"));
        }
        if !ascending(self.amount_caps.iter().map(|c| c.0)) {
            return Err(PolicyTableError::NotAscending("amount caps"));
        }
        Ok(())
    }

    fn within_caps(&self) -> bool {
        let scope_ok =
            |o: &Option<Vec<u64>>| o.as_ref().is_none_or(|xs| xs.len() <= MAX_POLICY_SCOPE);
        scope_ok(&self.resources)
            && scope_ok(&self.counterparties)
            && self.amount_caps.len() <= MAX_POLICY_CAPS
    }

    fn write(&self, out: &mut Vec<u8>) {
        write_head(out, CBE_TAG_UINT, self.kind);
        write_option_uints(out, self.resources.as_ref());
        write_head(out, CBE_TAG_UINT, u64::from(self.self_bound));
        write_option_uints(out, self.counterparties.as_ref());
        write_len(out, self.amount_caps.len());
        for (r, cap) in &self.amount_caps {
            write_head(out, CBE_TAG_UINT, *r);
            out.push(CBE_TAG_AMOUNT);
            out.extend_from_slice(&cap.to_le_bytes());
        }
    }
}

impl PolicyRule {
    fn check_ascending(&self) -> Result<(), PolicyTableError> {
        if !ascending(self.grants.iter().map(|g| g.kind)) {
            return Err(PolicyTableError::NotAscending("grants"));
        }
        self.grants.iter().try_for_each(KindGrant::check_ascending)
    }

    fn within_caps(&self) -> bool {
        self.grants.len() <= MAX_POLICY_KINDS && self.grants.iter().all(KindGrant::within_caps)
    }

    fn write(&self, out: &mut Vec<u8>) {
        write_len(out, self.grants.len());
        for g in &self.grants {
            g.write(out);
        }
        write_head(out, CBE_TAG_UINT, u64::from(self.other_kinds));
    }
}

impl PolicyTable {
    /// Every ordering condition of the canonical form, reporting the
    /// first list that breaks it.
    ///
    /// # Errors
    ///
    /// [`PolicyTableError::NotAscending`] naming the list.
    pub fn check_ascending(&self) -> Result<(), PolicyTableError> {
        if !ascending(self.rows.iter().map(|r| r.signer)) {
            return Err(PolicyTableError::NotAscending("rows"));
        }
        self.rows
            .iter()
            .try_for_each(|row| row.rule.check_ascending())?;
        self.default.check_ascending()
    }

    /// Whether the table is canonical (Lean `PolicyTable.isCanonical`).
    #[must_use]
    pub fn is_canonical(&self) -> bool {
        self.rows.len() <= MAX_POLICY_ROWS
            && self.rows.iter().all(|row| row.rule.within_caps())
            && self.default.within_caps()
            && self.check_ascending().is_ok()
    }

    /// The table's bytes (Lean `PolicyTable.encode`).
    #[must_use]
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        write_len(&mut out, self.rows.len());
        for row in &self.rows {
            write_head(&mut out, CBE_TAG_UINT, row.signer);
            row.rule.write(&mut out);
        }
        self.default.write(&mut out);
        write_head(&mut out, CBE_TAG_UINT, u64::from(self.fault_proof_only));
        out
    }

    /// The table's commitment under keccak-256 (Lean `PolicyTable.hash`
    /// on a keccak-linked build).
    #[must_use]
    pub fn hash(&self) -> [u8; 32] {
        hash_encoding(&self.encode())
    }
}

/// The commitment of an already-encoded table:
/// `keccak256(POLICY_TABLE_DOMAIN ++ bytes)`.
#[must_use]
pub fn hash_encoding(bytes: &[u8]) -> [u8; 32] {
    let mut h = Keccak256::new();
    h.update(POLICY_TABLE_DOMAIN);
    h.update(bytes);
    h.finalize().into()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> PolicyTable {
        PolicyTable {
            rows: vec![
                PolicyRow {
                    signer: 1,
                    rule: PolicyRule {
                        grants: vec![KindGrant {
                            kind: 0,
                            resources: Some(vec![0, 1]),
                            self_bound: true,
                            counterparties: Some(vec![2]),
                            amount_caps: vec![(0, Amount::from_u64(100)), (1, Amount::MAX)],
                        }],
                        other_kinds: false,
                    },
                },
                PolicyRow {
                    signer: 7,
                    rule: PolicyRule::default(),
                },
            ],
            default: PolicyRule {
                grants: vec![KindGrant {
                    kind: 25,
                    self_bound: true,
                    counterparties: Some(vec![3]),
                    ..KindGrant::default()
                }],
                other_kinds: true,
            },
            fault_proof_only: false,
        }
    }

    #[test]
    fn encode_then_decode_round_trips() {
        let t = sample();
        assert!(t.is_canonical());
        assert_eq!(decode(&t.encode()), Ok(t));
    }

    #[test]
    fn descending_rows_are_refused() {
        let mut t = sample();
        t.rows.reverse();
        assert_eq!(
            decode(&t.encode()),
            Err(PolicyTableError::NotAscending("rows"))
        );
    }

    #[test]
    fn unsorted_grants_and_caps_are_refused() {
        let mut t = sample();
        t.default.grants.push(KindGrant {
            kind: 2,
            ..KindGrant::default()
        });
        assert_eq!(
            decode(&t.encode()),
            Err(PolicyTableError::NotAscending("grants"))
        );
        let mut t = sample();
        t.rows[0].rule.grants[0].amount_caps.reverse();
        assert_eq!(
            decode(&t.encode()),
            Err(PolicyTableError::NotAscending("amount caps"))
        );
        let mut t = sample();
        t.rows[0].rule.grants[0].counterparties = Some(vec![4, 4]);
        assert_eq!(
            decode(&t.encode()),
            Err(PolicyTableError::NotAscending("counterparties"))
        );
    }

    #[test]
    fn a_hostile_row_count_is_refused_before_reading_rows() {
        let mut bytes = vec![CBE_TAG_ARRAY];
        bytes.extend_from_slice(&u64::MAX.to_le_bytes());
        assert!(matches!(
            decode(&bytes),
            Err(PolicyTableError::TooLong { what: "rows", .. })
        ));
    }

    #[test]
    fn trailing_bytes_are_refused() {
        let mut bytes = sample().encode();
        bytes.push(0);
        assert_eq!(decode(&bytes), Err(PolicyTableError::TrailingBytes(1)));
    }

    #[test]
    fn hash_is_domain_separated() {
        let bytes = sample().encode();
        let plain: [u8; 32] = Keccak256::digest(&bytes).into();
        assert_ne!(hash_encoding(&bytes), plain);
    }
}
