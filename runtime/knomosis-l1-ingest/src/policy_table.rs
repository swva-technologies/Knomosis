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
//! table := array(rows) ++ bool defaultAllow ++ bool faultProofOnly
//! row   := uint signer ++ array(uint kind) ++ option(array(uint resource))
//!          ++ bool senderIsSigner ++ option(array(uint receiver))
//!          ++ array(uint resource ++ amount cap)
//! ```
//!
//! The decoder checks the list caps as soon as it reads a count, so a
//! hostile count costs nothing; the set of accepted inputs is still
//! exactly Lean's (structure first, then `isCanonical`).

use knomosis_amount::Amount;
use sha3::{Digest, Keccak256};

use crate::encoding::{AMOUNT_HEAD_LEN, CBE_TAG_AMOUNT, CBE_TAG_UINT, HEAD_LEN};

/// CBE array head tag (Lean `cbeTagArray`).
const CBE_TAG_ARRAY: u8 = 0x04;

/// Most rows a canonical table holds (Lean `MAX_POLICY_ROWS`).
pub const MAX_POLICY_ROWS: usize = 256;
/// Most kinds one row lists (Lean `MAX_POLICY_KINDS`).
pub const MAX_POLICY_KINDS: usize = 32;
/// Most entries in a resource scope or receiver list (Lean `MAX_POLICY_SCOPE`).
pub const MAX_POLICY_SCOPE: usize = 64;
/// Most amount caps one row carries (Lean `MAX_POLICY_CAPS`).
pub const MAX_POLICY_CAPS: usize = 16;

/// Domain prefix of the hash pre-image (Lean `policyTableDomain`).
pub const POLICY_TABLE_DOMAIN: &[u8] = b"knomosis/policy-table/v1";

/// What one signer may sign (Lean `Authority.PolicyRow`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyRow {
    /// The signer this row restricts.
    pub signer: u64,
    /// The permitted action kinds (`Action.tag`).
    pub kinds: Vec<u64>,
    /// The resources the signer may touch; `None` places no limit.
    pub resources: Option<Vec<u64>>,
    /// For a `transfer`: the sender must be the signer.
    pub sender_is_signer: bool,
    /// For a `transfer`: the allowed receivers; `None` places no limit.
    pub receivers: Option<Vec<u64>>,
    /// For a `transfer`: per-resource amount caps.
    pub amount_caps: Vec<(u64, Amount)>,
}

/// A deployment's authority as data (Lean `Authority.PolicyTable`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyTable {
    /// One row per restricted signer, strictly ascending by signer.
    pub rows: Vec<PolicyRow>,
    /// Whether a signer with no row may sign anything.
    pub default_allow: bool,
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
    /// The rows are not strictly ascending by signer.
    #[error("rows are not strictly ascending by signer")]
    RowsNotAscending,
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

    fn row(&mut self) -> Result<PolicyRow, PolicyTableError> {
        let signer = self.uint()?;
        let kinds = self.uints("kinds", MAX_POLICY_KINDS)?;
        let resources = self.option_uints("resources", MAX_POLICY_SCOPE)?;
        let sender_is_signer = self.boolean()?;
        let receivers = self.option_uints("receivers", MAX_POLICY_SCOPE)?;
        let n = self.count("amountCaps", MAX_POLICY_CAPS)?;
        let mut amount_caps = Vec::with_capacity(n);
        for _ in 0..n {
            let r = self.uint()?;
            let cap = self.amount()?;
            amount_caps.push((r, cap));
        }
        Ok(PolicyRow {
            signer,
            kinds,
            resources,
            sender_is_signer,
            receivers,
            amount_caps,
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
        rows.push(r.row()?);
    }
    let default_allow = r.boolean()?;
    let fault_proof_only = r.boolean()?;
    if r.pos != bytes.len() {
        return Err(PolicyTableError::TrailingBytes(bytes.len() - r.pos));
    }
    let table = PolicyTable {
        rows,
        default_allow,
        fault_proof_only,
    };
    if !table.signers_ascending() {
        return Err(PolicyTableError::RowsNotAscending);
    }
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

impl PolicyTable {
    /// Whether the rows are strictly ascending by signer (so distinct).
    #[must_use]
    pub fn signers_ascending(&self) -> bool {
        self.rows.windows(2).all(|w| w[0].signer < w[1].signer)
    }

    /// Whether the table is canonical (Lean `PolicyTable.isCanonical`).
    #[must_use]
    pub fn is_canonical(&self) -> bool {
        let scope_ok =
            |o: &Option<Vec<u64>>| o.as_ref().is_none_or(|xs| xs.len() <= MAX_POLICY_SCOPE);
        self.rows.len() <= MAX_POLICY_ROWS
            && self.rows.iter().all(|row| {
                row.kinds.len() <= MAX_POLICY_KINDS
                    && scope_ok(&row.resources)
                    && scope_ok(&row.receivers)
                    && row.amount_caps.len() <= MAX_POLICY_CAPS
            })
            && self.signers_ascending()
    }

    /// The table's bytes (Lean `PolicyTable.encode`).
    #[must_use]
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        write_len(&mut out, self.rows.len());
        for row in &self.rows {
            write_head(&mut out, CBE_TAG_UINT, row.signer);
            write_uints(&mut out, &row.kinds);
            write_option_uints(&mut out, row.resources.as_ref());
            write_head(&mut out, CBE_TAG_UINT, u64::from(row.sender_is_signer));
            write_option_uints(&mut out, row.receivers.as_ref());
            write_len(&mut out, row.amount_caps.len());
            for (r, cap) in &row.amount_caps {
                write_head(&mut out, CBE_TAG_UINT, *r);
                out.push(CBE_TAG_AMOUNT);
                out.extend_from_slice(&cap.to_le_bytes());
            }
        }
        write_head(&mut out, CBE_TAG_UINT, u64::from(self.default_allow));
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
                    kinds: vec![0],
                    resources: Some(vec![0, 1]),
                    sender_is_signer: true,
                    receivers: Some(vec![2]),
                    amount_caps: vec![(0, Amount::from_u64(100)), (1, Amount::MAX)],
                },
                PolicyRow {
                    signer: 7,
                    kinds: vec![],
                    resources: None,
                    sender_is_signer: false,
                    receivers: None,
                    amount_caps: vec![],
                },
            ],
            default_allow: true,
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
        assert_eq!(decode(&t.encode()), Err(PolicyTableError::RowsNotAscending));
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
