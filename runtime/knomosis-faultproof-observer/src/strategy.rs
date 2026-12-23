// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Rust port of `LegalKernel.FaultProof.Strategy`.
//!
//! ## Purpose
//!
//! Given the *truthful commit function* (`LogIndex → StateCommit`)
//! and the current `GameState`, compute the unique honest move.
//! Mirrors Lean's `honestStrategy` byte-for-byte.
//!
//! ## Truth oracle
//!
//! The truthful commit function is abstracted behind the
//! [`TruthOracle`] trait.  Two implementations ship:
//!
//!   * [`MemoryTruthOracle`] — pre-computed map, used by tests and
//!     by the in-memory mode of the observer (where the full
//!     `LogIndex → StateCommit` mapping is known upfront).
//!   * [`KernelOracle`] — asks a read-only `knomosis serve` process.
//!     Used in production.
//!
//! The observer's design philosophy: the **L2 kernel** (Lean
//! `runtimeReplay`) is the authoritative truth function.  The
//! observer NEVER attempts to re-implement the truth function in
//! Rust — that would re-introduce divergence risk between Rust and
//! Lean.  Instead, the observer DELEGATES to a Lean subprocess for
//! truth computation, and uses Rust only for the *game-state
//! machine* (which is small enough to port faithfully and
//! cross-stack property-test).
//!
//! ## Honest-strategy invariant
//!
//! The plan §RH-G.4's load-bearing claim:
//!
//!   > Every reply byte-equals the Lean reference's reply
//!   > (verified against cross-stack corpus).
//!
//! [`compute_next_move`] satisfies this because:
//!
//!   1. The Rust game-state machine ([`crate::game`]) is
//!      byte-equivalent to Lean's `Game.lean` (property-tested).
//!   2. The truth oracle is the Lean subprocess itself (in
//!      production), so the truthful-commit lookups are
//!      definitionally byte-equal.
//!   3. The decision tree in [`compute_next_move`] mirrors the
//!      Lean `honestStrategy` case-split exactly.
//!
//! Together, these three facts close the byte-equivalence
//! argument.

use knomosis_kernel_process::{KernelCommand, KernelProcess, Query, Status};

use crate::game::{Claim, GameState, GameTransition, LogIndex, StateCommit, TurnSide};

/// A truth oracle: given a `LogIndex`, return the canonical
/// `StateCommit` at that index.  The observer DELEGATES truth
/// computation to this trait rather than re-implementing the L2
/// kernel's `commitExtendedState ∘ runtimeReplay` in Rust.
///
/// # Errors
///
/// Implementations should return `None` when the requested log
/// index is past the local log's tail — that is, the observer
/// hasn't caught up to that index yet.  The caller's response is
/// usually "back off and retry"; an [`HonestMoveError::TruthOracleMissed`]
/// surfaces this to higher layers.
pub trait TruthOracle {
    /// Look up the canonical state commit at `idx`.  Returns
    /// `None` if the oracle doesn't yet know the commit (e.g.,
    /// the local replay hasn't reached `idx` yet).
    fn commit_at(&self, idx: LogIndex) -> Option<StateCommit>;
}

/// Blanket impl: any [`Box`]ed [`TruthOracle`] is itself a
/// `TruthOracle`.  Required so that production callers can
/// runtime-select between [`MemoryTruthOracle`] and
/// [`KernelOracle`] via `Box<dyn TruthOracle>` instead
/// of monomorphising the [`crate::observer::Observer`]
/// generic for every concrete combination.
impl<T: TruthOracle + ?Sized> TruthOracle for Box<T> {
    fn commit_at(&self, idx: LogIndex) -> Option<StateCommit> {
        (**self).commit_at(idx)
    }
}

impl<T: TruthOracle + ?Sized> TruthOracle for std::sync::Arc<T> {
    fn commit_at(&self, idx: LogIndex) -> Option<StateCommit> {
        (**self).commit_at(idx)
    }
}

/// In-memory truth oracle: stores a pre-computed `LogIndex →
/// StateCommit` map.  Used by tests + by the in-memory mode of
/// the observer (where the full canonical mapping is known
/// upfront).
#[derive(Clone, Debug, Default)]
pub struct MemoryTruthOracle {
    map: std::collections::BTreeMap<LogIndex, StateCommit>,
}

impl MemoryTruthOracle {
    /// Construct an empty oracle.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Insert `(idx, commit)` into the oracle's map.  Overwrites
    /// any prior value.
    pub fn insert(&mut self, idx: LogIndex, commit: StateCommit) {
        self.map.insert(idx, commit);
    }

    /// The number of entries cached.  Diagnostic only.
    #[must_use]
    pub fn len(&self) -> usize {
        self.map.len()
    }

    /// True iff no entries are cached.  Diagnostic only.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }
}

impl TruthOracle for MemoryTruthOracle {
    fn commit_at(&self, idx: LogIndex) -> Option<StateCommit> {
        self.map.get(&idx).copied()
    }
}

/// The production oracle: the Lean kernel itself, a read-only
/// `knomosis serve` process that follows the log the sequencer writes
/// (`docs/abi.md` §8.2).
///
/// It replays the log once and keeps the states along the way, so a
/// question about an old index replays only the entries since the last
/// kept state.  [`KernelProcess`] bounds each answer in time and size and
/// replaces a process that fails; a question that gets no answer is a
/// miss, and the observer asks again at its next poll.
#[derive(Debug)]
pub struct KernelOracle {
    kernel: KernelProcess,
}

impl KernelOracle {
    /// The oracle that runs `command`; the process starts with the first
    /// question.
    #[must_use]
    pub fn new(mut command: KernelCommand) -> Self {
        command.read_only = true;
        Self {
            kernel: KernelProcess::new(command),
        }
    }

    /// The kernel's answer, if there is one.
    fn ask(&self, query: Query) -> Option<String> {
        match self.kernel.query(query) {
            Ok(reply) if reply.status == Status::Ok => Some(reply.text),
            Ok(reply) => {
                tracing::debug!(?query, reason = %reply.text, "the kernel has no answer");
                None
            }
            Err(e) => {
                tracing::warn!(?query, error = %e, "the kernel failed");
                None
            }
        }
    }
}

impl TruthOracle for KernelOracle {
    fn commit_at(&self, idx: LogIndex) -> Option<StateCommit> {
        let root = self.ask(Query::StateRoot { idx })?;
        hex::decode(root).ok()?.try_into().ok()
    }
}

/// A canonical bundle of inputs the off-chain observer submits
/// to `KnomosisFaultProofGame.terminateOnSingleStep` on L1.
///
/// Built from a `(pre-state, log-entry)` pair on the Lean side
/// via `LegalKernel.FaultProof.TerminateBundle.buildTerminateBundle`,
/// then emitted as JSON by the kernel (`knomosis serve`, or the
/// `export-terminate-bundle LOG IDX` subcommand).  The Rust observer consumes the JSON via
/// [`TerminateBundleOracle::terminate_bundle_at`].
///
/// Field encodings (matches the Lean emitter, Workstream SVC.3):
///
///   * `fixture_id` — operator-supplied identifier, free-form.
///   * `action_kind` — 0..24 dispatcher byte (Solidity
///     `actionKind` parameter; widened from 0..18 by Workstream
///     GP — indices 19 (`DepositWithFee`), 20
///     (`TopUpActionBudget`), 21 (`TopUpActionBudgetFor`),
///     22 (`ClaimBudgetRefund`), 24 (`ReclaimAmmReserves`) and 25
///     (`ReserveSwap`); 23 is the retired `ammSwap`'s permanent
///     hole).
///   * `action_fields` — canonical byte layout the L1 `_stepXX`
///     decoder consumes.
///   * `signer` — the action's signer's `ActorId` (`u64`).
///   * `expected_post_commit` — the Lean-computed step-VM hash
///     for the step.  Under the production keccak256 binding,
///     this byte-equals what `KnomosisStepVM.executeStep` returns.
///   * `opened_cells`, `proof` — the cells the step opens and their
///     proof against the pre-state root.
///   * `registry_value`, `registry_proof` — the signer's registry cell
///     and its proof against the same root.
#[derive(Clone, Debug, Default, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct TerminateBundle {
    /// Operator-supplied identifier (e.g. `"log[7]"`).  Free-form;
    /// used for logging.
    pub fixture_id: String,
    /// Action dispatcher byte (0..24 post-Workstream-GP) — the
    /// Solidity `actionKind` argument.  The range widened from
    /// 0..18 by Workstream GP — indices 19 (`DepositWithFee`),
    /// 20 (`TopUpActionBudget`), 21 (`TopUpActionBudgetFor`),
    /// 22 (`ClaimBudgetRefund`), 24 (`ReclaimAmmReserves`) and 25
    /// (`ReserveSwap`); 23 is the retired `ammSwap`'s permanent
    /// hole.
    pub action_kind: u8,
    /// Canonical byte layout the L1 `_stepXX` decoder consumes.
    ///
    /// JSON wire format: Lean emits as a lowercase hex string
    /// (no `0x` prefix).
    #[serde(
        rename = "action_fields_hex",
        serialize_with = "serialize_bytes_hex_lower",
        deserialize_with = "deserialize_bytes_hex_or_array"
    )]
    pub action_fields: Vec<u8>,
    /// The action's signer's `ActorId` (`u64` per the kernel's
    /// 64-bit actor-id convention).
    pub signer: u64,
    /// The Lean-computed step-VM hash for this step.  Under the
    /// production keccak256 binding, this is what the L1 step VM
    /// returns on the same inputs.
    ///
    /// JSON wire format: Lean emits as a 64-hex-char string
    /// (lowercase, no `0x` prefix).
    #[serde(
        rename = "expected_post_commit_hex",
        serialize_with = "serialize_bytes32_hex_lower",
        deserialize_with = "deserialize_bytes32_hex_or_array"
    )]
    pub expected_post_commit: [u8; 32],
    /// The step's FRONTIER: every cell it opens, with its proven
    /// PRE-state value, in path order.
    ///
    /// The budget-policy cell is in it on every step, because the
    /// epoch may advance.  A
    /// cell the step writes twice (a self-transfer, which anyone can
    /// submit) appears ONCE, because every opening is against the same
    /// root and the second carried no information the first did not.
    ///
    /// Order is free on the wire: the L1 sorts by path index.  The
    /// builder emits path order anyway, which is what the walk
    /// consumes.
    pub opened_cells: Vec<crate::submitter::OpenedCell>,
    /// The opened cells' proof against the pre-state root.
    pub proof: TreeProof,
    /// F-A: the signer's registry cell PRE-VALUE at the disputed
    /// range's pre-state.  A CBE byte string wrapping the 33-byte
    /// SEC1-compressed public key, or EMPTY when the signer is
    /// unregistered (a real, adjudicable state: no key can have
    /// authorised the entry, so the game treats the signature as
    /// invalid).
    #[serde(
        rename = "registry_value_hex",
        serialize_with = "serialize_bytes_hex_lower",
        deserialize_with = "deserialize_bytes_hex_or_array"
    )]
    pub registry_value: Vec<u8>,
    /// F-A: the registry cell's proof against the pre-state root.  A
    /// proof of absence when the signer is unregistered.
    pub registry_proof: TreeProof,

    // ---- The batch binding (Workstream SB ruling R7) ----------
    //
    // Emitted by `knomosis export-terminate-bundle LOG IDX
    // PREV_END END`; absent from a bundle exported without batch
    // bounds.  ALL-OR-NOTHING: `parse_terminate_bundle_json`
    // refuses a bundle carrying some of these fields but not all,
    // and `encode_calldata_with_bundle` refuses to build terminate
    // calldata without them — the L1 authenticates the disputed
    // action by inclusion proof, so calldata without the binding
    // reverts `ActionNotInBatch`.
    /// The batch's exclusive lower bound (the parent record's key).
    #[serde(default, rename = "prev_end")]
    pub prev_end: Option<u64>,
    /// The batch's end index (the disputed L1 record's key).
    #[serde(default, rename = "end")]
    pub end_index: Option<u64>,
    /// The disputed log index, in `[prev_end, end)`.  Cross-checked
    /// against the requested index.
    #[serde(default, rename = "batch_idx")]
    pub batch_idx: Option<u64>,
    /// The batch's actions root, as the L1 record committed it.
    /// Not calldata — retained so the observer can cross-check the
    /// inclusion wire against the on-chain record before
    /// broadcasting.
    #[serde(
        default,
        rename = "actions_root_hex",
        serialize_with = "serialize_opt_bytes32_hex_lower",
        deserialize_with = "deserialize_opt_bytes32_hex_or_array",
        skip_serializing_if = "Option::is_none"
    )]
    pub actions_root: Option<[u8; 32]>,
    /// The disputed action's SMT key (`actionKey idx`).  Not
    /// calldata — the L1 re-derives the key from the step index.
    #[serde(
        default,
        rename = "action_key_hex",
        serialize_with = "serialize_opt_bytes32_hex_lower",
        deserialize_with = "deserialize_opt_bytes32_hex_or_array",
        skip_serializing_if = "Option::is_none"
    )]
    pub action_key: Option<[u8; 32]>,
    /// The signature-bound leaf commit.  Not calldata — the L1
    /// re-derives the leaf from the `(kind, fields, signer, sig)`
    /// it is handed.
    #[serde(
        default,
        rename = "leaf_commit_hex",
        serialize_with = "serialize_opt_bytes32_hex_lower",
        deserialize_with = "deserialize_opt_bytes32_hex_or_array",
        skip_serializing_if = "Option::is_none"
    )]
    pub leaf_commit: Option<[u8; 32]>,
    /// The action's signature, verbatim from the log entry —
    /// CALLDATA (the leaf binds it, fixed 65-byte width).
    #[serde(
        default,
        rename = "action_sig_hex",
        serialize_with = "serialize_opt_bytes_hex_lower",
        deserialize_with = "deserialize_opt_bytes_hex_or_array",
        skip_serializing_if = "Option::is_none"
    )]
    pub action_sig: Option<Vec<u8>>,
    /// The action's inclusion proof against `actions_root` — CALLDATA.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub action_proof: Option<TreeProof>,
}

impl TerminateBundle {
    /// True iff the bundle carries the (validated, all-or-nothing)
    /// batch binding.  A `true` from a bundle that passed
    /// [`parse_terminate_bundle_json`] means every binding field is
    /// present and well-formed.
    #[must_use]
    pub fn has_batch_binding(&self) -> bool {
        self.action_sig.is_some()
    }
}

/// Maximum total bytes the bundle parser will admit from a
/// single JSON object.  Audit-pass-4-round-4 / SVC.4.f
/// defensive cap: a malicious / misconfigured knomosis subprocess
/// could emit a multi-megabyte JSON document and force a large
/// allocation in the observer.  Real terminate bundles ship
/// `≤ MAX_CELL_PROOFS_PER_STEP × ≤ 4 KiB ≈ 1 MiB` worst case;
/// we cap at 8 MiB for generous headroom while still bounding
/// pathological inputs.
pub const MAX_TERMINATE_BUNDLE_JSON_BYTES: usize = 8 * 1024 * 1024;

/// Maximum bytes in [`TerminateBundle::action_fields`].  The L1
/// step VM's `_decodeUint64BE` reads at most 32 bytes of header
/// plus a variable trailer (`newKey`/`pk`/`recipientL1`) capped
/// by the kernel's encoder.  Public-key trailers are 33 bytes
/// (`SEC1`-compressed); `EthAddress` is 20; `bindingHash` is 32.
/// We cap at 4 KiB as defense-in-depth.
pub const MAX_TERMINATE_BUNDLE_ACTION_FIELDS_BYTES: usize = 4 * 1024;

/// Maximum opened cells per terminate bundle.  Mirrors Solidity's
/// `KnomosisStepVMRoot.MAX_CELL_OPENINGS = 32`, which the contract's
/// `assertConsistent` in turn checks against the widest write set any
/// adjudicable variant produces (seven, including the policy cell).
///
/// Far below the chained path's 272: that bound counted per-WRITE
/// openings for the bulk variants, and a frontier counts distinct
/// cells for the adjudicable ones only.
pub const MAX_TERMINATE_BUNDLE_OPENED_CELLS: usize = 32;

/// A multiproof against a root of the compressed state tree: Solidity's
/// `SmtMultiVerifier::Proof`, Lean's `SmtMultiProof`.
///
/// The observer carries it from the exporter to calldata and never
/// reads it, so the two lists stay the byte regions the exporter wrote,
/// which are also their ABI form.  [`parse_terminate_bundle_json`]
/// refuses regions that hold no whole number of elements.
///
/// JSON wire format: an object of three lowercase hex strings (no `0x`
/// prefix).
#[derive(Clone, Debug, Default, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct TreeProof {
    /// One bit per gap, least significant bit first within each byte;
    /// set exactly when the gap's sibling is not an empty subtree.
    #[serde(
        rename = "gap_mask_hex",
        serialize_with = "serialize_bytes_hex_lower",
        deserialize_with = "deserialize_gap_mask"
    )]
    pub gap_mask: Vec<u8>,
    /// The non-empty siblings, in gap order,
    /// [`Self::SIBLING_BYTES`] each.
    #[serde(
        rename = "siblings_hex",
        serialize_with = "serialize_bytes_hex_lower",
        deserialize_with = "deserialize_siblings"
    )]
    pub siblings: Vec<u8>,
    /// The neighbours opened beside absent cells, each a key and the
    /// digest of its value, [`Self::WITNESS_BYTES`] each.
    #[serde(
        rename = "witnesses_hex",
        serialize_with = "serialize_bytes_hex_lower",
        deserialize_with = "deserialize_witnesses"
    )]
    pub witnesses: Vec<u8>,
}

impl TreeProof {
    /// Width of one sibling hash.
    pub const SIBLING_BYTES: usize = 32;
    /// Width of one witness.
    pub const WITNESS_BYTES: usize = 64;
    /// Maximum gap-mask bytes: one bit per level of the tree for each
    /// cell a walk may open.
    pub const MAX_GAP_MASK_BYTES: usize = 256 / 8 * MAX_TERMINATE_BUNDLE_OPENED_CELLS;
    /// Maximum sibling bytes: every gap has one.
    pub const MAX_SIBLINGS_BYTES: usize = 8 * Self::MAX_GAP_MASK_BYTES * Self::SIBLING_BYTES;
    /// Maximum witness bytes: a witness counts as an opened cell.
    pub const MAX_WITNESSES_BYTES: usize = MAX_TERMINATE_BUNDLE_OPENED_CELLS * Self::WITNESS_BYTES;

    /// Check what the regions' lengths must satisfy whatever the keys
    /// are.  The contract derives the exact shape from the keys; this
    /// stops a truncated proof before it becomes calldata that reverts,
    /// which would cost the responsible party the game by timeout.
    fn check_shape(&self) -> Result<(), String> {
        let set_bits: usize = self.gap_mask.iter().map(|b| b.count_ones() as usize).sum();
        if self.siblings.len() != set_bits * Self::SIBLING_BYTES {
            return Err(format!(
                "{} sibling bytes for {set_bits} set gap-mask bits",
                self.siblings.len()
            ));
        }
        if !self.witnesses.len().is_multiple_of(Self::WITNESS_BYTES) {
            return Err(format!(
                "{} witness bytes is not a whole number of witnesses",
                self.witnesses.len()
            ));
        }
        Ok(())
    }
}

/// The fixed action-signature width the batch leaf binds (SB ruling
/// R7): `r ‖ s ‖ v`.  The L1 (`ActionsRoot.actionLeafCommit`)
/// REVERTS on any other width — the fixed width is what keeps the
/// leaf pre-image's `fields ‖ sig` split injective — so a bundle
/// carrying a different width is refused before it can become
/// calldata that loses the game.
pub const TERMINATE_BUNDLE_ACTION_SIG_BYTES: usize = 65;

/// Errors the [`TerminateBundleOracle`] surfaces.
#[derive(Debug, thiserror::Error)]
pub enum TerminateBundleError {
    /// The oracle does not yet have the bundle for the requested
    /// log index (e.g., the knomosis subprocess hasn't been invoked
    /// or returned an empty response).  Caller should defer.
    #[error("terminate bundle oracle missed at log index {idx}")]
    Missed {
        /// The requested log index.
        idx: LogIndex,
    },
    /// The subprocess returned malformed JSON.
    #[error("subprocess returned malformed JSON for log index {idx}: {detail}")]
    Malformed {
        /// The requested log index.
        idx: LogIndex,
        /// Brief diagnostic.
        detail: String,
    },
    /// The subprocess returned a bundle whose declared size
    /// exceeded a defensive cap.
    #[error(
        "subprocess returned oversize bundle for log index {idx}: {observed} bytes \
         exceeds cap {cap}"
    )]
    Oversize {
        /// The requested log index.
        idx: LogIndex,
        /// The observed JSON size.
        observed: usize,
        /// The cap that was exceeded.
        cap: usize,
    },
}

/// Serialize a `Vec<u8>` as a lowercase hex string (no `0x`
/// prefix).  Same shape as Lean's `bytesHex`.
fn serialize_bytes_hex_lower<S: serde::Serializer>(
    value: &[u8],
    ser: S,
) -> Result<S::Ok, S::Error> {
    ser.serialize_str(&hex::encode(value))
}

/// Deserialize a byte region from either a hex string (Lean's wire
/// form) or a JSON byte-array (Rust round-trip), refusing more than
/// `cap` bytes before decoding them.
fn deserialize_capped<'de, D: serde::Deserializer<'de>>(
    de: D,
    cap: usize,
) -> Result<Vec<u8>, D::Error> {
    use serde::de::Error as _;
    use serde::Deserialize as _;
    #[derive(serde::Deserialize)]
    #[serde(untagged)]
    enum HexOrArray {
        Str(String),
        Arr(Vec<u8>),
    }
    let over = |len: usize| D::Error::custom(format!("{len} bytes exceeds cap {cap}"));
    match HexOrArray::deserialize(de)? {
        HexOrArray::Str(s) => {
            let trimmed = s.strip_prefix("0x").unwrap_or(&s);
            if trimmed.len() > cap.saturating_mul(2) {
                return Err(over(trimmed.len() / 2));
            }
            hex::decode(trimmed).map_err(|e| D::Error::custom(format!("invalid hex: {e}")))
        }
        HexOrArray::Arr(v) if v.len() > cap => Err(over(v.len())),
        HexOrArray::Arr(v) => Ok(v),
    }
}

/// [`deserialize_capped`] for the action's fields, its signature and
/// the registry value.
fn deserialize_bytes_hex_or_array<'de, D: serde::Deserializer<'de>>(
    de: D,
) -> Result<Vec<u8>, D::Error> {
    deserialize_capped(de, MAX_TERMINATE_BUNDLE_ACTION_FIELDS_BYTES)
}

/// [`deserialize_capped`] for [`TreeProof::gap_mask`].
fn deserialize_gap_mask<'de, D: serde::Deserializer<'de>>(de: D) -> Result<Vec<u8>, D::Error> {
    deserialize_capped(de, TreeProof::MAX_GAP_MASK_BYTES)
}

/// [`deserialize_capped`] for [`TreeProof::siblings`].
fn deserialize_siblings<'de, D: serde::Deserializer<'de>>(de: D) -> Result<Vec<u8>, D::Error> {
    deserialize_capped(de, TreeProof::MAX_SIBLINGS_BYTES)
}

/// [`deserialize_capped`] for [`TreeProof::witnesses`].
fn deserialize_witnesses<'de, D: serde::Deserializer<'de>>(de: D) -> Result<Vec<u8>, D::Error> {
    deserialize_capped(de, TreeProof::MAX_WITNESSES_BYTES)
}

/// Serialize a 32-byte commit as a lowercase hex string (no
/// `0x` prefix).
fn serialize_bytes32_hex_lower<S: serde::Serializer>(
    value: &[u8; 32],
    ser: S,
) -> Result<S::Ok, S::Error> {
    ser.serialize_str(&hex::encode(value))
}

/// Deserialize a 32-byte commit from hex (Lean wire form) or
/// array (Rust round-trip).
fn deserialize_bytes32_hex_or_array<'de, D: serde::Deserializer<'de>>(
    de: D,
) -> Result<[u8; 32], D::Error> {
    use serde::de::Error as _;
    use serde::Deserialize as _;
    #[derive(serde::Deserialize)]
    #[serde(untagged)]
    enum HexOrArray {
        Str(String),
        Arr(Vec<u8>),
    }
    let value = HexOrArray::deserialize(de)?;
    let bytes = match value {
        HexOrArray::Str(s) => {
            let trimmed = s.strip_prefix("0x").unwrap_or(&s);
            if trimmed.len() != 64 {
                return Err(D::Error::custom(format!(
                    "expected_post_commit hex must be 64 chars, got {}",
                    trimmed.len()
                )));
            }
            hex::decode(trimmed)
                .map_err(|e| D::Error::custom(format!("invalid hex commit: {e}")))?
        }
        HexOrArray::Arr(v) => v,
    };
    let arr: [u8; 32] = bytes
        .try_into()
        .map_err(|_| D::Error::custom("expected_post_commit must be exactly 32 bytes"))?;
    Ok(arr)
}

/// Serialize an optional byte vector as a lowercase hex string.
/// Paired with `skip_serializing_if = "Option::is_none"`, so the
/// `None` arm is unreachable in practice but total anyway.
///
/// The `&Option<_>` parameter is serde's `serialize_with`
/// calling convention (a reference to the FIELD type), not a
/// style choice — hence the lint allowance.
#[allow(clippy::ref_option)]
fn serialize_opt_bytes_hex_lower<S: serde::Serializer>(
    value: &Option<Vec<u8>>,
    ser: S,
) -> Result<S::Ok, S::Error> {
    match value {
        Some(v) => ser.serialize_str(&hex::encode(v)),
        None => ser.serialize_none(),
    }
}

/// Serialize an optional 32-byte word as a lowercase hex string.
/// `&Option<_>` per serde's `serialize_with` calling convention.
#[allow(clippy::ref_option)]
fn serialize_opt_bytes32_hex_lower<S: serde::Serializer>(
    value: &Option<[u8; 32]>,
    ser: S,
) -> Result<S::Ok, S::Error> {
    match value {
        Some(v) => ser.serialize_str(&hex::encode(v)),
        None => ser.serialize_none(),
    }
}

/// Deserialize an optional 32-byte word: absent keys take the serde
/// default (`None`, this fn not called); a present key must be a
/// well-formed 32-byte hex string or byte array.
fn deserialize_opt_bytes32_hex_or_array<'de, D: serde::Deserializer<'de>>(
    de: D,
) -> Result<Option<[u8; 32]>, D::Error> {
    deserialize_bytes32_hex_or_array(de).map(Some)
}

/// [`deserialize_bytes_hex_or_array`] for a key that may be absent.
fn deserialize_opt_bytes_hex_or_array<'de, D: serde::Deserializer<'de>>(
    de: D,
) -> Result<Option<Vec<u8>>, D::Error> {
    deserialize_bytes_hex_or_array(de).map(Some)
}

/// Parse a JSON document into a [`TerminateBundle`].  Caps the
/// declared JSON size at [`MAX_TERMINATE_BUNDLE_JSON_BYTES`], the
/// frontier at [`MAX_TERMINATE_BUNDLE_OPENED_CELLS`], and each byte
/// region at its own cap, as defense-in-depth.
///
/// The caps are not the L1's check and do not try to be: the contract
/// derives a proof's EXACT shape from the key set and refuses anything
/// else.  These bound what a
/// misconfigured or hostile `knomosis` subprocess can make the
/// observer allocate before that check ever runs.
///
/// # Errors
///
/// Returns [`TerminateBundleError::Malformed`] on any parser
/// failure, oversize region or malformed proof; returns
/// [`TerminateBundleError::Oversize`] if the JSON document
/// itself exceeds the size cap.
pub fn parse_terminate_bundle_json(
    idx: LogIndex,
    json: &str,
) -> Result<TerminateBundle, TerminateBundleError> {
    if json.len() > MAX_TERMINATE_BUNDLE_JSON_BYTES {
        return Err(TerminateBundleError::Oversize {
            idx,
            observed: json.len(),
            cap: MAX_TERMINATE_BUNDLE_JSON_BYTES,
        });
    }
    let bundle: TerminateBundle =
        serde_json::from_str(json).map_err(|e| TerminateBundleError::Malformed {
            idx,
            detail: format!("serde_json: {e}"),
        })?;
    if bundle.opened_cells.len() > MAX_TERMINATE_BUNDLE_OPENED_CELLS {
        return Err(TerminateBundleError::Malformed {
            idx,
            detail: format!(
                "opened_cells count {} exceeds cap {}",
                bundle.opened_cells.len(),
                MAX_TERMINATE_BUNDLE_OPENED_CELLS
            ),
        });
    }
    for (name, proof) in [
        ("proof", Some(&bundle.proof)),
        ("registry_proof", Some(&bundle.registry_proof)),
        ("action_proof", bundle.action_proof.as_ref()),
    ] {
        if let Some(Err(detail)) = proof.map(TreeProof::check_shape) {
            return Err(TerminateBundleError::Malformed {
                idx,
                detail: format!("{name}: {detail}"),
            });
        }
    }
    validate_batch_binding(idx, &bundle)?;
    Ok(bundle)
}

/// The batch-binding half of [`parse_terminate_bundle_json`]'s
/// validation (Workstream SB).  The binding is ALL-OR-NOTHING: the
/// CLI emits either every binding field or none, so a partial set
/// means a truncated / hand-edited document, and silently treating
/// it as unbound would turn a data error into an on-chain
/// `ActionNotInBatch` loss.
///
/// # Errors
///
/// Returns [`TerminateBundleError::Malformed`] on a partial
/// binding, a signature of any width but the fixed 65 bytes, or batch
/// bounds that exclude / contradict the requested index.
fn validate_batch_binding(
    idx: LogIndex,
    bundle: &TerminateBundle,
) -> Result<(), TerminateBundleError> {
    let binding_present = [
        bundle.prev_end.is_some(),
        bundle.end_index.is_some(),
        bundle.batch_idx.is_some(),
        bundle.actions_root.is_some(),
        bundle.action_key.is_some(),
        bundle.leaf_commit.is_some(),
        bundle.action_sig.is_some(),
        bundle.action_proof.is_some(),
    ];
    if binding_present.iter().any(|p| *p) && !binding_present.iter().all(|p| *p) {
        return Err(TerminateBundleError::Malformed {
            idx,
            detail: "partial batch binding: some batch fields present but not all".to_string(),
        });
    }
    if let Some(sig) = &bundle.action_sig {
        if sig.len() != TERMINATE_BUNDLE_ACTION_SIG_BYTES {
            return Err(TerminateBundleError::Malformed {
                idx,
                detail: format!(
                    "action_sig is {} bytes; the leaf binds a fixed {}-byte signature",
                    sig.len(),
                    TERMINATE_BUNDLE_ACTION_SIG_BYTES
                ),
            });
        }
    }
    if let (Some(prev_end), Some(end), Some(batch_idx)) =
        (bundle.prev_end, bundle.end_index, bundle.batch_idx)
    {
        if !(prev_end <= batch_idx && batch_idx < end) {
            return Err(TerminateBundleError::Malformed {
                idx,
                detail: format!("batch_idx {batch_idx} outside batch [{prev_end}, {end})"),
            });
        }
        if batch_idx != idx {
            return Err(TerminateBundleError::Malformed {
                idx,
                detail: format!("batch_idx {batch_idx} does not match the requested index {idx}"),
            });
        }
    }
    Ok(())
}

/// An oracle that returns the canonical terminate bundle for a
/// given log index.  The observer's
/// [`crate::observer::Observer::maybe_play_move`] consumes this
/// when computing terminate-on-single-step calldata.
///
/// # Errors
///
/// Implementations return [`TerminateBundleError::Missed`] when
/// the bundle is not yet known (the knomosis subprocess hasn't been
/// invoked, or the observer's local log hasn't caught up to the
/// requested index).  Other errors indicate operator
/// misconfiguration (malformed JSON, oversize input) and the
/// caller should surface them rather than retry.
pub trait TerminateBundleOracle {
    /// Look up the canonical terminate bundle at the given log
    /// index.  Returns [`TerminateBundleError::Missed`] if the
    /// bundle is not yet known.
    ///
    /// `batch` carries the disputed batch's `(prev_end, end)`
    /// bounds (Workstream SB): when `Some`, the produced bundle
    /// must additionally carry the action's batch binding — the
    /// signature and the inclusion wire against the batch's
    /// actions root — which the batched `terminateOnSingleStep`
    /// requires.  `None` requests a bare (pre-batching) bundle;
    /// the observer's production path always passes `Some`.
    ///
    /// # Errors
    ///
    /// See [`TerminateBundleError`].
    fn terminate_bundle_at(
        &self,
        idx: LogIndex,
        batch: Option<(LogIndex, LogIndex)>,
    ) -> Result<TerminateBundle, TerminateBundleError>;
}

/// Blanket impl: any [`Box`]ed [`TerminateBundleOracle`] is itself
/// a `TerminateBundleOracle`.  Mirrors the analogous impl for
/// [`TruthOracle`] so the observer can hold the oracle as a
/// `Box<dyn TerminateBundleOracle>` without monomorphisation
/// pressure.
impl<T: TerminateBundleOracle + ?Sized> TerminateBundleOracle for Box<T> {
    fn terminate_bundle_at(
        &self,
        idx: LogIndex,
        batch: Option<(LogIndex, LogIndex)>,
    ) -> Result<TerminateBundle, TerminateBundleError> {
        (**self).terminate_bundle_at(idx, batch)
    }
}

/// In-memory `TerminateBundleOracle`: stores a pre-computed
/// `LogIndex → TerminateBundle` map.  Used by tests + by the
/// in-memory mode of the observer (where the operator pre-stages
/// every bundle the observer might need).
#[derive(Clone, Debug, Default)]
pub struct MemoryTerminateBundleOracle {
    map: std::collections::BTreeMap<LogIndex, TerminateBundle>,
}

impl MemoryTerminateBundleOracle {
    /// Construct an empty oracle.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Insert `(idx, bundle)` into the oracle's map.  Overwrites
    /// any prior value.
    pub fn insert(&mut self, idx: LogIndex, bundle: TerminateBundle) {
        self.map.insert(idx, bundle);
    }

    /// The number of bundles cached.  Diagnostic only.
    #[must_use]
    pub fn len(&self) -> usize {
        self.map.len()
    }

    /// True iff no bundles are cached.  Diagnostic only.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }
}

impl TerminateBundleOracle for MemoryTerminateBundleOracle {
    /// The memory oracle keys by index alone: the operator
    /// pre-stages exactly the bundle (batch-bound or not) the
    /// observer should broadcast, so the bounds are advisory here.
    fn terminate_bundle_at(
        &self,
        idx: LogIndex,
        _batch: Option<(LogIndex, LogIndex)>,
    ) -> Result<TerminateBundle, TerminateBundleError> {
        self.map
            .get(&idx)
            .cloned()
            .ok_or(TerminateBundleError::Missed { idx })
    }
}

impl TerminateBundleOracle for KernelOracle {
    fn terminate_bundle_at(
        &self,
        idx: LogIndex,
        batch: Option<(LogIndex, LogIndex)>,
    ) -> Result<TerminateBundle, TerminateBundleError> {
        let json = self
            .ask(Query::TerminateBundle { idx, batch })
            .ok_or(TerminateBundleError::Missed { idx })?;
        parse_terminate_bundle_json(idx, &json)
    }
}

/// A shared oracle is an oracle: the observer reads roots and bundles from
/// one kernel process.
impl<T: TerminateBundleOracle + ?Sized> TerminateBundleOracle for std::sync::Arc<T> {
    fn terminate_bundle_at(
        &self,
        idx: LogIndex,
        batch: Option<(LogIndex, LogIndex)>,
    ) -> Result<TerminateBundle, TerminateBundleError> {
        (**self).terminate_bundle_at(idx, batch)
    }
}

/// Errors `compute_next_move` can surface.
#[derive(Debug, thiserror::Error)]
pub enum HonestMoveError {
    /// The truth oracle does not yet know the commit at the
    /// requested index.  Caller should back off and retry once the
    /// local replay catches up.
    #[error("truth oracle missed at log index {idx}")]
    TruthOracleMissed {
        /// The requested log index.
        idx: LogIndex,
    },
}

/// The honest move recommendation.  Mirrors Lean's
/// `honestStrategy` return type (`Option GameTransition`) but
/// flattens the inner option into a typed enum.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HonestMove {
    /// No move is required — the game is not in progress, it's
    /// not the player's turn, or the range is degenerate.
    NoMove,
    /// The player should submit the truthful midpoint.
    Submit(Claim),
    /// The player should respond by agreeing.
    RespondAgree,
    /// The player should respond by disagreeing.
    RespondDisagree,
    /// The player should terminate on single-step.  Carries the
    /// claimed post-commit (the truthful commit at the high
    /// index of the range).
    TerminateOnSingleStep {
        /// The honest expectation for what the L1 step VM will
        /// compute.  Local only: `terminateOnSingleStep` takes no
        /// claimed post-commit (the contract compares its own fold
        /// against the on-chain `g.high.commit`), so this never
        /// reaches the calldata — it feeds the observer's own
        /// pre-broadcast `BundleCommitMismatch` cross-check.
        expected_post_commit: StateCommit,
    },
}

impl HonestMove {
    /// Convert the `HonestMove` into the corresponding
    /// `GameTransition`, or `None` if no move is required.
    /// Mirrors Lean's `Option GameTransition` projection.
    #[must_use]
    pub fn to_transition(self) -> Option<GameTransition> {
        match self {
            Self::NoMove => None,
            // Only the commit: the transition derives the index.
            Self::Submit(c) => Some(GameTransition::SubmitMidpoint(c.commit)),
            Self::RespondAgree => Some(GameTransition::RespondAgree),
            Self::RespondDisagree => Some(GameTransition::RespondDisagree),
            Self::TerminateOnSingleStep {
                expected_post_commit,
            } => Some(GameTransition::TerminateOnSingleStep {
                expected_post_commit,
            }),
        }
    }
}

/// Compute the next honest move in a game.  Mirrors Lean's
/// `honestStrategy` byte-for-byte:
///
///   * Game not in progress → `NoMove`.
///   * Not my turn → `NoMove`.
///   * My turn + no pending midpoint:
///       * Range non-trivial: submit the truthful midpoint.
///       * Range single-step: terminate on single step with the
///         truthful high-commit.
///   * My turn + pending midpoint: agree iff midpoint matches
///     truth, else disagree.
///
/// # Errors
///
/// Returns [`HonestMoveError::TruthOracleMissed`] if the truth
/// oracle does not yet know a commit needed to compute the move.
pub fn compute_next_move<O: TruthOracle + ?Sized>(
    oracle: &O,
    gs: &GameState,
    me: TurnSide,
) -> Result<HonestMove, HonestMoveError> {
    if !gs.status.is_in_progress() {
        return Ok(HonestMove::NoMove);
    }
    if gs.turn != me {
        return Ok(HonestMove::NoMove);
    }
    match gs.pending_midpoint {
        None => {
            // My turn to either submit a midpoint or terminate on
            // single step.
            if gs.range.is_single_step() {
                // Range is `[low.idx, low.idx + 1]`.  Terminate
                // with the truthful high-commit.
                let truth_high = oracle.commit_at(gs.range.high.idx).ok_or(
                    HonestMoveError::TruthOracleMissed {
                        idx: gs.range.high.idx,
                    },
                )?;
                Ok(HonestMove::TerminateOnSingleStep {
                    expected_post_commit: truth_high,
                })
            } else {
                let mid_idx = gs.range.midpoint_idx();
                // The Lean strategy gates on
                //   `gs.range.low.idx < mid_idx ∧ mid_idx < gs.range.high.idx`.
                // For a non-single-step range, this holds: the
                // floor-division of `(low + high)` is at least
                // `low + 1` and at most `high - 1`.  Defensive:
                // re-check explicitly so the strategy mirrors
                // Lean's invariant even under future bound
                // changes.
                if mid_idx <= gs.range.low.idx || mid_idx >= gs.range.high.idx {
                    // Degenerate range (low + 1 == high actually
                    // checked above; this branch covers the
                    // mathematically impossible case where the
                    // arithmetic produces an out-of-range mid).
                    return Ok(HonestMove::NoMove);
                }
                let truth_mid = oracle
                    .commit_at(mid_idx)
                    .ok_or(HonestMoveError::TruthOracleMissed { idx: mid_idx })?;
                Ok(HonestMove::Submit(Claim {
                    idx: mid_idx,
                    commit: truth_mid,
                }))
            }
        }
        Some(mp) => {
            // My turn to respond.  Agree iff the pending midpoint
            // matches truth, else disagree.
            let truth_mid = oracle
                .commit_at(mp.idx)
                .ok_or(HonestMoveError::TruthOracleMissed { idx: mp.idx })?;
            if mp.commit == truth_mid {
                Ok(HonestMove::RespondAgree)
            } else {
                Ok(HonestMove::RespondDisagree)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{compute_next_move, HonestMove, HonestMoveError, MemoryTruthOracle, TruthOracle};
    use crate::game::{Claim, DisputedRange, GameState, GameStatus, StateCommit, TurnSide};

    fn commit(seed: u8) -> StateCommit {
        let mut out = [0u8; 32];
        out[0] = seed;
        out
    }

    fn fresh_game(low: u64, high: u64, turn: TurnSide) -> GameState {
        GameState {
            sequencer: 1,
            challenger: 2,
            range: DisputedRange {
                low: Claim {
                    idx: low,
                    commit: commit(1),
                },
                high: Claim {
                    idx: high,
                    commit: commit(2),
                },
            },
            pending_midpoint: None,
            depth: 0,
            turn,
            sequencer_bond: 1_000,
            challenger_bond: 1_000,
            status: GameStatus::InProgress,
            deployment_id: [0u8; 32],
            actions_root: [0u8; 32],
        }
    }

    /// On a non-in-progress game, the strategy returns `NoMove`.
    #[test]
    fn no_move_when_not_in_progress() {
        let mut gs = fresh_game(0, 64, TurnSide::Sequencer);
        gs.status = GameStatus::SequencerWon;
        let oracle = MemoryTruthOracle::new();
        let mv = compute_next_move(&oracle, &gs, TurnSide::Sequencer).unwrap();
        assert_eq!(mv, HonestMove::NoMove);
    }

    /// On a wrong-turn game, the strategy returns `NoMove`.
    #[test]
    fn no_move_when_not_my_turn() {
        let gs = fresh_game(0, 64, TurnSide::Sequencer);
        let oracle = MemoryTruthOracle::new();
        let mv = compute_next_move(&oracle, &gs, TurnSide::Challenger).unwrap();
        assert_eq!(mv, HonestMove::NoMove);
    }

    /// Submit happy path: my turn, no pending, multi-step range.
    #[test]
    fn submit_truthful_midpoint() {
        let gs = fresh_game(0, 64, TurnSide::Sequencer);
        let mut oracle = MemoryTruthOracle::new();
        oracle.insert(32, commit(99));
        let mv = compute_next_move(&oracle, &gs, TurnSide::Sequencer).unwrap();
        match mv {
            HonestMove::Submit(c) => {
                assert_eq!(c.idx, 32);
                assert_eq!(c.commit, commit(99));
            }
            other => panic!("expected Submit, got {other:?}"),
        }
    }

    /// Submit-mode missing truth → typed error.
    #[test]
    fn submit_truth_missing_errors() {
        let gs = fresh_game(0, 64, TurnSide::Sequencer);
        let oracle = MemoryTruthOracle::new();
        let err = compute_next_move(&oracle, &gs, TurnSide::Sequencer).unwrap_err();
        assert!(matches!(
            err,
            HonestMoveError::TruthOracleMissed { idx: 32 }
        ));
    }

    /// Respond-agree path: pending midpoint matches truth.
    #[test]
    fn respond_agree_when_midpoint_truthful() {
        let mut gs = fresh_game(0, 64, TurnSide::Challenger);
        gs.pending_midpoint = Some(Claim {
            idx: 32,
            commit: commit(99),
        });
        let mut oracle = MemoryTruthOracle::new();
        oracle.insert(32, commit(99));
        let mv = compute_next_move(&oracle, &gs, TurnSide::Challenger).unwrap();
        assert_eq!(mv, HonestMove::RespondAgree);
    }

    /// Respond-disagree path: pending midpoint mismatches truth.
    #[test]
    fn respond_disagree_when_midpoint_wrong() {
        let mut gs = fresh_game(0, 64, TurnSide::Challenger);
        gs.pending_midpoint = Some(Claim {
            idx: 32,
            commit: commit(7),
        });
        let mut oracle = MemoryTruthOracle::new();
        oracle.insert(32, commit(99));
        let mv = compute_next_move(&oracle, &gs, TurnSide::Challenger).unwrap();
        assert_eq!(mv, HonestMove::RespondDisagree);
    }

    /// Respond-mode missing truth → typed error.
    #[test]
    fn respond_truth_missing_errors() {
        let mut gs = fresh_game(0, 64, TurnSide::Challenger);
        gs.pending_midpoint = Some(Claim {
            idx: 32,
            commit: commit(7),
        });
        let oracle = MemoryTruthOracle::new();
        let err = compute_next_move(&oracle, &gs, TurnSide::Challenger).unwrap_err();
        assert!(matches!(
            err,
            HonestMoveError::TruthOracleMissed { idx: 32 }
        ));
    }

    /// Single-step termination path: my turn, no pending, single-
    /// step range.
    #[test]
    fn terminate_on_single_step() {
        let gs = fresh_game(5, 6, TurnSide::Sequencer);
        let mut oracle = MemoryTruthOracle::new();
        oracle.insert(6, commit(42));
        let mv = compute_next_move(&oracle, &gs, TurnSide::Sequencer).unwrap();
        match mv {
            HonestMove::TerminateOnSingleStep {
                expected_post_commit,
            } => {
                assert_eq!(expected_post_commit, commit(42));
            }
            other => panic!("expected TerminateOnSingleStep, got {other:?}"),
        }
    }

    /// Single-step termination missing truth → typed error.
    #[test]
    fn terminate_truth_missing_errors() {
        let gs = fresh_game(5, 6, TurnSide::Sequencer);
        let oracle = MemoryTruthOracle::new();
        let err = compute_next_move(&oracle, &gs, TurnSide::Sequencer).unwrap_err();
        assert!(matches!(err, HonestMoveError::TruthOracleMissed { idx: 6 }));
    }

    /// `HonestMove::to_transition` is a faithful projection.
    #[test]
    fn honest_move_to_transition_projection() {
        assert!(HonestMove::NoMove.to_transition().is_none());

        let c = Claim {
            idx: 7,
            commit: commit(1),
        };
        assert!(matches!(
            HonestMove::Submit(c).to_transition(),
            Some(crate::game::GameTransition::SubmitMidpoint(_))
        ));
        assert!(matches!(
            HonestMove::RespondAgree.to_transition(),
            Some(crate::game::GameTransition::RespondAgree)
        ));
        assert!(matches!(
            HonestMove::RespondDisagree.to_transition(),
            Some(crate::game::GameTransition::RespondDisagree)
        ));
        assert!(matches!(
            HonestMove::TerminateOnSingleStep {
                expected_post_commit: commit(99)
            }
            .to_transition(),
            Some(crate::game::GameTransition::TerminateOnSingleStep { .. })
        ));
    }

    /// `MemoryTruthOracle` accessors round-trip.
    #[test]
    fn memory_oracle_round_trip() {
        let mut o = MemoryTruthOracle::new();
        assert!(o.is_empty());
        assert_eq!(o.len(), 0);
        o.insert(42, commit(99));
        assert!(!o.is_empty());
        assert_eq!(o.len(), 1);
        assert_eq!(o.commit_at(42), Some(commit(99)));
        assert_eq!(o.commit_at(7), None);
        // Overwrite.
        o.insert(42, commit(7));
        assert_eq!(o.commit_at(42), Some(commit(7)));
    }

    /// End-to-end honest game: from open to single-step
    /// termination using the strategy.  The challenger plays
    /// honestly against a sequencer claiming an invalid high
    /// commit.  Expected: bisection narrows toward the single
    /// step where the sequencer's claim mismatches truth.
    #[test]
    fn end_to_end_honest_challenger_narrows_against_invalid_root() {
        use crate::game::{apply_transition, GameTransition};

        // Set up: truth is a deterministic per-idx commit; the
        // sequencer's high claim mismatches truth at the high
        // index.
        let mut oracle = MemoryTruthOracle::new();
        for idx in 0..=64u64 {
            // `idx % 256` fits in u8 by construction.
            let seed = u8::try_from(idx % 256).unwrap_or(0);
            oracle.insert(idx, commit(seed));
        }
        // Sequencer's high commit is wrong: claims `commit(255)`
        // but truth is `commit(64)`.
        let mut gs = GameState {
            sequencer: 1,
            challenger: 2,
            range: DisputedRange {
                low: Claim {
                    idx: 0,
                    commit: commit(0),
                },
                high: Claim {
                    idx: 64,
                    commit: commit(255), // wrong
                },
            },
            pending_midpoint: None,
            depth: 0,
            turn: TurnSide::Sequencer,
            sequencer_bond: 1_000,
            challenger_bond: 1_000,
            status: GameStatus::InProgress,
            deployment_id: [0u8; 32],
            actions_root: [0u8; 32],
        };

        let mut rounds = 0;
        // Play with sequencer-the-liar (always submits a wrong
        // midpoint commit) and challenger-the-honest (uses our
        // strategy).
        while !gs.range.is_single_step() && rounds < 100 {
            // Sequencer's turn: submit a wrong midpoint COMMIT.
            // The index is not the sequencer's to choose — the
            // transition derives it — so only the commit can lie.
            gs = apply_transition(&gs, GameTransition::SubmitMidpoint(commit(123))).unwrap();

            // Challenger's turn: respond honestly.
            let mv = compute_next_move(&oracle, &gs, TurnSide::Challenger).unwrap();
            // Honest challenger should disagree: the truth at
            // mid_idx is `commit((mid_idx % 256) as u8)` which
            // differs from the sequencer's `commit(123)` (unless
            // by coincidence; mid_idx values along the bisection
            // path of `[0, 64]` are powers-of-two * 1, 2, 4, ...
            // — none of which are 123).
            assert_eq!(mv, HonestMove::RespondDisagree);
            gs = apply_transition(&gs, mv.to_transition().unwrap()).unwrap();

            rounds += 1;
        }
        assert!(
            gs.range.is_single_step(),
            "bisection should converge to single step in ≤ 7 rounds for a 64-wide range"
        );
        // Bound: log2(64) = 6, plus one for the terminal narrowing.
        assert!(rounds <= 7);
    }

    /// Trait-object usage smoke test: `Box<dyn TruthOracle>`
    /// works.
    #[test]
    fn truth_oracle_is_object_safe() {
        let mut o = MemoryTruthOracle::new();
        o.insert(7, commit(11));
        let boxed: Box<dyn TruthOracle> = Box::new(o);
        assert_eq!(boxed.commit_at(7), Some(commit(11)));
    }
}

/// Workstream SVC.4 tests for the `TerminateBundleOracle`
/// surface.  Lives in a separate `cfg(test)` module so the
/// `super::*` imports don't pollute the existing tests.
#[cfg(test)]
mod terminate_bundle_tests {
    use super::{
        parse_terminate_bundle_json, MemoryTerminateBundleOracle, TerminateBundle,
        TerminateBundleError, TerminateBundleOracle, TreeProof, MAX_TERMINATE_BUNDLE_JSON_BYTES,
    };
    use crate::submitter::OpenedCell;

    fn sample_bundle(idx_str: &str) -> TerminateBundle {
        TerminateBundle {
            fixture_id: format!("log[{idx_str}]"),
            action_kind: 1,
            action_fields: vec![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2],
            signer: 5,
            expected_post_commit: [0xCD; 32],
            opened_cells: vec![OpenedCell {
                cell_kind: 14,
                key_a: 0,
                key_b: 0,
                pre_value: vec![0u8; 36],
            }],
            // No batch binding: the pre-batching bundle shape,
            // which must keep parsing (a bundle exported without
            // batch bounds).
            ..TerminateBundle::default()
        }
    }

    /// A bundle carrying a well-formed batch binding for disputed
    /// index `idx` inside batch `[0, 4)`.
    fn batch_bound_bundle(idx: u64) -> TerminateBundle {
        TerminateBundle {
            prev_end: Some(0),
            end_index: Some(4),
            batch_idx: Some(idx),
            actions_root: Some([0xA0; 32]),
            action_key: Some([0xA1; 32]),
            leaf_commit: Some([0xA2; 32]),
            action_sig: Some(vec![0x11; 65]),
            action_proof: Some(TreeProof {
                gap_mask: vec![0x05],
                siblings: vec![0xBB; 64],
                witnesses: vec![0xCC; 64],
            }),
            ..sample_bundle(&idx.to_string())
        }
    }

    /// `MemoryTerminateBundleOracle` returns `Missed` for an
    /// unknown index.
    #[test]
    fn memory_bundle_oracle_missed_default() {
        let oracle = MemoryTerminateBundleOracle::new();
        let result = oracle.terminate_bundle_at(7, None);
        assert!(matches!(
            result,
            Err(TerminateBundleError::Missed { idx: 7 })
        ));
    }

    /// `MemoryTerminateBundleOracle::insert` then lookup
    /// round-trips.
    #[test]
    fn memory_bundle_oracle_roundtrip() {
        let mut oracle = MemoryTerminateBundleOracle::new();
        let bundle = sample_bundle("7");
        oracle.insert(7, bundle.clone());
        let result = oracle.terminate_bundle_at(7, None).unwrap();
        assert_eq!(result, bundle);
        assert_eq!(oracle.len(), 1);
        assert!(!oracle.is_empty());
    }

    /// `MemoryTerminateBundleOracle::insert` overwrites the
    /// existing entry.
    #[test]
    fn memory_bundle_oracle_overwrite() {
        let mut oracle = MemoryTerminateBundleOracle::new();
        let b1 = sample_bundle("1");
        let mut b2 = sample_bundle("2");
        b2.action_kind = 5;
        oracle.insert(0, b1);
        oracle.insert(0, b2.clone());
        let result = oracle.terminate_bundle_at(0, None).unwrap();
        assert_eq!(result, b2);
        assert_eq!(oracle.len(), 1);
    }

    /// `Box<dyn TerminateBundleOracle>` blanket impl dispatches
    /// correctly.
    #[test]
    fn box_dyn_terminate_oracle_dispatches() {
        let mut inner = MemoryTerminateBundleOracle::new();
        let bundle = sample_bundle("99");
        inner.insert(99, bundle.clone());
        let boxed: Box<dyn TerminateBundleOracle + Send + Sync> = Box::new(inner);
        let result = boxed.terminate_bundle_at(99, None).unwrap();
        assert_eq!(result, bundle);
    }

    /// Parser round-trips a minimal valid bundle.
    #[test]
    fn parse_minimal_bundle_round_trip() {
        let bundle = sample_bundle("0");
        let json = serde_json::to_string(&bundle).unwrap();
        let parsed = parse_terminate_bundle_json(0, &json).unwrap();
        assert_eq!(parsed, bundle);
    }

    /// A batch-bound bundle (Workstream SB) round-trips: every
    /// binding field survives serialize → parse.
    #[test]
    fn parse_batch_bound_bundle_round_trip() {
        let bundle = batch_bound_bundle(2);
        let json = serde_json::to_string(&bundle).unwrap();
        let parsed = parse_terminate_bundle_json(2, &json).unwrap();
        assert_eq!(parsed, bundle);
        assert!(parsed.has_batch_binding());
    }

    /// The binding is ALL-OR-NOTHING: a bundle carrying some batch
    /// fields but not all is refused (a truncated / hand-edited
    /// document, not an unbound bundle).
    #[test]
    fn parse_rejects_partial_batch_binding() {
        let mut bundle = batch_bound_bundle(2);
        bundle.action_sig = None;
        let json = serde_json::to_string(&bundle).unwrap();
        let err = parse_terminate_bundle_json(2, &json).unwrap_err();
        assert!(
            matches!(err, TerminateBundleError::Malformed { .. }),
            "expected Malformed for a partial binding, got {err:?}",
        );
    }

    /// The leaf binds a FIXED 65-byte signature (ruling R7); the L1
    /// reverts on any other width, so the parser refuses first.
    #[test]
    fn parse_rejects_wrong_signature_width() {
        let mut bundle = batch_bound_bundle(2);
        bundle.action_sig = Some(vec![0x11; 64]);
        let json = serde_json::to_string(&bundle).unwrap();
        let err = parse_terminate_bundle_json(2, &json).unwrap_err();
        assert!(
            matches!(err, TerminateBundleError::Malformed { .. }),
            "expected Malformed for a 64-byte signature, got {err:?}",
        );
    }

    /// Each of the three proofs has one sibling per set mask bit and
    /// whole witnesses; a bundle that breaks either rule is refused
    /// wherever the proof sits.
    #[test]
    fn parse_rejects_a_misshapen_proof() {
        let misshapen = [
            // A truncated sibling region.
            TreeProof {
                gap_mask: vec![0x01],
                siblings: vec![0; 31],
                witnesses: vec![],
            },
            // Whole siblings, one too many for the mask.
            TreeProof {
                gap_mask: vec![0x01],
                siblings: vec![0; 64],
                witnesses: vec![],
            },
            // Half a witness.
            TreeProof {
                gap_mask: vec![],
                siblings: vec![],
                witnesses: vec![0; 32],
            },
        ];
        for bad in misshapen {
            for slot in 0..3 {
                let mut bundle = batch_bound_bundle(2);
                match slot {
                    0 => bundle.proof = bad.clone(),
                    1 => bundle.registry_proof = bad.clone(),
                    _ => bundle.action_proof = Some(bad.clone()),
                }
                let json = serde_json::to_string(&bundle).unwrap();
                assert!(
                    matches!(
                        parse_terminate_bundle_json(2, &json),
                        Err(TerminateBundleError::Malformed { .. })
                    ),
                    "slot {slot} accepted {bad:?}",
                );
            }
        }
    }

    /// The widest proof a walk may consume parses: its sibling region is
    /// far larger than the cap on the action's fields.
    #[test]
    fn parse_accepts_the_widest_proof() {
        let mut bundle = sample_bundle("0");
        bundle.proof = TreeProof {
            gap_mask: vec![0xFF; TreeProof::MAX_GAP_MASK_BYTES],
            siblings: vec![0xAB; TreeProof::MAX_SIBLINGS_BYTES],
            witnesses: vec![0xCD; TreeProof::MAX_WITNESSES_BYTES],
        };
        let json = serde_json::to_string(&bundle).unwrap();
        assert_eq!(parse_terminate_bundle_json(0, &json).unwrap(), bundle);
        bundle.proof.gap_mask.push(0);
        let json = serde_json::to_string(&bundle).unwrap();
        assert!(matches!(
            parse_terminate_bundle_json(0, &json),
            Err(TerminateBundleError::Malformed { .. })
        ));
    }

    /// `batch_idx` must sit inside `[prev_end, end)` AND match the
    /// requested index — a bundle for the wrong step is refused
    /// rather than broadcast.
    #[test]
    fn parse_rejects_batch_idx_out_of_range_or_mismatched() {
        // Outside the bounds.
        let mut outside = batch_bound_bundle(2);
        outside.batch_idx = Some(4);
        let json = serde_json::to_string(&outside).unwrap();
        assert!(matches!(
            parse_terminate_bundle_json(4, &json),
            Err(TerminateBundleError::Malformed { .. })
        ));
        // In-bounds but not the requested index.
        let mismatched = batch_bound_bundle(2);
        let json = serde_json::to_string(&mismatched).unwrap();
        assert!(matches!(
            parse_terminate_bundle_json(3, &json),
            Err(TerminateBundleError::Malformed { .. })
        ));
    }

    /// Parser rejects oversize JSON.
    #[test]
    fn parse_rejects_oversize_json() {
        let huge = "x".repeat(MAX_TERMINATE_BUNDLE_JSON_BYTES + 1);
        let err = parse_terminate_bundle_json(0, &huge).unwrap_err();
        assert!(matches!(err, TerminateBundleError::Oversize { idx: 0, .. }));
    }

    /// Parser rejects malformed JSON.
    #[test]
    fn parse_rejects_malformed_json() {
        let err = parse_terminate_bundle_json(0, "not-json").unwrap_err();
        assert!(matches!(err, TerminateBundleError::Malformed { .. }));
    }

    /// Parser rejects missing fields.
    #[test]
    fn parse_rejects_missing_fields() {
        let json = r#"{"fixture_id":"log[0]"}"#;
        let err = parse_terminate_bundle_json(0, json).unwrap_err();
        assert!(matches!(err, TerminateBundleError::Malformed { .. }));
    }

    /// Parser accepts hex-encoded `action_fields` (Lean wire form).
    #[test]
    fn parse_hex_action_fields() {
        let json = r#"{
            "fixture_id": "log[0]",
            "action_kind": 0,
            "action_fields_hex": "deadbeef",
            "signer": 0,
            "expected_post_commit_hex": "0000000000000000000000000000000000000000000000000000000000000001",
            "opened_cells": [{
                "cell_kind": 14,
                "key_a": "0000000000000000",
                "key_b": "0000000000000000",
                "pre_value": ""
            }],
            "proof": {"gap_mask_hex": "", "siblings_hex": "", "witnesses_hex": ""},
            "registry_value_hex": "",
            "registry_proof": {"gap_mask_hex": "", "siblings_hex": "", "witnesses_hex": ""}
        }"#;
        let parsed = parse_terminate_bundle_json(0, json).unwrap();
        assert_eq!(parsed.action_fields, vec![0xde, 0xad, 0xbe, 0xef]);
        assert_eq!(parsed.expected_post_commit[31], 0x01);
    }

    /// Parser rejects an oversize frontier.
    ///
    /// The cap is the contract's `MAX_CELL_OPENINGS`, which
    /// `assertConsistent` in turn checks against the widest write set
    /// any adjudicable variant produces.  A `knomosis` subprocess
    /// emitting more than that is misconfigured or hostile, and the
    /// observer refuses before allocating for it.
    #[test]
    fn parse_rejects_oversize_opened_cell_count() {
        let cell = OpenedCell {
            cell_kind: 0,
            key_a: 0,
            key_b: 0,
            pre_value: vec![],
        };
        let cells: Vec<OpenedCell> = (0..=super::MAX_TERMINATE_BUNDLE_OPENED_CELLS)
            .map(|_| cell.clone())
            .collect();
        let bundle = TerminateBundle {
            fixture_id: "log[0]".to_string(),
            action_kind: 0,
            action_fields: vec![],
            signer: 0,
            expected_post_commit: [0; 32],
            opened_cells: cells,
            ..TerminateBundle::default()
        };
        let json = serde_json::to_string(&bundle).unwrap();
        let err = parse_terminate_bundle_json(0, &json).unwrap_err();
        assert!(
            matches!(err, TerminateBundleError::Malformed { .. }),
            "expected Malformed for oversize frontier, got {err:?}",
        );
    }

    /// Serialize → deserialize round-trip preserves equality.
    #[test]
    fn serde_round_trip_equality() {
        let bundle = sample_bundle("42");
        let json = serde_json::to_string(&bundle).unwrap();
        let parsed: TerminateBundle = serde_json::from_str(&json).unwrap();
        assert_eq!(parsed, bundle);
    }

    /// Lean-emitted JSON (hex strings everywhere) parses to the
    /// same bundle as a Rust-constructed equivalent.
    #[test]
    fn lean_emitted_json_compatible_with_rust_construction() {
        // Synthesize a Lean-shape JSON (hex strings, snake_case
        // fields, expected_post_commit_hex as 64-char lowercase
        // hex).
        let lean_json = r#"{
            "fixture_id": "log[7]",
            "action_kind": 3,
            "action_fields_hex": "0000000000000005",
            "signer": 42,
            "expected_post_commit_hex": "deadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeef",
            "opened_cells": [
                {
                    "cell_kind": 14,
                    "key_a": "0000000000000000",
                    "key_b": "0000000000000000",
                    "pre_value": ""
                },
                {
                    "cell_kind": 1,
                    "key_a": "000000000000002a",
                    "key_b": "0000000000000000",
                    "pre_value": "1b00000000000000"
                }
            ],
            "proof": {
                "gap_mask_hex": "0002",
                "siblings_hex": "00000000000000000000000000000000000000000000000000000000000000ff",
                "witnesses_hex": ""
            },
            "registry_value_hex": "5821",
            "registry_proof": {"gap_mask_hex": "00", "siblings_hex": "", "witnesses_hex": ""}
        }"#;
        let parsed = parse_terminate_bundle_json(7, lean_json).unwrap();
        assert_eq!(parsed.fixture_id, "log[7]");
        assert_eq!(parsed.action_kind, 3);
        assert_eq!(parsed.action_fields.len(), 8);
        assert_eq!(parsed.signer, 42);
        // The commit hex decodes to 0xde repeated.
        assert_eq!(parsed.expected_post_commit[0], 0xde);
        assert_eq!(parsed.expected_post_commit[31], 0xef);
        // The frontier and the wire survive the hex decode.
        assert_eq!(parsed.opened_cells.len(), 2);
        assert_eq!(parsed.opened_cells[0].cell_kind, 14);
        assert_eq!(parsed.opened_cells[1].key_a, 42);
        assert_eq!(parsed.proof.gap_mask, vec![0x00, 0x02]);
        assert_eq!(parsed.proof.siblings.len(), 32);
        assert_eq!(parsed.proof.siblings[31], 0xff);
        assert_eq!(parsed.registry_value, vec![0x58, 0x21]);
        assert_eq!(parsed.registry_proof.gap_mask, vec![0x00]);
    }
}
