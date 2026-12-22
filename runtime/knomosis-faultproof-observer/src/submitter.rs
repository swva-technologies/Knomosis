// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! L1 transaction submission for fault-proof game moves.
//!
//! ## Submission flow
//!
//! 1. The observer's orchestrator computes an [`HonestMove`].
//! 2. The submitter's [`encode_calldata`] converts the move +
//!    game id into the L1 transaction calldata (Solidity ABI
//!    encoded).
//! 3. The submitter wraps that calldata into a signed EIP-1559
//!    transaction (or legacy, depending on the L1 RPC's
//!    capability) and broadcasts via `eth_sendRawTransaction`.
//! 4. The submitter records the tx-hash in
//!    [`crate::persistence`] as `ResponseStatus::Pending`.
//! 5. On subsequent watcher iterations, the submitter checks the
//!    tx receipt; on inclusion + N confirmations, updates the
//!    record to `Confirmed`.
//!
//! ## What this RH-G landing ships
//!
//! The submitter ships with two implementations:
//!
//!   * [`mock::MockSubmitter`] — in-memory; the test harness uses
//!     this to drive the observer without an actual L1 RPC.
//!     Records every submission for inspection.
//!   * [`encode_calldata`] — pure-Rust ABI encoder for
//!     the four L1 contract methods (`submitMidpoint`,
//!     `respondToMidpoint`, `terminateOnSingleStep`,
//!     `claimTimeout`).  Production deployments use this
//!     calldata as the `data` field of their transaction.
//!
//! The full production `JsonRpcSubmitter` that signs
//! and broadcasts is sketched as a public trait API but its
//! actual `eth_sendRawTransaction` driver requires EIP-1559
//! transaction-encoding work that mirrors RH-B's
//! `JsonRpcL1Source`.  The mock + calldata encoder cover the
//! observer's *correctness* (the calldata bytes are what get
//! tested cross-stack); the production driver is RH-G follow-up
//! work that doesn't change the calldata contract.
//!
//! ## Key zeroization
//!
//! The signing key is wrapped in
//! [`knomosis_l1_ingest::key::BridgeActorKey`] which holds the raw
//! private bytes in `Zeroizing<[u8; 32]>`.  Drop scrubs the
//! memory.  This is the same key wrapper used by RH-B (L1
//! ingestor); we re-use it directly to keep the audit surface
//! narrow.

use sha3::{Digest, Keccak256};

use crate::game::StateCommit;
use crate::strategy::{HonestMove, TerminateBundle, TreeProof};

/// The four method selectors the observer calls on the L1 game
/// contract.  Selector = first 4 bytes of `keccak256(signature)`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum MethodSelector {
    /// `submitMidpoint(uint256 gameId, bytes32 midpointCommit)`.
    SubmitMidpoint,
    /// `respondToMidpoint(uint256 gameId, bool agree)`.
    RespondToMidpoint,
    /// `terminateOnSingleStep(uint256 gameId, uint8 actionKind, …)`.
    ///
    /// There is no `claimedPostCommit` argument: the contract computes
    /// the post-commit from the step and compares it against the
    /// on-chain `g.high.commit`.
    TerminateOnSingleStep,
    /// `claimTimeout(uint256 gameId)`.
    ClaimTimeout,
}

impl MethodSelector {
    /// The canonical Solidity method signature, pinned against the
    /// compiled ABI by `runtime/tests/cross-stack/method_selectors.json`.
    #[must_use]
    pub const fn signature(self) -> &'static str {
        match self {
            Self::SubmitMidpoint => "submitMidpoint(uint256,bytes32)",
            Self::RespondToMidpoint => "respondToMidpoint(uint256,bool)",
            // `terminateOnSingleStep(uint256 gameId, uint8 actionKind,
            //                        bytes actionFields, uint64 signer,
            //                        bytes actionSig, Proof actionProof,
            //                        OpenedCell[] opened, Proof proof,
            //                        bytes registryValue,
            //                        Proof registryProof)`
            //
            // `OpenedCell` is `(uint8, uint256, uint256, bytes)`: the
            // cell's identity and its proven PRE-state value.  `Proof`
            // is `SmtMultiVerifier::Proof`, `(bytes gapMask, bytes32[]
            // siblings, (bytes32, bytes32)[] witnesses)`.
            //
            // `actionSig` and `actionProof` open the disputed action
            // under the batch record's actions root; `opened` and
            // `proof` open the step's cells under the pre-state root;
            // the last two open the signer's registry cell there.
            Self::TerminateOnSingleStep => {
                "terminateOnSingleStep(uint256,uint8,bytes,uint64,bytes,\
                 (bytes,bytes32[],(bytes32,bytes32)[]),\
                 (uint8,uint256,uint256,bytes)[],\
                 (bytes,bytes32[],(bytes32,bytes32)[]),bytes,\
                 (bytes,bytes32[],(bytes32,bytes32)[]))"
            }
            Self::ClaimTimeout => "claimTimeout(uint256)",
        }
    }

    /// The 4-byte method selector (first 4 bytes of
    /// `keccak256(signature)`).
    #[must_use]
    pub fn selector(self) -> [u8; 4] {
        let mut hasher = Keccak256::new();
        hasher.update(self.signature().as_bytes());
        let digest = hasher.finalize();
        let mut out = [0u8; 4];
        out.copy_from_slice(&digest[0..4]);
        out
    }
}

/// Errors specific to the submitter.
#[derive(Debug, thiserror::Error)]
pub enum SubmitError {
    /// The honest move is `NoMove`; cannot encode calldata for a
    /// no-op.
    #[error("cannot encode calldata for HonestMove::NoMove")]
    NoMove,

    /// The honest move is `TerminateOnSingleStep` but no
    /// [`crate::strategy::TerminateBundle`] was supplied.  The call
    /// takes the disputed action, its opening in the batch, and the
    /// step's opened cells, none of which the observer can synthesise
    /// from its local game state.  Callers route through
    /// [`encode_calldata_with_bundle`] with a bundle from the
    /// [`crate::strategy::TerminateBundleOracle`].
    #[error(
        "TerminateOnSingleStep calldata requires the full \
         (actionKind, actionFields, signer, actionSig, actionProof, \
         openedCells) bundle from the TerminateBundleOracle; the \
         off-chain observer cannot synthesise it from local state \
         alone"
    )]
    TerminateNotImplemented,

    /// The terminate bundle carries no batch binding (Workstream SB
    /// ruling R7): the batched L1 `terminateOnSingleStep`
    /// authenticates the disputed action by inclusion proof against
    /// the batch's actions root, so calldata built from an unbound
    /// bundle reverts `ActionNotInBatch` on-chain.  Re-export the
    /// bundle with the batch bounds
    /// (`knomosis export-terminate-bundle LOG IDX PREV_END END`).
    #[error(
        "terminate bundle carries no batch binding (actionSig + \
         actionProof); the batched terminateOnSingleStep requires \
         it — re-export the bundle with the batch bounds"
    )]
    MissingBatchBinding,

    /// Submission was rejected by the L1 RPC (e.g., invalid
    /// nonce, out-of-gas estimate).
    #[error("L1 RPC rejected submission: {0}")]
    RpcRejected(String),

    /// The submitter is in mock mode and was asked to perform a
    /// network call beyond what the mock can synthesise (e.g.,
    /// a fork-aware re-broadcast).
    #[error("mock submitter received unexpected network call")]
    MockUnsupported,

    /// The off-chain terminate-bundle oracle's `expected_post_commit`
    /// disagrees with the strategy's `expected_post_commit`.  This
    /// indicates the truth oracle and the bundle oracle have
    /// drifted (e.g., operator pointed at two different knomosis
    /// binaries / log files).  Workstream SVC.5 defence-in-depth:
    /// refuse to broadcast a calldata that would lose the game.
    #[error(
        "terminate-bundle oracle's expected_post_commit disagrees with strategy's; \
         truth oracle and bundle oracle have drifted"
    )]
    BundleCommitMismatch,
}

/// ABI-encode an Ethereum transaction calldata for the given
/// game id + honest move.  Returns the calldata bytes ready to
/// be wrapped in a transaction's `data` field.
///
/// Encoding rules:
///
///   * Method selector (4 bytes) is the first 4 bytes of
///     `keccak256(method-signature)`.
///   * `uint256` arguments are encoded as 32-byte big-endian
///     left-padded.
///   * `bytes32` arguments are encoded as raw 32 bytes.
///   * `bool` arguments are encoded as 32-byte left-padded
///     {0, 1}.
///
/// # Errors
///
/// See [`SubmitError`].
pub fn encode_calldata(game_id: u128, mv: HonestMove) -> Result<Vec<u8>, SubmitError> {
    match mv {
        HonestMove::NoMove => Err(SubmitError::NoMove),
        HonestMove::Submit(claim) => Ok(encode_submit_calldata(game_id, claim.commit)),
        HonestMove::RespondAgree => Ok(encode_respond_calldata(game_id, true)),
        HonestMove::RespondDisagree => Ok(encode_respond_calldata(game_id, false)),
        // The step's action and proofs come from the bundle; see
        // [`encode_calldata_with_bundle`].
        HonestMove::TerminateOnSingleStep { .. } => Err(SubmitError::TerminateNotImplemented),
    }
}

/// ABI-encode an Ethereum transaction calldata for the given
/// game id + honest move + (optional) terminate bundle.  Mirrors
/// [`encode_calldata`] but accepts a [`TerminateBundle`] for the
/// `TerminateOnSingleStep` arm.
///
/// This is the entry point Workstream SVC.5 routes the
/// off-chain observer through.  Callers that don't have a bundle
/// pass `None` and accept the `TerminateNotImplemented` error
/// for terminate moves (e.g., during cold-start before the
/// knomosis subprocess responds).
///
/// # Errors
///
/// See [`SubmitError`].  Returns
/// [`SubmitError::TerminateNotImplemented`] iff the move is
/// `TerminateOnSingleStep` AND `bundle` is `None`.
#[allow(clippy::needless_pass_by_value)]
pub fn encode_calldata_with_bundle(
    game_id: u128,
    mv: HonestMove,
    bundle: Option<&TerminateBundle>,
) -> Result<Vec<u8>, SubmitError> {
    match (mv, bundle) {
        (
            HonestMove::TerminateOnSingleStep {
                expected_post_commit,
            },
            Some(b),
        ) => {
            // Defence-in-depth: cross-check the claimed commit
            // against the bundle's own claim.  If they disagree,
            // the off-chain truth oracle and the off-chain
            // terminate-bundle oracle have drifted (e.g.,
            // operator pointed at two different `knomosis` binaries
            // or two different log files).  Refuse to broadcast
            // a calldata that would lose the game.
            if b.expected_post_commit != expected_post_commit {
                return Err(SubmitError::BundleCommitMismatch);
            }
            // The batch binding is REQUIRED (Workstream SB ruling
            // R7): fail closed here rather than broadcast calldata
            // the contract will refuse with `ActionNotInBatch`.
            // `parse_terminate_bundle_json` guarantees the fields
            // are all-or-nothing and well-formed, so one probe
            // suffices.
            let (Some(action_sig), Some(action_proof)) = (&b.action_sig, &b.action_proof) else {
                return Err(SubmitError::MissingBatchBinding);
            };
            Ok(encode_terminate_calldata(
                game_id,
                b,
                action_sig,
                action_proof,
            ))
        }
        (mv, _) => encode_calldata(game_id, mv),
    }
}

/// Encode a `submitMidpoint(uint256 gameId, bytes32 midpointCommit)`
/// call.  The L1 contract uses this commit + a side-computed
/// midpoint index to record the new pending midpoint.
#[must_use]
pub fn encode_submit_calldata(game_id: u128, commit: StateCommit) -> Vec<u8> {
    let mut out = Vec::with_capacity(4 + 32 + 32);
    out.extend_from_slice(&MethodSelector::SubmitMidpoint.selector());
    out.extend_from_slice(&u256_be(game_id));
    out.extend_from_slice(&commit);
    out
}

/// Encode a `respondToMidpoint(uint256 gameId, bool agree)` call.
#[must_use]
pub fn encode_respond_calldata(game_id: u128, agree: bool) -> Vec<u8> {
    let mut out = Vec::with_capacity(4 + 32 + 32);
    out.extend_from_slice(&MethodSelector::RespondToMidpoint.selector());
    out.extend_from_slice(&u256_be(game_id));
    out.extend_from_slice(&bool_word(agree));
    out
}

/// One opened cell in a MULTIPROOF terminate bundle: its identity and
/// its proven PRE-state value, with no opening of its own.
///
/// Mirrors the Solidity `KnomosisStepVMRoot::OpenedCell` struct and
/// Lean's `MultiBundle.cells` entries.  Under a multiproof every cell is
/// opened against the SAME root, so the openings share one sibling
/// list and a per-cell path would be redundant.  A cell also appears
/// exactly once, so `pre_value` is unambiguously the pre-state's
/// rather than "the running state's, which is the pre-state's only for
/// the first write".
///
/// Built by Lean's `buildTerminateBundle` and supplied to the observer
/// out of band (a `knomosis` subprocess).  The observer ABI-encodes
/// it; it does not construct proofs.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct OpenedCell {
    /// The cell kind (uint8 in Solidity; 0=Balance, 1=Nonce,
    /// 2=Registry, …, 14=BudgetPolicy).
    pub cell_kind: u8,
    /// The first key (resource id / actor id / deposit id /
    /// withdrawal id, depending on `cell_kind`).  Encoded as uint256.
    ///
    /// JSON wire format: Lean emits a 16-hex-char big-endian string;
    /// the deserializer also accepts a native JSON number so a
    /// `Serialize` round-trip parses.
    #[serde(
        serialize_with = "serialize_u128_hex_lowpadded",
        deserialize_with = "deserialize_u128_hex_or_number"
    )]
    pub key_a: u128,
    /// The second key (actor id for balance cells; 0 otherwise).
    #[serde(
        serialize_with = "serialize_u128_hex_lowpadded",
        deserialize_with = "deserialize_u128_hex_or_number"
    )]
    pub key_b: u128,
    /// The cell's CBE-encoded PRE-state value, as opaque bytes.
    ///
    /// Not trusted: it enters the verifier's PRE-side fold, which must
    /// reproduce the submitted pre-root, so a lie moves the aggregate
    /// off it.  There is no per-opening verdict to fail — that is what
    /// the single aggregate root check buys.
    ///
    /// JSON wire format: a lowercase hex string (no `0x` prefix), as
    /// emitted by `LegalKernel.FaultProof.TerminateBundle`.  The
    /// deserializer accepts the native byte-array form too.
    #[serde(
        serialize_with = "serialize_bytes_hex",
        deserialize_with = "deserialize_bytes_hex_or_array"
    )]
    pub pre_value: Vec<u8>,
}

/// Encode a `u128` as a 16-character lowercase big-endian hex
/// string (matches Lean's `formatCellTag::toHexU64`).
///
/// **Round-trip constraint.**  The Lean wire format pins
/// `key_a` / `key_b` at exactly 16 hex chars (low 64 bits).
/// If a caller constructs an `OpenedCell` in Rust with
/// `key_a > u64::MAX`, the high bits would be silently
/// truncated by this serializer, breaking round-trip.  We
/// `debug_assert!` against this in debug builds so the issue
/// surfaces in tests; in release builds the truncation is
/// silent (matching the existing Lean-side `% (1 << 64)`
/// projection convention).
fn serialize_u128_hex_lowpadded<S>(value: &u128, ser: S) -> Result<S::Ok, S::Error>
where
    S: serde::Serializer,
{
    debug_assert!(
        *value <= u128::from(u64::MAX),
        "serialize_u128_hex_lowpadded: value {value:#x} exceeds u64::MAX; \
         the 16-hex-char wire format cannot represent it.  If this is a \
         real production case (DepositId / WithdrawalId > 2^64), the wire \
         format itself needs widening on BOTH the Lean side and the Rust \
         side in coordinated PRs."
    );
    // Use only the low 64 bits for compatibility with the Lean
    // emitter (which projects DepositId / WithdrawalId through
    // `% (1 << 64)`).
    #[allow(clippy::cast_possible_truncation)]
    let low64 = *value as u64;
    ser.serialize_str(&format!("{low64:016x}"))
}

/// Deserialize `u128` from either a hex string (Lean's wire form)
/// OR a JSON number (e.g., direct construction in Rust tests).
fn deserialize_u128_hex_or_number<'de, D>(de: D) -> Result<u128, D::Error>
where
    D: serde::Deserializer<'de>,
{
    use serde::{de::Error, Deserialize};
    #[derive(Deserialize)]
    #[serde(untagged)]
    enum HexOrNumber {
        Str(String),
        Num(u128),
    }
    match HexOrNumber::deserialize(de)? {
        HexOrNumber::Str(s) => {
            let trimmed = s.strip_prefix("0x").unwrap_or(&s);
            u128::from_str_radix(trimmed, 16)
                .map_err(|e| D::Error::custom(format!("invalid hex u128 {trimmed:?}: {e}")))
        }
        HexOrNumber::Num(n) => Ok(n),
    }
}

/// Encode a `Vec<u8>` as a lowercase hex string (no `0x` prefix).
fn serialize_bytes_hex<S>(value: &Vec<u8>, ser: S) -> Result<S::Ok, S::Error>
where
    S: serde::Serializer,
{
    ser.serialize_str(&hex::encode(value))
}

/// Upper bound on the decoded length of an `OpenedCell::pre_value`
/// field.  Audit-pass-4-round-4 MEDIUM defence: a malicious JSON
/// source could send a multi-MB hex string and force a large
/// allocation.  Real cell values are bounded by the kernel's CBE
/// encoding limits: tens of bytes for `balance`/`nonce`/`registry`
/// (single Nat or 33-byte pubkey), low-hundreds for bridge records,
/// up to a few KB for the largest `localPolicy`.  Audit-pass-4-
/// round-5 tightening: cap at 64 KiB (well over the realistic max
/// of ~4 KiB) to fail fast on pathological inputs without
/// constraining legitimate use.
pub const MAX_CELL_VALUE_BYTES: usize = 64 * 1024;

/// Deserialize `Vec<u8>` from either a hex string (Lean's wire
/// form) OR a JSON array of bytes (direct Rust round-trip).
/// Caps at `MAX_CELL_VALUE_BYTES` to defend against allocation
/// `DoS`.
fn deserialize_bytes_hex_or_array<'de, D>(de: D) -> Result<Vec<u8>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    use serde::{de::Error, Deserialize};
    #[derive(Deserialize)]
    #[serde(untagged)]
    enum HexOrBytes {
        Str(String),
        Bytes(Vec<u8>),
    }
    let bytes = match HexOrBytes::deserialize(de)? {
        HexOrBytes::Str(s) => {
            let trimmed = s.strip_prefix("0x").unwrap_or(&s);
            // Pre-check: cap the hex string length BEFORE
            // hex::decode allocates.
            if trimmed.len() > MAX_CELL_VALUE_BYTES * 2 {
                return Err(D::Error::custom(format!(
                    "cell value hex exceeds cap: {} chars > {} max",
                    trimmed.len(),
                    MAX_CELL_VALUE_BYTES * 2,
                )));
            }
            hex::decode(trimmed).map_err(|e| D::Error::custom(format!("invalid hex bytes: {e}")))?
        }
        HexOrBytes::Bytes(b) => b,
    };
    if bytes.len() > MAX_CELL_VALUE_BYTES {
        return Err(D::Error::custom(format!(
            "cell value exceeds cap: {} bytes > {} max",
            bytes.len(),
            MAX_CELL_VALUE_BYTES,
        )));
    }
    Ok(bytes)
}

/// `ActionKind` values supported by `KnomosisStepVM` (mirror of
/// the Lean `Authority.Action` constructor tags).  See
/// `LegalKernel/Encoding/Action.lean` and `KnomosisStepVM.sol`
/// for the canonical table.  This enum just gives names to
/// the byte values; encoding is via `as u8`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
#[repr(u8)]
pub enum ActionKind {
    /// `Transfer(r, sender, receiver, amount)`.
    Transfer = 0,
    /// `Mint(r, to, amount)`.
    Mint = 1,
    /// `Burn(r, from_actor, amount)`.
    Burn = 2,
    /// `FreezeResource(r)`.
    FreezeResource = 3,
    /// `ReplaceKey(actor, new_key)`.
    ReplaceKey = 4,
    /// `Reward(r, to, amount)`.
    Reward = 5,
    /// `DistributeOthers(r, excluded, amount)`.
    DistributeOthers = 6,
    /// `ProportionalDilute(r, excluded, total_reward)`.
    ProportionalDilute = 7,
    /// `Dispute(...)`.
    Dispute = 8,
    /// `DisputeWithdraw(idx)`.
    DisputeWithdraw = 9,
    /// `Verdict(...)`.
    Verdict = 10,
    /// `Rollback(target_idx)`.
    Rollback = 11,
    /// `RegisterIdentity(actor, pk)`.
    RegisterIdentity = 12,
    /// `Deposit(r, recipient, amount, deposit_id)`.
    Deposit = 13,
    /// `Withdraw(r, sender, amount, recipient_l1)`.
    Withdraw = 14,
    /// `DeclareLocalPolicy(...)`.
    DeclareLocalPolicy = 15,
    /// `RevokeLocalPolicy`.
    RevokeLocalPolicy = 16,
    /// `FaultProofChallenge(...)`.
    FaultProofChallenge = 17,
    /// `FaultProofResolution(...)`.
    FaultProofResolution = 18,
    /// `DepositWithFee(resource, recipient, pool_actor, user_amount,
    /// pool_amount, budget_grant, deposit_id)` — Workstream GP
    /// action-index 19.  Bridge-signed deposit that splits the
    /// incoming amount between the recipient (user-facing balance)
    /// and the gas pool actor (action-budget pool), with an
    /// admission-layer budget grant credited to the recipient.
    DepositWithFee = 19,
    /// `TopUpActionBudget(gas_resource, gas_amount,
    /// budget_increment, pool_actor)` — Workstream GP
    /// action-index 20.  User-initiated debit of `gas_amount`
    /// from the signer's gas balance to the pool actor, in
    /// exchange for an admission-layer `budget_increment` grant
    /// on the signer's epoch-budget slot.
    TopUpActionBudget = 20,
    /// `TopUpActionBudgetFor(recipient, gas_resource, gas_amount,
    /// budget_increment, pool_actor)` — Workstream GP action-index
    /// 21 (GP.3.4 delegated top-up).  Same gas-transfer as
    /// `TopUpActionBudget` (debit the delegate-signer, credit the
    /// pool actor), but the admission-layer `budget_increment` is
    /// credited to a *different* `recipient`'s epoch-budget slot,
    /// gated by that recipient's prior `allowTopUpFrom` consent.
    /// The L1 step-VM execution arm landed in GP.5.3.
    TopUpActionBudgetFor = 21,
    /// `claimBudgetRefund(gasResource, budgetUnits, weiPerBudgetUnit,
    /// poolActor)` — Workstream GP action-index 22 (GP.9.1
    /// refund-on-exit).  The claimant (signer) is credited
    /// `budgetUnits × weiPerBudgetUnit` out of the gas pool (the
    /// debit/credit mirror of `TopUpActionBudget`).  The L1 step-VM
    /// execution arm landed in GP.9.1.  Consistency only — the
    /// production terminate-calldata path uses the raw `u8`, so kind 22
    /// already flowed through.
    ClaimBudgetRefund = 22,
    // Action-index 23 (the retired L1-AMM `ammSwap` mirror) is a
    // permanent hole: the L2 decoder refuses the tag, the L1 step VM
    // adjudicates nothing on it, and no variant may ever sit here.
    /// `ReclaimAmmReserves(r, amount, reserve_actor, pool_actor)` —
    /// the GP.11.10 post-disable exact sweep of the frozen AMM
    /// reserve into the gas pool.
    ReclaimAmmReserves = 24,
    /// `reserveSwap(fromResource, toResource, user, amountIn,
    /// minAmountOut, reserveActor)` — Workstream SB action-index 25.
    /// The user-signed L2 swap against the reserve actor's live
    /// balances, priced in-kernel; the L1 step-VM execution arm is
    /// `StepPlan.planBalances4`'s kind-25 quad.  Consistency only —
    /// the production terminate-calldata path uses the raw `u8`, so
    /// kind 25 already flowed through.
    ReserveSwap = 25,
}

/// Encode a `terminateOnSingleStep` call from a bundle and the two
/// halves of its batch binding.
///
/// `expected_post_commit` is not a calldata word: the contract computes
/// the post-commit and compares it against the on-chain
/// `g.high.commit`.  It rides the bundle only to feed the caller's
/// `BundleCommitMismatch` cross-oracle check.
#[must_use]
pub fn encode_terminate_calldata(
    game_id: u128,
    bundle: &TerminateBundle,
    action_sig: &[u8],
    action_proof: &TreeProof,
) -> Vec<u8> {
    let mut out = MethodSelector::TerminateOnSingleStep.selector().to_vec();
    out.extend_from_slice(&encode_tuple(&[
        AbiValue::word(game_id),
        AbiValue::word(u128::from(bundle.action_kind)),
        AbiValue::bytes(&bundle.action_fields),
        AbiValue::word(u128::from(bundle.signer)),
        AbiValue::bytes(action_sig),
        AbiValue::Dynamic(encode_tree_proof(action_proof)),
        AbiValue::Dynamic(encode_opened_cell_array(&bundle.opened_cells)),
        AbiValue::Dynamic(encode_tree_proof(&bundle.proof)),
        AbiValue::bytes(&bundle.registry_value),
        AbiValue::Dynamic(encode_tree_proof(&bundle.registry_proof)),
    ]));
    out
}

/// One component of an ABI tuple.
enum AbiValue {
    /// A static value: its word sits in the tuple's head.
    Static([u8; 32]),
    /// A dynamic value: its encoding sits in the tail, and the head
    /// holds the offset to it.
    Dynamic(Vec<u8>),
}

impl AbiValue {
    /// An unsigned integer.
    fn word(value: u128) -> Self {
        Self::Static(u256_be(value))
    }

    /// A `bytes` value.
    fn bytes(payload: &[u8]) -> Self {
        Self::Dynamic(encode_dynamic_bytes(payload))
    }
}

/// Encode an ABI tuple: one head word per component, then the dynamic
/// components in order.  Offsets count from the start of the tuple.
/// Calldata arguments are such a tuple.
fn encode_tuple(values: &[AbiValue]) -> Vec<u8> {
    let mut tail = Vec::new();
    let mut out = Vec::with_capacity(values.len() * 32);
    for value in values {
        match value {
            AbiValue::Static(word) => out.extend_from_slice(word),
            AbiValue::Dynamic(encoded) => {
                out.extend_from_slice(&u256_be((values.len() * 32 + tail.len()) as u128));
                tail.extend_from_slice(encoded);
            }
        }
    }
    out.extend_from_slice(&tail);
    out
}

/// Encode an `OpenedCell[]`: the length, then the elements as a tuple
/// of dynamic values.
fn encode_opened_cell_array(cells: &[OpenedCell]) -> Vec<u8> {
    let elements: Vec<AbiValue> = cells
        .iter()
        .map(|c| AbiValue::Dynamic(encode_opened_cell(c)))
        .collect();
    let mut out = u256_be(cells.len() as u128).to_vec();
    out.extend_from_slice(&encode_tuple(&elements));
    out
}

/// Encode one `OpenedCell`, `(uint8 cellKind, uint256 keyA, uint256
/// keyB, bytes preValue)`.
fn encode_opened_cell(c: &OpenedCell) -> Vec<u8> {
    encode_tuple(&[
        AbiValue::word(u128::from(c.cell_kind)),
        AbiValue::word(c.key_a),
        AbiValue::word(c.key_b),
        AbiValue::bytes(&c.pre_value),
    ])
}

/// Encode one `SmtMultiVerifier::Proof`, `(bytes gapMask, bytes32[]
/// siblings, (bytes32, bytes32)[] witnesses)`.
fn encode_tree_proof(proof: &TreeProof) -> Vec<u8> {
    encode_tuple(&[
        AbiValue::bytes(&proof.gap_mask),
        AbiValue::Dynamic(encode_word_array(&proof.siblings, TreeProof::SIBLING_BYTES)),
        AbiValue::Dynamic(encode_word_array(
            &proof.witnesses,
            TreeProof::WITNESS_BYTES,
        )),
    ])
}

/// Encode an array of static elements held as one byte region: the
/// element count, then the region, which is already the elements' ABI
/// form.
fn encode_word_array(region: &[u8], element_bytes: usize) -> Vec<u8> {
    let mut out = u256_be((region.len() / element_bytes) as u128).to_vec();
    out.extend_from_slice(region);
    out
}

/// Encode a `bytes` value: 32-byte length + payload + zero
/// padding to the next 32-byte boundary.
fn encode_dynamic_bytes(payload: &[u8]) -> Vec<u8> {
    let len = payload.len();
    let padded_len = (len + 31) & !31; // round up to multiple of 32
    let mut out = Vec::with_capacity(32 + padded_len);
    out.extend_from_slice(&u256_be(len as u128));
    out.extend_from_slice(payload);
    // Zero padding.
    out.extend(std::iter::repeat_n(0u8, padded_len - len));
    out
}

/// Encode a `claimTimeout(uint256 gameId)` call.
#[must_use]
pub fn encode_claim_timeout_calldata(game_id: u128) -> Vec<u8> {
    let mut out = Vec::with_capacity(4 + 32);
    out.extend_from_slice(&MethodSelector::ClaimTimeout.selector());
    out.extend_from_slice(&u256_be(game_id));
    out
}

/// Encode a `u128` as a 32-byte big-endian left-padded ABI word
/// (matching Solidity's `uint256` encoding).
fn u256_be(v: u128) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[16..32].copy_from_slice(&v.to_be_bytes());
    out
}

/// Encode a `bool` as a 32-byte left-padded ABI word.
fn bool_word(v: bool) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[31] = u8::from(v);
    out
}

/// A signed L1 transaction ready for broadcast.  The `tx_hash`
/// is the canonical Ethereum transaction hash (keccak256 of
/// the serialized signed bytes for legacy txs, or the EIP-2718
/// type-prefixed bytes for typed txs); it is knowable BEFORE
/// the L1 broadcast, which is the load-bearing property that
/// lets the observer persist a pre-submit intent record.
#[derive(Clone, Debug)]
pub struct PreparedTx {
    /// The 32-byte canonical Ethereum tx hash.
    pub tx_hash: [u8; 32],
    /// The serialized signed transaction bytes ready for
    /// `eth_sendRawTransaction`.
    pub raw_bytes: Vec<u8>,
}

/// Submitter trait — abstracts L1 transaction signing +
/// broadcasting.  Production deployments use the JSON-RPC impl;
/// tests use the mock.
///
/// ## Pre-submit intent discipline
///
/// The two-step `build_and_sign` + `broadcast` split lets the
/// observer:
///
///   1. Build + sign the tx — knows `tx_hash` before any L1
///      contact.
///   2. Persist a `ResponseRecord` with the known `tx_hash` and
///      `status = Pending` (intent recorded).
///   3. `commit_batch` — persistence is durable.
///   4. Broadcast — actually hit the L1 RPC.
///
/// On a crash between steps 3 and 4, the next process restart
/// sees the intent record and can re-broadcast (using the
/// stored `raw_bytes`).  This closes the H-1 audit-pass-3
/// gap where the previous single-step `submit` API could
/// silently lose the intent under a `commit_batch` failure
/// between submission and persistence.
pub trait Submitter {
    /// Build and sign a transaction carrying `calldata`.
    /// Returns a [`PreparedTx`] whose `tx_hash` is the
    /// canonical Ethereum tx hash and whose `raw_bytes` are
    /// ready for `eth_sendRawTransaction`.
    ///
    /// **No network I/O.**  The mock implementation is purely
    /// computational; the production implementation may need
    /// `eth_estimateGas` / `eth_feeHistory` to set gas limits
    /// and fee tiers — those are network calls but the actual
    /// transaction is NOT broadcast at this stage.
    ///
    /// # Errors
    ///
    /// See [`SubmitError`].
    fn build_and_sign(&self, calldata: &[u8]) -> Result<PreparedTx, SubmitError>;

    /// Broadcast a previously-prepared transaction via
    /// `eth_sendRawTransaction`.  Idempotent at the
    /// `tx_hash` level: re-broadcasting the same prepared tx
    /// after a crash recovery is safe (the L1 RPC will return
    /// "already known" rather than error).
    ///
    /// # Errors
    ///
    /// See [`SubmitError`].
    fn broadcast(&self, prepared: &PreparedTx) -> Result<(), SubmitError>;

    /// Check whether a previously-broadcast tx has been
    /// included on L1.  Returns `Some(true)` if confirmed,
    /// `Some(false)` if pending, `None` if dropped (the tx was
    /// re-orged out or never mined).
    ///
    /// # Errors
    ///
    /// See [`SubmitError`].
    fn check_inclusion(&self, tx_hash: &[u8; 32]) -> Result<Option<bool>, SubmitError>;

    /// Signal to the submitter that a previous `broadcast` call
    /// failed.  The submitter MAY use this to invalidate any
    /// in-memory state (e.g., a nonce cache) so that the next
    /// `build_and_sign` re-discovers the canonical state from
    /// the RPC.
    ///
    /// **Why this exists.**  The audit-pass-4 peek/commit nonce
    /// discipline ensures the cache is only bumped after a
    /// SIGN-time success.  But a BROADCAST-time failure (e.g.,
    /// RPC connection refused, "underpriced", etc.) still leaves
    /// the cache pointing at `N+1` while nonce `N` was never
    /// consumed on L1.  Without re-syncing, the next sign would
    /// pick `N+1` and L1 would reject it with "nonce too high".
    /// This trait method is the cross-cutting hook that lets the
    /// observer's `broadcast_and_update_status` recover.
    ///
    /// The default implementation is a no-op (sufficient for the
    /// `MockSubmitter`, which has no live nonce state).
    /// Production submitters (`JsonRpcSubmitter`) override it.
    fn invalidate_nonce_cache(&self) {
        // Default: no-op.
    }
}

/// In-memory mock submitter.  Records every submission for
/// inspection; reports tx-hashes derived from
/// `keccak256(calldata)` so tests get deterministic ids.
pub mod mock {
    use std::sync::Mutex;

    use sha3::{Digest, Keccak256};

    use super::{PreparedTx, SubmitError, Submitter};

    /// A recorded mock submission.
    #[allow(clippy::module_name_repetitions)]
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct MockSubmission {
        /// The calldata bytes submitted.
        pub calldata: Vec<u8>,
        /// The synthesised tx-hash.
        pub tx_hash: [u8; 32],
    }

    /// Mock submitter — records every submission and reports
    /// configurable inclusion-check results.
    #[allow(clippy::module_name_repetitions)]
    #[derive(Debug)]
    pub struct MockSubmitter {
        inner: Mutex<MockInner>,
    }

    #[derive(Debug, Default)]
    struct MockInner {
        submitted: Vec<MockSubmission>,
        /// If `true`, `submit` returns `RpcRejected("mock rejection")`.
        next_reject: bool,
        /// Map from `tx_hash` → inclusion-check result.  Defaults
        /// to `Some(true)` (confirmed).
        inclusion_map: std::collections::HashMap<[u8; 32], Option<bool>>,
        /// Counter — number of times `invalidate_nonce_cache` has
        /// been called.  Used by tests to verify the observer
        /// correctly signals broadcast failures to the submitter.
        invalidate_count: usize,
    }

    impl Default for MockSubmitter {
        fn default() -> Self {
            Self::new()
        }
    }

    impl MockSubmitter {
        /// Construct an empty mock submitter.
        #[must_use]
        pub fn new() -> Self {
            Self {
                inner: Mutex::new(MockInner::default()),
            }
        }

        /// Read-accessor for the submission history.
        #[must_use]
        pub fn submissions(&self) -> Vec<MockSubmission> {
            self.inner
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .submitted
                .clone()
        }

        /// Configure the next `submit` to return `RpcRejected`.
        pub fn set_next_reject(&self) {
            self.inner
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .next_reject = true;
        }

        /// Configure a specific tx-hash's inclusion outcome.
        pub fn set_inclusion(&self, tx_hash: [u8; 32], inclusion: Option<bool>) {
            self.inner
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .inclusion_map
                .insert(tx_hash, inclusion);
        }

        /// Read the `invalidate_nonce_cache` call count.  Tests
        /// use this to verify the observer correctly signals
        /// broadcast failures via the trait hook.
        #[must_use]
        pub fn invalidate_count(&self) -> usize {
            self.inner
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .invalidate_count
        }
    }

    impl Submitter for MockSubmitter {
        fn build_and_sign(&self, calldata: &[u8]) -> Result<PreparedTx, SubmitError> {
            // The mock's `tx_hash` is deterministic per calldata
            // for test reproducibility.  The `raw_bytes` is the
            // calldata itself — the mock has no real transaction
            // envelope.  Production submitters override.
            let mut hasher = Keccak256::new();
            hasher.update(calldata);
            let digest = hasher.finalize();
            let mut tx_hash = [0u8; 32];
            tx_hash.copy_from_slice(&digest);
            Ok(PreparedTx {
                tx_hash,
                raw_bytes: calldata.to_vec(),
            })
        }

        fn broadcast(&self, prepared: &PreparedTx) -> Result<(), SubmitError> {
            let mut inner = self
                .inner
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if inner.next_reject {
                inner.next_reject = false;
                return Err(SubmitError::RpcRejected("mock rejection".into()));
            }
            inner.submitted.push(MockSubmission {
                calldata: prepared.raw_bytes.clone(),
                tx_hash: prepared.tx_hash,
            });
            Ok(())
        }

        fn check_inclusion(&self, tx_hash: &[u8; 32]) -> Result<Option<bool>, SubmitError> {
            let inner = self
                .inner
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            Ok(inner
                .inclusion_map
                .get(tx_hash)
                .copied()
                .unwrap_or(Some(true)))
        }

        fn invalidate_nonce_cache(&self) {
            let mut inner = self
                .inner
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            inner.invalidate_count += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        encode_calldata, encode_claim_timeout_calldata, encode_respond_calldata,
        encode_submit_calldata, encode_terminate_calldata, MethodSelector, OpenedCell, SubmitError,
    };
    use crate::game::{Claim, StateCommit};
    use crate::strategy::{HonestMove, TerminateBundle, TreeProof};
    use crate::submitter::mock::MockSubmitter;
    use crate::submitter::Submitter;

    fn commit(seed: u8) -> StateCommit {
        let mut out = [0u8; 32];
        out[0] = seed;
        out
    }

    /// Method selectors are distinct.
    #[test]
    fn method_selectors_distinct() {
        let selectors = [
            MethodSelector::SubmitMidpoint.selector(),
            MethodSelector::RespondToMidpoint.selector(),
            MethodSelector::TerminateOnSingleStep.selector(),
            MethodSelector::ClaimTimeout.selector(),
        ];
        for (i, a) in selectors.iter().enumerate() {
            for (j, b) in selectors.iter().enumerate() {
                if i != j {
                    assert_ne!(a, b, "selectors {i} and {j} collide");
                }
            }
        }
    }

    /// Audit-pass-4-round-3 regression: pin every method
    /// selector against the canonical value `forge inspect`
    /// reports for the deployed `KnomosisFaultProofGame`.  A
    /// Solidity-side rename / signature change would silently
    /// produce wrong calldata on-chain; this test breaks the
    /// build instead.
    /// Every production `MethodSelector` matches the COMPILED contract.
    ///
    /// The pin is loaded from `method_selectors.json`, which
    /// `solidity/scripts/export_method_selectors.py` emits from
    /// `solidity/out/**`.  That indirection is the whole point: an
    /// earlier pin re-derived its expectation from the same signature
    /// string the code under test returns, so a wrong signature changed
    /// both sides together and the test could not fail.  It did not:
    /// `terminateOnSingleStep` was spelled with a trailing
    /// `bytes32 claimedPostCommit` the contract does not take, the
    /// selector was `2f32c798` instead of `0a5836ef`, and every honest
    /// terminate hit the fallback and reverted.
    ///
    /// Loading the compiled artifact means a signature change on the
    /// Solidity side breaks this build.
    #[test]
    fn method_selectors_pinned_against_solidity_abi() {
        /// Find `"<signature>": "<selector>"` in the fixture and return
        /// the selector bytes.  A missing signature means the contract
        /// does not expose it — which is the drift this test exists to
        /// catch, so it fails rather than skipping.
        fn selector_of(section: &str, signature: &str) -> [u8; 4] {
            let key = format!("\"{signature}\": \"");
            let start = section
                .find(&key)
                .unwrap_or_else(|| panic!("contract does not expose `{signature}`"))
                + key.len();
            let hex = &section[start..start + 8];
            let mut out = [0u8; 4];
            for (i, byte) in out.iter_mut().enumerate() {
                *byte = u8::from_str_radix(&hex[i * 2..i * 2 + 2], 16).expect("hex selector");
            }
            out
        }

        let raw = std::fs::read_to_string(
            std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../tests/cross-stack/method_selectors.json"),
        )
        .expect("method_selectors.json missing; run solidity/scripts/export_method_selectors.py");
        let game = raw
            .split("\"KnomosisFaultProofGame\": {")
            .nth(1)
            .expect("fixture has no KnomosisFaultProofGame section");

        for variant in [
            MethodSelector::SubmitMidpoint,
            MethodSelector::RespondToMidpoint,
            MethodSelector::ClaimTimeout,
            MethodSelector::TerminateOnSingleStep,
        ] {
            assert_eq!(
                variant.selector(),
                selector_of(game, variant.signature()),
                "selector drift for `{}`; the Rust table and the compiled \
                 contract disagree",
                variant.signature(),
            );
        }
    }

    /// Method-selector encoding matches expected calldata-prefix
    /// shape.  We don't pin the actual selector bytes here (they'd
    /// require computing keccak256 by hand); instead, check the
    /// selector length and that `signature()` round-trips.
    #[test]
    fn method_selector_length_4() {
        for m in [
            MethodSelector::SubmitMidpoint,
            MethodSelector::RespondToMidpoint,
            MethodSelector::TerminateOnSingleStep,
            MethodSelector::ClaimTimeout,
        ] {
            assert_eq!(m.selector().len(), 4);
            assert!(!m.signature().is_empty());
        }
    }

    /// `encode_calldata(NoMove)` errors.
    #[test]
    fn no_move_errors() {
        let err = encode_calldata(1, HonestMove::NoMove).unwrap_err();
        assert!(matches!(err, SubmitError::NoMove));
    }

    /// `encode_calldata(Submit(_))` uses the submit calldata
    /// encoding.
    #[test]
    fn submit_uses_submit_calldata() {
        let c = Claim {
            idx: 32,
            commit: commit(99),
        };
        let bytes = encode_calldata(42, HonestMove::Submit(c)).unwrap();
        // 4-byte selector + 32 (u256 game id) + 32 (bytes32 commit).
        assert_eq!(bytes.len(), 68);
        assert_eq!(&bytes[0..4], &MethodSelector::SubmitMidpoint.selector());
    }

    /// `encode_calldata(RespondAgree)` uses the respond calldata.
    #[test]
    fn respond_agree_uses_respond_calldata() {
        let bytes = encode_calldata(42, HonestMove::RespondAgree).unwrap();
        assert_eq!(bytes.len(), 68);
        assert_eq!(&bytes[0..4], &MethodSelector::RespondToMidpoint.selector());
        // Last byte is the bool: 1 = true.
        assert_eq!(bytes[67], 1);
    }

    /// `encode_calldata(RespondDisagree)` uses the respond
    /// calldata with `agree=false`.
    #[test]
    fn respond_disagree_uses_respond_calldata() {
        let bytes = encode_calldata(42, HonestMove::RespondDisagree).unwrap();
        assert_eq!(bytes.len(), 68);
        assert_eq!(&bytes[0..4], &MethodSelector::RespondToMidpoint.selector());
        assert_eq!(bytes[67], 0);
    }

    /// `encode_calldata` refuses a terminate move: its calldata needs
    /// the exported bundle.
    #[test]
    fn terminate_calldata_needs_a_bundle() {
        let err = encode_calldata(
            42,
            HonestMove::TerminateOnSingleStep {
                expected_post_commit: commit(7),
            },
        )
        .unwrap_err();
        assert!(matches!(err, SubmitError::TerminateNotImplemented));
    }

    /// `encode_claim_timeout_calldata` length is 4 + 32 = 36.
    #[test]
    fn claim_timeout_calldata_length() {
        let bytes = encode_claim_timeout_calldata(42);
        assert_eq!(bytes.len(), 36);
        assert_eq!(&bytes[0..4], &MethodSelector::ClaimTimeout.selector());
    }

    /// `encode_terminate_calldata` agrees byte for byte with an
    /// independent ABI encoder: the digest is `cast keccak` of `cast
    /// calldata <signature>` on the same arguments.  Every dynamic
    /// component differs in length, so no misplaced offset can cancel.
    #[test]
    fn terminate_calldata_matches_an_independent_encoder() {
        use sha3::Digest as _;
        let bundle = TerminateBundle {
            action_kind: 0,
            action_fields: vec![1, 2, 3, 4],
            signer: 999,
            opened_cells: vec![
                OpenedCell {
                    cell_kind: 0,
                    key_a: 7,
                    key_b: 11,
                    pre_value: vec![0xAA, 0xBB, 0xCC],
                },
                OpenedCell {
                    cell_kind: 14,
                    key_a: 0,
                    key_b: 0,
                    pre_value: vec![],
                },
            ],
            proof: TreeProof {
                gap_mask: [&[0xFF][..], &[0; 32]].concat(),
                siblings: vec![0xDD; 8 * 32],
                witnesses: vec![],
            },
            registry_value: vec![0x77; 42],
            registry_proof: TreeProof {
                gap_mask: vec![],
                siblings: vec![],
                witnesses: vec![0xEE; 2 * 64],
            },
            ..TerminateBundle::default()
        };
        let action_proof = TreeProof {
            gap_mask: vec![0x01],
            siblings: vec![0xBB; 32],
            witnesses: vec![0xCC; 64],
        };
        let calldata = encode_terminate_calldata(123, &bundle, &[0x11; 65], &action_proof);
        assert_eq!(calldata.len(), 2212);
        assert_eq!(
            hex::encode(sha3::Keccak256::digest(&calldata)),
            "a10cc68fb4575cfa7ce8d807057ee13d6ca85a3726f9441d72d91f1c938671fc"
        );
    }

    /// `OpenedCell`-tuple encoding: head/tail boundaries checked.
    /// One cell with an empty `pre_value` produces a tuple of exactly
    /// 4×32 head + 32 (length word only, no payload) = 160 bytes.
    #[test]
    fn opened_cell_tuple_with_empty_pre_value() {
        use super::{encode_opened_cell, OpenedCell};
        let cell = OpenedCell {
            cell_kind: 1,
            key_a: 0,
            key_b: 0,
            pre_value: vec![],
        };
        let bytes = encode_opened_cell(&cell);
        assert_eq!(bytes.len(), 4 * 32 + 32);
        // The preValue offset (word 3) is `4 * 32 = 128`.
        let mut expected_offset = [0u8; 32];
        expected_offset[31] = 128;
        assert_eq!(&bytes[3 * 32..4 * 32], &expected_offset);
        // Following it lands on a zero length word.
        assert_eq!(&bytes[128..160], [0u8; 32].as_slice());
    }

    /// A `pre_value` whose length is not a multiple of 32 is padded to
    /// a word boundary, and the tuple's total length reflects the
    /// PADDED tail — a decoder sizing the tuple from the raw length
    /// would land mid-padding on the next element.
    #[test]
    fn opened_cell_tuple_pads_the_value_to_a_word() {
        use super::{encode_opened_cell, OpenedCell};
        let cell = OpenedCell {
            cell_kind: 0,
            key_a: 1,
            key_b: 2,
            pre_value: vec![0xDE, 0xAD, 0xBE],
        };
        let bytes = encode_opened_cell(&cell);
        // 128 head + 32 length + 32 padded payload.
        assert_eq!(bytes.len(), 192);
        let mut expected_len = [0u8; 32];
        expected_len[31] = 3;
        assert_eq!(&bytes[128..160], &expected_len);
        assert_eq!(&bytes[160..163], &[0xDE, 0xAD, 0xBE]);
        assert_eq!(&bytes[163..192], [0u8; 29].as_slice());
    }

    /// Empty `opened` array: length=0, no pointers, no data.
    #[test]
    fn encode_opened_cell_array_empty() {
        use super::encode_opened_cell_array;
        let bytes = encode_opened_cell_array(&[]);
        assert_eq!(bytes.len(), 32);
        assert_eq!(bytes, vec![0u8; 32]);
    }

    /// **The array's element pointers are relative to the start of the
    /// pointer region, and account for each element's PADDED size.**
    /// Two cells whose values pad differently is the shape a
    /// fixed-stride reader gets wrong.
    #[test]
    fn encode_opened_cell_array_pointers_follow_padded_elements() {
        use super::{encode_opened_cell_array, OpenedCell};
        let cells = [
            OpenedCell {
                cell_kind: 0,
                key_a: 1,
                key_b: 2,
                pre_value: vec![0xAA; 3],
            },
            OpenedCell {
                cell_kind: 1,
                key_a: 3,
                key_b: 0,
                pre_value: vec![],
            },
        ];
        let bytes = encode_opened_cell_array(&cells);
        // length + 2 pointers + (192-byte element) + (160-byte element)
        assert_eq!(bytes.len(), 32 + 64 + 192 + 160);
        let mut want_len = [0u8; 32];
        want_len[31] = 2;
        assert_eq!(&bytes[0..32], &want_len);
        // Pointer 0 = 64 (past both pointers).
        let mut p0 = [0u8; 32];
        p0[31] = 64;
        assert_eq!(&bytes[32..64], &p0);
        // Pointer 1 = 64 + 192 = 256.
        let mut p1 = [0u8; 32];
        p1[30] = 1;
        assert_eq!(&bytes[64..96], &p1);
    }

    /// `ActionKind` byte values match the documented
    /// constructor tags (mirror of Lean's `Authority.Action`).
    /// GP.3.3 closure: pins the two new Workstream-GP variants
    /// at indices 19 / 20 so cross-stack drift is caught at
    /// build time.
    #[test]
    fn action_kind_byte_values() {
        use super::ActionKind;
        assert_eq!(ActionKind::Transfer as u8, 0);
        assert_eq!(ActionKind::Mint as u8, 1);
        assert_eq!(ActionKind::Burn as u8, 2);
        assert_eq!(ActionKind::FaultProofResolution as u8, 18);
        assert_eq!(ActionKind::DepositWithFee as u8, 19);
        assert_eq!(ActionKind::TopUpActionBudget as u8, 20);
        assert_eq!(ActionKind::TopUpActionBudgetFor as u8, 21);
        assert_eq!(ActionKind::ClaimBudgetRefund as u8, 22);
        // 23 is the retired ammSwap's permanent hole — no variant.
        assert_eq!(ActionKind::ReclaimAmmReserves as u8, 24);
        assert_eq!(ActionKind::ReserveSwap as u8, 25);
    }

    /// Game id is encoded as 32-byte big-endian.
    #[test]
    fn game_id_encoded_as_32_byte_be() {
        let bytes = encode_submit_calldata(0xFEED_BEEF, commit(1));
        // Selector + u256(0xFEEDBEEF padded) + commit
        // u256 of 0xFEEDBEEF: 28 zero bytes then 4 bytes BE.
        let id_word = &bytes[4..36];
        assert_eq!(&id_word[28..32], &0xFEED_BEEFu32.to_be_bytes());
        for b in &id_word[..28] {
            assert_eq!(*b, 0);
        }
    }

    /// Game id `u128::MAX` is encoded correctly.
    #[test]
    fn game_id_u128_max_encoded() {
        let bytes = encode_submit_calldata(u128::MAX, commit(1));
        // u128::MAX = upper 16 bytes zero, lower 16 bytes 0xFF.
        let id_word = &bytes[4..36];
        for b in &id_word[..16] {
            assert_eq!(*b, 0);
        }
        for b in &id_word[16..32] {
            assert_eq!(*b, 0xFF);
        }
    }

    /// Bool encoding pads correctly.
    #[test]
    fn bool_encoding_padded() {
        let bytes = encode_respond_calldata(1, true);
        // The bool word is the last 32 bytes.
        let bool_word = &bytes[36..68];
        for b in &bool_word[..31] {
            assert_eq!(*b, 0);
        }
        assert_eq!(bool_word[31], 1);
    }

    /// Mock submitter records broadcasts via the new two-step
    /// `build_and_sign` + `broadcast` API.
    #[test]
    fn mock_submitter_records_broadcast() {
        let m = MockSubmitter::new();
        let calldata = vec![1u8, 2, 3, 4];
        let prepared = m.build_and_sign(&calldata).unwrap();
        // The prepared `tx_hash` is the deterministic
        // keccak256(calldata).  The `raw_bytes` is calldata.
        assert_eq!(prepared.raw_bytes, calldata);
        // build_and_sign should NOT record into `submissions`
        // (it's a build-only step; broadcast records).
        assert_eq!(m.submissions().len(), 0);
        m.broadcast(&prepared).unwrap();
        let recorded = m.submissions();
        assert_eq!(recorded.len(), 1);
        assert_eq!(recorded[0].calldata, calldata);
        assert_eq!(recorded[0].tx_hash, prepared.tx_hash);
    }

    /// Mock submitter's tx-hash is deterministic
    /// (keccak256(calldata)).
    #[test]
    fn mock_submitter_tx_hash_deterministic() {
        let m1 = MockSubmitter::new();
        let m2 = MockSubmitter::new();
        let calldata = vec![5u8, 6, 7];
        let p1 = m1.build_and_sign(&calldata).unwrap();
        let p2 = m2.build_and_sign(&calldata).unwrap();
        assert_eq!(p1.tx_hash, p2.tx_hash);
    }

    /// Mock submitter `set_next_reject` triggers a typed
    /// error on the next broadcast call.
    #[test]
    fn mock_submitter_set_next_reject() {
        let m = MockSubmitter::new();
        m.set_next_reject();
        let p1 = m.build_and_sign(&[1u8]).unwrap();
        let err = m.broadcast(&p1).unwrap_err();
        assert!(matches!(err, SubmitError::RpcRejected(_)));
        // Subsequent broadcasts succeed.
        let p2 = m.build_and_sign(&[2u8]).unwrap();
        m.broadcast(&p2).unwrap();
    }

    /// Mock submitter inclusion-check default: `Some(true)`.
    #[test]
    fn mock_submitter_inclusion_default_confirmed() {
        let m = MockSubmitter::new();
        let p = m.build_and_sign(&[1u8]).unwrap();
        m.broadcast(&p).unwrap();
        assert_eq!(m.check_inclusion(&p.tx_hash).unwrap(), Some(true));
    }

    /// Mock submitter inclusion-check honors `set_inclusion`.
    #[test]
    fn mock_submitter_inclusion_configurable() {
        let m = MockSubmitter::new();
        let p = m.build_and_sign(&[1u8]).unwrap();
        m.broadcast(&p).unwrap();
        m.set_inclusion(p.tx_hash, Some(false));
        assert_eq!(m.check_inclusion(&p.tx_hash).unwrap(), Some(false));
        m.set_inclusion(p.tx_hash, None);
        assert_eq!(m.check_inclusion(&p.tx_hash).unwrap(), None);
    }

    /// `build_and_sign` is purely computational — no network
    /// I/O — so it never fails for the mock.  Property of the
    /// trait contract.
    #[test]
    fn mock_build_and_sign_is_pure() {
        let m = MockSubmitter::new();
        let p = m.build_and_sign(&[]).unwrap();
        assert_eq!(p.raw_bytes.len(), 0);
        // Tx hash for empty calldata is keccak256("") =
        // 0xc5d2... which is the canonical empty-input hash.
        // Just verify it's non-zero.
        assert_ne!(p.tx_hash, [0u8; 32]);
    }

    /// `build_and_sign` + `broadcast` separation: the broadcast can
    /// happen multiple times for the same prepared tx without
    /// computing the hash twice (idempotent at the tx-hash level).
    #[test]
    fn mock_broadcast_idempotent_at_tx_hash_level() {
        let m = MockSubmitter::new();
        let p = m.build_and_sign(&[1u8, 2, 3]).unwrap();
        m.broadcast(&p).unwrap();
        m.broadcast(&p).unwrap();
        // Both broadcasts are recorded — the mock doesn't
        // dedup.  Production submitters MAY dedup at the
        // network layer (eth_sendRawTransaction returns
        // "already known"), but the mock is intentionally
        // dumb so tests can observe re-broadcast attempts.
        assert_eq!(m.submissions().len(), 2);
    }

    /// Selectors for different methods are non-zero.
    #[test]
    fn selectors_non_zero() {
        for m in [
            MethodSelector::SubmitMidpoint,
            MethodSelector::RespondToMidpoint,
            MethodSelector::TerminateOnSingleStep,
            MethodSelector::ClaimTimeout,
        ] {
            assert_ne!(m.selector(), [0u8; 4]);
        }
    }

    /// The JSON one opened cell of `knomosis export-terminate-bundle`
    /// arrives as: keys as 16 hex digits, the value as hex.
    fn opened_cell_json(pre_value_hex: &str) -> String {
        format!(
            r#"{{"cell_kind":0,"key_a":"0000000000000007","key_b":"0000000000000001","pre_value":"{pre_value_hex}"}}"#
        )
    }

    /// `OpenedCell` parses the Lean emitter's text and re-serialises to
    /// the same bytes.
    #[test]
    fn opened_cell_round_trips_the_lean_wire_text() {
        use super::OpenedCell;
        let json = opened_cell_json("00ab");
        let parsed: OpenedCell = serde_json::from_str(&json).unwrap();
        let expected = OpenedCell {
            cell_kind: 0,
            key_a: 7,
            key_b: 1,
            pre_value: vec![0x00, 0xab],
        };
        assert_eq!(parsed, expected);
        assert_eq!(serde_json::to_string(&parsed).unwrap(), json);
    }

    /// Malformed hex, and a value above the allocation cap, are errors.
    #[test]
    fn opened_cell_rejects_malformed_and_oversize_values() {
        use super::{OpenedCell, MAX_CELL_VALUE_BYTES};
        assert!(serde_json::from_str::<OpenedCell>(&opened_cell_json("zz")).is_err());
        let oversize = "00".repeat(MAX_CELL_VALUE_BYTES + 1);
        assert!(serde_json::from_str::<OpenedCell>(&opened_cell_json(&oversize)).is_err());
    }

    // -------------------------------------------------------------
    // Workstream SVC.5 tests: `encode_calldata_with_bundle`
    // -------------------------------------------------------------

    fn sample_bundle(commit_bytes: [u8; 32]) -> TerminateBundle {
        use super::OpenedCell;
        TerminateBundle {
            fixture_id: "log[0]".to_string(),
            action_kind: 1,
            action_fields: vec![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2],
            signer: 5,
            expected_post_commit: commit_bytes,
            opened_cells: vec![OpenedCell {
                cell_kind: 14,
                key_a: 0,
                key_b: 0,
                pre_value: vec![0u8; 36],
            }],
            proof: TreeProof::default(),
            // The batch binding (Workstream SB ruling R7): the
            // batched terminate calldata is refused without it.
            prev_end: Some(0),
            end_index: Some(1),
            batch_idx: Some(0),
            actions_root: Some([0xA0; 32]),
            action_key: Some([0xA1; 32]),
            leaf_commit: Some([0xA2; 32]),
            action_sig: Some(vec![0x11; 65]),
            action_proof: Some(TreeProof {
                gap_mask: vec![0x01],
                siblings: vec![0xBB; 32],
                witnesses: vec![0xCC; 64],
            }),
            registry_value: vec![0x02; 42],
            registry_proof: TreeProof::default(),
        }
    }

    /// `encode_calldata_with_bundle` for non-terminate moves
    /// delegates to `encode_calldata`.
    #[test]
    fn encode_with_bundle_delegates_for_non_terminate() {
        let c = commit(7);
        let claim = crate::game::Claim { idx: 42, commit: c };
        let with_bundle =
            crate::submitter::encode_calldata_with_bundle(10, HonestMove::Submit(claim), None)
                .unwrap();
        let without_bundle = encode_submit_calldata(10, c);
        assert_eq!(with_bundle, without_bundle);
    }

    /// `encode_calldata_with_bundle` for terminate WITHOUT a
    /// bundle returns `TerminateNotImplemented`.
    #[test]
    fn encode_with_bundle_terminate_without_bundle_errors() {
        let c = commit(7);
        let result = crate::submitter::encode_calldata_with_bundle(
            10,
            HonestMove::TerminateOnSingleStep {
                expected_post_commit: c,
            },
            None,
        );
        assert!(matches!(result, Err(SubmitError::TerminateNotImplemented)));
    }

    /// `encode_calldata_with_bundle` for terminate WITH a bundle
    /// returns full-form calldata.
    #[test]
    fn encode_with_bundle_terminate_with_bundle_succeeds() {
        let c = commit(7);
        let bundle = sample_bundle(c);
        let calldata = crate::submitter::encode_calldata_with_bundle(
            10,
            HonestMove::TerminateOnSingleStep {
                expected_post_commit: c,
            },
            Some(&bundle),
        )
        .unwrap();
        // Calldata must start with the full-form selector.
        assert!(calldata.len() >= 4);
        assert_eq!(
            &calldata[0..4],
            MethodSelector::TerminateOnSingleStep.selector()
        );
    }

    /// `encode_calldata_with_bundle` refuses when the bundle's
    /// `expected_post_commit` disagrees with the strategy's
    /// `expected_post_commit` (defence-in-depth against oracle
    /// drift).
    #[test]
    fn encode_with_bundle_terminate_commit_mismatch_errors() {
        let c1 = commit(7);
        let c2 = commit(8);
        let bundle = sample_bundle(c1);
        let result = crate::submitter::encode_calldata_with_bundle(
            10,
            HonestMove::TerminateOnSingleStep {
                expected_post_commit: c2,
            },
            Some(&bundle),
        );
        assert!(matches!(result, Err(SubmitError::BundleCommitMismatch)));
    }

    /// `encode_calldata_with_bundle` REFUSES a bundle without the
    /// batch binding (Workstream SB ruling R7): the batched
    /// `terminateOnSingleStep` authenticates the disputed action by
    /// inclusion proof, so calldata built from an unbound bundle
    /// would revert `ActionNotInBatch` on-chain — fail closed here.
    #[test]
    fn encode_with_bundle_refuses_a_bundle_without_the_batch_binding() {
        let c = commit(7);
        let mut bundle = sample_bundle(c);
        bundle.prev_end = None;
        bundle.end_index = None;
        bundle.batch_idx = None;
        bundle.actions_root = None;
        bundle.action_key = None;
        bundle.leaf_commit = None;
        bundle.action_sig = None;
        bundle.action_proof = None;
        let result = crate::submitter::encode_calldata_with_bundle(
            10,
            HonestMove::TerminateOnSingleStep {
                expected_post_commit: c,
            },
            Some(&bundle),
        );
        assert!(matches!(result, Err(SubmitError::MissingBatchBinding)));
    }
}
