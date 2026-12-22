-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.StepVMCoherence: the L1 field layout of an action
(Workstream SVC).

  * `actionKindByte`: the dispatcher byte, the constructor index of
    `Encoding.Action.encode` and of Solidity's `ActionKind`.
  * `actionFieldsForL1`: the packed fields the L1 step VM reads.
    Structured variants are fixed-width big-endian fields; the others
    carry their CBE payload.
  * `l1NextEntryHash`: one step of the L1 log-entry chain.

`Bridge/CrossCheck/StepVM.lean` pins the layout byte for byte against
Solidity.  This module is **not** part of the trusted computing base.
-/

import LegalKernel.Authority.Action
import LegalKernel.Bridge.HashAdaptor
import LegalKernel.Bridge.State
import LegalKernel.Encoding.Encodable
import LegalKernel.FaultProof.Cell
import LegalKernel.FaultProof.StateCells
import LegalKernel.FaultProof.StepVariants
import LegalKernel.Runtime.Hash

namespace LegalKernel
namespace FaultProof
namespace StepVMCoherence

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Disputes
open LegalKernel.Encoding
open LegalKernel.FaultProof
open LegalKernel.Runtime

/-! ## `actionKindByte` — the constructor-index dispatcher byte

Mirrors `Encoding.Action.encode`'s leading-tag table (which uses
`Encodable.encode (T := Nat) <idx>`).  The Solidity-side
`KnomosisStepVM.ActionKind` enum has the same indices. -/

/-! ## Endian-encoding helpers

These match the byte layout `abi.encodePacked` produces in Solidity
0.8.x: each integer is big-endian, fixed-width per its declared type. -/

/-- Encode a `Nat` (assumed `< 2^64`) as 8 big-endian bytes.
    Matches Solidity's `abi.encodePacked(uint64)`. -/
def uint64BE (n : Nat) : ByteArray :=
  ByteArray.mk
    #[((n >>> 56) &&& 0xFF).toUInt8,
      ((n >>> 48) &&& 0xFF).toUInt8,
      ((n >>> 40) &&& 0xFF).toUInt8,
      ((n >>> 32) &&& 0xFF).toUInt8,
      ((n >>> 24) &&& 0xFF).toUInt8,
      ((n >>> 16) &&& 0xFF).toUInt8,
      ((n >>>  8) &&& 0xFF).toUInt8,
      ( n         &&& 0xFF).toUInt8]

/-- Encode a `Nat` (assumed `< 2^256`) as 32 big-endian bytes.
    Matches Solidity's `abi.encodePacked(uint256)`.  Inlined as
    a 32-element array literal so `rfl` can decide its size.

    The width for *value-carrying* fields in the L1 step-VM calldata
    layout.  `uint64BE` remains correct for identifiers, log indices,
    deposit ids and unit counts, which are `UInt64`-typed at the
    source and cannot exceed the narrower range; an amount can, and
    this layout is a *separate* encoding from the CBE codec with its
    own truncation boundary.  Widening one without the other would
    leave the fault proof unable to adjudicate a large-amount action,
    which is why the two move together.

    A 16-byte `uint256BE` sat here through the previous widening and
    is gone: nothing should be able to reach for a too-narrow amount
    encoder by accident, and `Laws.maxAmount` is `2^256` exactly so
    that this field and the CBE head have the same ceiling. -/
def uint256BE (n : Nat) : ByteArray :=
  ByteArray.mk
    #[((n >>> 248) &&& 0xFF).toUInt8,
      ((n >>> 240) &&& 0xFF).toUInt8,
      ((n >>> 232) &&& 0xFF).toUInt8,
      ((n >>> 224) &&& 0xFF).toUInt8,
      ((n >>> 216) &&& 0xFF).toUInt8,
      ((n >>> 208) &&& 0xFF).toUInt8,
      ((n >>> 200) &&& 0xFF).toUInt8,
      ((n >>> 192) &&& 0xFF).toUInt8,
      ((n >>> 184) &&& 0xFF).toUInt8,
      ((n >>> 176) &&& 0xFF).toUInt8,
      ((n >>> 168) &&& 0xFF).toUInt8,
      ((n >>> 160) &&& 0xFF).toUInt8,
      ((n >>> 152) &&& 0xFF).toUInt8,
      ((n >>> 144) &&& 0xFF).toUInt8,
      ((n >>> 136) &&& 0xFF).toUInt8,
      ((n >>> 128) &&& 0xFF).toUInt8,
      ((n >>> 120) &&& 0xFF).toUInt8,
      ((n >>> 112) &&& 0xFF).toUInt8,
      ((n >>> 104) &&& 0xFF).toUInt8,
      ((n >>>  96) &&& 0xFF).toUInt8,
      ((n >>>  88) &&& 0xFF).toUInt8,
      ((n >>>  80) &&& 0xFF).toUInt8,
      ((n >>>  72) &&& 0xFF).toUInt8,
      ((n >>>  64) &&& 0xFF).toUInt8,
      ((n >>>  56) &&& 0xFF).toUInt8,
      ((n >>>  48) &&& 0xFF).toUInt8,
      ((n >>>  40) &&& 0xFF).toUInt8,
      ((n >>>  32) &&& 0xFF).toUInt8,
      ((n >>>  24) &&& 0xFF).toUInt8,
      ((n >>>  16) &&& 0xFF).toUInt8,
      ((n >>>   8) &&& 0xFF).toUInt8,
      ( n          &&& 0xFF).toUInt8]

/-- Size of `uint64BE` is exactly 8. -/
theorem uint64BE_size (n : Nat) : (uint64BE n).size = 8 := by
  unfold uint64BE
  rfl

set_option maxHeartbeats 1000000 in
/-- **`uint64BE` determines its argument modulo `2 ^ 64`.**

    Proof strategy: byte-equality of the two encodings yields the
    eight big-endian byte equations; rewriting shifts as division and
    the `0xFF` mask as `% 256` turns them into linear div/mod facts
    `omega` can combine. -/
theorem uint64BE_mod {n₁ n₂ : Nat} (h : uint64BE n₁ = uint64BE n₂) :
    n₁ % 2 ^ 64 = n₂ % 2 ^ 64 := by
  -- ByteArray → Array → List → per-byte equations.
  unfold uint64BE at h
  injection h with harr
  have hlist := congrArg Array.toList harr
  simp only [List.cons.injEq, and_true] at hlist
  obtain ⟨e7, e6, e5, e4, e3, e2, e1, e0⟩ := hlist
  -- UInt8 equality → Nat-mod equality per byte.
  have toNat8 : ∀ {a b : Nat}, a.toUInt8 = b.toUInt8 → a % 256 = b % 256 := by
    intro a b hab
    have := congrArg UInt8.toNat hab
    simpa [Nat.toUInt8, UInt8.toNat_ofNat] using this
  have m7 := toNat8 e7
  have m6 := toNat8 e6
  have m5 := toNat8 e5
  have m4 := toNat8 e4
  have m3 := toNat8 e3
  have m2 := toNat8 e2
  have m1 := toNat8 e1
  have m0 := toNat8 e0
  -- Stage 1: shifts → division; mask → mod (`0xFF = 2 ^ 8 - 1`).
  -- Kept SEPARATE from the pow-reduction stage: in one pass the
  -- `Nat.reducePow` simproc rewrites `2 ^ 8 - 1` straight back to a
  -- numeral before the mask lemma can see the `&&& (2 ^ 8 - 1)`
  -- shape, the `&&&`s survive, and `omega` silently drops every
  -- hypothesis containing one.
  simp only [Nat.shiftRight_eq_div_pow,
             show (0xFF : Nat) = 2 ^ 8 - 1 from rfl,
             Nat.and_two_pow_sub_one_eq_mod] at m7 m6 m5 m4 m3 m2 m1 m0
  -- Stage 2: pows → numerals so `omega` sees plain div/mod facts.
  simp only [Nat.reducePow] at m7 m6 m5 m4 m3 m2 m1 m0 ⊢
  omega

/-- `uint64BE` is injective below `2 ^ 64`.  It truncates above
    (`uint64BE (2 ^ 64) = uint64BE 0`), so every consumer carries the
    bound or reads the value out of a `UInt64`. -/
theorem uint64BE_inj {n₁ n₂ : Nat} (h₁ : n₁ < 2 ^ 64) (h₂ : n₂ < 2 ^ 64)
    (h : uint64BE n₁ = uint64BE n₂) : n₁ = n₂ := by
  have := uint64BE_mod h
  rwa [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at this

/-- Size of `uint256BE` is exactly 32. -/
theorem uint256BE_size (n : Nat) : (uint256BE n).size = 32 := by
  unfold uint256BE
  rfl

/-- The constructor-index dispatcher byte for an `Action`.  Mirrors
    the Solidity `ActionKind` enum and `Encoding.Action.encode`'s
    leading-tag emission.  Frozen, append-only: a new variant takes
    the next index (currently `0..25`; `25` = `reserveSwap`). -/
def actionKindByte : Action → UInt8
  | .transfer _ _ _ _              => 0
  | .mint _ _ _                    => 1
  | .burn _ _ _                    => 2
  | .freezeResource _              => 3
  | .replaceKey _ _                => 4
  | .reward _ _ _                  => 5
  | .distributeOthers _ _ _        => 6
  | .proportionalDilute _ _ _      => 7
  | .dispute _                     => 8
  | .disputeWithdraw _             => 9
  | .verdict _                     => 10
  | .rollback _                    => 11
  | .registerIdentity _ _          => 12
  | .deposit _ _ _ _               => 13
  | .withdraw _ _ _ _              => 14
  | .declareLocalPolicy _          => 15
  | .revokeLocalPolicy             => 16
  | .faultProofChallenge _ _ _ _   => 17
  | .faultProofResolution _ _ _ _  => 18
  -- Workstream GP (v1.0): depositWithFee + topUpActionBudget.
  | .depositWithFee _ _ _ _ _ _ _ _  => 19
  | .topUpActionBudget _ _ _ _     => 20
  | .topUpActionBudgetFor _ _ _ _ _ => 21
  | .claimBudgetRefund _ _ _ _      => 22
  -- Index 23 (`ammSwap`) is RETIRED with the excised L1 embedded AMM;
  -- the dispatcher slot stays reserved and no kind may reuse it.
  | .reclaimAmmReserves _ _ _ _     => 24
  -- Workstream SB: the user-facing L2 swap.  Dispatcher index 25.
  -- The verifier-side derivation (`VerifierWrites`) and the Solidity
  -- root-computing kind-25 arm re-derive the constant-product quote
  -- from the opened pre-value cells at the shared
  -- `AmmMath.swapFeeBps`.
  | .reserveSwap _ _ _ _ _ _        => 25

/-! ## `actionFieldsForL1` — canonical byte layout per variant

For STRUCTURED variants (Transfer, Mint, Burn, FreezeResource,
ReplaceKey, Reward, DistributeOthers, ProportionalDilute,
RegisterIdentity, Deposit, Withdraw): the layout is a sequence of
fixed-width big-endian fields followed by any variable-length
trailing payload.  Field width is set by what the field *is*:
identifiers, log indices, deposit ids and budget-unit counts are
`uint64BE` (8 bytes); value-carrying amounts are `uint256BE`
(32 bytes).  This matches the Solidity `_stepXX` decoder's
`readFieldUint` reads byte-for-byte.

The amount width is not the CBE codec's.  `actionFieldsForL1` is a
*separate* encoding — untagged, big-endian, fixed-width — read only
by the L1 step VM, so it carried its own independent `2^64`
truncation boundary.  Widening the CBE head alone would have left
the fault proof unable to adjudicate an action whose amount the L2
can represent.

For OPAQUE variants (Dispute, DisputeWithdraw, Verdict, Rollback,
DeclareLocalPolicy, RevokeLocalPolicy, FaultProofChallenge,
FaultProofResolution): the L1's `_stepXX` only hashes the bytes
(`keccak256(actionFields)`); the internal structure is opaque.  We
use the Lean-side `Encodable.encode` payload directly, which is
the most natural cross-stack convention.

**Width discipline.**  Each `uint64BE` produces exactly 8 bytes;
each `uint256BE` exactly 32;
variable-length trailers (newKey, pk, recipientL1) are appended
as-is. -/

/-- The canonical byte layout the L1 step VM's `_stepXX` decoder
    consumes.  For structured variants this is a sequence of
    big-endian fixed-width fields plus any variable-length trailing
    payload; for opaque variants this is the Lean-side
    `Encodable.encode` payload (the L1 step VM only hashes it). -/
def actionFieldsForL1 : Action → ByteArray
  -- Structured variants: identifiers on `uint64BE`, amounts on
  -- `uint256BE`, e.g. `uint64BE r || uint64BE sender || ...`
  | .transfer r sender receiver amount =>
      uint64BE r.toNat ++ uint64BE sender.toNat ++
      uint64BE receiver.toNat ++ uint256BE amount
  | .mint r to amount =>
      uint64BE r.toNat ++ uint64BE to.toNat ++ uint256BE amount
  | .burn r fromActor amount =>
      uint64BE r.toNat ++ uint64BE fromActor.toNat ++ uint256BE amount
  | .freezeResource r =>
      uint64BE r.toNat
  | .replaceKey actor newKey =>
      -- `uint64BE actor || newKey-bytes` (variable trailer).
      uint64BE actor.toNat ++ newKey
  | .reward r to amount =>
      uint64BE r.toNat ++ uint64BE to.toNat ++ uint256BE amount
  | .distributeOthers r excluded amount =>
      uint64BE r.toNat ++ uint64BE excluded.toNat ++ uint256BE amount
  | .proportionalDilute r excluded totalReward =>
      uint64BE r.toNat ++ uint64BE excluded.toNat ++ uint256BE totalReward
  | .registerIdentity actor pk =>
      uint64BE actor.toNat ++ pk
  | .deposit r recipient amount depositId =>
      uint64BE r.toNat ++ uint64BE recipient.toNat ++
      uint256BE amount ++ uint64BE depositId
  | .withdraw r sender amount recipientL1 =>
      uint64BE r.toNat ++ uint64BE sender.toNat ++
      uint256BE amount ++ Bridge.EthAddress.toBytes recipientL1
  -- Opaque variants: use Lean's CBE encoding (the L1 step VM only
  -- hashes the bytes; structure is internal to both sides).
  | .dispute d =>
      ByteArray.mk (Encodable.encode (T := Dispute) d).toArray
  | .disputeWithdraw idx =>
      ByteArray.mk (Encodable.encode (T := Nat) idx).toArray
  | .verdict v =>
      ByteArray.mk (Encodable.encode (T := Verdict) v).toArray
  | .rollback targetIdx =>
      ByteArray.mk (Encodable.encode (T := Nat) targetIdx).toArray
  | .declareLocalPolicy policy =>
      ByteArray.mk (Encodable.encode (T := LocalPolicy) policy).toArray
  | .revokeLocalPolicy =>
      ByteArray.empty
  | .faultProofChallenge bindingHash startIdx endIdx challengerCommit =>
      ByteArray.mk (Encodable.encode (T := ByteArray) bindingHash).toArray ++
      ByteArray.mk (Encodable.encode (T := Nat) startIdx).toArray ++
      ByteArray.mk (Encodable.encode (T := Nat) endIdx).toArray ++
      ByteArray.mk (Encodable.encode (T := ByteArray) challengerCommit).toArray
  | .faultProofResolution bindingHash gameId winner revertFromIdx =>
      ByteArray.mk (Encodable.encode (T := ByteArray) bindingHash).toArray ++
      ByteArray.mk (Encodable.encode (T := Nat) gameId).toArray ++
      ByteArray.mk (Encodable.encode (T := Nat) winner.toNat).toArray ++
      ByteArray.mk (Encodable.encode (T := Nat) revertFromIdx).toArray
  -- Workstream GP (v1.0): depositWithFee is a structured variant:
  -- `uint64BE resource || uint64BE recipient || uint64BE poolActor ||
  -- uint256BE userAmount || uint256BE poolAmount || uint64BE budgetGrant
  -- || uint64BE depositId || uint256BE seedAmount`.  Mirrors the
  -- Solidity `_step19` decoder's byte-for-byte field reads.
  -- `budgetGrant` is a budget UNIT count and `depositId` an
  -- identifier, so both stay 8 bytes.  Workstream SB APPENDS the
  -- wei-denominated `seedAmount` (104 → 136 bytes), so every
  -- pre-existing field offset survives.
  | .depositWithFee r recipient poolActor userAmount poolAmount budgetGrant depositId
                     seedAmount =>
      uint64BE r.toNat ++ uint64BE recipient.toNat ++ uint64BE poolActor.toNat ++
      uint256BE userAmount ++ uint256BE poolAmount ++ uint64BE budgetGrant ++
      uint64BE depositId ++ uint256BE seedAmount
  -- topUpActionBudget is a structured variant:
  -- `uint64BE gasResource || uint256BE gasAmount || uint64BE budgetIncrement ||
  -- uint64BE poolActor`.  `gasAmount` is wei-denominated and so rides the
  -- wide field; `budgetIncrement` is a UNIT count and stays 8 bytes.  The
  -- signer is provided separately to the L1 step VM via the SignedAction
  -- payload, not encoded in the action fields.
  | .topUpActionBudget gasResource gasAmount budgetIncrement poolActor =>
      uint64BE gasResource.toNat ++ uint256BE gasAmount ++
      uint64BE budgetIncrement ++ uint64BE poolActor.toNat
  -- Workstream GP (GP.3.4 / GP.5.3): delegated top-up is a structured
  -- variant: `uint64BE recipient || uint64BE gasResource ||
  -- uint256BE gasAmount || uint64BE budgetIncrement || uint64BE
  -- poolActor`.  The kernel-state effect mirrors `topUpActionBudget`
  -- (debit signer at gasResource, credit poolActor); `recipient` and
  -- `budgetIncrement` are admission-layer fields (recipient consent +
  -- budget grant).
  | .topUpActionBudgetFor recipient gasResource gasAmount budgetIncrement poolActor =>
      uint64BE recipient.toNat ++ uint64BE gasResource.toNat ++
      uint256BE gasAmount ++ uint64BE budgetIncrement ++ uint64BE poolActor.toNat
  -- Workstream GP (GP.9.1): claimBudgetRefund is a structured variant:
  -- `uint64BE gasResource || uint64BE budgetUnits ||
  -- uint256BE weiPerBudgetUnit || uint64BE poolActor`.  The kernel-state
  -- effect (debit poolActor at gasResource by `budgetUnits ×
  -- weiPerBudgetUnit`, credit the signer/claimant) is the MIRROR of
  -- `topUpActionBudget`; `weiPerBudgetUnit` is decoded for layout
  -- symmetry (it determines the refund amount) while the signer
  -- (claimant) is provided to the L1 step VM via the SignedAction
  -- payload, not encoded in the action fields.
  -- `budgetUnits * weiPerBudgetUnit` can reach about 2^192, so the L1
  -- computes it in `uint256`.
  | .claimBudgetRefund gasResource budgetUnits weiPerBudgetUnit poolActor =>
      uint64BE gasResource.toNat ++ uint64BE budgetUnits ++
      uint256BE weiPerBudgetUnit ++ uint64BE poolActor.toNat
  -- Workstream GP (GP.11.10): reclaimAmmReserves is a structured
  -- variant: `uint64BE r || uint256BE amount || uint64BE reserveActor
  -- || uint64BE poolActor`.  The kernel-state effect (debit
  -- reserveActor at r by amount — its entire balance under the
  -- exact-sweep precondition — and credit poolActor the same amount)
  -- is mirrored byte-for-byte by the Solidity
  -- `_stepReclaimAmmReserves`.
  | .reclaimAmmReserves r amount reserveActor poolActor =>
      uint64BE r.toNat ++ uint256BE amount ++
      uint64BE reserveActor.toNat ++ uint64BE poolActor.toNat
  -- Workstream SB: reserveSwap is a structured variant:
  -- `uint64BE fromResource || uint64BE toResource || uint64BE user ||
  -- uint256BE amountIn || uint256BE minAmountOut || uint64BE
  -- reserveActor` (96 bytes: fromResource@0, toResource@8, user@16,
  -- amountIn@24, minAmountOut@56, reserveActor@88).  The kernel-state
  -- effect (the four chained balance writes priced by the
  -- constant-product quote over the reserve's opened pre-values) is
  -- re-derived — not read from the fields — by both stacks'
  -- verifier-side write derivations; `minAmountOut` is decoded so the
  -- evaluated precondition can check the slippage floor exactly as
  -- the law does.
  | .reserveSwap fromResource toResource user amountIn minAmountOut reserveActor =>
      uint64BE fromResource.toNat ++ uint64BE toResource.toNat ++
      uint64BE user.toNat ++ uint256BE amountIn ++ uint256BE minAmountOut ++
      uint64BE reserveActor.toNat

/-! ## The L1 log-entry chain

The L1 mirror of `Runtime.LogFile.LogEntry.hash`: it chains each batch's
state commitment and actions root to its predecessor.  Mirrored byte for
byte by `solidity/src/lib/LogChain.sol`. -/

/-- Extend the L1 log-entry chain by one entry:
    `hash(prevLogEntryHash ‖ stateCommit ‖ actionsRoot)`.

    Solidity spells this `keccak256(abi.encode(a, b, c))`, which for
    three `bytes32` values is their plain 96-byte concatenation — no
    offsets, no padding — so the mirror is a concatenation. -/
def l1NextEntryHash
    (prevLogEntryHash stateCommit actionsRoot : ByteArray) : ByteArray :=
  LegalKernel.Runtime.hashBytes (prevLogEntryHash ++ stateCommit ++ actionsRoot)

/-- The chain value is 32 bytes. -/
theorem l1NextEntryHash_size (p s a : ByteArray) :
    (l1NextEntryHash p s a).size = 32 :=
  LegalKernel.Runtime.hashBytes_size _

/-! ## Smoke checks -/

/-- `actionKindByte` agrees with the constructor index in
    `Encoding.Action.encode`. -/
example : actionKindByte (.transfer 0 0 0 0) = 0 := rfl
example : actionKindByte (.mint 0 0 0) = 1 := rfl
example : actionKindByte (.burn 0 0 0) = 2 := rfl
example : actionKindByte (.freezeResource 0) = 3 := rfl
example : actionKindByte (.faultProofResolution ByteArray.empty 0 0 0) = 18 := rfl

/-- `actionFieldsForL1` for RevokeLocalPolicy is empty (no
    fields).  Mechanical via `rfl`. -/
example : (actionFieldsForL1 .revokeLocalPolicy).size = 0 := rfl

end StepVMCoherence
end FaultProof
end LegalKernel
