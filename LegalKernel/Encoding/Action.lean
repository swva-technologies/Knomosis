-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Encoding.Action — `Encodable` instance for `Action`.

Phase 4 WU 4.3 + WU 4.6 + WU 4.7.  The `Action` inductive (defined
in `Authority/Action.lean`) is the boundary between the kernel's
operational `Transition`-shape and the deployment's first-order
data shape.  Every signed action that crosses a network, a disk, or
a signature lives in `Action`-space; this module provides the
canonical bytes for that space.

Encoding scheme (per Genesis Plan §8.8.3):

  * Each `Action` is encoded as a constructor-tag uint followed
    by the constructor's field encodings in declaration order.
  * Constructor indices are *frozen*: they match the inductive's
    declaration order.  Adding a new constructor must append at the
    end.

The constructor-tag map (frozen):

  | Tag | Constructor          | Fields (in order)                                       |
  |-----|----------------------|---------------------------------------------------------|
  | 0   | `transfer`           | `r`, `sender`, `receiver`, `amount`                     |
  | 1   | RETIRED (`mint`) | the decoder refuses the tag; never reuse |
  | 2   | RETIRED (`burn`) | the decoder refuses the tag; never reuse |
  | 3   | RETIRED (`freezeResource`) | the decoder refuses the tag; never reuse |
  | 4   | `replaceKey`         | `actor`, `newKey` (CBE bstr)                            |
  | 5   | RETIRED (`reward`) | the decoder refuses the tag; never reuse |
  | 6   | RETIRED (`distributeOthers`) | the decoder refuses the tag; never reuse |
  | 7   | RETIRED (`proportionalDilute`) | the decoder refuses the tag; never reuse |
  | 8   | RETIRED (`dispute`) | the decoder refuses the tag; never reuse |
  | 9   | RETIRED (`disputeWithdraw`) | the decoder refuses the tag; never reuse |
  | 10  | RETIRED (`verdict`) | the decoder refuses the tag; never reuse |
  | 11  | RETIRED (`rollback`) | the decoder refuses the tag; never reuse |
  | 12  | RETIRED (`registerIdentity`) | the decoder refuses the tag; never reuse |
  | 13  | `deposit`            | `r`, `recipient`, `amount`, `depositId`                 |
  | 14  | `withdraw`           | `r`, `sender`, `amount`, `recipientL1` (CBE bstr 20B)   |
  | 15  | `declareLocalPolicy` | `policy` (encoded via `Encoding.LocalPolicy`)           |
  | 16  | `revokeLocalPolicy`  | (no fields)                                             |
  | 17  | RETIRED (`faultProofChallenge`) | the decoder refuses the tag; never reuse |
  | 18  | RETIRED (`faultProofResolution`) | the decoder refuses the tag; never reuse |
  | 19  | `depositWithFee`     | `recipient`, `userAmount`, `poolAmount`, `depositId`, `seedAmount` |
  | 20  | `topUpActionBudget`  | `recipient`, `units`                                    |
  | 21  | RETIRED (`topUpActionBudgetFor`) | the decoder refuses the tag; never reuse |
  | 22  | RETIRED (`claimBudgetRefund`) | the decoder refuses the tag; never reuse |
  | 23  | RETIRED (`ammSwap`)  | the excised L1-AMM mirror — the decoder refuses tag 23; never reuse |
  | 24  | RETIRED (`reclaimAmmReserves`) | the decoder refuses the tag; never reuse  |
  | 25  | RETIRED (`reserveSwap`) | the decoder refuses the tag; never reuse         |
  | 26 to 31 | `room`          | the `RoomAction`'s own (`Encoding.Governance`)          |
  | 32  | `sellBudget`         | `units`                                                 |
  | 33, 34 | `swap`            | the `SwapAction`'s own (`Encoding.Swaps`)               |
  | 35 to 42 | `deal`          | the `DealAction`'s own (`Encoding.Deals`)               |

The `Action.fieldsBounded` predicate captures the canonical-encoding
bound on every numeric field: `< 2^256` for the wei-denominated amount
fields, which ride the 33-byte CBE amount head, and `< 2^64` for
identifiers, unit counts, nonces and deposit ids, which ride
the 9-byte uint head.  Round-trip and injectivity
hold for `Action`s that satisfy `fieldsBounded`; outside that range
the encoder is total but lossy.  Phase 5's runtime adaptor must gate
on `fieldsBounded` before applying `encode`.

This module is **not** part of the trusted computing base.  Bugs
here produce wrong serialisations, but cannot violate any kernel
invariant.
-/

import LegalKernel.Encoding.Governance
import LegalKernel.Encoding.Swaps
import LegalKernel.Encoding.Deals
import LegalKernel.Authority.Action
import LegalKernel.Authority.LocalPolicySemantics
import LegalKernel.Encoding.Encodable
import LegalKernel.Encoding.LocalPolicy
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace Encoding

open LegalKernel.Authority

/-! ## Numerical bound predicate

`Action.fieldsBounded a` holds when every numeric field of `a` fits
its canonical CBE head: the 32-byte amount payload (`< 2^256`) for
the wei-denominated amount fields, the 8-byte uint payload (`< 2^64`)
for everything else.  Phase 5's runtime adaptor gates on this before
serialising. -/

/-- The canonical-encoding bound on every numeric field of `a`:
    `< 2^256` for a wei-denominated amount, `< 2^64` for an
    identifier, unit count, nonce, index or deposit id.  For
    `replaceKey`, the public key's byte length is the relevant bound.
    For `declareLocalPolicy` it is the policy's own
    `fieldsBounded`. -/
def Action.fieldsBounded : Action → Prop
  | .transfer r s r' a            =>
      r.toNat < 256 ^ 8 ∧ s.toNat < 256 ^ 8 ∧ r'.toNat < 256 ^ 8 ∧ a < 256 ^ 32
  | .replaceKey actor newKey      => actor.toNat < 256 ^ 8 ∧ newKey.size < 256 ^ 8
  | .deposit r recipient amount d =>
      r.toNat < 256 ^ 8 ∧ recipient.toNat < 256 ^ 8 ∧
      amount < 256 ^ 32 ∧ d < 256 ^ 8
  | .withdraw r sender amount _rcp maxFee =>
      -- Audit-2: `recipientL1` is encoded as a 20-byte ByteArray
      -- (lossless via `EthAddress.toBytes`); no per-field bound
      -- needed (the EthAddress's bound `< 2^160` is enforced at
      -- the type level via `Fin (2^160)`, and the 20-byte encoded
      -- form is `< 2^64` unconditionally).
      r.toNat < 256 ^ 8 ∧ sender.toNat < 256 ^ 8 ∧
      amount < 256 ^ 32 ∧ maxFee < 256 ^ 32
  | .declareLocalPolicy p           => LocalPolicy.fieldsBounded p
  | .revokeLocalPolicy              => True
  | .depositWithFee recipient userAmount poolAmount depositId seedAmount =>
      -- The consumed-deposit record holds the sum.
      recipient.toNat < 256 ^ 8 ∧ userAmount + poolAmount < 256 ^ 32 ∧
      depositId < 256 ^ 8 ∧ seedAmount < 256 ^ 32
  | .topUpActionBudget recipient units =>
      recipient.toNat < 256 ^ 8 ∧ units < 256 ^ 8
  | .sellBudget units => units < 256 ^ 8
  | .room a => RoomAction.fieldsBounded a
  | .swap a => SwapAction.fieldsBounded a
  | .deal a => DealAction.fieldsBounded a

/-- Decidable instance for `fieldsBounded`.  Each branch reduces to
    a finite conjunction of `Nat <` comparisons, so `Decidable`
    follows from `inferInstance` on each branch. -/
instance Action.decFieldsBounded (a : Action) : Decidable (Action.fieldsBounded a) := by
  cases a <;> unfold Action.fieldsBounded <;> infer_instance

/-! ## Decoder -/

/-- Read a `Nat` field from the stream and assert it fits in `UInt64`. -/
def Action.readUInt64Field (s : Stream) :
    Except DecodeError (UInt64 × Stream) :=
  match Encodable.decode (T := Nat) s with
  | .ok (n, rest) =>
    if h : n < 18446744073709551616 then
      .ok (n.toUInt64, rest)
    else
      let _ := h
      .error (.invalidLength s!"Action field {n} exceeds 2^64")
  | .error e => .error e

/-- Read a `Nat` field from the stream (used for `Amount`, which is a
    `Nat` and so unbounded at the type level, but bounded in practice
    by `fieldsBounded`). -/
def Action.readNatField (s : Stream) :
    Except DecodeError (Nat × Stream) :=
  Encodable.decode (T := Nat) s

/-- Read an `Amount` field from the stream: the 33-byte
    `cbeTagAmount` head (`decodeAmount`), not the 8-byte uint head.

    Amounts are the one `Action` field that legitimately exceeds
    `2^64` — a wei-denominated balance passes that at ~18.45 ETH —
    so they carry their own tag and a 32-byte body.  Identifiers,
    nonces, log indices and budget UNIT counts stay on
    `readNatField`. -/
def Action.readAmountField (s : Stream) :
    Except DecodeError (Nat × Stream) :=
  decodeAmount s

/-! ## Helper round-trip lemmas -/

/-- Reading a `UInt64` field that was encoded via `encode (T := Nat)
    n.toNat` recovers the original `UInt64`.

    Public (not `private`) so the `SignedAction` encoder can re-use
    the same lemma for its `signer` field — both fields go through
    `Action.readUInt64Field` after the encoder writes a `Nat` head. -/
theorem readUInt64Field_roundtrip (n : UInt64) (rest : Stream) :
    Action.readUInt64Field (Encodable.encode (T := Nat) n.toNat ++ rest) = .ok (n, rest) := by
  unfold Action.readUInt64Field
  have hbound : n.toNat < 256 ^ 8 := by
    have : n.toNat < 2 ^ 64 := UInt64.toNat_lt n
    have h256 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
    omega
  rw [nat_roundtrip n.toNat rest hbound]
  dsimp only
  have hp : n.toNat < 18446744073709551616 := by
    have : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
    have : n.toNat < 2 ^ 64 := UInt64.toNat_lt n
    omega
  rw [dite_eq_left hp]
  congr 1
  congr 1
  show UInt64.ofNat n.toNat = n
  exact UInt64.ofNat_toNat

/-- Reading a `Nat` field that was encoded via `encode (T := Nat) n`
    recovers `n`, given the canonical-encoding bound.

    Public (not `private`) so the `SignedAction` encoder can re-use
    the same lemma for its `nonce` field. -/
theorem readNatField_roundtrip (n : Nat) (rest : Stream) (h : n < 256 ^ 8) :
    Action.readNatField (Encodable.encode (T := Nat) n ++ rest) = .ok (n, rest) := by
  unfold Action.readNatField
  exact nat_roundtrip n rest h

/-- Reading an `Amount` field that was encoded via `encodeAmount n`
    recovers `n`, given the 128-bit canonical-encoding bound.  The
    amount counterpart of `readNatField_roundtrip`. -/
theorem readAmountField_roundtrip (n : Nat) (rest : Stream) (h : n < 256 ^ 32) :
    Action.readAmountField (encodeAmount n ++ rest) = .ok (n, rest) := by
  unfold Action.readAmountField
  exact amount_roundtrip n rest h

/-! ## The actions, in one table -/

/-- A policy. -/
def Codec.policy : Codec LocalPolicy where
  encode := LocalPolicy.encode
  decode := LocalPolicy.decode
  Fits := LocalPolicy.fieldsBounded
  minLength := 0
  maxLength := LocalPolicy.MAX_POLICY_ENCODE_BYTES
  roundtrip := localPolicy_roundtrip
  fits h := by
    unfold LocalPolicy.decode at h
    split at h
    · split at h <;> cases h
      assumption
    · cases h
  le_length _ := Nat.zero_le _
  length_le _ h := h.2.2

/-- A policy, whose bytes a wallet hashes. -/
def Layout.policy (name : String) : Layout LocalPolicy :=
  .blob "bytes" name .policy .policy (fun p => ⟨(LocalPolicy.encode p).toArray⟩) (fun _ => Iff.rfl)
    fun a b ha hb h => localPolicy_encode_injective a b ha hb (congrArg (·.data.toList) h)

/-- It holds the policies inside their bounds. -/
theorem Layout.policy_fits (n : String) (p : LocalPolicy) :
    (policy n).long.Fits p ↔ LocalPolicy.fieldsBounded p := Iff.rfl

open scoped Layout in
/-- A deposit with its fee.  Its record holds the sum of its two parts. -/
def Layout.depositWithFee : Layout (ActorId × Amount × Amount × Nat × Amount) :=
  (id "recipient" ⊕ amount "userAmount" ⊕ amount "poolAmount" ⊕ count "depositId" ⊕
    amount "seedAmount").only (fun (_, u, p, d, s) => u + p < 256 ^ 32 ∧ d < 256 ^ 8 ∧ s < 256 ^ 32)
    "a deposit of more than there can be" fun (_, u, p, _, _) ⟨h, hd, hs⟩ =>
      ⟨⟨⟩, Nat.lt_of_le_of_lt (Nat.le_add_right u p) h, Nat.lt_of_le_of_lt (Nat.le_add_left p u) h, hd, hs⟩

/-- It holds the deposits whose sum is an amount. -/
theorem Layout.depositWithFee_fits (x : ActorId) (u p d s : Nat) :
    depositWithFee.long.Fits (x, u, p, d, s) ↔ u + p < 256 ^ 32 ∧ d < 256 ^ 8 ∧ s < 256 ^ 32 := Iff.rfl

open scoped Layout in
/-- The actions that belong to no family. -/
def ledgerKinds : List (Kind Action.tag) := [
  .mk 0 "Transfer" _ (.id "resource" ⊕ .id "sender" ⊕ .id "recipient" ⊕ .amount "amount")
    (fun | .transfer r s r' a => some (r, s, r', a) | _ => none)
    (fun (r, s, r', a) => .transfer r s r' a),
  .mk 4 "ReplaceKey" _ (.id "actor" ⊕ .key "newKey")
    (fun | .replaceKey a k => some (a, k) | _ => none)
    (fun (a, k) => .replaceKey a k),
  .mk 13 "Deposit" _ (.id "resource" ⊕ .id "recipient" ⊕ .amount "amount" ⊕ .count "depositId")
    (fun | .deposit r x a d => some (r, x, a, d) | _ => none)
    (fun (r, x, a, d) => .deposit r x a d),
  .mk 14 "Withdraw" _ (.id "resource" ⊕ .id "sender" ⊕ .amount "amount" ⊕ .address "recipientL1" ⊕
      .amount "maxFee")
    (fun | .withdraw r s a x f => some (r, s, a, x, f) | _ => none)
    (fun (r, s, a, x, f) => .withdraw r s a x f),
  .mk 15 "DeclareLocalPolicy" _ (.policy "policy")
    (fun | .declareLocalPolicy p => some p | _ => none)
    .declareLocalPolicy,
  .mk 16 "RevokeLocalPolicy" _ .none
    (fun | .revokeLocalPolicy => some () | _ => none)
    (fun _ => .revokeLocalPolicy),
  .mk 19 "DepositWithFee" _ .depositWithFee
    (fun | .depositWithFee x u p d s => some (x, u, p, d, s) | _ => none)
    (fun (x, u, p, d, s) => .depositWithFee x u p d s),
  .mk 20 "TopUpActionBudget" _ (.id "recipient" ⊕ .count "units")
    (fun | .topUpActionBudget x n => some (x, n) | _ => none)
    (fun (x, n) => .topUpActionBudget x n),
  .mk 32 "SellBudget" _ (.count "units")
    (fun | .sellBudget n => some n | _ => none)
    .sellBudget]

/-- **Every action**: its number, what a wallet calls it, and its fields,
    which give its three written forms. -/
def actionKinds : Kinds Action where
  tag := Action.tag
  table := ledgerKinds ++
    Codec.roomAction.table.map (·.lift Action.tag .room (fun | .room a => some a | _ => none)
      (fun _ => rfl) fun _ => rfl) ++
    Codec.swapAction.table.map (·.lift Action.tag .swap (fun | .swap a => some a | _ => none)
      (fun _ => rfl) fun _ => rfl) ++
    Codec.dealAction.table.map (·.lift Action.tag .deal (fun | .deal a => some a | _ => none)
      (fun _ => rfl) fun _ => rfl)
  small := by
    simp only [List.forall_mem_append, List.forall_mem_map]
    exact ⟨⟨⟨by decide, Codec.roomAction.small⟩, Codec.swapAction.small⟩, Codec.dealAction.small⟩
  covers := by
    intro a
    cases a with
    | room a | swap a | deal a => cases a <;> exact ⟨_, _, rfl, rfl, rfl⟩
    | _ => exact ⟨_, _, rfl, rfl, rfl⟩

/-- The table holds the actions whose fields are bounded. -/
theorem Action.fits_iff (a : Action) : actionKinds.Fits a ↔ Action.fieldsBounded a := by
  cases a with
  | room a => have h := RoomAction.fits_iff a; cases a <;> exact h
  | swap a => have h := SwapAction.fits_iff a; cases a <;> exact h
  | deal a => have h := DealAction.fits_iff a; cases a <;> exact h
  | _ =>
    have id (x : UInt64) : x.toNat < 18446744073709551616 := x.toNat_lt
    simp [Kinds.Fits, Kinds.on, Kinds.find, actionKinds, ledgerKinds, Action.tag, fieldsBounded, id,
      Layout.policy_fits, Layout.depositWithFee_fits]

instance instEncodableAction : Encodable Action := actionKinds.long.toEncodable

/-! ## Action round-trip headline theorem -/

/-- Round-trip with suffix: encoding `a` and appending `rest`, then
    decoding, yields `(a, rest)` for `Action`s satisfying the
    canonical-encoding bound. -/
@[headline "Phase 4" "CBE round-trip"]
theorem action_roundtrip (a : Action) (rest : Stream) (h : Action.fieldsBounded a) :
    Encodable.decode (T := Action) (Encodable.encode a ++ rest) = .ok (a, rest) :=
  actionKinds.long.roundtrip a rest ((Action.fits_iff a).mpr h)

/-- Empty-suffix round-trip for `Action`. -/
theorem action_roundtrip_empty (a : Action) (h : Action.fieldsBounded a) :
    Encodable.decode (T := Action) (Encodable.encode a) = .ok (a, []) := by
  have := action_roundtrip a [] h
  simpa using this

/-- Action injectivity (bounded): for `a₁`, `a₂` both
    `fieldsBounded`, equal encodings imply equal actions. -/
@[headline "Phase 4" "CBE injectivity"]
theorem action_encode_injective (a₁ a₂ : Action)
    (h₁ : Action.fieldsBounded a₁) (h₂ : Action.fieldsBounded a₂)
    (h : Encodable.encode (T := Action) a₁ = Encodable.encode (T := Action) a₂) :
    a₁ = a₂ := by
  have r₁ := action_roundtrip_empty a₁ h₁
  have r₂ := action_roundtrip_empty a₂ h₂
  rw [h] at r₁
  have heq : (Except.ok (a₁, ([] : Stream)) : Except DecodeError (Action × Stream))
           = Except.ok (a₂, []) := r₁.symm.trans r₂
  exact (Prod.mk.injEq _ _ _ _).mp (Except.ok.inj heq) |>.1

/-- An action's bytes begin with its kind, so a policy that denies kinds
    (`denyTags`) and the bytes speak of the same ones. -/
theorem Action.tag_matches_encode_tag (a : Action) :
    ∃ tail : Stream,
      Encodable.encode (T := Action) a = Encodable.encode (T := Nat) (Action.tag a) ++ tail :=
  ⟨_, rfl⟩

/-! ## Spot-check `example`s (compile-time-only test vectors) -/

/-- Spot-check: encoding a transfer action produces a non-empty byte
    stream beginning with the constructor tag (a CBE uint with value
    0).  The first 9 bytes are the `Encodable.encode (T := Nat) 0`
    head: tag `0x00` + 8 bytes of zero. -/
example : (Encodable.encode (T := Action) (.transfer 1 2 3 4)).length > 0 := by decide

/-- Spot-check: round-trip of a small transfer action. -/
example : Encodable.decode (T := Action) (Encodable.encode (T := Action) (.transfer 1 2 3 4))
        = .ok (.transfer 1 2 3 4, []) := by
  apply action_roundtrip_empty
  show 1 < _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end Encoding
end LegalKernel
