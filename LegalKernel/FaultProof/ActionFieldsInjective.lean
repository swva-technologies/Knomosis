-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.ActionFieldsInjective: the L1 field bytes
determine the action (Genesis Plan §12.4; remediation plan GM.3).

The L1 adjudicates an action from its kind byte and its packed fields
(`StepVMCoherence.actionFieldsForL1`), and a batch's leaf commits to
those bytes.  This module proves the packing loses nothing.

This module is non-TCB.
-/

import LegalKernel.Encoding.BridgeInjective
import LegalKernel.FaultProof.ActionsRoot

namespace LegalKernel
namespace FaultProof

open LegalKernel.Bridge LegalKernel.Disputes LegalKernel.Authority LegalKernel.Encoding
open StepVMCoherence

variable {H : ByteArray → ByteArray}

/-- A 32-byte field is four 8-byte ones. -/
private theorem uint256BE_limbs (n : Nat) : uint256BE n =
    uint64BE (n >>> 192) ++ (uint64BE (n >>> 128) ++ (uint64BE (n >>> 64) ++ uint64BE n)) := by
  apply ByteArray.ext
  simp [uint256BE, uint64BE, ← Nat.shiftRight_add]

/-- `uint256BE` is injective below `2 ^ 256`. -/
theorem uint256BE_inj {n₁ n₂ : Nat} (h₁ : n₁ < 256 ^ 32) (h₂ : n₂ < 256 ^ 32)
    (h : uint256BE n₁ = uint256BE n₂) : n₁ = n₂ := by
  rw [uint256BE_limbs, uint256BE_limbs] at h
  obtain ⟨e3, h⟩ := byteArray_append_inj_left _ _ _ _ h (by simp only [uint64BE_size])
  obtain ⟨e2, h⟩ := byteArray_append_inj_left _ _ _ _ h (by simp only [uint64BE_size])
  obtain ⟨e1, e0⟩ := byteArray_append_inj_left _ _ _ _ h (by simp only [uint64BE_size])
  have m3 := uint64BE_mod e3
  have m2 := uint64BE_mod e2
  have m1 := uint64BE_mod e1
  have m0 := uint64BE_mod e0
  simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow] at m3 m2 m1 m0 h₁ h₂
  omega

/-- An identifier in front comes off. -/
private theorem peel_id {a b : UInt64} {x y : ByteArray}
    (h : uint64BE a.toNat ++ x = uint64BE b.toNat ++ y) : a = b ∧ x = y := by
  obtain ⟨e, h⟩ := byteArray_append_inj_left _ _ _ _ h (by simp only [uint64BE_size])
  exact ⟨UInt64.toNat_inj.mp (uint64BE_inj a.toNat_lt b.toNat_lt e), h⟩

/-- So does a counter that fits its field. -/
private theorem peel_nat {m n : Nat} {x y : ByteArray} (hm : m < 256 ^ 8) (hn : n < 256 ^ 8)
    (h : uint64BE m ++ x = uint64BE n ++ y) : m = n ∧ x = y := by
  obtain ⟨e, h⟩ := byteArray_append_inj_left _ _ _ _ h (by simp only [uint64BE_size])
  exact ⟨uint64BE_inj hm hn e, h⟩

/-- A counter with nothing behind it. -/
private theorem last_nat {m n : Nat} (hm : m < 256 ^ 8) (hn : n < 256 ^ 8)
    (h : uint64BE m = uint64BE n) : m = n := uint64BE_inj hm hn h

/-- An amount in front comes off. -/
private theorem peel_amount {m n : Nat} {x y : ByteArray} (hm : m < 256 ^ 32) (hn : n < 256 ^ 32)
    (h : uint256BE m ++ x = uint256BE n ++ y) : m = n ∧ x = y := by
  obtain ⟨e, h⟩ := byteArray_append_inj_left _ _ _ _ h (by simp only [uint256BE_size])
  exact ⟨uint256BE_inj hm hn e, h⟩

/-- A self-delimiting encoding in front comes off. -/
private theorem peel_encoded {T : Type} [Encodable T] {a b : T} {x y : Stream}
    (ha : ∀ r, Encodable.decode (T := T) (Encodable.encode a ++ r) = .ok (a, r))
    (hb : ∀ r, Encodable.decode (T := T) (Encodable.encode b ++ r) = .ok (b, r))
    (h : Encodable.encode a ++ x = Encodable.encode b ++ y) : a = b ∧ x = y := by
  have := ha x
  rw [h, hb y] at this
  injection this with this
  exact ⟨(Prod.mk.inj this).1.symm, (Prod.mk.inj this).2.symm⟩

/-- A byte array holds its stream. -/
private theorem stream_of_bytes {x y : Stream}
    (h : ByteArray.mk x.toArray = ByteArray.mk y.toArray) : x = y := by
  simpa using h

/-- Packing distributes over append. -/
private theorem bytes_append (x y : Stream) :
    ByteArray.mk x.toArray ++ ByteArray.mk y.toArray = ByteArray.mk (x ++ y).toArray := by
  apply ByteArray.ext; simp

attribute [local irreducible] uint64BE uint256BE in
/-- **The bytes the L1 executes name one action.**  Two representable
    actions of one kind with the same field bytes are equal, so the
    signature-bound leaf (`actionProof_binds_action`) fixes the action
    itself.  Both bounds are needed: a deposit id is cut to 8 bytes.
    Strategy: peel the fields off the front, one at a time. -/
theorem actionFieldsForL1_injective (a₁ a₂ : Action) (h₁ : Action.fieldsBounded a₁)
    (h₂ : Action.fieldsBounded a₂) (h_kind : actionKindByte a₁ = actionKindByte a₂)
    (h : actionFieldsForL1 a₁ = actionFieldsForL1 a₂) : a₁ = a₂ := by
  cases a₁ <;> cases a₂ <;> try exact absurd h_kind (by simp only [actionKindByte]; decide)
  all_goals clear h_kind
  all_goals simp only [actionFieldsForL1, ByteArray.append_assoc, bytes_append, 
    List.append_assoc] at h
  all_goals simp only [Action.fieldsBounded] at h₁ h₂
  all_goals try simp only [ByteArray.append_assoc] at h
  all_goals repeat first
    | replace h := peel_id h; obtain ⟨e, h⟩ := h; subst e
    | replace h := peel_nat (by simp only [h₁]) (by simp only [h₂]) h; obtain ⟨e, h⟩ := h; subst e
    | replace h := peel_amount (by simp only [h₁]) (by simp only [h₂]) h; obtain ⟨e, h⟩ := h; subst e
  all_goals first
    | rfl
    | cases h; rfl
    | cases UInt64.toNat_inj.mp (uint64BE_inj (UInt64.toNat_lt _) (UInt64.toNat_lt _) h); rfl
    | cases last_nat (by simp only [h₁]) (by simp only [h₂]) h; rfl
    | cases uint256BE_inj (by simp only [h₁]) (by simp only [h₂]) h; rfl
    | cases Encoding.Bridge.EthAddress.toBytes_injective _ _ h; rfl
    | cases dispute_encode_injective _ _ h₁ h₂ (stream_of_bytes h); rfl
    | cases nat_encode_injective _ _ h₁ h₂ (stream_of_bytes h); rfl
    | cases verdict_encode_injective _ _ h₁.1 h₂.1 h₁.2 h₂.2 (stream_of_bytes h); rfl
    | cases localPolicy_encode_injective _ _ h₁ h₂ (stream_of_bytes h); rfl
    | skip
  case faultProofChallenge.faultProofChallenge =>
    replace h := stream_of_bytes h
    obtain ⟨e₁, h⟩ := peel_encoded (byteArray_roundtrip _ · h₁.1) (byteArray_roundtrip _ · h₂.1) h
    obtain ⟨e₂, h⟩ := peel_encoded (nat_roundtrip _ · h₁.2.1) (nat_roundtrip _ · h₂.2.1) h
    obtain ⟨e₃, h⟩ := peel_encoded (nat_roundtrip _ · h₁.2.2.1) (nat_roundtrip _ · h₂.2.2.1) h
    rw [e₁, e₂, e₃, byteArray_encode_injective _ _ h₁.2.2.2 h₂.2.2.2 h]
  case faultProofResolution.faultProofResolution =>
    replace h := stream_of_bytes h
    obtain ⟨e₁, h⟩ := peel_encoded (byteArray_roundtrip _ · h₁.1) (byteArray_roundtrip _ · h₂.1) h
    obtain ⟨e₂, h⟩ := peel_encoded (nat_roundtrip _ · h₁.2.1) (nat_roundtrip _ · h₂.2.1) h
    obtain ⟨h_w, h⟩ := peel_encoded (nat_roundtrip _ · h₁.2.2.1) (nat_roundtrip _ · h₂.2.2.1) h
    rw [e₁, e₂, UInt64.toNat_inj.mp h_w, nat_encode_injective _ _ h₁.2.2.2 h₂.2.2.2 h]

/-! ## One leaf, one action -/

/-- What two openings of the batch at index `n` hash: both leaves, their
    pre-images and both proofs. -/
def actionBindingPreimages (H : ByteArray → ByteArray) (n : Nat) (st₁ st₂ : SignedAction)
    (proof₁ proof₂ : SmtMultiProof) :
    List ByteArray :=
  let pre st := actionLeafPreimage (actionKindByte st.action) st.signer.toNat
    (actionFieldsForL1 st.action) st.sig
  pre st₁ :: pre st₂ :: actionLeafValue H st₁ :: actionLeafValue H st₂ ::
    (actionProofPreimages H n (actionLeafValue H st₁) proof₁ ++
      actionProofPreimages H n (actionLeafValue H st₂) proof₂)

/-- **The authentication guarantee the terminal step rests on.**  Two
    signed actions that open at one index of one batch agree on the
    action, the signer and the signature, so a responder cannot run an
    action the batch did not commit there.  The nonce is not in the leaf:
    the signature binds it. -/
@[api] theorem actionProof_binds_action (hH : Hash32 H) (root : ByteArray)
    (n : Nat) {st₁ st₂ : SignedAction}
    (h_fields₁ : Action.fieldsBounded st₁.action) (h_fields₂ : Action.fieldsBounded st₂.action)
    (h_sig₁ : st₁.sig.size = 65) (h_sig₂ : st₂.sig.size = 65) (proof₁ proof₂ : SmtMultiProof)
    (h_cf : CollisionFreeOn (actionBindingPreimages H n st₁ st₂ proof₁ proof₂)
      (cutHash H))
    (h_verify₁ : verifyActionProof H root n (actionLeafValue H st₁) proof₁ = true)
    (h_verify₂ : verifyActionProof H root n (actionLeafValue H st₂) proof₂ = true) :
    st₁.action = st₂.action ∧ st₁.signer = st₂.signer ∧ st₁.sig = st₂.sig := by
  have h_leaf := actionProof_no_value_substitution hH root n _ _ proof₁ proof₂
    (h_cf.mono fun _ hz => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)) h_verify₁ h_verify₂
  have h_pre := hash_inj_of_cutHash h_cf (by simp [actionBindingPreimages])
    (by simp [actionBindingPreimages]) h_leaf
  obtain ⟨h_kind, h_signer, h_fields, h_sig⟩ :=
    actionLeafPreimage_inj (UInt64.toNat_lt _) (UInt64.toNat_lt _) h_sig₁ h_sig₂ h_pre
  exact ⟨actionFieldsForL1_injective _ _ h_fields₁ h_fields₂ h_kind h_fields,
    UInt64.toNat_inj.mp h_signer, h_sig⟩

end FaultProof
end LegalKernel
