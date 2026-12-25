-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Bridge.Eip712: the parts of EIP-712 every typed signature
here shares (Genesis Plan §15D.7).

EIP-712 signs `0x19 ‖ 0x01 ‖ domainSeparator ‖ structHash`.  This module
holds the prefix and the 32-byte number encoding.  What a user signs to
act on the ledger is `Authority/TypedAction.lean`; L1 verifies no other
signature.

It also holds `CollisionFreeOn`, the one form in which this project
assumes anything about a hash: a hypothesis on the finite set of inputs
a theorem hashes, never an axiom.

This module is not part of the trusted computing base.
-/

import LegalKernel.Runtime.Hash
import LegalKernel.Meta.Attributes

namespace LegalKernel.Bridge

open LegalKernel.Encoding
open LegalKernel.Runtime

/-! ## Hash collision-resistance hypothesis

`CollisionFreeOn S h` says: `h` does not collide on the finite set
of pre-images `S`.  Stated as a Prop parameter (not an axiom), so
the EIP-712 theorems are *conditional* on the deployment-supplied
hash being collision-resistant on the pre-images each theorem
actually hashes.  Real-world security requires linking the
keccak256 binding (Workstream A.2).

**Why the hypothesis is scoped to a pre-image set.**  The obvious
statement — `∀ b₁ b₂, h b₁ = h b₂ → b₁ = b₂`, i.e. `h` injective on
*all* of `ByteArray` — is unsatisfiable for any hash with bounded
output, and Knomosis proves that bound: `Runtime.hashBytes_size`
gives `(hashBytes b).size = 32` for every `b`.  `ByteArray` is
infinite and the 32-byte arrays are finite, so no injection exists;
a global-injectivity hypothesis is refutable *inside Lean* and every
theorem conditioned on it is vacuously true.

Scoping to a finite pre-image set removes the contradiction while
keeping exactly the strength each proof uses: every proof below
applies the hypothesis at finitely many points, so the pre-image
list is read straight off the proof.  Satisfiability is exhibited:
`Meta/HashWitnesses.lean` gives a hash and a pre-image list for each
headline. -/

/-- A hash with 32-byte outputs, as `hashBytes` is
    (`Runtime.hashBytes_size`). -/
def Hash32 (H : ByteArray → ByteArray) : Prop := ∀ x, (H x).size = 32

/-- Hash collision-resistance predicate, scoped to a set of
    pre-images.  `CollisionFreeOn S h` says `h` is injective on `S`.
    Stated for any `ByteArray → ByteArray` function so it composes
    with both `hashBytes` and any future hash adaptor.  The Lean
    fallback (FNV-1a-64 padded) collides even on small sets;
    production deployments link keccak256 via `@[extern]`. -/
def CollisionFreeOn (S : List ByteArray) (h : ByteArray → ByteArray) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, h x = h y → x = y

/-- Apply the hypothesis at a pair of pre-images drawn from the set. -/
theorem CollisionFreeOn.apply {S : List ByteArray} {h : ByteArray → ByteArray}
    (hcf : CollisionFreeOn S h) {x y : ByteArray}
    (hx : x ∈ S) (hy : y ∈ S) (heq : h x = h y) : x = y :=
  hcf x hx y hy heq

/-- Collision-freeness on a set restricts to any subset.  This is
    what lets an inductive proof hand its induction hypothesis the
    tail of the pre-image list. -/
theorem CollisionFreeOn.mono {S S' : List ByteArray} {h : ByteArray → ByteArray}
    (hsub : ∀ x ∈ S', x ∈ S) (hcf : CollisionFreeOn S h) :
    CollisionFreeOn S' h :=
  fun x hx y hy heq => hcf x (hsub x hx) y (hsub y hy) heq

/-- Both halves of a concatenated pre-image list inherit the
    hypothesis. -/
theorem CollisionFreeOn.append_left {S₁ S₂ : List ByteArray}
    {h : ByteArray → ByteArray} (hcf : CollisionFreeOn (S₁ ++ S₂) h) :
    CollisionFreeOn S₁ h :=
  hcf.mono (fun _ hx => List.mem_append_left _ hx)

/-- Symmetric counterpart of `CollisionFreeOn.append_left`. -/
theorem CollisionFreeOn.append_right {S₁ S₂ : List ByteArray}
    {h : ByteArray → ByteArray} (hcf : CollisionFreeOn (S₁ ++ S₂) h) :
    CollisionFreeOn S₂ h :=
  hcf.mono (fun _ hx => List.mem_append_right _ hx)

/-! ## ByteArray helper lemmas

Two small auxiliary lemmas for ByteArray manipulation.  Both lift
List-level identities to ByteArray-level ones via `.data.toList`. -/

/-- ByteArray equality reduces to `.data.toList` equality (since
    arrays are determined by their underlying lists). -/
theorem byteArray_eq_of_data_toList_eq (a b : ByteArray)
    (h : a.data.toList = b.data.toList) : a = b := by
  cases a with
  | mk a' =>
    cases b with
    | mk b' =>
      show ByteArray.mk _ = ByteArray.mk _
      congr 1
      exact Array.toList_inj.mp h

/-- ByteArray append injectivity at a fixed-size left boundary:
    if `a ++ b = c ++ d` and `a.size = c.size`, then `a = c`
    and `b = d`.  Lifts `List.append_inj` via `.data.toList`. -/
theorem byteArray_append_inj_of_size_left
    (a b c d : ByteArray) (h : a ++ b = c ++ d) (hs : a.size = c.size) :
    a = c ∧ b = d := by
  have hlist : (a ++ b).data.toList = (c ++ d).data.toList := by rw [h]
  have hlist' :
      a.data.toList ++ b.data.toList = c.data.toList ++ d.data.toList := hlist
  have ha_size : a.data.toList.length = c.data.toList.length := by
    show a.size = c.size
    exact hs
  obtain ⟨h_a, h_b⟩ := List.append_inj hlist' ha_size
  exact ⟨byteArray_eq_of_data_toList_eq a c h_a,
         byteArray_eq_of_data_toList_eq b d h_b⟩

/-! ## EIP-712 prefix -/

/-- The EIP-712 magic bytes "\x19\x01" prefix.  Required by the
    EIP-712 spec to distinguish typed-data signatures from raw
    signatures and personal-sign messages. -/
def eip712Prefix : ByteArray := ByteArray.mk #[0x19, 0x01]

/-- The EIP-712 prefix is exactly 2 bytes.  Used in the
    fixed-size-boundary extraction proofs. -/
theorem eip712Prefix_size : eip712Prefix.size = 2 := rfl

/-! ## 32-byte big-endian uint encoding

EIP-712 encodes `uint256` (and any uint that fits) as 32-byte
big-endian.  Composes `natToBytesLE n 32` with `List.reverse` to
get the BE form. -/

/-- 32-byte big-endian encoding of a `Nat` (EIP-712 `uint256` shape).
    Pads with leading zero bytes; truncates to 32 bytes for inputs
    exceeding `2^256`. -/
def encodeUint256BE (n : Nat) : ByteArray :=
  ByteArray.mk (natToBytesLE n 32).reverse.toArray

/-- The 32-byte BE encoding has size exactly 32. -/
theorem encodeUint256BE_size (n : Nat) : (encodeUint256BE n).size = 32 := by
  show (ByteArray.mk (natToBytesLE n 32).reverse.toArray).size = 32
  show (natToBytesLE n 32).reverse.toArray.size = 32
  rw [List.size_toArray, List.length_reverse]
  exact natToBytesLE_length n 32

/-- `encodeUint256BE` is injective on inputs `< 2^256`.  Lifted from
    the LE-codec round-trip via `List.reverse_inj`. -/
theorem encodeUint256BE_injective
    (n₁ n₂ : Nat) (h₁ : n₁ < 256 ^ 32) (h₂ : n₂ < 256 ^ 32)
    (h : encodeUint256BE n₁ = encodeUint256BE n₂) : n₁ = n₂ := by
  -- Lift to the underlying lists.
  have hbytes : (natToBytesLE n₁ 32).reverse = (natToBytesLE n₂ 32).reverse := by
    have hba : ByteArray.mk (natToBytesLE n₁ 32).reverse.toArray =
               ByteArray.mk (natToBytesLE n₂ 32).reverse.toArray := h
    have harr : (natToBytesLE n₁ 32).reverse.toArray =
                (natToBytesLE n₂ 32).reverse.toArray := by
      injection hba
    -- Lift Array equality to List equality via toList.
    have hl : (natToBytesLE n₁ 32).reverse.toArray.toList =
              (natToBytesLE n₂ 32).reverse.toArray.toList := by rw [harr]
    rwa [List.toList_toArray, List.toList_toArray] at hl
  -- Reverse-inject to get LE bytes equal.
  have hle : natToBytesLE n₁ 32 = natToBytesLE n₂ 32 :=
    List.reverse_inj.mp hbytes
  -- Apply LE round-trip to recover n.
  have hr₁ := natFromBytesLE_natToBytesLE n₁ 32 h₁
  have hr₂ := natFromBytesLE_natToBytesLE n₂ 32 h₂
  rw [hle] at hr₁
  -- hr₁ : natFromBytesLE (natToBytesLE n₂ 32) 32 = .ok (n₁, [])
  -- hr₂ : natFromBytesLE (natToBytesLE n₂ 32) 32 = .ok (n₂, [])
  have heq : (Except.ok (n₁, ([] : Stream)) : Except DecodeError (Nat × Stream)) =
             Except.ok (n₂, []) := hr₁.symm.trans hr₂
  exact (Prod.mk.injEq _ _ _ _).mp (Except.ok.inj heq) |>.1

/-- `2 ^ 64 ≤ 256 ^ 32` — used to widen UInt64-bounded numbers
    to the `< 256 ^ 32` precondition of
    `encodeUint256BE_injective`. -/
private theorem pow_2_64_le_pow_256_32 : (2 : Nat) ^ 64 ≤ 256 ^ 32 := by
  have h : (256 : Nat) ^ 32 = 2 ^ 256 := by
    show ((2 : Nat) ^ 8) ^ 32 = 2 ^ 256
    rw [← Nat.pow_mul]
  rw [h]
  exact Nat.pow_le_pow_right (by decide : (1 : Nat) ≤ 2) (by decide : 64 ≤ 256)

/-- Convenience: `encodeUint256BE` is injective on UInt64-bounded
    inputs. -/
theorem encodeUint256BE_injective_uint64
    (n₁ n₂ : Nat) (h₁ : n₁ < 2 ^ 64) (h₂ : n₂ < 2 ^ 64)
    (h : encodeUint256BE n₁ = encodeUint256BE n₂) : n₁ = n₂ := by
  have hb₁ : n₁ < 256 ^ 32 := Nat.lt_of_lt_of_le h₁ pow_2_64_le_pow_256_32
  have hb₂ : n₂ < 256 ^ 32 := Nat.lt_of_lt_of_le h₂ pow_2_64_le_pow_256_32
  exact encodeUint256BE_injective n₁ n₂ hb₁ hb₂ h

end LegalKernel.Bridge
