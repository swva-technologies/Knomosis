-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.KeyDerivation: which leaf of the state tree a cell
is.  Lean, Solidity and Rust derive the same key, or they would compute
different roots.

This module is **not** part of the trusted computing base.
-/

import LegalKernel.Bridge.Eip712
import LegalKernel.FaultProof.Cell
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace FaultProof

open LegalKernel.Bridge

/-! ## Canonical SMT key for a cell (WU H.2.6 / SC.2)

An SMT cell proof opens ONE leaf of the state tree.  Which leaf is
determined by the key, so if the key were caller-supplied a proof
for cell X could be replayed as a proof for cell Y — the responder
would open the balance cell it likes and present the value as, say,
the AMM kill switch.  `KnomosisStepVM` must therefore DERIVE the
key from `(cellKind, keyA, keyB)` rather than accept one, and the
two stacks must derive byte-identically or they compute different
roots.

The pre-image layout is fixed-width and packed so the Solidity side
is a single `abi.encodePacked`:

```
cellKeyPreimage t
  = [kindIndex : 1 byte] ++ [keyA : 32 bytes BE] ++ [keyB : 32 bytes BE]
```

which is exactly
`abi.encodePacked(uint8(cellKind), uint256(keyA), uint256(keyB))`
— 65 bytes, no length prefixes, no padding ambiguity.

Hashing rather than packing directly into 32 bytes is forced by the
key types: `DepositId` and `WithdrawalId` are `Nat`, so a packed
`(1 + 8 + 8)`-byte key would alias two deposit ids agreeing mod
`2^64`.  Injectivity is therefore conditional on collision-freeness
over the finitely many pre-images in play, in the same
`Bridge.CollisionFreeOn` style the commitment chain uses. -/

/-- Big-endian 32-byte encoding of a `Nat`, truncated mod `2^256`.
    Mirrors Solidity's `uint256` word.

    Byte `i` is `(n >>> (8 * (31 - i))) % 256`, which is exactly the
    EIP-712 `uint256` word `Bridge.encodeUint256BE` already builds
    (little-endian bytes, reversed).  Defined as that rather than
    re-spelled, so the two encoders cannot drift and the bounded
    injectivity below is the one already proved for it. -/
def natToBytes32BE (n : Nat) : ByteArray :=
  Bridge.encodeUint256BE n

/-- `natToBytes32BE` always produces exactly 32 bytes. -/
theorem natToBytes32BE_size (n : Nat) : (natToBytes32BE n).size = 32 :=
  Bridge.encodeUint256BE_size n

/-- `natToBytes32BE` is injective below the `2^256` word boundary.
    The bound is real rather than decorative: the encoding truncates,
    so `0` and `2^256` share a word. -/
theorem natToBytes32BE_injective (n₁ n₂ : Nat)
    (h₁ : n₁ < 256 ^ 32) (h₂ : n₂ < 256 ^ 32)
    (h : natToBytes32BE n₁ = natToBytes32BE n₂) : n₁ = n₂ :=
  Bridge.encodeUint256BE_injective n₁ n₂ h₁ h₂ h

/-- The packed `(kind, keyA, keyB)` pre-image.  Kept separate from
    `cellKeyPreimage` so the layout can be stated and reasoned about
    without case-splitting the 17-constructor tag, and so the
    Solidity mirror has a named counterpart to point at:

        abi.encodePacked(uint8(kind), uint256(keyA), uint256(keyB)) -/
def cellKeyPreimageOf (kind keyA keyB : Nat) : ByteArray :=
  ByteArray.mk #[UInt8.ofNat (kind % 256)] ++
    natToBytes32BE keyA ++ natToBytes32BE keyB

/-- The packed pre-image is exactly 65 bytes: `1 + 32 + 32`. -/
theorem cellKeyPreimageOf_size (kind keyA keyB : Nat) :
    (cellKeyPreimageOf kind keyA keyB).size = 65 := by
  -- Rewrite the appends first: letting `simp` at the whole term
  -- unfold both 32-element `List.range` maps blows `maxRecDepth`.
  unfold cellKeyPreimageOf
  rw [ByteArray.size_append, ByteArray.size_append,
      natToBytes32BE_size, natToBytes32BE_size]
  simp [ByteArray.size]

/-- The packed pre-image determines `(kind, keyA, keyB)` inside the
    widths it can represent.  The three bounds are the truncation
    boundaries of the layout itself — a kind ≥ 256 aliases mod 256
    and a key ≥ `2^256` aliases mod `2^256` — not incidental
    hypotheses. -/
theorem cellKeyPreimageOf_injective
    (k₁ a₁ b₁ k₂ a₂ b₂ : Nat)
    (hk₁ : k₁ < 256) (hk₂ : k₂ < 256)
    (ha₁ : a₁ < 256 ^ 32) (ha₂ : a₂ < 256 ^ 32)
    (hb₁ : b₁ < 256 ^ 32) (hb₂ : b₂ < 256 ^ 32)
    (h : cellKeyPreimageOf k₁ a₁ b₁ = cellKeyPreimageOf k₂ a₂ b₂) :
    k₁ = k₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  -- The layout is `((kindByte ++ keyA) ++ keyB)`; split it right to
  -- left at the two known widths.
  obtain ⟨h_head, h_b⟩ :=
    byteArray_append_inj_left _ _ _ _ h
      (by rw [ByteArray.size_append, ByteArray.size_append,
        natToBytes32BE_size, natToBytes32BE_size]
          simp [ByteArray.size])
  obtain ⟨h_kind, h_a⟩ :=
    byteArray_append_inj_left _ _ _ _ h_head (by simp [ByteArray.size])
  refine ⟨?_, natToBytes32BE_injective a₁ a₂ ha₁ ha₂ h_a,
    natToBytes32BE_injective b₁ b₂ hb₁ hb₂ h_b⟩
  -- The kind byte round-trips through `UInt8.ofNat` below 256.
  have h_byte : UInt8.ofNat (k₁ % 256) = UInt8.ofNat (k₂ % 256) := by
    have h_arr : (#[UInt8.ofNat (k₁ % 256)] : Array UInt8)
               = #[UInt8.ofNat (k₂ % 256)] := by injection h_kind
    have := congrArg (fun (arr : Array UInt8) => arr[0]?) h_arr
    simpa using this
  have h_nat := congrArg UInt8.toNat h_byte
  simp at h_nat
  omega

/-- The hash pre-image for a cell's SMT key. -/
def cellKeyPreimage (t : CellTag) : ByteArray :=
  let (kind, keyA, keyB) := t.flatKey
  cellKeyPreimageOf kind keyA keyB

/-- The pre-image is exactly 65 bytes, for every tag. -/
theorem cellKeyPreimage_size (t : CellTag) :
    (cellKeyPreimage t).size = 65 := by
  unfold cellKeyPreimage
  exact cellKeyPreimageOf_size _ _ _

/-! ### Tag-level pre-image injectivity

`smtCellKey_injective_under_collision_free` takes pre-image
injectivity as a hypothesis rather than proving it, because the two
`Nat`-typed key spaces (`DepositId`, `WithdrawalId`) are unbounded
while the layout's word is 256 bits.  `CellTag.KeyBounded` is that
side condition, stated once so callers discharge it from the state's
canonical bounds instead of re-deriving it. -/

/-- A cell tag whose key components fit the 256-bit words the
    pre-image layout gives them.  Automatic for every tag keyed by a
    `UInt64`-backed id; a real obligation only for `bridgeConsumed`
    and `bridgePending`, whose ids are `Nat`. -/
def CellTag.KeyBounded (t : CellTag) : Prop :=
  t.keyParts.1 < 256 ^ 32 ∧ t.keyParts.2 < 256 ^ 32

/-- Every kind index is a single byte, so the layout's kind slot
    never truncates. -/
theorem CellTag.kindIndex_lt (t : CellTag) : t.kindIndex < 256 := by
  cases t <;> simp [CellTag.kindIndex]

/-- Only the two bridge maps have keys a word may not hold: every other
    key part is made of one or two `UInt64`s. -/
theorem CellTag.keyBounded_of_bridge {t : CellTag}
    (h_consumed : ∀ d, t = .bridgeConsumed d → d < 256 ^ 32)
    (h_pending : ∀ w, t = .bridgePending w → w < 256 ^ 32) : t.KeyBounded := by
  have key (u : UInt64) : u.toNat < 256 ^ 32 := Nat.lt_of_lt_of_le u.toNat_lt (by decide)
  have pair (u v : UInt64) : u.toNat * 2 ^ 64 + v.toNat < 256 ^ 32 := by
    have := u.toNat_lt; have := v.toNat_lt; omega
  have zero : 0 < 256 ^ 32 := by decide
  cases t with
  | bridgeConsumed d => exact ⟨h_consumed d rfl, zero⟩
  | bridgePending w => exact ⟨h_pending w rfl, zero⟩
  | balance r a | role r a => exact ⟨key r, key a⟩
  | nonce a | registry a | localPolicy a | budget a | room a | swapRound a | juryPool a
  | dealCount a => exact ⟨key a, zero⟩
  | proposal r n | juryPlace r n => exact ⟨pair r n, zero⟩
  | deal d => exact ⟨pair d.1 d.2, zero⟩
  | ballot d a => exact ⟨pair d.1 d.2, key a⟩
  | vote r n a | swapOrder r n a => exact ⟨pair r n, key a⟩
  | _ => exact ⟨zero, zero⟩

/-- Two 8-byte halves of a word determine each other. -/
private theorem halves_inj {a b c d : UInt64} :
    a.toNat * 18446744073709551616 + b.toNat = c.toNat * 18446744073709551616 + d.toNat ↔
      a = c ∧ b = d := by
  have := b.toNat_lt; have := d.toNat_lt
  rw [← UInt64.toNat_inj, ← UInt64.toNat_inj]
  omega

/-- `(kindIndex, keyA, keyB)` determines the tag.  The kind index
    picks the constructor and the key parts carry its fields, so the
    flat projection loses nothing. -/
theorem CellTag.flatKey_injective (t₁ t₂ : CellTag)
    (h : t₁.flatKey = t₂.flatKey) : t₁ = t₂ := by
  cases t₁ <;> cases t₂ <;>
    simp_all [CellTag.flatKey, CellTag.kindIndex, CellTag.keyParts, Prod.ext_iff,
      UInt64.toNat_inj, halves_inj]

/-- Pre-image injectivity for bounded tags: the hypothesis
    `smtCellKey_injective_under_collision_free` asks for, discharged
    rather than assumed. -/
theorem cellKeyPreimage_injective (t₁ t₂ : CellTag)
    (hb₁ : t₁.KeyBounded) (hb₂ : t₂.KeyBounded)
    (h : cellKeyPreimage t₁ = cellKeyPreimage t₂) : t₁ = t₂ := by
  obtain ⟨h_kind, h_a, h_b⟩ :=
    cellKeyPreimageOf_injective _ _ _ _ _ _
      (CellTag.kindIndex_lt t₁) (CellTag.kindIndex_lt t₂)
      hb₁.1 hb₂.1 hb₁.2 hb₂.2 h
  refine CellTag.flatKey_injective t₁ t₂ ?_
  show (t₁.kindIndex, t₁.keyParts.1, t₁.keyParts.2)
     = (t₂.kindIndex, t₂.keyParts.1, t₂.keyParts.2)
  rw [h_kind, h_a, h_b]

/-- The SMT key for a cell: `H` of its identity pre-image.

    At keccak256 this is `KnomosisStepVM`'s
    `keccak256(abi.encodePacked(uint8(cellKind), uint256(keyA),
    uint256(keyB)))`. -/
def smtCellKey (H : ByteArray → ByteArray) (t : CellTag) : ByteArray :=
  H (cellKeyPreimage t)

/-- The cell key is a 32-byte hash, so it indexes a depth-256 SMT. -/
theorem smtCellKey_size {H : ByteArray → ByteArray} (hH : Hash32 H) (t : CellTag) :
    (smtCellKey H t).size = 32 :=
  hH _

/-- Distinct cells get distinct keys, under collision-freeness on
    the two pre-images involved.

    This is the property that makes an SMT cell proof
    non-replayable: a proof opening `smtCellKey t₁` cannot be
    presented as a proof about `t₂`.  Conditional rather than
    unconditional because the pre-image itself is only injective up
    to the `2^256` truncation of the `Nat` key components — which no
    reachable `DepositId` approaches, but which the statement does
    not get to assume. -/
theorem smtCellKey_injective_under_collision_free {H : ByteArray → ByteArray}
    (t₁ t₂ : CellTag)
    (h_cf : Bridge.CollisionFreeOn
      [cellKeyPreimage t₁, cellKeyPreimage t₂] H)
    (h_preimage_inj : cellKeyPreimage t₁ = cellKeyPreimage t₂ → t₁ = t₂)
    (h_key : smtCellKey H t₁ = smtCellKey H t₂) :
    t₁ = t₂ := by
  apply h_preimage_inj
  exact h_cf _ (by simp) _ (by simp) h_key

end FaultProof
end LegalKernel
