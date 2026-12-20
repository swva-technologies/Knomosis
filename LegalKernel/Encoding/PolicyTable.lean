-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.PolicyTable
import LegalKernel.Encoding.Encodable
import LegalKernel.Runtime.Hash

/-!
# Canonical encoding of a `PolicyTable` (remediation plan PT.3)

A policy table is committed to by its hash: in the genesis manifest
(PT.2) and, from DG.1, as an L1 immutable that the one-step proof checks
admissions against (AD.6).  All three stacks must therefore agree on the
bytes.  This module fixes them; the Rust decoder
(`runtime/knomosis-l1-ingest/src/policy_table.rs`) and the Solidity
decoder (`solidity/src/lib/PolicyTableDecode.sol`) mirror it, and the
`policy_table.json` cross-stack corpus pins both against Lean.

**Layout** (every head is the fixed-width CBE head, so the encoding of a
value is unique):

```
PolicyTable := array(rows) ++ bool defaultAllow ++ bool faultProofOnly
PolicyRow   := uint signer ++ array(uint kind) ++ option(array(uint resource))
               ++ bool senderIsSigner ++ option(array(uint receiver))
               ++ array(uint resource ++ amount cap)
```

`option` is an array of length 0 or 1.  An amount is the 33-byte amount
head.

**Canonical form.**  `PolicyTable.isCanonical` bounds every list (DoS
caps for the L1 decoder), every kind below `2^64` and every cap below
`2^256`, and asks the rows to be strictly ascending by signer, so one
table has one encoding and one hash, and a canonical table is
`WellFormed` (`PolicyTable.wellFormed_of_isCanonical`).  The decoder
accepts exactly the canonical tables: `PolicyTable.decode_encode`
round-trips them and `PolicyTable.encode_injective` follows.

**Hash.**  `PolicyTable.hash t = hashBytes (policyTableDomain ++ bytes)`,
the domain separating it from every other hashed pre-image.
-/

namespace LegalKernel
namespace Encoding

open LegalKernel.Authority
open LegalKernel.Runtime

/-! ## Bounds -/

/-- Most rows a canonical table holds. -/
def MAX_POLICY_ROWS : Nat := 256

/-- Most kinds one row lists. -/
def MAX_POLICY_KINDS : Nat := 32

/-- Most entries in a row's resource scope or receiver list. -/
def MAX_POLICY_SCOPE : Nat := 64

/-- Most amount caps one row carries. -/
def MAX_POLICY_CAPS : Nat := 16

/-- Whether an optional list is within `MAX_POLICY_SCOPE`. -/
def scopeBounded : Option (List UInt64) → Bool
  | some xs => decide (xs.length ≤ MAX_POLICY_SCOPE)
  | none => true

/-- Whether a row is within every bound. -/
def PolicyRow.isCanonical (row : PolicyRow) : Bool :=
  decide (row.kinds.length ≤ MAX_POLICY_KINDS) &&
  row.kinds.all (fun k => decide (k < 256 ^ 8)) &&
  scopeBounded row.resources &&
  scopeBounded row.receivers &&
  decide (row.amountCaps.length ≤ MAX_POLICY_CAPS) &&
  row.amountCaps.all (fun c => decide (c.2 < 256 ^ 32))

/-- Whether a table is canonical: bounded, every row bounded, and rows
    strictly ascending by signer. -/
def PolicyTable.isCanonical (t : PolicyTable) : Bool :=
  decide (t.rows.length ≤ MAX_POLICY_ROWS) &&
  t.rows.all PolicyRow.isCanonical &&
  decide ((t.rows.map PolicyRow.signer).Pairwise (· < ·))

/-- A canonical table names each signer once. -/
@[api] theorem PolicyTable.wellFormed_of_isCanonical (t : PolicyTable)
    (h : PolicyTable.isCanonical t = true) : t.WellFormed := by
  unfold PolicyTable.isCanonical at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.imp (fun hlt => UInt64.ne_of_lt hlt)

/-! ## Encoders -/

/-- Encode one amount cap. -/
def encodeCap (c : ResourceId × Amount) : Stream :=
  Encodable.encode (T := UInt64) c.1 ++ encodeAmount c.2

/-- Decode one amount cap. -/
def decodeCap (s : Stream) : Except DecodeError ((ResourceId × Amount) × Stream) :=
  match Encodable.decode (T := UInt64) s with
  | .ok (r, s₁) =>
    match decodeAmount s₁ with
    | .ok (a, s₂) => .ok ((r, a), s₂)
    | .error e => .error e
  | .error e => .error e

/-- The cap codec, local to this module so no other pair type picks it
    up. -/
@[reducible] def capEncodable : Encodable (ResourceId × Amount) where
  encode := encodeCap
  decode := decodeCap

attribute [local instance] capEncodable

/-- Encode a row. -/
def PolicyRow.encode (row : PolicyRow) : Stream :=
  Encodable.encode (T := UInt64) row.signer ++
  Encodable.encode (T := List Nat) row.kinds ++
  Encodable.encode (T := Option (List UInt64)) row.resources ++
  Encodable.encode (T := Bool) row.senderIsSigner ++
  Encodable.encode (T := Option (List UInt64)) row.receivers ++
  Encodable.encode (T := List (ResourceId × Amount)) row.amountCaps

/-- Decode a row (structure only; bounds are checked on the table). -/
def PolicyRow.decode (s : Stream) : Except DecodeError (PolicyRow × Stream) :=
  match Encodable.decode (T := UInt64) s with
  | .error e => .error e
  | .ok (signer, s₁) =>
  match Encodable.decode (T := List Nat) s₁ with
  | .error e => .error e
  | .ok (kinds, s₂) =>
  match Encodable.decode (T := Option (List UInt64)) s₂ with
  | .error e => .error e
  | .ok (resources, s₃) =>
  match Encodable.decode (T := Bool) s₃ with
  | .error e => .error e
  | .ok (senderIsSigner, s₄) =>
  match Encodable.decode (T := Option (List UInt64)) s₄ with
  | .error e => .error e
  | .ok (receivers, s₅) =>
  match Encodable.decode (T := List (ResourceId × Amount)) s₅ with
  | .error e => .error e
  | .ok (amountCaps, s₆) =>
    .ok ({ signer, kinds, resources, senderIsSigner, receivers, amountCaps }, s₆)

instance instEncodablePolicyRow : Encodable PolicyRow where
  encode := PolicyRow.encode
  decode := PolicyRow.decode

/-- Encode a table. -/
def PolicyTable.encode (t : PolicyTable) : Stream :=
  Encodable.encode (T := List PolicyRow) t.rows ++
  Encodable.encode (T := Bool) t.defaultAllow ++
  Encodable.encode (T := Bool) t.faultProofOnly

/-- Decode a table, accepting only a canonical one. -/
def PolicyTable.decode (s : Stream) : Except DecodeError (PolicyTable × Stream) :=
  match Encodable.decode (T := List PolicyRow) s with
  | .error e => .error e
  | .ok (rows, s₁) =>
  match Encodable.decode (T := Bool) s₁ with
  | .error e => .error e
  | .ok (defaultAllow, s₂) =>
  match Encodable.decode (T := Bool) s₂ with
  | .error e => .error e
  | .ok (faultProofOnly, s₃) =>
    let t : PolicyTable := { rows, defaultAllow, faultProofOnly }
    if PolicyTable.isCanonical t then .ok (t, s₃)
    else .error (.invalidLength "policy table is not canonical")

instance instEncodablePolicyTable : Encodable PolicyTable where
  encode := PolicyTable.encode
  decode := PolicyTable.decode

/-! ## Round trip -/

private theorem pow8_lt_bound {n m : Nat} (h : n ≤ m) (hm : m < 256 ^ 8) : n < 256 ^ 8 :=
  Nat.lt_of_le_of_lt h hm

/-- `Option (List UInt64)` round-trips when the list is short enough for
    its head. -/
theorem optionUInt64List_roundtrip (o : Option (List UInt64)) (rest : Stream)
    (h : scopeBounded o = true) :
    Encodable.decode (T := Option (List UInt64))
      (Encodable.encode (T := Option (List UInt64)) o ++ rest) = .ok (o, rest) := by
  cases o with
  | none =>
    simp only [Encodable.encode, Encodable.decode]
    rw [cborHeadRoundtrip_append cbeTagArray 0 rest (by decide)]
  | some xs =>
    have hlen : xs.length < 256 ^ 8 := by
      simp only [scopeBounded, decide_eq_true_eq] at h
      exact pow8_lt_bound h (by decide)
    have hl := list_roundtrip (fun a r => uInt64_roundtrip a r) xs rest hlen
    simp only [Encodable.encode, Encodable.decode] at hl ⊢
    rw [List.append_assoc, cborHeadRoundtrip_append cbeTagArray 1 _ (by decide)]
    dsimp only
    rw [hl]

/-- A row within its bounds round-trips. -/
theorem PolicyRow.decode_encode (row : PolicyRow) (rest : Stream)
    (h : PolicyRow.isCanonical row = true) :
    PolicyRow.decode (PolicyRow.encode row ++ rest) = .ok (row, rest) := by
  obtain ⟨signer, kinds, resources, senderIsSigner, receivers, amountCaps⟩ := row
  simp only [PolicyRow.isCanonical, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hkl, hka⟩, hres⟩, hrcv⟩, hcl⟩, hca⟩ := h
  have hkinds : ElemRoundtripIn kinds := by
    intro x hx r
    exact nat_roundtrip x r (by simpa using (List.all_eq_true.mp hka) x hx)
  have hcaps : ElemRoundtripIn amountCaps := by
    intro c hc r
    have hc' : c.2 < 256 ^ 32 := by simpa using (List.all_eq_true.mp hca) c hc
    show decodeCap (encodeCap c ++ r) = .ok (c, r)
    unfold encodeCap decodeCap
    rw [List.append_assoc, uInt64_roundtrip]
    dsimp only
    rw [amount_roundtrip c.2 r hc']
  unfold PolicyRow.encode PolicyRow.decode
  simp only [List.append_assoc]
  rw [uInt64_roundtrip]; dsimp only
  rw [list_roundtrip_bounded kinds hkinds _ (pow8_lt_bound hkl (by decide))]; dsimp only
  rw [optionUInt64List_roundtrip resources _ hres]; dsimp only
  rw [bool_roundtrip]; dsimp only
  rw [optionUInt64List_roundtrip receivers _ hrcv]; dsimp only
  rw [list_roundtrip_bounded amountCaps hcaps _ (pow8_lt_bound hcl (by decide))]

/-- **A canonical table round-trips.** -/
@[api] theorem PolicyTable.decode_encode (t : PolicyTable) (rest : Stream)
    (h : PolicyTable.isCanonical t = true) :
    PolicyTable.decode (PolicyTable.encode t ++ rest) = .ok (t, rest) := by
  have h' := h
  simp only [PolicyTable.isCanonical, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨hlen, hrows⟩, _⟩ := h'
  have hrt : ElemRoundtripIn t.rows := by
    intro row hrow r
    exact PolicyRow.decode_encode row r (List.all_eq_true.mp hrows row hrow)
  obtain ⟨rows, defaultAllow, faultProofOnly⟩ := t
  unfold PolicyTable.encode PolicyTable.decode
  simp only [List.append_assoc]
  rw [list_roundtrip_bounded rows hrt _ (pow8_lt_bound hlen (by decide))]; dsimp only
  rw [bool_roundtrip]; dsimp only
  rw [bool_roundtrip]; dsimp only
  rw [if_pos h]

/-- **The encoding is injective on canonical tables**, so the hash of
    the bytes commits to the table. -/
@[api] theorem PolicyTable.encode_injective (t₁ t₂ : PolicyTable)
    (h₁ : PolicyTable.isCanonical t₁ = true) (h₂ : PolicyTable.isCanonical t₂ = true)
    (h : PolicyTable.encode t₁ = PolicyTable.encode t₂) : t₁ = t₂ := by
  have r₁ := PolicyTable.decode_encode t₁ [] h₁
  have r₂ := PolicyTable.decode_encode t₂ [] h₂
  rw [h] at r₁
  rw [r₁] at r₂
  injection r₂ with hp
  exact (Prod.mk.inj hp).1

/-- Everything the decoder accepts is canonical. -/
@[api] theorem PolicyTable.isCanonical_of_decode (s rest : Stream) (t : PolicyTable)
    (h : PolicyTable.decode s = .ok (t, rest)) : PolicyTable.isCanonical t = true := by
  unfold PolicyTable.decode at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · dsimp only at h
        split at h
        · injection h with hp
          rw [← (Prod.mk.inj hp).1]
          assumption
        · cases h

/-! ## Hash -/

/-- Domain prefix of the table hash's pre-image. -/
def policyTableDomain : ByteArray := "knomosis/policy-table/v1".toUTF8

/-- The table's bytes. -/
def PolicyTable.encodeAsBytes (t : PolicyTable) : ByteArray :=
  ⟨(PolicyTable.encode t).toArray⟩

/-- The commitment a genesis manifest and the L1 pin. -/
def PolicyTable.hash (t : PolicyTable) : ContentHash :=
  hashBytes (policyTableDomain ++ PolicyTable.encodeAsBytes t)

end Encoding
end LegalKernel
