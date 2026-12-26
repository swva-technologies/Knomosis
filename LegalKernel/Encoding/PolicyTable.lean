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
(`runtime/knomosis-action/src/policy_table.rs`) and the Solidity
decoder (`solidity/src/lib/PolicyTableDecode.sol`) mirror it, and the
`policy_table.json` cross-stack corpus pins both against Lean.

**Layout** (every head is the fixed-width CBE head, so the encoding of a
value is unique):

```
PolicyTable := array(rows) ++ rule default ++ bool faultProofOnly
PolicyRow   := uint signer ++ rule
rule        := array(grants) ++ bool otherKinds
grant       := uint kind ++ option(array(uint resource)) ++ bool selfBound
               ++ option(array(uint counterparty))
               ++ array(uint resource ++ amount cap)
```

`option` is an array of length 0 or 1.  An amount is the 33-byte amount
head.

**Canonical form.**  `PolicyTable.isCanonical` caps the encoded size,
bounds every kind below `2^64` and every cap below `2^256`, and asks
every list to be strictly ascending by its key: rows by signer, grants
by kind, resource and counterparty lists by value, caps by resource.  So
one table has one encoding and one hash, no row or grant shadows
another, and a canonical table is `WellFormed`
(`PolicyTable.wellFormed_of_isCanonical`).  The decoder accepts exactly
the canonical tables: `PolicyTable.decode_encode` round-trips them and
`PolicyTable.encode_injective` follows.

**Hash.**  `PolicyTable.hash t = hashBytes (policyTableDomain ++ bytes)`,
the domain separating it from every other hashed pre-image.
-/

namespace LegalKernel
namespace Encoding

open LegalKernel.Authority
open LegalKernel.Runtime

/-! ## Bounds -/

/-- Most bytes a canonical table encodes to.  A dispute carries the
    whole table in its transaction, so the limit is on the total: no
    list needs one of its own. -/
def MAX_POLICY_TABLE_BYTES : Nat := 2048

/-- Whether an optional list is strictly ascending. -/
def scopeCanonical : Option (List UInt64) → Bool
  | some xs => decide (xs.Pairwise (· < ·))
  | none => true

/-- Whether a grant is canonical: its numbers fit their heads, and its
    lists are strictly ascending. -/
def KindGrant.isCanonical (g : KindGrant) : Bool :=
  decide (g.kind < 256 ^ 8) &&
  scopeCanonical g.resources &&
  scopeCanonical g.counterparties &&
  g.amountCaps.all (fun c => decide (c.2 < 256 ^ 32)) &&
  decide ((g.amountCaps.map Prod.fst).Pairwise (· < ·))

/-- Whether a rule is canonical: every grant canonical, and grants
    strictly ascending by kind. -/
def PolicyRule.isCanonical (rule : PolicyRule) : Bool :=
  rule.grants.all KindGrant.isCanonical &&
  decide ((rule.grants.map KindGrant.kind).Pairwise (· < ·))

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

/-- Encode a grant. -/
def KindGrant.encode (g : KindGrant) : Stream :=
  Encodable.encode (T := Nat) g.kind ++
  Encodable.encode (T := Option (List UInt64)) g.resources ++
  Encodable.encode (T := Bool) g.selfBound ++
  Encodable.encode (T := Option (List UInt64)) g.counterparties ++
  Encodable.encode (T := List (ResourceId × Amount)) g.amountCaps

/-- Decode a grant (structure only; canonical form is checked on the
    table). -/
def KindGrant.decode (s : Stream) : Except DecodeError (KindGrant × Stream) :=
  match Encodable.decode (T := Nat) s with
  | .error e => .error e
  | .ok (kind, s₁) =>
  match Encodable.decode (T := Option (List UInt64)) s₁ with
  | .error e => .error e
  | .ok (resources, s₂) =>
  match Encodable.decode (T := Bool) s₂ with
  | .error e => .error e
  | .ok (selfBound, s₃) =>
  match Encodable.decode (T := Option (List UInt64)) s₃ with
  | .error e => .error e
  | .ok (counterparties, s₄) =>
  match Encodable.decode (T := List (ResourceId × Amount)) s₄ with
  | .error e => .error e
  | .ok (amountCaps, s₅) =>
    .ok ({ kind, resources, selfBound, counterparties, amountCaps }, s₅)

instance instEncodableKindGrant : Encodable KindGrant where
  encode := KindGrant.encode
  decode := KindGrant.decode

/-- Encode a rule. -/
def PolicyRule.encode (rule : PolicyRule) : Stream :=
  Encodable.encode (T := List KindGrant) rule.grants ++
  Encodable.encode (T := Bool) rule.otherKinds

/-- Decode a rule (structure only). -/
def PolicyRule.decode (s : Stream) : Except DecodeError (PolicyRule × Stream) :=
  match Encodable.decode (T := List KindGrant) s with
  | .error e => .error e
  | .ok (grants, s₁) =>
  match Encodable.decode (T := Bool) s₁ with
  | .error e => .error e
  | .ok (otherKinds, s₂) => .ok ({ grants, otherKinds }, s₂)

instance instEncodablePolicyRule : Encodable PolicyRule where
  encode := PolicyRule.encode
  decode := PolicyRule.decode

/-- Encode a row. -/
def PolicyRow.encode (row : PolicyRow) : Stream :=
  Encodable.encode (T := UInt64) row.signer ++
  Encodable.encode (T := PolicyRule) row.rule

/-- Decode a row (structure only). -/
def PolicyRow.decode (s : Stream) : Except DecodeError (PolicyRow × Stream) :=
  match Encodable.decode (T := UInt64) s with
  | .error e => .error e
  | .ok (signer, s₁) =>
  match Encodable.decode (T := PolicyRule) s₁ with
  | .error e => .error e
  | .ok (rule, s₂) => .ok ({ signer, rule }, s₂)

instance instEncodablePolicyRow : Encodable PolicyRow where
  encode := PolicyRow.encode
  decode := PolicyRow.decode

/-- Encode a table. -/
def PolicyTable.encode (t : PolicyTable) : Stream :=
  Encodable.encode (T := List PolicyRow) t.rows ++
  Encodable.encode (T := PolicyRule) t.default ++
  Encodable.encode (T := Bool) t.faultProofOnly

/-- Whether a table is canonical: within `MAX_POLICY_TABLE_BYTES`, every
    rule canonical, and rows strictly ascending by signer. -/
def PolicyTable.isCanonical (t : PolicyTable) : Bool :=
  decide ((PolicyTable.encode t).length ≤ MAX_POLICY_TABLE_BYTES) &&
  t.rows.all (fun row => PolicyRule.isCanonical row.rule) &&
  PolicyRule.isCanonical t.default &&
  decide ((t.rows.map PolicyRow.signer).Pairwise (· < ·))

/-- A canonical table names each signer once. -/
@[api] theorem PolicyTable.wellFormed_of_isCanonical (t : PolicyTable)
    (h : PolicyTable.isCanonical t = true) : t.WellFormed := by
  unfold PolicyTable.isCanonical at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.imp (fun hlt => UInt64.ne_of_lt hlt)

/-- Decode a table, accepting only a canonical one. -/
def PolicyTable.decode (s : Stream) : Except DecodeError (PolicyTable × Stream) :=
  match Encodable.decode (T := List PolicyRow) s with
  | .error e => .error e
  | .ok (rows, s₁) =>
  match Encodable.decode (T := PolicyRule) s₁ with
  | .error e => .error e
  | .ok (default, s₂) =>
  match Encodable.decode (T := Bool) s₂ with
  | .error e => .error e
  | .ok (faultProofOnly, s₃) =>
    let t : PolicyTable := { rows, default, faultProofOnly }
    if PolicyTable.isCanonical t then .ok (t, s₃)
    else .error (.invalidLength "policy table is not canonical")

instance instEncodablePolicyTable : Encodable PolicyTable where
  encode := PolicyTable.encode
  decode := PolicyTable.decode

/-! ## Round trip -/

/-- An element's bytes are among its list's. -/
private theorem length_encode_mem {α : Type} [Encodable α] (xs : List α) (x : α)
    (hx : x ∈ xs) : (Encodable.encode x).length ≤ (Encodable.encode xs).length := by
  show _ ≤ (cborHeadEncode cbeTagArray xs.length ++
    xs.foldr (fun x acc => Encodable.encode x ++ acc) []).length
  suffices h : (Encodable.encode x).length ≤
      (xs.foldr (fun x acc => Encodable.encode x ++ acc) []).length by
    rw [List.length_append]; omega
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.foldr_cons, List.length_append]
    cases hx with
    | head => omega
    | tail _ h => have := ih h; omega

/-- A list of non-empty encodings has no more elements than bytes. -/
private theorem length_le_length_encode {α : Type} [Encodable α] (xs : List α)
    (h : ∀ x ∈ xs, 0 < (Encodable.encode x).length) :
    xs.length ≤ (Encodable.encode xs).length := by
  show _ ≤ (cborHeadEncode cbeTagArray xs.length ++
    xs.foldr (fun x acc => Encodable.encode x ++ acc) []).length
  suffices hf : xs.length ≤ (xs.foldr (fun x acc => Encodable.encode x ++ acc) []).length by
    rw [List.length_append]; omega
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
    rw [List.foldr_cons, List.length_append, List.length_cons]
    have := h y (List.mem_cons_self ..)
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

/-- A `UInt64` encodes to at least one byte. -/
private theorem length_encode_uint64_pos (x : UInt64) :
    0 < (Encodable.encode (T := UInt64) x).length := by
  show 0 < (cborHeadEncode cbeTagUint x.toNat).length
  rw [cborHeadEncode_length]; decide

/-- `Option (List UInt64)` round-trips when its bytes are few enough for
    a head to count. -/
private theorem optionUInt64List_roundtrip (o : Option (List UInt64)) (rest : Stream)
    (h : (Encodable.encode (T := Option (List UInt64)) o).length < 256 ^ 8) :
    Encodable.decode (T := Option (List UInt64))
      (Encodable.encode (T := Option (List UInt64)) o ++ rest) = .ok (o, rest) := by
  cases o with
  | none =>
    simp only [Encodable.encode, Encodable.decode,
      cborHeadRoundtrip_append cbeTagArray 0 rest (by decide)]
  | some xs =>
    have hlen : xs.length < 256 ^ 8 := by
      have hle := length_le_length_encode xs (fun x _ => length_encode_uint64_pos x)
      have h' : (cborHeadEncode cbeTagArray 1 ++
        Encodable.encode (T := List UInt64) xs).length < 256 ^ 8 := h
      rw [List.length_append] at h'
      omega
    have hl := list_roundtrip (fun a r => uInt64_roundtrip a r) xs rest hlen
    simp only [Encodable.encode, Encodable.decode] at hl ⊢
    rw [List.append_assoc, cborHeadRoundtrip_append cbeTagArray 1 _ (by decide)]
    simp only []
    rw [hl]

/-- A canonical grant round-trips. -/
theorem KindGrant.decode_encode (g : KindGrant) (rest : Stream)
    (h : KindGrant.isCanonical g = true) (hlen : (KindGrant.encode g).length < 256 ^ 8) :
    KindGrant.decode (KindGrant.encode g ++ rest) = .ok (g, rest) := by
  obtain ⟨kind, resources, selfBound, counterparties, amountCaps⟩ := g
  simp only [KindGrant.isCanonical, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hk, _⟩, _⟩, hca⟩, _⟩ := h
  simp only [KindGrant.encode, List.length_append] at hlen
  have hcl := length_le_length_encode amountCaps (fun c _ => by
    show 0 < (Encodable.encode (T := UInt64) c.1 ++ encodeAmount c.2).length
    rw [List.length_append]
    exact Nat.add_pos_left (length_encode_uint64_pos c.1) _)
  have hcaps : ElemRoundtripIn amountCaps := by
    intro c hc r
    have hc' : c.2 < 256 ^ 32 := by simpa using (List.all_eq_true.mp hca) c hc
    show decodeCap (encodeCap c ++ r) = .ok (c, r)
    unfold encodeCap decodeCap
    rw [List.append_assoc, uInt64_roundtrip]
    dsimp only
    rw [amount_roundtrip c.2 r hc']
  unfold KindGrant.encode KindGrant.decode
  simp only [List.append_assoc]
  rw [nat_roundtrip kind _ hk]; dsimp only
  rw [optionUInt64List_roundtrip resources _ (by omega)]; dsimp only
  rw [bool_roundtrip]; dsimp only
  rw [optionUInt64List_roundtrip counterparties _ (by omega)]; dsimp only
  rw [list_roundtrip_bounded amountCaps hcaps _ (by omega)]

/-- A canonical rule round-trips. -/
theorem PolicyRule.decode_encode (rule : PolicyRule) (rest : Stream)
    (h : PolicyRule.isCanonical rule = true) (hlen : (PolicyRule.encode rule).length < 256 ^ 8) :
    PolicyRule.decode (PolicyRule.encode rule ++ rest) = .ok (rule, rest) := by
  obtain ⟨grants, otherKinds⟩ := rule
  simp only [PolicyRule.isCanonical, Bool.and_eq_true] at h
  simp only [PolicyRule.encode, List.length_append] at hlen
  have hgl := length_le_length_encode grants (fun g _ => by
    show 0 < (KindGrant.encode g).length
    simp only [KindGrant.encode, List.length_append]
    have : (Encodable.encode (T := Nat) g.kind).length = 9 := cborHeadEncode_length _ _
    omega)
  have hgrants : ElemRoundtripIn grants := by
    intro g hg r
    have := length_encode_mem grants g hg
    exact KindGrant.decode_encode g r (List.all_eq_true.mp h.1 g hg)
      (show (Encodable.encode g).length < _ by omega)
  unfold PolicyRule.encode PolicyRule.decode
  simp only [List.append_assoc]
  rw [list_roundtrip_bounded grants hgrants _ (by omega)]; dsimp only
  rw [bool_roundtrip]

/-- A row with a canonical rule round-trips. -/
theorem PolicyRow.decode_encode (row : PolicyRow) (rest : Stream)
    (h : PolicyRule.isCanonical row.rule = true)
    (hlen : (PolicyRow.encode row).length < 256 ^ 8) :
    PolicyRow.decode (PolicyRow.encode row ++ rest) = .ok (row, rest) := by
  obtain ⟨signer, rule⟩ := row
  simp only [PolicyRow.encode, List.length_append] at hlen
  unfold PolicyRow.encode PolicyRow.decode
  simp only [List.append_assoc]
  rw [uInt64_roundtrip]; dsimp only
  rw [show Encodable.decode (T := PolicyRule) (Encodable.encode (T := PolicyRule) rule ++ rest)
      = .ok (rule, rest) from PolicyRule.decode_encode rule rest h
        (show (Encodable.encode (T := PolicyRule) rule).length < _ by omega)]

/-- **A canonical table round-trips.** -/
@[api] theorem PolicyTable.decode_encode (t : PolicyTable) (rest : Stream)
    (h : PolicyTable.isCanonical t = true) :
    PolicyTable.decode (PolicyTable.encode t ++ rest) = .ok (t, rest) := by
  have h' := h
  simp only [PolicyTable.isCanonical, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨hlen, hrows⟩, hdef⟩, _⟩ := h'
  obtain ⟨rows, default, faultProofOnly⟩ := t
  simp only [PolicyTable.encode, List.length_append, MAX_POLICY_TABLE_BYTES] at hlen
  have hrl := length_le_length_encode rows (fun row _ => by
    show 0 < (PolicyRow.encode row).length
    rw [PolicyRow.encode, List.length_append]
    exact Nat.add_pos_left (length_encode_uint64_pos row.signer) _)
  have hrt : ElemRoundtripIn rows := by
    intro row hrow r
    have := length_encode_mem rows row hrow
    exact PolicyRow.decode_encode row r (List.all_eq_true.mp hrows row hrow)
      (show (Encodable.encode row).length < _ by omega)
  unfold PolicyTable.encode PolicyTable.decode
  simp only [List.append_assoc]
  rw [list_roundtrip_bounded rows hrt _ (by omega)]; simp only []
  rw [show Encodable.decode (T := PolicyRule)
      (Encodable.encode (T := PolicyRule) default ++ (Encodable.encode (T := Bool) faultProofOnly ++ rest))
      = .ok (default, Encodable.encode (T := Bool) faultProofOnly ++ rest)
      from PolicyRule.decode_encode default _ hdef
        (show (Encodable.encode (T := PolicyRule) default).length < _ by omega)]; simp only []
  rw [bool_roundtrip]; dsimp only
  rw [ite_eq_left h]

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
