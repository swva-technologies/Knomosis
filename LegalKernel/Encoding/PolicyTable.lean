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
PolicyTable := array(rows) ++ rule default ++ bool faultProofOnly
PolicyRow   := uint signer ++ rule
rule        := array(grants) ++ bool otherKinds
grant       := uint kind ++ option(array(uint resource)) ++ bool selfBound
               ++ option(array(uint counterparty))
               ++ array(uint resource ++ amount cap)
```

`option` is an array of length 0 or 1.  An amount is the 33-byte amount
head.

**Canonical form.**  `PolicyTable.isCanonical` bounds every list (DoS
caps for the L1 decoder), every kind below `2^64` and every cap below
`2^256`, and asks every list to be strictly ascending by its key: rows
by signer, grants by kind, resource and counterparty lists by value,
caps by resource.  So one table has one encoding and one hash, no row or
grant shadows another, and a canonical table is `WellFormed`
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

/-- Most rows a canonical table holds. -/
def MAX_POLICY_ROWS : Nat := 256

/-- Most grants one rule holds. -/
def MAX_POLICY_KINDS : Nat := 32

/-- Most entries in a grant's resource scope or counterparty list. -/
def MAX_POLICY_SCOPE : Nat := 64

/-- Most amount caps one grant carries. -/
def MAX_POLICY_CAPS : Nat := 16

/-- Whether an optional list is within `MAX_POLICY_SCOPE` and strictly
    ascending. -/
def scopeCanonical : Option (List UInt64) → Bool
  | some xs => decide (xs.length ≤ MAX_POLICY_SCOPE) && decide (xs.Pairwise (· < ·))
  | none => true

/-- Whether a grant is canonical: bounded, and its lists strictly
    ascending. -/
def KindGrant.isCanonical (g : KindGrant) : Bool :=
  decide (g.kind < 256 ^ 8) &&
  scopeCanonical g.resources &&
  scopeCanonical g.counterparties &&
  decide (g.amountCaps.length ≤ MAX_POLICY_CAPS) &&
  g.amountCaps.all (fun c => decide (c.2 < 256 ^ 32)) &&
  decide ((g.amountCaps.map Prod.fst).Pairwise (· < ·))

/-- Whether a rule is canonical: bounded, every grant canonical, and
    grants strictly ascending by kind. -/
def PolicyRule.isCanonical (rule : PolicyRule) : Bool :=
  decide (rule.grants.length ≤ MAX_POLICY_KINDS) &&
  rule.grants.all KindGrant.isCanonical &&
  decide ((rule.grants.map KindGrant.kind).Pairwise (· < ·))

/-- Whether a table is canonical: bounded, every rule canonical, and
    rows strictly ascending by signer. -/
def PolicyTable.isCanonical (t : PolicyTable) : Bool :=
  decide (t.rows.length ≤ MAX_POLICY_ROWS) &&
  t.rows.all (fun row => PolicyRule.isCanonical row.rule) &&
  PolicyRule.isCanonical t.default &&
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

private theorem pow8_lt_bound {n m : Nat} (h : n ≤ m) (hm : m < 256 ^ 8) : n < 256 ^ 8 :=
  Nat.lt_of_le_of_lt h hm

/-- `Option (List UInt64)` round-trips when the list is short enough for
    its head. -/
theorem optionUInt64List_roundtrip (o : Option (List UInt64)) (rest : Stream)
    (h : scopeCanonical o = true) :
    Encodable.decode (T := Option (List UInt64))
      (Encodable.encode (T := Option (List UInt64)) o ++ rest) = .ok (o, rest) := by
  cases o with
  | none =>
    simp only [Encodable.encode, Encodable.decode]
    rw [cborHeadRoundtrip_append cbeTagArray 0 rest (by decide)]
  | some xs =>
    have hlen : xs.length < 256 ^ 8 := by
      simp only [scopeCanonical, Bool.and_eq_true, decide_eq_true_eq] at h
      exact pow8_lt_bound h.1 (by decide)
    have hl := list_roundtrip (fun a r => uInt64_roundtrip a r) xs rest hlen
    simp only [Encodable.encode, Encodable.decode] at hl ⊢
    rw [List.append_assoc, cborHeadRoundtrip_append cbeTagArray 1 _ (by decide)]
    dsimp only
    rw [hl]

/-- A canonical grant round-trips. -/
theorem KindGrant.decode_encode (g : KindGrant) (rest : Stream)
    (h : KindGrant.isCanonical g = true) :
    KindGrant.decode (KindGrant.encode g ++ rest) = .ok (g, rest) := by
  obtain ⟨kind, resources, selfBound, counterparties, amountCaps⟩ := g
  simp only [KindGrant.isCanonical, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hk, hres⟩, hcp⟩, hcl⟩, hca⟩, _⟩ := h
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
  rw [optionUInt64List_roundtrip resources _ hres]; dsimp only
  rw [bool_roundtrip]; dsimp only
  rw [optionUInt64List_roundtrip counterparties _ hcp]; dsimp only
  rw [list_roundtrip_bounded amountCaps hcaps _ (pow8_lt_bound hcl (by decide))]

/-- A canonical rule round-trips. -/
theorem PolicyRule.decode_encode (rule : PolicyRule) (rest : Stream)
    (h : PolicyRule.isCanonical rule = true) :
    PolicyRule.decode (PolicyRule.encode rule ++ rest) = .ok (rule, rest) := by
  obtain ⟨grants, otherKinds⟩ := rule
  simp only [PolicyRule.isCanonical, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hgl, hga⟩, _⟩ := h
  have hgrants : ElemRoundtripIn grants := by
    intro g hg r
    exact KindGrant.decode_encode g r (List.all_eq_true.mp hga g hg)
  unfold PolicyRule.encode PolicyRule.decode
  simp only [List.append_assoc]
  rw [list_roundtrip_bounded grants hgrants _ (pow8_lt_bound hgl (by decide))]; dsimp only
  rw [bool_roundtrip]

/-- A row with a canonical rule round-trips. -/
theorem PolicyRow.decode_encode (row : PolicyRow) (rest : Stream)
    (h : PolicyRule.isCanonical row.rule = true) :
    PolicyRow.decode (PolicyRow.encode row ++ rest) = .ok (row, rest) := by
  obtain ⟨signer, rule⟩ := row
  unfold PolicyRow.encode PolicyRow.decode
  simp only [List.append_assoc]
  rw [uInt64_roundtrip]; dsimp only
  rw [show Encodable.decode (T := PolicyRule) (Encodable.encode (T := PolicyRule) rule ++ rest)
      = .ok (rule, rest) from PolicyRule.decode_encode rule rest h]

/-- **A canonical table round-trips.** -/
@[api] theorem PolicyTable.decode_encode (t : PolicyTable) (rest : Stream)
    (h : PolicyTable.isCanonical t = true) :
    PolicyTable.decode (PolicyTable.encode t ++ rest) = .ok (t, rest) := by
  have h' := h
  simp only [PolicyTable.isCanonical, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨hlen, hrows⟩, hdef⟩, _⟩ := h'
  have hrt : ElemRoundtripIn t.rows := by
    intro row hrow r
    exact PolicyRow.decode_encode row r (List.all_eq_true.mp hrows row hrow)
  obtain ⟨rows, default, faultProofOnly⟩ := t
  unfold PolicyTable.encode PolicyTable.decode
  simp only [List.append_assoc]
  rw [list_roundtrip_bounded rows hrt _ (pow8_lt_bound hlen (by decide))]; dsimp only
  rw [show Encodable.decode (T := PolicyRule)
      (Encodable.encode (T := PolicyRule) default ++ (Encodable.encode (T := Bool) faultProofOnly ++ rest))
      = .ok (default, Encodable.encode (T := Bool) faultProofOnly ++ rest)
      from PolicyRule.decode_encode default _ hdef]; dsimp only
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
