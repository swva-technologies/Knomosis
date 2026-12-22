-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Encoding.LocalPolicy — `Encodable` instances for the
LP.1 LocalPolicy data layer.

Workstream LP work unit LP.2.  Provides canonical CBE byte
encodings for `LocalPolicyClause`, `LocalPolicy`, and
`LocalPolicies`, with per-type round-trip and injectivity
proofs and a `fieldsBounded` predicate enforcing the §3.0
DoS bounds.

Encoded forms:

  * `LocalPolicyClause` → constructor-tag (uint, 0..2) + per-variant fields
  * `LocalPolicy`       → length-prefixed CBE array of clause encodings
  * `LocalPolicies`     → sorted-key CBE map of (ActorId, encoded-policy-bytes)

The constructor-tag indices are *frozen* (denyTags = 0,
requireRecipientIn = 1, capAmount = 2).  Adding a new variant must
append at the end (so existing serialised policies remain decodable).

`LocalPolicyClause.fieldsBounded` and `LocalPolicy.fieldsBounded`
predicates capture the canonical-encoding bound (`< 2^64`) on every
numeric field and list length, plus the size limit on a policy.  Round-trip and
injectivity hold for values that satisfy the predicate.

This module is **not** part of the trusted computing base.  Bugs
here produce wrong serialisations (caught by the per-type round-trip
proofs at build time) but cannot violate any kernel invariant.
-/

import LegalKernel.Authority.LocalPolicy
import LegalKernel.Encoding.Encodable
import LegalKernel.Meta.Attributes

open Std

namespace LegalKernel
namespace Encoding

open LegalKernel.Authority

/-! ## §3.0 / §3.5 LocalPolicyClause field-bounds discipline

Each clause declares a `fieldsBounded` predicate: the
canonical-encoding bound of the head each field rides, `< 2^64` for a
tag or a list length and `< 2^256` for a wei amount. -/

/-- The canonical-encoding bound on every numeric / list field of a
    `LocalPolicyClause`. -/
def LocalPolicyClause.fieldsBounded : LocalPolicyClause → Prop
  | .denyTags tags             =>
      tags.length < 256 ^ 8 ∧
      tags.all (fun n => decide (n < 256 ^ 8)) = true
  | .requireRecipientIn _ allow =>
      allow.length < 256 ^ 8
  | .capAmount _ max           =>
      max < 256 ^ 32
  | .allowTopUpFrom delegates  =>
      delegates.length < 256 ^ 8

/-- Decidability of `LocalPolicyClause.fieldsBounded`.  Each branch
    reduces to a finite conjunction of decidable comparisons. -/
instance LocalPolicyClause.decFieldsBounded (c : LocalPolicyClause) :
    Decidable (LocalPolicyClause.fieldsBounded c) := by
  cases c <;> unfold LocalPolicyClause.fieldsBounded <;> infer_instance

/-! ## §3.6 LocalPolicyClause encoding

Three constructor-tag indices (0..2):

  | Tag | Constructor          | Fields                                |
  |-----|----------------------|---------------------------------------|
  | 0   | `denyTags`           | `tags : List Nat`                     |
  | 1   | `requireRecipientIn` | `resource : ResourceId`, `allowed : List ActorId` |
  | 2   | `capAmount`          | `resource : ResourceId`, `max : Amount` |
  | 3   | `allowTopUpFrom`     | `delegates : List ActorId` (GP.3.4) |
-/

/-- Encode a `LocalPolicyClause` as constructor-tag + fields. -/
def LocalPolicyClause.encode : LocalPolicyClause → Stream
  | .denyTags tags             =>
      Encodable.encode (T := Nat) 0 ++
      Encodable.encode (T := List Nat) tags
  | .requireRecipientIn r allow =>
      Encodable.encode (T := Nat) 1 ++
      Encodable.encode (T := Nat) r.toNat ++
      Encodable.encode (T := List ActorId) allow
  | .capAmount r max           =>
      Encodable.encode (T := Nat) 2 ++
      Encodable.encode (T := Nat) r.toNat ++
      encodeAmount max
  | .allowTopUpFrom delegates  =>
      Encodable.encode (T := Nat) 3 ++
      Encodable.encode (T := List ActorId) delegates

/-- Decode a `LocalPolicyClause` from the front of `s`.

    List lengths and `Nat` fields need no check of their own: they are
    `< 2^64` by `cborHeadDecode`'s 8-byte length.  `LocalPolicy.decode`
    limits the size of the whole policy. -/
def LocalPolicyClause.decode (s : Stream) :
    Except DecodeError (LocalPolicyClause × Stream) :=
  match Encodable.decode (T := Nat) s with
  | .ok (0, s₁) =>
    -- denyTags (tags : List Nat).
    match Encodable.decode (T := List Nat) s₁ with
    | .ok (tags, s₂) => .ok (.denyTags tags, s₂)
    | .error e => .error e
  | .ok (1, s₁) =>
    -- requireRecipientIn (resource, allowed).
    match Encodable.decode (T := Nat) s₁ with
    | .ok (rN, s₂) =>
      if h : rN < 18446744073709551616 then
        let _ := h
        match Encodable.decode (T := List ActorId) s₂ with
        | .ok (allow, s₃) => .ok (.requireRecipientIn rN.toUInt64 allow, s₃)
        | .error e => .error e
      else
        .error (.invalidLength s!"requireRecipientIn resource {rN} exceeds 2^64")
    | .error e => .error e
  | .ok (2, s₁) =>
    -- capAmount (resource, max).  `max` is a wei amount on the 33-byte
    -- amount head, whose `< 2^256` bound is automatic from the decoder;
    -- the resource bound is checked here.
    match Encodable.decode (T := Nat) s₁ with
    | .ok (rN, s₂) =>
      if h : rN < 18446744073709551616 then
        let _ := h
        match decodeAmount s₂ with
        | .ok (max, s₃) => .ok (.capAmount rN.toUInt64 max, s₃)
        | .error e => .error e
      else
        .error (.invalidLength s!"capAmount resource {rN} exceeds 2^64")
    | .error e => .error e
  | .ok (3, s₁) =>
    -- GP.3.4: allowTopUpFrom (delegates : List ActorId).
    match Encodable.decode (T := List ActorId) s₁ with
    | .ok (delegates, s₂) => .ok (.allowTopUpFrom delegates, s₂)
    | .error e => .error e
  | .ok (other, _) => .error (.invalidConstructorIndex other)
  | .error e => .error e

instance instEncodableLocalPolicyClause : Encodable LocalPolicyClause where
  encode := LocalPolicyClause.encode
  decode := LocalPolicyClause.decode

/-! ## Round-trip helpers for clause lists -/

/-- Per-element round-trip for `Nat` restricted to a list whose
    elements are all `< 2^64`. -/
private theorem nat_elem_roundtripIn (xs : List Nat)
    (h_all : xs.all (fun n => decide (n < 256 ^ 8)) = true) :
    ElemRoundtripIn xs := by
  intro x hx rest
  have h_each : ∀ y ∈ xs, decide (y < 256 ^ 8) = true := by
    intro y hy
    exact (List.all_eq_true.mp h_all) y hy
  have hx_bound : x < 256 ^ 8 := of_decide_eq_true (h_each x hx)
  exact nat_roundtrip x rest hx_bound

/-- Per-element round-trip for `ActorId = UInt64`: every UInt64
    encoded then decoded recovers itself.  Unconditional. -/
private theorem actorId_elem_roundtrip : ElemRoundtrip ActorId :=
  fun a rest => uInt64_roundtrip a rest

/-! ## Clause round-trip -/

/-- Round-trip with suffix for `LocalPolicyClause`, conditional on
    `fieldsBounded`. -/
theorem localPolicyClause_roundtrip
    (c : LocalPolicyClause) (rest : Stream)
    (h : LocalPolicyClause.fieldsBounded c) :
    Encodable.decode (T := LocalPolicyClause)
        (Encodable.encode c ++ rest) = .ok (c, rest) := by
  cases c with
  | denyTags tags =>
    obtain ⟨hLen, hAll⟩ := h
    show LocalPolicyClause.decode
            (LocalPolicyClause.encode (.denyTags tags) ++ rest) = .ok _
    unfold LocalPolicyClause.encode LocalPolicyClause.decode
    rw [show
      Encodable.encode (T := Nat) 0 ++
        Encodable.encode (T := List Nat) tags ++ rest =
      Encodable.encode (T := Nat) 0 ++
        (Encodable.encode (T := List Nat) tags ++ rest)
        from by simp [List.append_assoc]]
    rw [nat_roundtrip 0 _ (by decide)]
    dsimp only
    rw [list_roundtrip_bounded tags
          (nat_elem_roundtripIn tags hAll) rest hLen]
  | requireRecipientIn r allow =>
    have hAllowLen : allow.length < 256 ^ 8 := h
    show LocalPolicyClause.decode
            (LocalPolicyClause.encode (.requireRecipientIn r allow) ++ rest) = .ok _
    unfold LocalPolicyClause.encode LocalPolicyClause.decode
    rw [show
      Encodable.encode (T := Nat) 1 ++
        Encodable.encode (T := Nat) r.toNat ++
        Encodable.encode (T := List ActorId) allow ++ rest =
      Encodable.encode (T := Nat) 1 ++
        (Encodable.encode (T := Nat) r.toNat ++
          (Encodable.encode (T := List ActorId) allow ++ rest))
        from by simp [List.append_assoc]]
    rw [nat_roundtrip 1 _ (by decide)]
    dsimp only
    -- r.toNat < 2^64 unconditionally (UInt64).
    have hR : r.toNat < 256 ^ 8 := by
      have h64 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
      have : r.toNat < 2 ^ 64 := UInt64.toNat_lt r
      omega
    rw [nat_roundtrip r.toNat _ hR]
    dsimp only
    have hP : r.toNat < 18446744073709551616 := by
      have h2 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      have : r.toNat < 2 ^ 64 := UInt64.toNat_lt r
      omega
    rw [dif_pos hP]
    rw [list_roundtrip actorId_elem_roundtrip allow rest hAllowLen]
    -- The decoded resource: r.toNat.toUInt64 = r.
    show Except.ok (LocalPolicyClause.requireRecipientIn r.toNat.toUInt64 allow, rest)
       = .ok (.requireRecipientIn r allow, rest)
    have hRR : r.toNat.toUInt64 = r := UInt64.ofNat_toNat
    rw [hRR]
  | capAmount r max =>
    -- h : LocalPolicyClause.fieldsBounded (.capAmount r max) = max < 2^256
    have hMax : max < 256 ^ 32 := h
    show LocalPolicyClause.decode
            (LocalPolicyClause.encode (.capAmount r max) ++ rest) = .ok _
    unfold LocalPolicyClause.encode LocalPolicyClause.decode
    rw [show
      Encodable.encode (T := Nat) 2 ++
        Encodable.encode (T := Nat) r.toNat ++
        encodeAmount max ++ rest =
      Encodable.encode (T := Nat) 2 ++
        (Encodable.encode (T := Nat) r.toNat ++
          (encodeAmount max ++ rest))
        from by simp [List.append_assoc]]
    rw [nat_roundtrip 2 _ (by decide)]
    dsimp only
    have hR : r.toNat < 256 ^ 8 := by
      have h64 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
      have : r.toNat < 2 ^ 64 := UInt64.toNat_lt r
      omega
    rw [nat_roundtrip r.toNat _ hR]
    dsimp only
    have hP : r.toNat < 18446744073709551616 := by
      have h2 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      have : r.toNat < 2 ^ 64 := UInt64.toNat_lt r
      omega
    rw [dif_pos hP]
    rw [amount_roundtrip max rest hMax]
    dsimp only
    show Except.ok (LocalPolicyClause.capAmount r.toNat.toUInt64 max, rest)
       = .ok (.capAmount r max, rest)
    have hRR : r.toNat.toUInt64 = r := UInt64.ofNat_toNat
    rw [hRR]
  | allowTopUpFrom delegates =>
    have hDelLen : delegates.length < 256 ^ 8 := h
    show LocalPolicyClause.decode
            (LocalPolicyClause.encode (.allowTopUpFrom delegates) ++ rest) = .ok _
    unfold LocalPolicyClause.encode LocalPolicyClause.decode
    rw [show
      Encodable.encode (T := Nat) 3 ++
        Encodable.encode (T := List ActorId) delegates ++ rest =
      Encodable.encode (T := Nat) 3 ++
        (Encodable.encode (T := List ActorId) delegates ++ rest)
        from by simp [List.append_assoc]]
    rw [nat_roundtrip 3 _ (by decide)]
    dsimp only
    rw [list_roundtrip actorId_elem_roundtrip delegates rest hDelLen]

/-- Empty-suffix round-trip for `LocalPolicyClause`. -/
theorem localPolicyClause_roundtrip_empty
    (c : LocalPolicyClause) (h : LocalPolicyClause.fieldsBounded c) :
    Encodable.decode (T := LocalPolicyClause)
        (Encodable.encode c) = .ok (c, []) := by
  have := localPolicyClause_roundtrip c [] h
  simpa using this

/-- `LocalPolicyClause` injectivity (bounded). -/
theorem localPolicyClause_encode_injective
    (c₁ c₂ : LocalPolicyClause)
    (h₁ : LocalPolicyClause.fieldsBounded c₁)
    (h₂ : LocalPolicyClause.fieldsBounded c₂)
    (h : Encodable.encode (T := LocalPolicyClause) c₁ =
         Encodable.encode (T := LocalPolicyClause) c₂) :
    c₁ = c₂ := by
  have r₁ := localPolicyClause_roundtrip_empty c₁ h₁
  have r₂ := localPolicyClause_roundtrip_empty c₂ h₂
  rw [h] at r₁
  have heq : (Except.ok (c₁, ([] : Stream)) : Except DecodeError (LocalPolicyClause × Stream))
           = Except.ok (c₂, []) := r₁.symm.trans r₂
  exact (Prod.mk.injEq _ _ _ _).mp (Except.ok.inj heq) |>.1

/-! ## LocalPolicy encoding

A `LocalPolicy` is encoded as the underlying `List
LocalPolicyClause`, which uses the parameterised `encodeList` /
`decodeListN` helpers from `Encoding/Encodable.lean`. -/

/-- Encode a `LocalPolicy` as the CBE-encoded list of its clauses. -/
def LocalPolicy.encode (p : LocalPolicy) : Stream :=
  Encodable.encode (T := List LocalPolicyClause) p.clauses

/-- What a declared policy must satisfy: every count and field under its
    encoding head, and the size limit on the whole encoding.  The first
    two hold of anything the decoder returns, so the size is the one rule
    another implementation has to check. -/
def LocalPolicy.fieldsBounded (p : LocalPolicy) : Prop :=
  p.clauses.length < 256 ^ 8 ∧
  p.clauses.all (fun c => decide (LocalPolicyClause.fieldsBounded c)) = true ∧
  (LocalPolicy.encode p).length ≤ LocalPolicy.MAX_POLICY_ENCODE_BYTES

/-- Decidability of `LocalPolicy.fieldsBounded`. -/
instance LocalPolicy.decFieldsBounded (p : LocalPolicy) :
    Decidable (LocalPolicy.fieldsBounded p) := by
  unfold LocalPolicy.fieldsBounded
  exact inferInstance

/-- Decode a `LocalPolicy` from the front of `s`.

    Enforces `MAX_POLICY_ENCODE_BYTES`, which also bounds what an
    admissibility check against the policy costs. -/
def LocalPolicy.decode (s : Stream) :
    Except DecodeError (LocalPolicy × Stream) :=
  match Encodable.decode (T := List LocalPolicyClause) s with
  | .ok (clauses, rest) =>
    let size := (LocalPolicy.encode { clauses }).length
    if size ≤ LocalPolicy.MAX_POLICY_ENCODE_BYTES then
      .ok ({ clauses }, rest)
    else
      .error (.invalidLength
        s!"LocalPolicy: {size} bytes exceeds MAX_POLICY_ENCODE_BYTES={LocalPolicy.MAX_POLICY_ENCODE_BYTES}")
  | .error e => .error e

instance instEncodableLocalPolicy : Encodable LocalPolicy where
  encode := LocalPolicy.encode
  decode := LocalPolicy.decode

/-- Per-element-bounded round-trip helper for clauses. -/
private theorem localPolicyClause_elem_roundtripIn
    (xs : List LocalPolicyClause)
    (h_all : xs.all (fun c => decide (LocalPolicyClause.fieldsBounded c)) = true) :
    ElemRoundtripIn xs := by
  intro x hx rest
  have h_each : ∀ y ∈ xs, decide (LocalPolicyClause.fieldsBounded y) = true := by
    intro y hy
    exact (List.all_eq_true.mp h_all) y hy
  have hx_bound : LocalPolicyClause.fieldsBounded x := of_decide_eq_true (h_each x hx)
  exact localPolicyClause_roundtrip x rest hx_bound

/-- Round-trip with suffix for `LocalPolicy`, conditional on
    `fieldsBounded`. -/
theorem localPolicy_roundtrip
    (p : LocalPolicy) (rest : Stream) (h : LocalPolicy.fieldsBounded p) :
    Encodable.decode (T := LocalPolicy) (Encodable.encode p ++ rest) = .ok (p, rest) := by
  obtain ⟨hLen, hAll, hSize⟩ := h
  show LocalPolicy.decode (Encodable.encode (T := List LocalPolicyClause) p.clauses ++ rest)
    = .ok (p, rest)
  unfold LocalPolicy.decode
  rw [list_roundtrip_bounded p.clauses
        (localPolicyClause_elem_roundtripIn p.clauses hAll) rest hLen]
  -- After the rewrite the match reduces; take the true branch of the
  -- size check, and structure eta closes the goal.
  dsimp only
  rw [if_pos hSize]

/-- Empty-suffix round-trip for `LocalPolicy`. -/
theorem localPolicy_roundtrip_empty
    (p : LocalPolicy) (h : LocalPolicy.fieldsBounded p) :
    Encodable.decode (T := LocalPolicy) (Encodable.encode p) = .ok (p, []) := by
  have := localPolicy_roundtrip p [] h
  simpa using this

/-- `LocalPolicy` injectivity (bounded). -/
theorem localPolicy_encode_injective
    (p₁ p₂ : LocalPolicy)
    (h₁ : LocalPolicy.fieldsBounded p₁) (h₂ : LocalPolicy.fieldsBounded p₂)
    (h : Encodable.encode (T := LocalPolicy) p₁ =
         Encodable.encode (T := LocalPolicy) p₂) :
    p₁ = p₂ := by
  have r₁ := localPolicy_roundtrip_empty p₁ h₁
  have r₂ := localPolicy_roundtrip_empty p₂ h₂
  rw [h] at r₁
  have heq : (Except.ok (p₁, ([] : Stream)) : Except DecodeError (LocalPolicy × Stream))
           = Except.ok (p₂, []) := r₁.symm.trans r₂
  exact (Prod.mk.injEq _ _ _ _).mp (Except.ok.inj heq) |>.1

/-! ## Encoded lengths of the CBE building blocks -/

/-- Every CBE head is exactly 9 bytes: a 1-byte tag plus an 8-byte
    little-endian length. -/
theorem cborHeadEncode_length (major : UInt8) (n : Nat) :
    (cborHeadEncode major n).length = 9 := by
  unfold cborHeadEncode
  simp [natToBytesLE_length]

/-- A `Nat`'s canonical encoding is exactly one CBE head. -/
theorem nat_encode_length (n : Nat) :
    (Encodable.encode (T := Nat) n).length = 9 :=
  cborHeadEncode_length _ _

/-- An amount's canonical encoding is one 33-byte amount head. -/
theorem encodeAmount_length (n : Nat) : (encodeAmount n).length = 33 := by
  simp [encodeAmount, cborAmountHeadEncode, natToBytesLE_length]

/-- A byte string's canonical encoding is one CBE head and its bytes. -/
theorem byteArray_encode_length (bs : ByteArray) :
    (Encodable.encode (T := ByteArray) bs).length = 9 + bs.size := by
  show (cborHeadEncode cbeTagBytes bs.data.toList.length ++ bs.data.toList).length = _
  rw [List.length_append, cborHeadEncode_length, Array.length_toList]
  rfl

/-! ## §3.3 LocalPolicies map encoding (sorted-key CBE map)

The `LocalPolicies` table is encoded as a sorted-key CBE map of
`(ActorId, encoded-policy-bytes)` pairs, mirroring the
`KeyRegistry.encodeMap` / `BalanceMap.encode` pattern from
Workstream-C / Phase-4.  Each per-actor policy is wrapped as a
length-prefixed CBE byte string before being placed in the outer
map's value slot. -/

/-- Helper: encode a list of `(key, value)` pairs (already sorted) as
    a CBE map.  Mirrors `Encoding.encodeSortedPairs` from
    `Encoding/State.lean`, but kept private to this module so we
    don't pull in the State encoder for LP.2's needs.

    **INVARIANT (load-bearing for EI.5.d).**  This definition must
    remain byte-identical to `Encoding.encodeSortedPairs` in
    `LegalKernel/Encoding/State.lean`.  EI.5.d's headline theorem
    `LocalPolicies.encodeMap_injective` relies on the
    definitional `rfl`-equality between these two definitions
    (via `localPolicies_encodeMap_eq_via_outerProj` in
    `LegalKernel/Encoding/LocalPolicyInjective.lean`).  Any
    optimisation or refactor here must mirror the public sibling
    in lockstep, or EI.5.d's proof breaks silently. -/
private def encodeSortedPairs {K V : Type} [Encodable K] [Encodable V]
    (pairs : List (K × V)) : Stream :=
  cborHeadEncode cbeTagMap pairs.length ++
    pairs.foldr (fun p acc =>
      Encodable.encode p.1 ++ Encodable.encode p.2 ++ acc) []

/-- Wrap a policy payload as a length-prefixed CBE byte string for
    placement in the outer `LocalPolicies` map's value slot.

    **Visibility note (EI.5 / OQ-EI-2 option (a)).**  Promoted from
    `private` to non-private when EI.5 shipped, so the per-sub-state
    framing-injectivity lemma `LocalPolicy.encodeAsBytes_injective`
    can live in `LegalKernel/Encoding/LocalPolicyInjective.lean`
    alongside the headline `LocalPolicies.encodeMap_injective`. -/
def LocalPolicy.encodeAsBytes (p : LocalPolicy) : ByteArray :=
  ByteArray.mk (LocalPolicy.encode p).toArray

/-- Encode a `LocalPolicies` table as a sorted-key CBE map of
    `(actor → encoded-policy-bytes)` pairs. -/
def LocalPolicies.encodeMap (lp : LocalPolicies) : Stream :=
  encodeSortedPairs (lp.toList.map (fun (a, p) =>
    (a.toNat, LocalPolicy.encodeAsBytes p)))

/-- Decode the outer-map header and recover a list of `(ActorId,
    encoded-policy-bytes)` pairs.  Mirrors `decodeMap` from
    `Encoding/State.lean` but kept private to this module. -/
private def decodeNPairs {K V : Type} [Encodable K] [Encodable V] :
    Nat → Stream → Except DecodeError (List (K × V) × Stream)
  | 0,     s => .ok ([], s)
  | k + 1, s =>
    match Encodable.decode (T := K) s with
    | .ok (key, s') =>
      match Encodable.decode (T := V) s' with
      | .ok (val, s'') =>
        match decodeNPairs k s'' with
        | .ok (rest, s''') => .ok ((key, val) :: rest, s''')
        | .error e => .error e
      | .error e => .error e
    | .error e => .error e

/-- Predicate: the keys of `pairs` are *strictly* ascending under
    `cmp`.  Strictly ascending implies both sorted and duplicate-
    free, which together are the §8.8.2 / §8.8.6 canonicalisation
    requirement for CBE maps. -/
private def keysStrictlyAscending {K V : Type} (cmp : K → K → Ordering)
    (pairs : List (K × V)) : Bool :=
  match pairs with
  | []                    => true
  | _ :: []               => true
  | (k₁, _) :: (k₂, v₂) :: rest =>
      (cmp k₁ k₂ == Ordering.lt) && keysStrictlyAscending cmp ((k₂, v₂) :: rest)

/-- Decode a `LocalPolicies` map from a sorted-key CBE map of
    `(actor → encoded-policy-bytes)` pairs.  Inner-policy decoding
    is performed for each entry; canonicality is enforced on the
    keys. -/
def LocalPolicies.decodeMap (s : Stream) :
    Except DecodeError (LocalPolicies × Stream) :=
  match cborHeadDecode s cbeTagMap with
  | .ok (count, rest) =>
    match decodeNPairs (K := Nat) (V := ByteArray) count rest with
    | .ok (pairs, rest') =>
      if keysStrictlyAscending compare pairs then
        let inner : Except DecodeError (List (ActorId × LocalPolicy)) :=
          pairs.foldlM
            (fun (acc : List (ActorId × LocalPolicy))
                 (p : Nat × ByteArray) =>
              match LocalPolicy.decode p.2.data.toList with
              -- Cons + reverse: `acc ++ [x]` walks the whole
              -- accumulator per element, so decoding an N-entry map
              -- cost O(N^2) on attacker-controlled input.
              | .ok (lp, []) => .ok ((p.1.toUInt64, lp) :: acc)
              | .ok (_, _ :: _) => .error (.trailingBytes 1)
              | .error e => .error e)
            []
        match inner with
        | .ok entries => .ok (TreeMap.ofList entries.reverse compare, rest')
        | .error e => .error e
      else
        .error (.nonCanonical "localPolicies map keys must be strictly ascending")
    | .error e => .error e
  | .error e => .error e

instance instEncodableLocalPolicies : Encodable LocalPolicies where
  encode := LocalPolicies.encodeMap
  decode := LocalPolicies.decodeMap

/-- Determinism (extensional, via Equiv): two extensionally equal
    `LocalPolicies` tables encode to identical bytes, via
    `TreeMap.equiv_iff_toList_eq`. -/
theorem localPolicies_encodeMap_deterministic_of_equiv
    (lp₁ lp₂ : LocalPolicies) (h : lp₁.Equiv lp₂) :
    LocalPolicies.encodeMap lp₁ = LocalPolicies.encodeMap lp₂ := by
  unfold LocalPolicies.encodeMap
  congr 1
  rw [TreeMap.equiv_iff_toList_eq.mp h]

/-! ## Sanity smoke checks -/

/-- Spot-check: encoding a single-clause policy produces a non-empty
    byte stream. -/
example :
    (Encodable.encode (T := LocalPolicy)
      ({ clauses := [.denyTags [0]] } : LocalPolicy)).length > 0 := by decide

/-- Spot-check: round-trip of an empty policy. -/
example :
    Encodable.decode (T := LocalPolicy)
        (Encodable.encode (T := LocalPolicy) LocalPolicy.empty) =
    .ok (LocalPolicy.empty, []) := by
  apply localPolicy_roundtrip_empty
  unfold LocalPolicy.fieldsBounded LocalPolicy.empty
  decide

end Encoding
end LegalKernel
