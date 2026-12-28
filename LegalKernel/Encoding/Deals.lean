-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Deals.Action
import LegalKernel.Encoding.Governance

/-!
LegalKernel.Encoding.Deals — the bytes of jury pools, deals and ballots.

`docs/GENESIS_PLAN.md` §8.13.  Each record is its fields in declaration
order.  What a pool and a deal hold stays below `Swaps.sizeLimit`, and
other bytes encode neither.  An offer is one amount: `0` for none, and one
more than it otherwise.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Encoding

open LegalKernel.Deals
open LegalKernel.Governance (pairCmp)
open LegalKernel.Swaps (sizeLimit)

/-- What a pool must satisfy to be stored. -/
def JuryPool.fieldsBounded (p : JuryPool) : Prop :=
  p.maxDeal < sizeLimit ∧ p.maxOpen < sizeLimit ∧ p.opened < sizeLimit

/-- `JuryPool.fieldsBounded` is decidable. -/
instance JuryPool.decidableFieldsBounded (p : JuryPool) : Decidable (JuryPool.fieldsBounded p) := by
  unfold JuryPool.fieldsBounded; infer_instance

/-- What a deal must satisfy to be stored. -/
def Deal.fieldsBounded (d : Deal) : Prop :=
  DealTerms.fieldsBounded d.terms ∧ (∀ x ∈ d.byPayer, x < sizeLimit) ∧
    ∀ x ∈ d.byPayee, x < sizeLimit

/-- `Deal.fieldsBounded` is decidable. -/
instance Deal.decidableFieldsBounded (d : Deal) : Decidable (Deal.fieldsBounded d) := by
  unfold Deal.fieldsBounded; infer_instance

/-! ## Codecs -/

instance instEncodableSide : Encodable Side where
  encode c := Encodable.encode (T := Nat) c.ctorIdx
  decode s := do
    let (tag, s) ← Encodable.decode (T := Nat) s
    match tag with
    | 0 => .ok (.payer, s)
    | 1 => .ok (.payee, s)
    | n => .error (.invalidConstructorIndex n)

instance instEncodableJuryPool : Encodable JuryPool where
  encode p := Encodable.encode p.keeper ++ (Encodable.encode p.places ++
    (encodeAmount p.maxDeal ++ (encodeAmount p.maxOpen ++ encodeAmount p.opened)))
  decode s := do
    let (keeper, s) ← Encodable.decode s
    let (places, s) ← Encodable.decode s
    let (maxDeal, s) ← Codec.smallAmount.decode s
    let (maxOpen, s) ← Codec.smallAmount.decode s
    let (opened, s) ← Codec.smallAmount.decode s
    .ok ({ keeper, places, maxDeal, maxOpen, opened }, s)

instance instEncodablePlace : Encodable Place where
  encode p := Encodable.encode p.actor ++ (Encodable.encode p.since ++ Encodable.encode p.left)
  decode s := do
    let (actor, s) ← Encodable.decode s
    let (since, s) ← Encodable.decode s
    let (left, s) ← Encodable.decode s
    .ok ({ actor, since, left }, s)

instance instEncodableJuryRound : Encodable JuryRound where
  encode r := Encodable.encode r.start ++ (Encodable.encode r.places ++
    (Encodable.encode r.forPayer ++ (Encodable.encode r.forPayee ++ Encodable.encode r.decided)))
  decode s := do
    let (start, s) ← Encodable.decode s
    let (places, s) ← Encodable.decode s
    let (forPayer, s) ← Encodable.decode s
    let (forPayee, s) ← Encodable.decode s
    let (decided, s) ← Encodable.decode s
    .ok ({ start, places, forPayer, forPayee, decided }, s)

/-- An offer. -/
def encodeOffer (o : Option Amount) : Stream := encodeAmount (o.elim 0 (· + 1))

/-- Read an offer. -/
def decodeOffer (s : Stream) : Except DecodeError (Option Amount × Stream) := do
  let (n, s) ← decodeAmount s
  if n = 0 then .ok (none, s)
  else if n ≤ sizeLimit then .ok (some (n - 1), s)
  else .error (.invalidLength "no deal holds this much")

instance instEncodableDeal : Encodable Deal where
  encode d := Encodable.encode d.terms ++ (Encodable.encode d.accepted ++
    (encodeOffer d.byPayer ++ (encodeOffer d.byPayee ++ (Encodable.encode d.offered ++
      (Encodable.encode d.first ++ Encodable.encode d.appeal)))))
  decode s := do
    let (terms, s) ← Encodable.decode s
    let (accepted, s) ← Encodable.decode s
    let (byPayer, s) ← decodeOffer s
    let (byPayee, s) ← decodeOffer s
    let (offered, s) ← Encodable.decode s
    let (first, s) ← Encodable.decode s
    let (appeal, s) ← Encodable.decode s
    .ok ({ terms, accepted, byPayer, byPayee, offered, first, appeal }, s)

/-- The five maps, in declaration order. -/
instance instEncodableDealState : Encodable DealState where
  encode w := encodeSortedPairs w.pools.toList ++ encodeSortedPairs w.places.toList ++
    encodeSortedPairs w.counts.toList ++ encodeSortedPairs w.deals.toList ++
    encodeSortedPairs w.ballots.toList
  decode s := do
    let (pools, s) ← decodeMap s
    let (places, s) ← decodeMap s (pairCmp compare compare)
    let (counts, s) ← decodeMap s
    let (deals, s) ← decodeMap s (pairCmp compare compare)
    let (ballots, s) ← decodeMap s (pairCmp (pairCmp compare compare) compare)
    .ok ({ pools := .ofList pools _, places := .ofList places _, counts := .ofList counts _,
           deals := .ofList deals _, ballots := .ofList ballots _ }, s)

/-! ## Round trips -/

/-- A side reads back. -/
theorem side_roundtrip (c : Side) (rest : Stream) :
    Encodable.decode (Encodable.encode c ++ rest) = .ok (c, rest) := by
  rw [Encodable.encode, Encodable.decode]
  cases c <;> simp [instEncodableSide, Side.ctorIdx, nat_roundtrip, bind, Except.bind]

/-- A pair reads back if both halves do. -/
theorem prod_roundtrip {α β : Type} [Encodable α] [Encodable β] (ha : ElemRoundtrip α)
    (hb : ElemRoundtrip β) : ElemRoundtrip (α × β) := by
  intro p rest
  rw [Encodable.encode, Encodable.decode]
  simp [instEncodableProd, ha _ _, hb _ _, bind, Except.bind]

/-- A pool reads back. -/
theorem juryPool_roundtrip (p : JuryPool) (rest : Stream) (h : JuryPool.fieldsBounded p) :
    Encodable.decode (Encodable.encode p ++ rest) = .ok (p, rest) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [Encodable.encode, Encodable.decode]
  simp [instEncodableJuryPool, uInt64_roundtrip, smallAmount_roundtrip _ _ h1,
    smallAmount_roundtrip _ _ h2, smallAmount_roundtrip _ _ h3, bind, Except.bind]

/-- A place reads back. -/
theorem place_roundtrip (p : Place) (rest : Stream) :
    Encodable.decode (Encodable.encode p ++ rest) = .ok (p, rest) := by
  rw [Encodable.encode, Encodable.decode]
  simp [instEncodablePlace, uInt64_roundtrip, option_roundtrip uInt64_roundtrip, bind, Except.bind]

/-- A round reads back. -/
theorem juryRound_roundtrip (r : JuryRound) (rest : Stream) :
    Encodable.decode (Encodable.encode r ++ rest) = .ok (r, rest) := by
  rw [Encodable.encode, Encodable.decode]
  simp [instEncodableJuryRound, uInt64_roundtrip,
    option_roundtrip (prod_roundtrip uInt64_roundtrip side_roundtrip), bind, Except.bind]

/-- An offer reads back. -/
theorem offer_roundtrip (o : Option Amount) (rest : Stream) (h : ∀ x ∈ o, x < sizeLimit) :
    decodeOffer (encodeOffer o ++ rest) = .ok (o, rest) := by
  have hl : sizeLimit < 256 ^ 32 := by decide
  rcases o with _ | x
  · simp [decodeOffer, encodeOffer, amount_roundtrip 0 _ (by decide), bind, Except.bind]
  · have hx : x < sizeLimit := h x rfl
    have h' : x + 1 < 256 ^ 32 := Nat.lt_of_le_of_lt hx hl
    simp [decodeOffer, encodeOffer, amount_roundtrip _ _ h', bind, Except.bind,
      Nat.succ_le_of_lt hx]

/-- A deal reads back. -/
theorem deal_roundtrip (d : Deal) (rest : Stream) (h : Deal.fieldsBounded d) :
    Encodable.decode (Encodable.encode d ++ rest) = .ok (d, rest) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [Encodable.encode, Encodable.decode]
  simp [instEncodableDeal, uInt64_roundtrip, bool_roundtrip, dealTerms_roundtrip _ _ h1,
    offer_roundtrip _ _ h2, offer_roundtrip _ _ h3, option_roundtrip juryRound_roundtrip,
    option_roundtrip (prod_roundtrip juryRound_roundtrip uInt64_roundtrip), bind, Except.bind]

/-! ## Deal actions

The kind is written by the two action codecs, as for a room action. -/

/-- What a deal action must satisfy to be encoded. -/
def DealAction.fieldsBounded : DealAction → Prop
  | .openPool _ maxDeal maxOpen => maxDeal < sizeLimit ∧ maxOpen < sizeLimit
  | .openDeal _ terms => DealTerms.fieldsBounded terms
  | .offer _ _ share file _ deposit => share < 256 ^ 32 ∧ file.size = 32 ∧ deposit < 256 ^ 32
  | .ballot _ _ _ _ _ _ _ _ _ pay => pay < 256 ^ 32
  | .appeal _ _ _ bond => bond < 256 ^ 32
  | .close _ _ _ _ _ toPayer toPayee toAppellant =>
    toPayer < 256 ^ 32 ∧ toPayee < 256 ^ 32 ∧ toAppellant < 256 ^ 32
  | .setPlace _ _ _ | .accept _ _ => True

instance DealAction.decidableFieldsBounded (a : DealAction) : Decidable (DealAction.fieldsBounded a) := by
  cases a <;> unfold DealAction.fieldsBounded <;> infer_instance

/-- A deal action's fields, in order. -/
def DealAction.encodeFields : DealAction → Stream
  | .openPool pool maxDeal maxOpen =>
    Encodable.encode pool ++ (encodeAmount maxDeal ++ encodeAmount maxOpen)
  | .setPlace pool place juror =>
    Encodable.encode pool ++ (Encodable.encode place ++ Encodable.encode juror)
  | .openDeal number terms => Encodable.encode number ++ Encodable.encode terms
  | .accept deal pool => Encodable.encode deal ++ Encodable.encode pool
  | .offer deal pool share file resource deposit =>
    Encodable.encode deal ++ (Encodable.encode pool ++ (encodeAmount share ++
      (Encodable.encode file ++ (Encodable.encode resource ++ encodeAmount deposit))))
  | .ballot deal pool onAppeal seat place period random choice resource pay =>
    Encodable.encode deal ++ (Encodable.encode pool ++ (Encodable.encode onAppeal ++ (Encodable.encode seat ++
      (Encodable.encode place ++ (Encodable.encode period ++ (Encodable.encode random ++
        (Encodable.encode choice ++ (Encodable.encode resource ++ encodeAmount pay))))))))
  | .appeal deal pool resource bond =>
    Encodable.encode deal ++ (Encodable.encode pool ++ (Encodable.encode resource ++
      encodeAmount bond))
  | .close deal pool resource payee appellant toPayer toPayee toAppellant =>
    Encodable.encode deal ++ (Encodable.encode pool ++ (Encodable.encode resource ++ (Encodable.encode payee ++
      (Encodable.encode appellant ++ (encodeAmount toPayer ++ (encodeAmount toPayee ++
        encodeAmount toAppellant))))))

/-- Read the fields of the deal action with this kind; any other kind is
    refused. -/
def DealAction.decodeFields (kind : Nat) (s : Stream) :
    Except DecodeError (DealAction × Stream) := do
  match kind with
  | 35 =>
    let (pool, s) ← Encodable.decode s
    let (maxDeal, s) ← Codec.smallAmount.decode s
    let (maxOpen, s) ← Codec.smallAmount.decode s
    return (.openPool pool maxDeal maxOpen, s)
  | 36 =>
    let (pool, s) ← Encodable.decode s
    let (place, s) ← Encodable.decode s
    let (juror, s) ← Encodable.decode s
    return (.setPlace pool place juror, s)
  | 37 =>
    let (number, s) ← Encodable.decode s
    let (terms, s) ← Encodable.decode s
    return (.openDeal number terms, s)
  | 38 =>
    let (deal, s) ← Encodable.decode s
    let (pool, s) ← Encodable.decode s
    return (.accept deal pool, s)
  | 39 =>
    let (deal, s) ← Encodable.decode s
    let (pool, s) ← Encodable.decode s
    let (share, s) ← decodeAmount s
    let (file, s) ← Codec.hash.decode s
    let (resource, s) ← Encodable.decode s
    let (deposit, s) ← decodeAmount s
    return (.offer deal pool share file resource deposit, s)
  | 40 =>
    let (deal, s) ← Encodable.decode s
    let (pool, s) ← Encodable.decode s
    let (onAppeal, s) ← Encodable.decode s
    let (seat, s) ← Encodable.decode s
    let (place, s) ← Encodable.decode s
    let (period, s) ← Encodable.decode s
    let (random, s) ← Encodable.decode s
    let (choice, s) ← Encodable.decode s
    let (resource, s) ← Encodable.decode s
    let (pay, s) ← decodeAmount s
    return (.ballot deal pool onAppeal seat place period random choice resource pay, s)
  | 41 =>
    let (deal, s) ← Encodable.decode s
    let (pool, s) ← Encodable.decode s
    let (resource, s) ← Encodable.decode s
    let (bond, s) ← decodeAmount s
    return (.appeal deal pool resource bond, s)
  | 42 =>
    let (deal, s) ← Encodable.decode s
    let (pool, s) ← Encodable.decode s
    let (resource, s) ← Encodable.decode s
    let (payee, s) ← Encodable.decode s
    let (appellant, s) ← Encodable.decode s
    let (toPayer, s) ← decodeAmount s
    let (toPayee, s) ← decodeAmount s
    let (toAppellant, s) ← decodeAmount s
    return (.close deal pool resource payee appellant toPayer toPayee toAppellant, s)
  | n => throw (.invalidConstructorIndex n)

/-- A deal action's fields read back. -/
theorem dealAction_roundtrip (a : DealAction) (rest : Stream) (h : DealAction.fieldsBounded a) :
    DealAction.decodeFields a.tag (DealAction.encodeFields a ++ rest) = .ok (a, rest) := by
  have id := prod_roundtrip uInt64_roundtrip uInt64_roundtrip
  cases a <;> simp only [DealAction.fieldsBounded] at h <;>
    simp [DealAction.decodeFields, DealAction.tag, DealAction.encodeFields, uInt64_roundtrip,
      bool_roundtrip, side_roundtrip, id _ _, h, hash_roundtrip, dealTerms_roundtrip,
      smallAmount_roundtrip, amount_roundtrip, bind, Except.bind, pure, Except.pure]

/-- The longest deal action opens a deal. -/
theorem dealAction_length_le (a : DealAction) (h : DealAction.fieldsBounded a) :
    (DealAction.encodeFields a).length ≤ 203 := by
  have nat (n : Nat) : (Encodable.encode n).length = 9 := cborHeadEncode_length _ n
  have id (n : UInt64) : (Encodable.encode n).length = 9 := cborHeadEncode_length _ _
  have bool (b : Bool) : (Encodable.encode b).length = 9 := cborHeadEncode_length _ _
  have side (c : Side) : (Encodable.encode c).length = 9 := nat _
  have deal (d : DealId) : (Encodable.encode d).length = 18 := by
    show (Encodable.encode d.1 ++ Encodable.encode d.2).length = 18
    rw [List.length_append, id, id]
  have amount (n : Nat) : (encodeAmount n).length = 33 := cborAmountHeadEncode_length n
  have bytes (b : ByteArray) : (Encodable.encode b).length = 9 + b.size := by
    show (cborHeadEncode _ _ ++ b.data.toList).length = _
    rw [List.length_append, cborHeadEncode_length]; rfl
  cases a <;> simp only [DealAction.fieldsBounded] at h <;>
    simp [DealAction.encodeFields, id, bool, side, deal, amount, bytes, dealTerms_length, h]

end Encoding
end LegalKernel
