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

open scoped Codec

/-! ## Codecs -/

/-- One of the two sides. -/
def Codec.side : Codec Side :=
  .choice [.payer, .payee] Side.ctorIdx (by intro a; cases a <;> rfl) (by decide)

/-- A jury pool. -/
def Codec.juryPool : Codec JuryPool :=
  .record (word ⊹ word ⊹ smallAmount ⊹ smallAmount ⊹ smallAmount)
    (fun p => (p.keeper, p.places, p.maxDeal, p.maxOpen, p.opened))
    (fun (keeper, places, maxDeal, maxOpen, opened) => { keeper, places, maxDeal, maxOpen, opened })
    JuryPool.fieldsBounded (fun _ => rfl) (fun _ => rfl) fun _ => ⟨fun h => ⟨⟨⟩, ⟨⟩, h⟩, (·.2.2)⟩

/-- A juror's place. -/
def Codec.place : Codec Place :=
  .record (word ⊹ word ⊹ option word) (fun p => (p.actor, p.since, p.left))
    (fun (actor, since, left) => { actor, since, left })
    (fun _ => True) (fun _ => rfl) (fun _ => rfl) fun _ => ⟨fun _ => ⟨⟨⟩, ⟨⟩, fun _ _ => ⟨⟩⟩, fun _ => ⟨⟩⟩

/-- A jury's round. -/
def Codec.juryRound : Codec JuryRound :=
  .record (word ⊹ word ⊹ word ⊹ word ⊹ option (word ⊹ side))
    (fun r => (r.start, r.places, r.forPayer, r.forPayee, r.decided))
    (fun (start, places, forPayer, forPayee, decided) => { start, places, forPayer, forPayee, decided })
    (fun _ => True) (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun _ => ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, fun _ _ => ⟨⟨⟩, ⟨⟩⟩⟩, fun _ => ⟨⟩⟩

/-- An offer: 0 where there is none, and one more than it otherwise. -/
def Codec.offer : Codec (Option Amount) where
  encode o := encodeAmount (o.elim 0 (· + 1))
  decode s := do
    let (n, s) ← decodeAmount s
    if n = 0 then .ok (none, s)
    else if n ≤ sizeLimit then .ok (some (n - 1), s)
    else .error (.invalidLength "no deal holds this much")
  Fits o := ∀ x ∈ o, x < sizeLimit
  ne_nil _ := amount.ne_nil _
  maxLength := 33
  roundtrip
    | none, rest, _ => by simp [amount_roundtrip 0 _ (by decide), bind, Except.bind]
    | some x, rest, h => by
      have hx : x < sizeLimit := h x rfl
      have h' : x + 1 < 256 ^ 32 := Nat.lt_of_le_of_lt hx (by decide)
      simp [amount_roundtrip _ _ h', bind, Except.bind, Nat.succ_le_of_lt hx]
  fits h := by
    obtain ⟨_, -, h⟩ := read_bind h
    dsimp only at h
    split at h
    · cases h; exact nofun
    · split at h
      · next h0 h1 => cases h; rintro _ ⟨⟩; exact Nat.lt_of_lt_of_le (Nat.sub_one_lt h0) h1
      · cases h
  length_le _ _ := Nat.le_of_eq (cborAmountHeadEncode_length _)

/-- A deal. -/
def Codec.deal : Codec Deal :=
  .record (dealTerms ⊹ bool ⊹ offer ⊹ offer ⊹ word ⊹ option juryRound ⊹ option (juryRound ⊹ word))
    (fun d => (d.terms, d.accepted, d.byPayer, d.byPayee, d.offered, d.first, d.appeal))
    (fun (terms, accepted, byPayer, byPayee, offered, first, appeal) =>
      { terms, accepted, byPayer, byPayee, offered, first, appeal })
    Deal.fieldsBounded (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨⟩, h2, h3, ⟨⟩, fun _ _ => ⟨⟩, fun _ _ => ⟨⟨⟩, ⟨⟩⟩⟩,
      fun ⟨h1, _, h2, h3, _⟩ => ⟨h1, h2, h3⟩⟩


instance instEncodableSide : Encodable Side := Codec.side.toEncodable
instance instEncodableJuryPool : Encodable JuryPool := Codec.juryPool.toEncodable
instance instEncodablePlace : Encodable Place := Codec.place.toEncodable
instance instEncodableJuryRound : Encodable JuryRound := Codec.juryRound.toEncodable
instance instEncodableDeal : Encodable Deal := Codec.deal.toEncodable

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

/-- A deal's name: its payer, and its number. -/
def Codec.dealId : Codec DealId := word ⊹ word

/-- The eight deal actions. -/
def Codec.dealAction : Variants DealAction where
  kind := DealAction.tag
  kind_lt a := by cases a <;> exact Nat.le_of_ble_eq_true rfl
  Fits := DealAction.fieldsBounded
  variant
    | 35 => some ⟨_, word ⊹ smallAmount ⊹ smallAmount,
        fun | .openPool p x y => some (p, x, y) | _ => none,
        fun (p, x, y) => .openPool p x y, fun _ h => h.2⟩
    | 36 => some ⟨_, word ⊹ word ⊹ word,
        fun | .setPlace p i j => some (p, i, j) | _ => none,
        fun (p, i, j) => .setPlace p i j, fun _ _ => ⟨⟩⟩
    | 37 => some ⟨_, word ⊹ dealTerms,
        fun | .openDeal n t => some (n, t) | _ => none, fun (n, t) => .openDeal n t, fun _ h => h.2⟩
    | 38 => some ⟨_, dealId ⊹ word,
        fun | .accept d p => some (d, p) | _ => none, fun (d, p) => .accept d p, fun _ _ => ⟨⟩⟩
    | 39 => some ⟨_, dealId ⊹ word ⊹ amount ⊹ hash ⊹ word ⊹ amount,
        fun | .offer d p s f r x => some (d, p, s, f, r, x) | _ => none,
        fun (d, p, s, f, r, x) => .offer d p s f r x, fun _ ⟨_, _, h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩⟩
    | 40 => some ⟨_, dealId ⊹ word ⊹ bool ⊹ word ⊹ word ⊹ word ⊹ word ⊹ side ⊹ word ⊹ amount,
        fun | .ballot d p a s i t x c r v => some (d, p, a, s, i, t, x, c, r, v) | _ => none,
        fun (d, p, a, s, i, t, x, c, r, v) => .ballot d p a s i t x c r v,
        fun _ h => h.2.2.2.2.2.2.2.2.2⟩
    | 41 => some ⟨_, dealId ⊹ word ⊹ word ⊹ amount,
        fun | .appeal d p r b => some (d, p, r, b) | _ => none,
        fun (d, p, r, b) => .appeal d p r b, fun _ h => h.2.2.2⟩
    | 42 => some ⟨_, dealId ⊹ word ⊹ word ⊹ word ⊹ word ⊹ amount ⊹ amount ⊹ amount,
        fun | .close d p r a b x y z => some (d, p, r, a, b, x, y, z) | _ => none,
        fun (d, p, r, a, b, x, y, z) => .close d p r a b x y z, fun _ h => h.2.2.2.2.2⟩
    | _ => none
  maxLength := 203
  covers
    | .openPool .., h => ⟨_, _, rfl, rfl, rfl, ⟨⟨⟩, h⟩, by decide⟩
    | .setPlace .., _ => ⟨_, _, rfl, rfl, rfl, ⟨⟨⟩, ⟨⟩, ⟨⟩⟩, by decide⟩
    | .openDeal .., h => ⟨_, _, rfl, rfl, rfl, ⟨⟨⟩, h⟩, by decide⟩
    | .accept .., _ => ⟨_, _, rfl, rfl, rfl, ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩, by decide⟩
    | .offer .., ⟨h1, h2, h3⟩ => ⟨_, _, rfl, rfl, rfl, ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩, h1, h2, ⟨⟩, h3⟩, by decide⟩
    | .ballot .., h => ⟨_, _, rfl, rfl, rfl, ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, h⟩, by decide⟩
    | .appeal .., h => ⟨_, _, rfl, rfl, rfl, ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩, ⟨⟩, h⟩, by decide⟩
    | .close .., h => ⟨_, _, rfl, rfl, rfl, ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, h⟩, by decide⟩

end Encoding
end LegalKernel
