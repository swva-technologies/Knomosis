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
  p.maxDeal < sizeLimit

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

/-- One of the two sides, which a wallet names. -/
def Layout.side (name : String) : Layout Side :=
  .choice name [.payer, .payee] Side.ctorIdx (fun | .payer => "payer" | .payee => "payee")
    (by intro a; cases a <;> exact ⟨rfl, by decide⟩) (by intro a b; cases a <;> cases b <;> simp)

/-- One of the two sides. -/
abbrev Codec.side : Codec Side :=
  (Layout.side "choice").long

/-- A jury pool. -/
def Codec.juryPool : Codec JuryPool :=
  .record (word ⊹ word ⊹ word ⊹ smallAmount)
    (fun p => (p.keeper, p.places, p.resource, p.maxDeal))
    (fun (keeper, places, resource, maxDeal) => { keeper, places, resource, maxDeal })
    JuryPool.fieldsBounded (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun h => ⟨⟨⟩, ⟨⟩, ⟨⟩, h⟩, (·.2.2.2)⟩

/-- A juror's place. -/
def Codec.place : Codec Place :=
  .record (word ⊹ word ⊹ option word ⊹ option word) (fun p => (p.actor, p.since, p.left, p.removed))
    (fun (actor, since, left, removed) => { actor, since, left, removed })
    (fun _ => True) (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun _ => ⟨⟨⟩, ⟨⟩, fun _ _ => ⟨⟩, fun _ _ => ⟨⟩⟩, fun _ => ⟨⟩⟩

/-- A jury's round. -/
def Codec.juryRound : Codec JuryRound :=
  .record (word ⊹ word ⊹ word ⊹ option (word ⊹ side))
    (fun r => (r.start, r.forPayer, r.forPayee, r.decided))
    (fun (start, forPayer, forPayee, decided) => { start, forPayer, forPayee, decided })
    (fun _ => True) (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun _ => ⟨⟨⟩, ⟨⟩, ⟨⟩, fun _ _ => ⟨⟨⟩, ⟨⟩⟩⟩, fun _ => ⟨⟩⟩

/-- An offer: 0 where there is none, and one more than it otherwise. -/
def Codec.offer : Codec (Option Amount) :=
  .via (.only amount (· ≤ sizeLimit) "no deal holds this much" fun _ h => Nat.lt_of_le_of_lt h (by decide))
    (·.elim 0 (· + 1)) (fun n => some (if n = 0 then none else some (n - 1))) ""
    (fun o => ∀ x ∈ o, x < sizeLimit)
    (fun
      | none, _ => ⟨rfl, Nat.zero_le _⟩
      | some x, h => ⟨rfl, h x rfl⟩)
    fun n o h ho => by
      cases ho
      split
      · exact nofun
      · next h0 => rintro _ ⟨⟩; exact Nat.lt_of_lt_of_le (Nat.sub_one_lt h0) h

/-- A deal. -/
def Codec.deal : Codec Deal :=
  .record (dealTerms ⊹ word ⊹ word ⊹ bool ⊹ offer ⊹ offer ⊹ word ⊹ option juryRound ⊹
      option (juryRound ⊹ word))
    (fun d => (d.terms, d.opened, d.places, d.accepted, d.byPayer, d.byPayee, d.offered, d.first,
      d.appeal))
    (fun (terms, opened, places, accepted, byPayer, byPayee, offered, first, appeal) =>
      { terms, opened, places, accepted, byPayer, byPayee, offered, first, appeal })
    Deal.fieldsBounded (fun _ => rfl) (fun _ => rfl)
    fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨⟩, ⟨⟩, ⟨⟩, h2, h3, ⟨⟩, fun _ _ => ⟨⟩, fun _ _ => ⟨⟨⟩, ⟨⟩⟩⟩,
      fun ⟨h1, _, _, _, h2, h3, _⟩ => ⟨h1, h2, h3⟩⟩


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
  | .openPool _ _ maxDeal => maxDeal < sizeLimit
  | .openDeal _ terms => DealTerms.fieldsBounded terms
  | .offer _ share file _ deposit => share < 256 ^ 32 ∧ file.size = 32 ∧ deposit < 256 ^ 32
  | .ballot _ _ _ _ _ _ _ _ _ pay => pay < 256 ^ 32
  | .appeal _ _ bond => bond < 256 ^ 32
  | .close _ _ _ _ toPayer toPayee toAppellant =>
    toPayer < 256 ^ 32 ∧ toPayee < 256 ^ 32 ∧ toAppellant < 256 ^ 32
  | .setPlace _ _ _ | .accept _ => True

instance DealAction.decidableFieldsBounded (a : DealAction) : Decidable (DealAction.fieldsBounded a) := by
  cases a <;> unfold DealAction.fieldsBounded <;> infer_instance

open scoped Layout

/-- A deal's name: its payer, and its number. -/
def Layout.dealId : Layout DealId := id "payer" ⊕ id "deal"

/-- The eight deal actions. -/
def Codec.dealAction : Kinds DealAction where
  tag := DealAction.tag
  table := [
    .mk 35 "OpenPool" _ (.id "pool" ⊕ .id "resource" ⊕ .smallAmount "largestDeal")
      (fun | .openPool p r x => some (p, r, x) | _ => none)
      (fun (p, r, x) => .openPool p r x),
    .mk 36 "SetPlace" _ (.id "pool" ⊕ .id "place" ⊕ .id "juror")
      (fun | .setPlace p i j => some (p, i, j) | _ => none)
      (fun (p, i, j) => .setPlace p i j),
    .mk 37 "OpenDeal" _ (.id "deal" ⊕ .dealTerms)
      (fun | .openDeal n t => some (n, t) | _ => none)
      (fun (n, t) => .openDeal n t),
    .mk 38 "AcceptDeal" _ .dealId
      (fun | .accept d => some d | _ => none)
      .accept,
    .mk 39 "OfferSplit" _ (.dealId ⊕ .amount "payeeShare" ⊕ .hash "file" ⊕ .id "resource" ⊕ .amount "deposit")
      (fun | .offer d s f r x => some (d, s, f, r, x) | _ => none)
      (fun (d, s, f, r, x) => .offer d s f r x),
    .mk 40 "CastBallot" _ (.dealId ⊕ .id "pool" ⊕ .bool "onAppeal" ⊕ .id "seat" ⊕ .id "place" ⊕ .id "period" ⊕
        .id "random" ⊕ .side "choice" ⊕ .id "resource" ⊕ .amount "pay")
      (fun | .ballot d p a s i t x c r v => some (d, p, a, s, i, t, x, c, r, v) | _ => none)
      (fun (d, p, a, s, i, t, x, c, r, v) => .ballot d p a s i t x c r v),
    .mk 41 "AppealRuling" _ (.dealId ⊕ .id "resource" ⊕ .amount "bond")
      (fun | .appeal d r b => some (d, r, b) | _ => none)
      (fun (d, r, b) => .appeal d r b),
    .mk 42 "CloseDeal" _ (.dealId ⊕ .id "resource" ⊕ .id "payee" ⊕ .id "appellant" ⊕ .amount "toPayer" ⊕
        .amount "toPayee" ⊕ .amount "toAppellant")
      (fun | .close d r a b x y z => some (d, r, a, b, x, y, z) | _ => none)
      (fun (d, r, a, b, x, y, z) => .close d r a b x y z)]

/-- The table holds the actions whose fields are bounded. -/
theorem DealAction.fits_iff (a : DealAction) : Codec.dealAction.Fits a ↔ DealAction.fieldsBounded a := by
  cases a <;> simp [Kinds.Fits, Kinds.on, Kinds.find, Codec.dealAction, Layout.dealId, fieldsBounded, DealAction.tag,
    Layout.side]

end Encoding
end LegalKernel
