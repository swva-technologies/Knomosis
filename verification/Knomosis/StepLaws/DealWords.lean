-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.Rounds
import Knomosis.StepLaws.DealLaw

/-!
Knomosis.StepLaws.DealWords: a deal, a jury pool and a place, as the words
that `DealSteps` keeps of them in memory, and as the bytes of their cells
(MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm LegalKernel LegalKernel.Encoding LegalKernel.Deals
open LegalKernel.Swaps (sizeLimit)
open Knomosis.StepVMRoot hiding prog code

/-! ### Words one after the other -/

/-- **Numbers in memory**, one after the other. -/
def Row (m : Memory) (p : Nat) (ws : List Nat) : Prop := ∀ i, ∀ h : i < ws.length, m.wordAt (p + 32 * i) = ws[i].toU256

variable {m m' : Memory} {p a : Nat} {ws : List Nat}

/-- They stay when their bytes do. -/
theorem Row.same (h : Row m p ws) (hs : Same m m' p (32 * ws.length)) : Row m' p ws := fun i hi =>
  (hs.wordAt (by omega) (by omega)).trans (h i hi)

/-- They stay when a word is written elsewhere. -/
theorem Row.other {w : U256} (h : Row m p ws) (ha : a + 32 ≤ p ∨ p + 32 * ws.length ≤ a) : Row (m.write a w.toBytes) p ws :=
  h.same (.word (ha.symm))

/-- They stay when memory is read. -/
theorem Row.extend {n : Nat} (h : Row m p ws) : Row (m.extend a n) p ws := h.same .extend

/-- **One of them changes.** -/
theorem Row.set (h : Row m p ws) (i : Nat) {v : Nat} (ha : a = p + 32 * i) : Row (m.write a v.toU256.toBytes) p (ws.set i v) := by
  subst ha
  intro j hj
  rw [List.length_set] at hj
  rw [List.getElem_set]
  split
  · next e => subst e; exact wordAt_same rfl
  · next e => rw [wordAt_other (by omega)]; exact h j hj

/-- The words after a change, by another name. -/
theorem Row.to {vs : List Nat} (h : Row m p ws) (e : ws = vs) : Row m p vs := e ▸ h

/-! ### The words of the records -/

/-- A side, as the contract counts them. -/
def sideWord : Side → Nat
  | .payer => 1
  | .payee => 2

/-- A flag. -/
def flagWord (b : Bool) : Nat := if b then 1 else 0

/-- An offer, one more than its amount. -/
def offerWord (o : Option Amount) : Nat := o.elim 0 (· + 1)

/-- A round.  Where nothing is decided, the word of when it was may hold any `u`: nobody reads it. -/
def roundWords (u : Nat) : Option JuryRound → List Nat
  | none => [0, 0, 0, 0, 0, 0, 0]
  | some r => [1, r.start.toNat, r.places.toNat, r.forPayer.toNat, r.forPayee.toNat, r.decided.elim u (·.1.toNat),
      r.decided.elim 0 (sideWord ·.2)]

/-- A deal, its rounds at `q₁` and `q₂`. -/
def dealWords (q₁ q₂ : Nat) : Option Deal → List Nat
  | none => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, q₁, q₂, 0]
  | some d => [d.terms.resource.toNat, d.terms.payer.toNat, d.terms.agent.toNat, d.terms.payee.toNat, d.terms.pool.toNat, d.terms.amount,
      d.terms.fallback, d.terms.last.toNat, d.terms.minPay, flagWord d.accepted, offerWord d.byPayer, offerWord d.byPayee, d.offered.toNat,
      q₁, q₂, d.appeal.elim 0 (·.2.toNat)]

/-- A pool. -/
def poolWords : Option JuryPool → List Nat
  | none => [0, 0, 0, 0, 0]
  | some q => [q.keeper.toNat, q.places.toNat, q.maxDeal, q.maxOpen, q.opened]

/-- A place. -/
def placeWords : Option Place → List Nat
  | none => [0, 0, 0, 0]
  | some l => [l.actor.toNat, l.since.toNat, flagWord l.left.isSome, l.left.elim 0 (·.toNat)]

/-- There are 7. -/
theorem roundWords_length {u : Nat} (r : Option JuryRound) : (roundWords u r).length = 7 := by cases r <;> rfl

/-- There are 16. -/
theorem dealWords_length {q₁ q₂ : Nat} (d : Option Deal) : (dealWords q₁ q₂ d).length = 16 := by cases d <;> rfl

/-- There are 5. -/
theorem poolWords_length (q : Option JuryPool) : (poolWords q).length = 5 := by cases q <;> rfl

/-- There are 4. -/
theorem placeWords_length (l : Option Place) : (placeWords l).length = 4 := by cases l <;> rfl

/-- **A deal in memory**, with its two rounds. -/
structure DealAt (m : Memory) (o q₁ q₂ : Nat) (d : Option Deal) : Prop where
  /-- Its own words. -/
  own : Row m o (dealWords q₁ q₂ d)
  /-- The first round. -/
  first : ∃ u, Row m q₁ (roundWords u (d.bind (·.first)))
  /-- The appeal's. -/
  appeal : ∃ u, Row m q₂ (roundWords u (d.bind fun d => d.appeal.map (·.1)))

/-- **What a step opens of the deals**, in memory from `o` on. -/
structure OpenedAt (m : Memory) (o : Nat) (c : DealCells) : Prop where
  /-- Where each is. -/
  head : Row m o [o + 128, o + 1088, o + 1248, c.count.elim 0 (·.toNat)]
  /-- The deal. -/
  deal : DealAt m (o + 128) (o + 640) (o + 864) c.deal
  /-- The pool. -/
  pool : Row m (o + 1088) (poolWords c.pool)
  /-- The place. -/
  place : Row m (o + 1248) (placeWords c.place)

/-- It stays when its bytes do. -/
theorem DealAt.same {o q₁ q₂ : Nat} {d : Option Deal} (h : DealAt m o q₁ q₂ d) (h0 : Same m m' o 512) (h1 : Same m m' q₁ 224)
    (h2 : Same m m' q₂ 224) : DealAt m' o q₁ q₂ d :=
  ⟨h.own.same (by rwa [dealWords_length]), h.first.imp fun _ h => h.same (by rwa [roundWords_length]), h.appeal.imp fun _ h => h.same (by rwa [roundWords_length])⟩

/-- It stays when its bytes do. -/
theorem OpenedAt.same {o : Nat} {c : DealCells} (h : OpenedAt m o c) (hs : Same m m' o 1376) : OpenedAt m' o c :=
  ⟨h.head.same (hs.part (by omega) (by simp)),
    h.deal.same (hs.part (by omega) (by omega)) (hs.part (by omega) (by omega)) (hs.part (by omega) (by omega)),
    h.pool.same (hs.part (by omega) (by rw [poolWords_length]; omega)), h.place.same (hs.part (by omega) (by rw [placeWords_length]))⟩

/-! ### Bytes in their places -/

variable {xs : List UInt8} {o : Nat}

/-- A number in its place, by its bytes. -/
theorem number_iff {n : UInt64} : Tagged xs o 0 8 n.toNat ↔ Has xs o (Encodable.encode n) := ⟨fun h => h.2, fun h => ⟨n.toNat_lt, h⟩⟩

/-- An encoding that reads back is read one way. -/
theorem Has.unique {α : Type} [Encodable α] {P : α → Prop} (back : ∀ x rest, P x → Encodable.decode (Encodable.encode x ++ rest) = .ok (x, rest))
    {x y : α} (hx : P x) (hy : P y) (h : Has xs o (Encodable.encode x)) (h' : Has xs o (Encodable.encode y)) : x = y := by
  have e {ys : List UInt8} (h : Has xs o ys) : xs.drop o = ys ++ (xs.drop o).drop ys.length := by
    conv_lhs => rw [← List.take_append_drop ys.length (xs.drop o), h]
  have h1 := back x ((xs.drop o).drop (Encodable.encode x).length) hx
  have h2 := back y ((xs.drop o).drop (Encodable.encode y).length) hy
  rw [← e h] at h1
  rw [← e h'] at h2
  exact congrArg Prod.fst (Except.ok.inj (h1.symm.trans h2))

/-- A round is read one way. -/
theorem round_unique {r r' : Option JuryRound} (h : Has xs o (Encodable.encode r)) (h' : Has xs o (Encodable.encode r')) : r = r' :=
  Has.unique (P := fun _ => True) (fun x rest _ => option_roundtrip juryRound_roundtrip x rest) trivial trivial h h'

/-- The length of terms. -/
theorem terms_length {t : DealTerms} (h : t.text.size = 32) : (Encodable.encode t).length = 194 := by
  have ht : (Encodable.encode t.text).length = 41 := by
    show (cborHeadEncode _ _ ++ t.text.data.toList).length = _
    rw [List.length_append, cborHeadEncode_length]; show 9 + t.text.size = 41; rw [h]
  change (Encodable.encode t.text ++ (Encodable.encode t.resource ++ (Encodable.encode t.payer ++ (Encodable.encode t.agent ++
    (Encodable.encode t.payee ++ (Encodable.encode t.pool ++ (encodeAmount t.amount ++ (encodeAmount t.fallback ++
      (Encodable.encode t.last ++ encodeAmount t.minPay))))))))).length = 194
  simp only [List.length_append, number_length, amount_length, ht]

/-- The terms' fields in their places. -/
theorem terms_place {t : DealTerms} (h : t.text.size = 32) : Has xs o (Encodable.encode t.text) ∧ Tagged xs (o + 41) 0 8 t.resource.toNat ∧
    Tagged xs (o + 50) 0 8 t.payer.toNat ∧ Tagged xs (o + 59) 0 8 t.agent.toNat ∧ Tagged xs (o + 68) 0 8 t.payee.toNat ∧
    Tagged xs (o + 77) 0 8 t.pool.toNat ∧ Has xs (o + 86) (encodeAmount t.amount) ∧ Has xs (o + 119) (encodeAmount t.fallback) ∧
    Tagged xs (o + 152) 0 8 t.last.toNat ∧ Has xs (o + 161) (encodeAmount t.minPay) ↔ Has xs o (Encodable.encode t) := by
  have e : Encodable.encode t = Encodable.encode t.text ++ (Encodable.encode t.resource ++ (Encodable.encode t.payer ++
    (Encodable.encode t.agent ++ (Encodable.encode t.payee ++ (Encodable.encode t.pool ++ (encodeAmount t.amount ++
      (encodeAmount t.fallback ++ (Encodable.encode t.last ++ encodeAmount t.minPay)))))))) := rfl
  have ht : (Encodable.encode t.text).length = 41 := by
    show (cborHeadEncode _ _ ++ t.text.data.toList).length = _
    rw [List.length_append, cborHeadEncode_length]; show 9 + t.text.size = 41; rw [h]
  rw [e]
  simp only [number_iff, has_both, ht, amount_length, number_length, Nat.add_assoc, Nat.reduceAdd]

/-- An appeal after its round: whether there is one, the round, and who appealed. -/
theorem appeal_bytes (a : Option (JuryRound × ActorId)) :
    Encodable.encode a = Encodable.encode (a.map (·.1)) ++ a.elim [] fun x => Encodable.encode x.2 := by
  cases a with
  | none => exact (List.append_nil _).symm
  | some x => exact (List.append_assoc ..).symm

/-- The length of a flag. -/
theorem flag_length (b : Bool) : (Encodable.encode b).length = 9 := cborHeadEncode_length _ _

/-- **A deal's fields in their places.** -/
theorem deal_place {d : Deal} (h : d.terms.text.size = 32) : xs = Encodable.encode d ↔
    Has xs 0 (Encodable.encode d.terms) ∧ Has xs 194 (Encodable.encode d.accepted) ∧ Has xs 203 (encodeOffer d.byPayer) ∧
      Has xs 236 (encodeOffer d.byPayee) ∧ Has xs 269 (Encodable.encode d.offered) ∧ Has xs 278 (Encodable.encode d.first) ∧
      Has xs (278 + (Encodable.encode d.first).length) (Encodable.encode (d.appeal.map (·.1))) ∧
      Has xs (278 + (Encodable.encode d.first).length + (Encodable.encode (d.appeal.map (·.1))).length)
        (d.appeal.elim [] fun x => Encodable.encode x.2) ∧
      278 + (Encodable.encode d.first).length + (Encodable.encode (d.appeal.map (·.1))).length +
        (d.appeal.elim [] fun x => Encodable.encode x.2).length = xs.length := by
  have e : Encodable.encode d = Encodable.encode d.terms ++ (Encodable.encode d.accepted ++ (encodeOffer d.byPayer ++ (encodeOffer d.byPayee ++
    (Encodable.encode d.offered ++ (Encodable.encode d.first ++ Encodable.encode d.appeal))))) := rfl
  have l (x : Option Amount) : (encodeOffer x).length = 33 := amount_length _
  rw [has_all, e, appeal_bytes]
  simp only [has_both, terms_length h, flag_length, l, number_length, List.length_append, Nat.zero_add, Nat.reduceAdd, ← Nat.add_assoc,
    and_assoc]

/-- A pool's fields in their places. -/
theorem juryPool_place {q : JuryPool} : JuryPool.fieldsBounded q ∧ xs = Encodable.encode q ↔ Tagged xs 0 0 8 q.keeper.toNat ∧ Tagged xs 9 0 8 q.places.toNat ∧
    Small xs 18 q.maxDeal ∧ Small xs 51 q.maxOpen ∧ Small xs 84 q.opened ∧ 117 = xs.length := by
  have e : Encodable.encode q = Encodable.encode q.keeper ++ (Encodable.encode q.places ++ (encodeAmount q.maxDeal ++
    (encodeAmount q.maxOpen ++ encodeAmount q.opened))) := rfl
  rw [has_all, e]
  simp only [number_iff, small_iff, has_both, amount_length, number_length, List.length_append, Nat.zero_add, Nat.reduceAdd, JuryPool.fieldsBounded]
  tauto

/-- A place's. -/
theorem place_place {l : Place} : xs = Encodable.encode l ↔ Tagged xs 0 0 8 l.actor.toNat ∧ Tagged xs 9 0 8 l.since.toNat ∧
    Has xs 18 (Encodable.encode l.left) ∧ 18 + (Encodable.encode l.left).length = xs.length := by
  have e : Encodable.encode l = Encodable.encode l.actor ++ (Encodable.encode l.since ++ Encodable.encode l.left) := rfl
  rw [has_all, e]
  simp only [number_iff, has_both, number_length, List.length_append, Nat.zero_add, Nat.reduceAdd, ← Nat.add_assoc, and_assoc]

/-- The length of a round. -/
theorem jury_length (r : Option JuryRound) : (Encodable.encode r).length = 9 ∨ (Encodable.encode r).length = 54 ∨ (Encodable.encode r).length = 72 := by
  obtain _ | ⟨_, _, _, _, _ | ⟨_, _⟩⟩ := r
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

end Knomosis.StepLaws
