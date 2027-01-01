-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealValues

/-!
Knomosis.StepLaws.DealTable: what the laws of deals work on: the values of a
step's cells, and what was read of them (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.Deals
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f f' p C O : Nat} {P : Nat → Nat}
  {v : Nat → List UInt8} {c c' : DealCells}

/-- **The values of a step's cells**, and at `O` what was read of the deal cells. -/
structure Desk (m : Memory) (f C : Nat) (P : Nat → Nat) (v : Nat → List UInt8) (O : Nat) (c : DealCells) : Prop where
  /-- The values. -/
  table : Table m f C P v
  /-- What was read. -/
  opened : OpenedAt m O c
  /-- It is past the array of the values. -/
  low : C + 512 ≤ O
  /-- It is in use. -/
  high : O + 1408 ≤ f
  /-- No value shares memory with it. -/
  clear : ∀ i < 16, P i + 32 + (v i).length ≤ O ∨ O + 1408 ≤ P i

/-- It stays when memory is read. -/
theorem Desk.extend {a n : Nat} (h : Desk m f C P v O c) : Desk (m.extend a n) f C P v O c :=
  ⟨h.table.extend, h.opened.same .extend, h.low, h.high, h.clear⟩

/-- The table stays when a word is written where no value is. -/
theorem Table.poke {a : Nat} {w : U256} (t : Table m f C P v) (low : C + 512 ≤ O)
    (clear : ∀ i < 16, P i + 32 + (v i).length ≤ O ∨ O + 1408 ≤ P i) (h1 : O ≤ a) (h2 : a + 32 ≤ O + 1408) : Table (m.write a w.toBytes) f C P v := by
  have := t.low
  have F := t.free
  refine ⟨⟨(wordAt_other (by omega)).trans F.ptr, F.low, F.top, (wordAt_other (by omega)).trans F.zero⟩, t.low, t.high,
    fun i hi => (wordAt_other (by omega)).trans (t.ptr i hi), fun i hi => ?_, t.place, t.apart⟩
  have := clear i hi
  exact ⟨(t.held i hi).str.same (.word (by omega)), (t.held i hi).low, (t.held i hi).high⟩

/-- **A word of what was read is written anew.** -/
theorem Desk.poke {a : Nat} {w : U256} (h : Desk m f C P v O c) (h1 : O ≤ a) (h2 : a + 32 ≤ O + 1408) (o : OpenedAt (m.write a w.toBytes) O c') :
    Desk (m.write a w.toBytes) f C P v O c' :=
  ⟨h.table.poke h.low h.clear h1 h2, o, h.low, h.high, h.clear⟩

/-- **A value replaced.** -/
theorem Desk.put {i : Nat} {x : List UInt8} (h : Desk m f C P v O c) (hi : i < 16) (g : Grown m m' f f') (hx : Held m' f' p x) (hp : f ≤ p) :
    Desk (m'.write (C + 32 * i) p.toU256.toBytes) f' C (fun j => if j = i then p else P j) (upd v i x) O c := by
  have := h.low; have := h.high; have := h.table.low; have := g.le
  refine ⟨h.table.set hi g hx (.inl hp), h.opened.same (.trans (g.same.part (by omega) (by omega)) (.word (.inr (by omega)))), h.low, by omega, fun j hj => ?_⟩
  by_cases e : j = i
  · subst e; simp only [ite_true]; omega
  · simp only [upd, ite_eq_right e]; exact h.clear j hj

/-- **The deal's value cut to its terms.** -/
theorem Table.cut {d : Deal} (t : Table m f C P v) (hv : v 10 = Encodable.encode d) (ht : d.terms.text.size = 32) :
    C + 512 ≤ P 10 ∧ Table (m.write (P 10) (Nat.toU256 194).toBytes) f C P (upd v 10 (Encodable.encode d.terms)) := by
  have F := t.free
  have F0 := F.low; have T0 := t.low
  have hh := t.held 10 (by decide)
  have hP := t.place 10 (by decide)
  have e : Encodable.encode d = Encodable.encode d.terms ++ (Encodable.encode d.opened ++ (Encodable.encode d.places ++ (Encodable.encode d.accepted ++ (Codec.offer.encode d.byPayer ++ (Codec.offer.encode d.byPayee ++
    (Encodable.encode d.offered ++ (Encodable.encode d.first ++ Encodable.encode d.appeal))))))) := rfl
  have ht := terms_length ht
  have hl : (Encodable.encode d.terms).length ≤ (v 10).length := by rw [hv, e, List.length_append]; omega
  have hP : C + 512 ≤ P 10 := hP.resolve_left fun e => by rw [e.2, ht] at hl; simp at hl
  have h1 := hh.high; have h2 := hh.low
  have lu (j : Nat) : (upd v 10 (Encodable.encode d.terms) j).length ≤ (v j).length := by
    unfold upd; split
    · next e => rw [e]; exact hl
    · exact Nat.le_refl _
  refine ⟨hP, ⟨(wordAt_other (by omega)).trans F.ptr, F.low, F.top, (wordAt_other (by omega)).trans F.zero⟩, t.low, t.high,
    fun i hi => (wordAt_other (by omega)).trans (t.ptr i hi), fun i hi => ?_, fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · by_cases e' : i = 10
    · subst e'
      simp only [upd, ite_true]
      refine ⟨⟨by rw [wordAt_same rfl, ht], fun i hi => ?_⟩, h2, by omega⟩
      rw [Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega), hh.str.2 i (by omega), hv, e, List.getD_append _ _ _ _ hi]
    · simp only [upd, ite_eq_right e']
      have := t.apart i hi 10 (by decide) e'
      refine ⟨(t.held i hi).str.same (.word ?_), (t.held i hi).low, (t.held i hi).high⟩
      rcases t.place i hi with ⟨e1, e2⟩ | e1
      · rw [e1, e2]; exact .inl (by simp; omega)
      · omega
  · by_cases e' : i = 10
    · subst e'; exact .inr hP
    · simp only [upd, ite_eq_right e']; exact t.place i hi
  · have := t.apart i hi j hj hij; have := lu i; have := lu j; omega

/-- What the function of a law has to leave: 1 if it applies and 0 if not, and the values after it. -/
def DealLawful (Q : Res → Prop) (s : List U256) (f C : Nat) (c : DealCells) (o : Option DealCells) : Prop :=
  ∀ m' f' P', Table m' f' C P' (o.getD c).values → f' ≤ f + 2 ^ 16 → Q (.returned ⟨(if o.isSome = true then Nat.toU256 1 else Nat.toU256 0) :: s, m'⟩)

/-- A law that does not apply. -/
theorem DealLawful.no {o : Option DealCells} (h : DealLawful Q s f C c o) (ho : o = none) (t : Table m f' C P c.values)
    (hf : f' ≤ f + 2 ^ 16) : Q (.returned ⟨Nat.toU256 0 :: s, m⟩) := by
  subst ho; exact h m f' P t hf

/-- A law that applies. -/
theorem DealLawful.yes {o : Option DealCells} (h : DealLawful Q s f C c o) (ho : o = some c') (t : Table m f' C P v) (hv : v = c'.values)
    (hf : f' ≤ f + 2 ^ 16) : Q (.returned ⟨Nat.toU256 1 :: s, m⟩) := by
  subst ho; subst hv; exact h m f' P t hf

/-- The values with another pool. -/
theorem values_pool {q : JuryPool} : upd c.values 7 (Encodable.encode q) = { c with pool := some q }.values := by
  funext i; unfold upd; split
  · next e => subst e; rfl
  · next e => unfold DealCells.values; split <;> first | exact absurd rfl e | rfl

/-- With another place. -/
theorem values_place {l : Place} : upd c.values 8 (Encodable.encode l) = { c with place := some l }.values := by
  funext i; unfold upd; split
  · next e => subst e; rfl
  · next e => unfold DealCells.values; split <;> first | exact absurd rfl e | rfl

/-- With another count. -/
theorem values_count {n : UInt64} : upd c.values 9 (Encodable.encode n) = { c with count := some n }.values := by
  funext i; unfold upd; split
  · next e => subst e; rfl
  · next e => unfold DealCells.values; split <;> first | exact absurd rfl e | rfl

/-- With another deal. -/
theorem values_deal {d : Deal} : upd c.values 10 (Encodable.encode d) = { c with deal := some d }.values := by
  funext i; unfold upd; split
  · next e => subst e; rfl
  · next e => unfold DealCells.values; split <;> first | exact absurd rfl e | rfl

/-- With another ballot. -/
theorem values_ballot {a : Side} : upd c.values 11 (Encodable.encode a) = { c with ballot := some a }.values := by
  funext i; unfold upd; split
  · next e => subst e; rfl
  · next e => unfold DealCells.values; split <;> first | exact absurd rfl e | rfl

/-- Whether a cell holds anything. -/
theorem cell_empty {α : Type} [Encodable α] {o : Option α} (h : ∀ a : α, (Encodable.encode a).length ≠ 0) : (cellBytes o).length = 0 ↔ o = none := by
  cases o with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some a => exact ⟨fun e => absurd e (h a), nofun⟩

end Knomosis.StepLaws
