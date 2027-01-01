-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Before


/-!
Knomosis.StepVMRoot.Pays: whether the signer's budget covers the charge, and what
`StepPlan.planStep` makes of an action that needs no law of its own, from the
deployed bytes (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.FaultProof.StepVMCoherence LegalKernel.Encoding

variable {e0 e1 e2 e3 : U256}

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {f p q b : Nat}
  {recipient units signer charge poster pay : Nat}

/-- **`canPay`**: whether the signer's budget covers the charge, with what the action buys it. -/
theorem canPay_enter {v : List UInt8} {ret : U256} (hf : Free m f) (hv : Held m f p v)
    (hm : MovesAt m b recipient units signer charge poster pay) (hb : 128 ≤ b) (hbf : b + 192 ≤ f)
    (b1 : recipient < 2 ^ 64) (b2 : units < 2 ^ 64) (b3 : signer < 2 ^ 64) (b4 : charge < 2 ^ 256)
    (hr : ¬ IsCounter v → ∀ o, Q (.reverted o))
    (h : ∀ m' c, Grown m m' f f → c < 2 ^ 64 → decodeNatCellValue ⟨v.toArray⟩ = some c →
      Q (.returned ⟨yes (charge ≤ c + if recipient = signer then units else 0) :: s, m'⟩)) :
    Enter prog ctx 190 ⟨p.toU256 :: b.toU256 :: ret :: s, m⟩ Q := by
  have ht := hf.top
  steps [code 190]
  refine decode_enter hf hv (fun hc z => ?_) fun M c g hc hd => ?_
  · steps [hr hc z]
  have w {i : Nat} (hi : i + 32 ≤ 192) : M.wordAt (b + i) = m.wordAt (b + i) :=
    g.same.wordAt (by omega) (by omega)
  have w0 : M.wordAt b = recipient.toU256 := (w (i := 0) (by omega)).trans hm.recipient
  have w1 := (w (i := 32) (by omega)).trans hm.units
  have w2 := (w (i := 64) (by omega)).trans hm.signer
  have w3 := (w (i := 96) (by omega)).trans hm.charge
  steps_mem [w0, w1, w2, w3, low64 b1, low64' b1, low64 b3, low64' b3,
    yes_eq (show recipient < 2 ^ 256 by omega) (show signer < 2 ^ 256 by omega),
    yes_eq (show signer < 2 ^ 256 by omega) (show recipient < 2 ^ 256 by omega)]
  steps_mem [yes_not', yes_eq_zero, not_not, sum_enter, w3,
    yes_gt b4 (show c + units < 2 ^ 256 by omega), yes_gt b4 (show c + 0 < 2 ^ 256 by omega), yes_not,
    Nat.not_lt]
  have fin (M : Memory) (hM : Grown m M f f) := h M c hM hc hd
  have y1 {N : Memory} (hN : Grown m N f f) {j k : Nat} : Grown m (N.extend j k) f f :=
    hN.trans hf hN.free.extend
  by_cases e : signer = recipient
  · rw [ite_eq_left e]
    rw [ite_eq_left e.symm] at fin
    refine fin _ ?_
    repeat first | with_reducible refine y1 ?_ | exact g
  · rw [ite_eq_right e]
    rw [ite_eq_right (Ne.symm e)] at fin
    refine fin _ ?_
    repeat first | with_reducible refine y1 ?_ | exact g

/-- The signer's opened budget is `c`. -/
def BudgetHeld (ctx : CallContext) (o : U256) (n a c : Nat) : Prop :=
  ∃ i, First ctx o n (Nat.toU256 13) a.toU256 0 i ∧ decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ = some c

/-- **The records of a plan** at `r`: twelve byte strings, none of them below `lo`. -/
structure RecordsAt (m : Memory) (lo f r : Nat) (rs : Nat → List UInt8) : Prop where
  /-- It is past the plan. -/
  low : lo ≤ r
  /-- It is in use. -/
  high : r + 384 ≤ f
  /-- Each record, or the empty one. -/
  item : ∀ i < 12, ∃ t, m.wordAt (r + 32 * i) = Nat.toU256 t ∧ Held m f t (rs i) ∧ (t = 96 ∧ rs i = [] ∨ lo ≤ t)

/-- **A plan in the making** at `p`: memory `M` holds it, `f` was free before it and `f'` is now. -/
structure Planned (m M : Memory) (f p f' r : Nat) (bal : Nat → Nat) (fits applies : Nat)
    (recipient units signer charge poster pay : Nat) (rs : Nat → List UInt8) (len : Nat) (n o : U256) : Prop where
  /-- What was in use before it. -/
  spilled : Spilled m M f f'
  /-- What the code keeps beside it. -/
  aside : Aside M len n o
  /-- That is before all of it. -/
  base : 288 ≤ f
  /-- It is past what was in use. -/
  low : f ≤ p
  /-- It is in use. -/
  high : p + 1056 ≤ f'
  /-- Its words. -/
  plan : PlanAt M p (p + 160) (p + 864) r bal fits applies
  /-- Its budget moves. -/
  moves : MovesAt M (p + 864) recipient units signer charge poster pay
  /-- Its records. -/
  records : RecordsAt M (p + 480) f' r rs

section Planned

variable {M M' : Memory} {f' r f'' len : Nat} {bal : Nat → Nat} {fits applies : Nat} {rs : Nat → List UInt8} {no oo : U256}

/-- It stays when memory changes only past it and in the one word that nobody reads. -/
theorem Planned.over
    (h : Planned m M f p f' r bal fits applies recipient units signer charge poster pay rs len no oo)
    (hf : Free M' f'') (hle : f' ≤ f'') (h1 : Same M M' 96 128) (h2 : Same M M' 256 (f' - 256)) :
    Planned m M' f p f'' r bal fits applies recipient units signer charge poster pay rs len no oo := by
  have h0 := h.base
  have h3 := h.low
  have h4 := h.high
  have w {a : Nat} {w : U256} (e : M.wordAt a = w) (ha : p ≤ a) (ha' : a + 32 ≤ p + 1056) : M'.wordAt a = w :=
    (h2.wordAt (by omega) (by omega)).trans e
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.plan
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.moves
  obtain ⟨d1, d2, d3, d4⟩ := h.aside
  have r1 := h.records.low
  have r2 := h.records.high
  refine ⟨⟨hf, Nat.le_trans h.spilled.le hle, h.spilled.same.trans (h2.part (by omega) (by omega))⟩,
    ⟨(h1.wordAt (by omega) (by omega)).trans d1, (h1.wordAt (by omega) (by omega)).trans d2,
      (h1.wordAt (by omega) (by omega)).trans d3, (h2.wordAt (by omega) (by omega)).trans d4⟩,
    h0, h3, Nat.le_trans h4 hle, ⟨w a1 ?_ ?_, fun i hi => w (a2 i hi) ?_ ?_, w a3 ?_ ?_,
      w a4 ?_ ?_, w a5 ?_ ?_, w a6 ?_ ?_⟩, ⟨w b1 ?_ ?_, w b2 ?_ ?_, w b3 ?_ ?_, w b4 ?_ ?_, w b5 ?_ ?_,
      w b6 ?_ ?_⟩, ⟨r1, Nat.le_trans r2 hle, fun i hi => ?_⟩⟩
  all_goals try omega
  obtain ⟨t, e, ht, ht'⟩ := h.records.item i hi
  refine ⟨t, (h2.wordAt (by omega) (by omega)).trans e, ?_, ht'⟩
  have hh := ht.high
  rcases ht' with ⟨rfl, e'⟩ | hlo
  · rw [e']; exact hf.empty
  · exact ⟨ht.str.same (h2.part (by omega) (by omega)), ht.low, Nat.le_trans hh hle⟩

/-- It stays when memory grows. -/
theorem Planned.grow
    (h : Planned m M f p f' r bal fits applies recipient units signer charge poster pay rs len no oo)
    (g : Grown M M' f' f'') :
    Planned m M' f p f'' r bal fits applies recipient units signer charge poster pay rs len no oo := by
  have h0 := h.base
  have h3 := h.low
  have h4 := h.high
  exact h.over g.free g.le (g.same.part (by omega) (by omega)) (g.same.part (by omega) (by omega))

/-- Other words, and other records.  One of the words set aside may change, too. -/
theorem Planned.set {bal' : Nat → Nat} {fits' applies' r' : Nat} {rs' : Nat → List UInt8}
    (h : Planned m M f p f' r bal fits applies recipient units signer charge poster pay rs len no oo)
    (h1 : Same M M' 64 160) (h1' : Same M M' 256 (p - 256)) (h2 : Same M M' (p + 288) (f' - (p + 288)))
    (hr : RecordsAt M (p + 480) f' r' rs')
    (hp : PlanAt M' p (p + 160) (p + 864) r' bal' fits' applies') :
    Planned m M' f p f' r' bal' fits' applies' recipient units signer charge poster pay rs' len no oo := by
  have c0 := h.base
  have c1 := h.low
  have c2 := h.high
  have c3 := h.spilled.free
  have w {a : Nat} {w : U256} (e : M.wordAt a = w) (ha : p + 288 ≤ a) (ha' : a + 32 ≤ p + 1056) :
      M'.wordAt a = w := (h2.wordAt (by omega) (by omega)).trans e
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.moves
  obtain ⟨d1, d2, d3, d4⟩ := h.aside
  have r1 := hr.low
  have r2 := hr.high
  refine ⟨⟨⟨(h1.wordAt (by omega) (by omega)).trans c3.ptr, c3.low, c3.top,
    (h1.wordAt (by omega) (by omega)).trans c3.zero⟩, h.spilled.le,
    h.spilled.same.trans (h1'.part (by omega) (by omega))⟩, ⟨(h1.wordAt (by omega) (by omega)).trans d1,
      (h1.wordAt (by omega) (by omega)).trans d2, (h1.wordAt (by omega) (by omega)).trans d3,
      (h1'.wordAt (by omega) (by omega)).trans d4⟩, c0, c1, c2, hp, ⟨w b1 ?_ ?_, w b2 ?_ ?_, w b3 ?_ ?_,
    w b4 ?_ ?_, w b5 ?_ ?_, w b6 ?_ ?_⟩, ⟨r1, r2, fun i hi => ?_⟩⟩
  all_goals try omega
  obtain ⟨t, e, ht, ht'⟩ := hr.item i hi
  refine ⟨t, (h2.wordAt (by omega) (by omega)).trans e, ?_, ht'⟩
  have hh := ht.high
  rcases ht' with ⟨rfl, e'⟩ | hlo
  · rw [e'] at hh ⊢
    exact ⟨⟨(h1.wordAt (by omega) (by omega)).trans c3.zero, by simp⟩, Nat.le_refl _, hh⟩
  · exact ⟨ht.str.same (h2.part (by omega) (by omega)), ht.low, hh⟩

/-- A word of the plan, written. -/
theorem Planned.word {a : Nat} {w : U256} {fits' applies' r' : Nat} {rs' : Nat → List UInt8}
    (h : Planned m M f p f' r bal fits applies recipient units signer charge poster pay rs len no oo)
    (h1 : p + 32 ≤ a) (h2 : a + 32 ≤ p + 160) (hr : RecordsAt M (p + 480) f' r' rs')
    (hp : (M.write a w.toBytes).wordAt p = (p + 160).toU256 → Four (M.write a w.toBytes) (p + 160) bal →
      PlanAt (M.write a w.toBytes) p (p + 160) (p + 864) r' bal fits' applies') :
    Planned m (M.write a w.toBytes) f p f' r' bal fits' applies' recipient units signer charge poster pay rs' len no oo := by
  have c0 := h.base
  have c1 := h.low
  refine h.set (Same.word (by omega)) (Same.word (by omega)) (Same.word (by omega)) hr
    (hp ?_ fun i hi => ?_)
  · rw [wordAt_other (by omega)]; exact h.plan.balances
  · rw [wordAt_other (by omega)]; exact h.plan.bal i hi

/-- The word that says whether the action applies, written. -/
theorem Planned.applied {ap : Nat}
    (h : Planned m M f p f' r bal fits applies recipient units signer charge poster pay rs len no oo) :
    Planned m (M.write (p + 128) (Nat.toU256 ap).toBytes) f p f' r bal fits ap
      recipient units signer charge poster pay rs len no oo := by
  obtain ⟨-, -, a3, a4, a5, -⟩ := h.plan
  have o {b : Nat} (hb : b + 32 ≤ p + 128) := wordAt_other (m := M) (w := ap.toU256) (a := p + 128) (b := b) (.inr hb)
  exact h.word (by omega) (by omega) h.records fun e1 e2 => ⟨e1, e2, (o (by omega)).trans a3, (o (by omega)).trans a4,
    (o (by omega)).trans a5, wordAt_same rfl⟩

/-- Whether everything fits, written. -/
theorem Planned.fitted {ok : Nat}
    (h : Planned m M f p f' r bal fits applies recipient units signer charge poster pay rs len no oo) :
    Planned m (M.write (p + 96) (Nat.toU256 ok).toBytes) f p f' r bal ok applies
      recipient units signer charge poster pay rs len no oo := by
  obtain ⟨-, -, a3, a4, -, a6⟩ := h.plan
  have o {b : Nat} (hb : p + 96 + 32 ≤ b ∨ b + 32 ≤ p + 96) := wordAt_other (m := M) (w := ok.toU256) hb
  exact h.word (by omega) (by omega) h.records fun e1 e2 => ⟨e1, e2, (o (by omega)).trans a3, (o (by omega)).trans a4,
    wordAt_same rfl, (o (by omega)).trans a6⟩

/-- Twelve other records, written. -/
theorem Planned.recorded {r' : Nat} {rs' : Nat → List UInt8}
    (h : Planned m M f p f' r bal fits applies recipient units signer charge poster pay rs len no oo)
    (hr : RecordsAt M (p + 480) f' r' rs') :
    Planned m (M.write (p + 64) r'.toU256.toBytes) f p f' r' bal fits applies
      recipient units signer charge poster pay rs' len no oo := by
  obtain ⟨-, -, a3, -, a5, a6⟩ := h.plan
  have o {b : Nat} (hb : p + 64 + 32 ≤ b ∨ b + 32 ≤ p + 64) := wordAt_other (m := M) (w := r'.toU256) hb
  exact h.word (by omega) (by omega) hr fun e1 e2 => ⟨e1, e2, (o (by omega)).trans a3, wordAt_same rfl,
    (o (by omega)).trans a5, (o (by omega)).trans a6⟩

/-- Other balances. -/
theorem Planned.balanced {bal' : Nat → Nat}
    (h : Planned m M f p f' r bal fits applies recipient units signer charge poster pay rs len no oo)
    (hB : BesideFour M M' f' f'' (p + 160)) (h4 : Four M' (p + 160) bal') :
    Planned m M' f p f'' r bal' fits applies recipient units signer charge poster pay rs len no oo := by
  have c0 := h.base
  have c1 := h.low
  have c2 := h.high
  have c3 := h.spilled.free
  have r1 := h.records.low
  have r2 := h.records.high
  have w {a : Nat} {w : U256} (e : M.wordAt a = w) (h1 : 96 ≤ a) (h2 : a + 32 ≤ f') (h3 : a + 32 ≤ p + 160 ∨ p + 160 + 128 ≤ a) :
      M'.wordAt a = w := ((hB.same a 32 h1 h2 h3).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans e
  obtain ⟨a1, -, a3, a4, a5, a6⟩ := h.plan
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.moves
  obtain ⟨d1, d2, d3, d4⟩ := h.aside
  refine ⟨⟨hB.free, Nat.le_trans h.spilled.le hB.le, h.spilled.same.trans (hB.same _ _ (by omega) (by omega) (by omega))⟩,
    ⟨w d1 ?_ ?_ ?_, w d2 ?_ ?_ ?_, w d3 ?_ ?_ ?_, w d4 ?_ ?_ ?_⟩, c0, c1, Nat.le_trans c2 hB.le,
    ⟨w a1 ?_ ?_ ?_, h4, w a3 ?_ ?_ ?_, w a4 ?_ ?_ ?_, w a5 ?_ ?_ ?_, w a6 ?_ ?_ ?_⟩,
    ⟨w b1 ?_ ?_ ?_, w b2 ?_ ?_ ?_, w b3 ?_ ?_ ?_, w b4 ?_ ?_ ?_, w b5 ?_ ?_ ?_, w b6 ?_ ?_ ?_⟩,
    ⟨r1, Nat.le_trans r2 hB.le, fun i hi => ?_⟩⟩
  all_goals try omega
  obtain ⟨t, e, ht, ht'⟩ := h.records.item i hi
  refine ⟨t, w e (by omega) (by omega) (by omega), ?_, ht'⟩
  have hh := ht.high
  rcases ht' with ⟨rfl, e'⟩ | hlo
  · rw [e'] at hh ⊢
    exact hB.free.empty
  · exact ⟨ht.str.same (hB.same _ _ (by omega) (by omega) (by omega)), ht.low, Nat.le_trans hh hB.le⟩

/-- An action whose law is in a contract of its own. -/
def HasLaw (k : Nat) : Prop := 26 ≤ k ∧ k ≠ 32

instance {k : Nat} : Decidable (HasLaw k) := by unfold HasLaw; infer_instance

/-- **The end of `planStep`**: the action applies where the law, the balances and the signer's budget
let it. -/
theorem finish_plan {a ret : U256} {n : Nat} {A B : Prop} [Decidable A] [Decidable B]
    (h : Planned m M f p f' r bal 1 (if A then 1 else 0) recipient units signer charge poster pay rs len n.toU256 oo)
    (ht : f' + 2 ^ 33 < 2 ^ 64) (hn : n < 2 ^ 63) (hcd : ctx.calldata.length < 2 ^ 32)
    (hsig : ∀ {M : Memory} {ret : U256} {s : List U256} {Q : Res → Prop},
      Enter prog ctx 121 ⟨(a + Nat.toU256 64) :: ret :: s, M⟩ Q ↔ Q (.returned ⟨signer.toU256 :: s, M⟩))
    (b1 : recipient < 2 ^ 64) (b2 : units < 2 ^ 64) (b3 : signer < 2 ^ 64) (b4 : charge < 2 ^ 256)
    (hr : (¬ ∀ i < n, Fine ctx oo i) → ∀ z, Q (.reverted z))
    (hz : A ∧ B → (∀ c, ¬ BudgetHeld ctx oo n signer c) → ∀ z, Q (.reverted z))
    (hQ : ∀ M' f'' c, f'' ≤ f' + 2 ^ 32 + 64 → (A ∧ B → BudgetHeld ctx oo n signer c) →
      Planned m M' f p f'' r bal 1
        (if (A ∧ B) ∧ charge ≤ c + (if recipient = signer then units else 0) then 1 else 0)
        recipient units signer charge poster pay rs len n.toU256 oo → Q (.returned ⟨p.toU256 :: s, M'⟩)) :
    Enter prog ctx 43 ⟨e0 :: e1 :: e2 :: yes B :: a :: ret :: p.toU256 :: s, M⟩ Q := by
  have c0 := h.base
  have c1 := h.low
  have c2 := h.high
  have c3 : M.wordAt (p + 128) = yes A := h.plan.applies.trans (by unfold yes; split <;> rfl)
  have d2 := h.aside.block
  have d3 := h.aside.count
  have d4 := h.aside.cells
  have g1 := h.grow (h.spilled.free.extend (a := 160) (n := 32) |>.extend (a := p + 128) (n := 32))
  generalize hN : (M.extend 160 32).extend (p + 128) 32 = N at g1
  have none (hAB : ¬ (A ∧ B)) : Q (.returned ⟨p.toU256 :: s, N.write (p + 128) (yes False).toBytes⟩) := by
    refine hQ _ f' 0 (by omega) (fun h => absurd h hAB) ?_
    have := g1.applied (ap := 0)
    simpa only [yes, hAB, false_and, ite_false] using this
  have pays (hAB : A ∧ B) (j : U256) : Ends prog ctx t_2270_c44 ⟨a :: j :: (p + 128).toU256 :: ret :: p.toU256 :: s, N⟩ Q := by
    have hz' := hz hAB
    have e3 := g1.aside.count
    have e4 := g1.aside.cells
    have g2 := g1.grow ((g1.spilled.free.extend (a := 192) (n := 32)).extend (a := 256) (n := 32))
    steps_mem [hsig, low64 b3, low64' b3, e3, e4]
    refine opened_enter hn (fun h z => ?_) (fun h z => ?_) fun i hi hd => ?_
    · steps [hr h z]
    · steps [hz' (fun c ⟨j, hj, _⟩ => h j hj.1 hj.2.1) z]
    obtain ⟨hl1, hl2⟩ := hd.value_le hcd
    generalize (N.extend 192 32).extend 256 32 = K at *
    have hKb := g2.plan.budget
    steps_mem [hKb]
    have g3 := g2.grow (g2.spilled.free.extend (a := p + 32) (n := 32))
    refine copy_enter (p := f') g3.spilled.free hcd (by omega) hl1 hl2 (fun hc z => ?_) fun m1 f1 g4 hf1 hv => ?_
    · steps [hr (fun hf => hc (hf i hi.1).inside) z]
    have hv' : Held m1 f1 f' (valueAt ctx oo i) := hv
    have g5 := g3.grow g4
    steps []
    refine canPay_enter g5.spilled.free hv' g5.moves (by omega) (by have := g5.high; omega) b1 b2 b3 b4
      (fun hc z => ?_) fun m2 c g6 hc hd => ?_
    · steps [hz' (fun c ⟨j, hj, hv⟩ => by
        rw [first_same hj hi, decodeNat_none hc] at hv; cases hv) z]
    have g7 := g5.grow g6
    steps_mem [code 45, yes_not, not_not]
    have := hQ _ f1 c hf1 (fun _ => ⟨i, hi, hd⟩) g7.applied
    simpa only [yes, hAB, true_and, and_self] using this
  have at_61 {q' : St} : Ends prog ctx t_2260_c44 q' Q ↔ Enter prog ctx 44 q' Q :=
    (Enter.of (show prog[44]? = some t_2260_c44 from rfl)).symm
  have last {C : Prop} [Decidable C] (j : U256) (hC : C ↔ A ∧ B) :
      Enter prog ctx 44 ⟨e0 :: a :: e2 :: e3 :: yes C :: (p + 128).toU256 :: ret :: p.toU256 :: s, N⟩ Q := by
    by_cases hAB : C
    · have := pays (hC.1 hAB) (yes C)
      revert this
      steps [code 44, yes_eq_zero, hAB, not_true_eq_false, ite_false]
      exact id
    · have := none (fun h => hAB (hC.2 h))
      revert this
      steps_mem [code 44, yes_eq_zero, hAB, not_false_eq_true, ite_true, yes_not, not_not, not_true_eq_false]
      exact id
  steps_mem [code 43, d2, c3, yes_eq_zero, yes_not, not_not, ↓at_61, hN]
  by_cases hA : A
  · rw [ite_eq_right (not_not.2 hA)]
    exact last _ (by simp only [hA, true_and])
  · rw [ite_eq_left hA]
    exact last _ (by simp only [hA, false_and])

end Planned

end Knomosis.StepVMRoot
