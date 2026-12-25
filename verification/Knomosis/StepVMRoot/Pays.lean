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

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256} {f p q b : Nat}
  {recipient units signer charge poster pay : Nat}

/-- **`canPay`**: whether the signer's budget covers the charge, with what the action buys it. -/
theorem canPay_enter {v : List UInt8} {ret : U256} (hf : Free m f) (hv : Held m f p v)
    (hm : MovesAt m b recipient units signer charge poster pay) (hb : 128 ≤ b) (hbf : b + 192 ≤ f)
    (b1 : recipient < 2 ^ 64) (b2 : units < 2 ^ 64) (b3 : signer < 2 ^ 64) (b4 : charge < 2 ^ 256)
    (hr : ¬ IsCounter v → ∀ o, Q (.reverted o))
    (h : ∀ m' c, Grown m m' f f → c < 2 ^ 64 → decodeNatCellValue ⟨v.toArray⟩ = some c →
      Q (.returned ⟨yes (charge ≤ c + if recipient = signer then units else 0) :: s, m'⟩)) :
    Enter prog ctx 192 ⟨p.toU256 :: b.toU256 :: ret :: s, m⟩ Q := by
  have ht := hf.top
  steps [code 192]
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

/-- **The records of a plan** at `r`: seven byte strings, none of them below `lo`. -/
structure RecordsAt (m : Memory) (lo f r : Nat) (rs : Nat → List UInt8) : Prop where
  /-- It is past the plan. -/
  low : lo ≤ r
  /-- It is in use. -/
  high : r + 224 ≤ f
  /-- Each record, or the empty one. -/
  item : ∀ i < 7, ∃ t, m.wordAt (r + 32 * i) = Nat.toU256 t ∧ Held m f t (rs i) ∧ (t = 96 ∧ rs i = [] ∨ lo ≤ t)

/-- **A plan in the making** at `p`: memory `M` holds it, `f` was free before it and `f'` is now. -/
structure Planned (m M : Memory) (f p f' r : Nat) (bal0 bal1 bal2 fits applies : Nat)
    (recipient units signer charge poster pay : Nat) (rs : Nat → List UInt8) : Prop where
  /-- What was in use before it. -/
  grown : Grown m M f f'
  /-- It is past that. -/
  low : f ≤ p
  /-- It is in use. -/
  high : p + 832 ≤ f'
  /-- Its words. -/
  plan : PlanAt M p (p + 640) r bal0 bal1 bal2 fits applies
  /-- Its budget moves. -/
  moves : MovesAt M (p + 640) recipient units signer charge poster pay
  /-- Its records. -/
  records : RecordsAt M (p + 224) f' r rs

section Planned

variable {M M' : Memory} {f' r f'' : Nat} {bal0 bal1 bal2 fits applies : Nat} {rs : Nat → List UInt8}

/-- It stays when memory grows. -/
theorem Planned.grow (hf : Free m f)
    (h : Planned m M f p f' r bal0 bal1 bal2 fits applies recipient units signer charge poster pay rs)
    (g : Grown M M' f' f'') :
    Planned m M' f p f'' r bal0 bal1 bal2 fits applies recipient units signer charge poster pay rs := by
  have h0 := hf.low
  have h1 := h.low
  have h2 := h.high
  have w {a : Nat} {w : U256} (e : M.wordAt a = w) (ha : p ≤ a) (ha' : a + 32 ≤ p + 832) : M'.wordAt a = w :=
    (g.same.wordAt (by omega) (by omega)).trans e
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.plan
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.moves
  have r1 := h.records.low
  have r2 := h.records.high
  refine ⟨h.grown.trans hf g, h1, Nat.le_trans h2 g.le, ⟨w a1 ?_ ?_, w a2 ?_ ?_, w a3 ?_ ?_, w a4 ?_ ?_,
    w a5 ?_ ?_, w a6 ?_ ?_, w a7 ?_ ?_⟩, ⟨w b1 ?_ ?_, w b2 ?_ ?_, w b3 ?_ ?_, w b4 ?_ ?_, w b5 ?_ ?_,
    w b6 ?_ ?_⟩, ⟨r1, Nat.le_trans r2 g.le, fun i hi => ?_⟩⟩
  all_goals first | omega | skip
  obtain ⟨t, e, ht, ht'⟩ := h.records.item i hi
  exact ⟨t, (g.same.wordAt (by omega) (by omega)).trans e, ht.grown g, ht'⟩

/-- Other words, and other records. -/
theorem Planned.set {bal0' bal1' bal2' fits' applies' r' : Nat} {rs' : Nat → List UInt8} (hf : Free m f)
    (h : Planned m M f p f' r bal0 bal1 bal2 fits applies recipient units signer charge poster pay rs)
    (h1 : Same M M' 64 (p - 64)) (h2 : Same M M' (p + 224) (f' - (p + 224)))
    (hr : RecordsAt M (p + 224) f' r' rs')
    (hp : PlanAt M' p (p + 640) r' bal0' bal1' bal2' fits' applies') :
    Planned m M' f p f' r' bal0' bal1' bal2' fits' applies' recipient units signer charge poster pay rs' := by
  have c0 := hf.low
  have c1 := h.low
  have c2 := h.high
  have c3 := h.grown.free
  have w {a : Nat} {w : U256} (e : M.wordAt a = w) (ha : p + 224 ≤ a) (ha' : a + 32 ≤ p + 832) :
      M'.wordAt a = w := (h2.wordAt (by omega) (by omega)).trans e
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.moves
  have r1 := hr.low
  have r2 := hr.high
  refine ⟨⟨⟨(h1.wordAt (by omega) (by omega)).trans c3.ptr, c3.low, c3.top,
    (h1.wordAt (by omega) (by omega)).trans c3.zero⟩, h.grown.le,
    h.grown.same.trans (h1.part (by omega) (by omega))⟩, c1, c2, hp, ⟨w b1 ?_ ?_, w b2 ?_ ?_, w b3 ?_ ?_,
    w b4 ?_ ?_, w b5 ?_ ?_, w b6 ?_ ?_⟩, ⟨r1, r2, fun i hi => ?_⟩⟩
  all_goals first | omega | skip
  obtain ⟨t, e, ht, ht'⟩ := hr.item i hi
  refine ⟨t, (h2.wordAt (by omega) (by omega)).trans e, ?_, ht'⟩
  have hh := ht.high
  rcases ht' with ⟨rfl, e'⟩ | hlo
  · rw [e'] at hh ⊢
    exact ⟨⟨(h1.wordAt (by omega) (by omega)).trans c3.zero, by simp⟩, Nat.le_refl _, hh⟩
  · exact ⟨ht.str.same (h2.part hlo (by omega)), ht.low, hh⟩

/-- The word that says whether the action applies, written. -/
theorem Planned.applied {ap : Nat} (hf : Free m f)
    (h : Planned m M f p f' r bal0 bal1 bal2 fits applies recipient units signer charge poster pay rs) :
    Planned m (M.write (p + 192) (Nat.toU256 ap).toBytes) f p f' r bal0 bal1 bal2 fits ap
      recipient units signer charge poster pay rs := by
  have c0 := hf.low
  have c1 := h.low
  have c2 := h.high
  generalize hw : ap.toU256 = w
  have hl : w.toBytes.length = 32 := U256.length_toBytes w
  have e {i : Nat} (hi : i + 32 ≤ p + 192) : (M.write (p + 192) w.toBytes).wordAt i = M.wordAt i :=
    wordAt_other (.inr hi)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.plan
  exact h.set hf (Same.write (.inl (by omega))) (Same.write (.inr (by rw [hl]))) h.records
    ⟨(e (by omega)).trans a1, (e (by omega)).trans a2, (e (by omega)).trans a3, (e (by omega)).trans a4,
      (e (by omega)).trans a5, (e (by omega)).trans a6, (wordAt_same rfl).trans hw.symm⟩

/-- The new balances and whether they apply, written. -/
theorem Planned.stored {n0 n1 n2 ap : Nat} (hf : Free m f)
    (h : Planned m M f p f' r bal0 bal1 bal2 fits applies recipient units signer charge poster pay rs) :
    Planned m ((((M.write (p + 64) n2.toU256.toBytes).write (p + 32) n1.toU256.toBytes).write p
      n0.toU256.toBytes).write (p + 192) ap.toU256.toBytes) f p f' r n0 n1 n2 fits ap
      recipient units signer charge poster pay rs := by
  have c0 := hf.low
  have c1 := h.low
  have hl (w : U256) : w.toBytes.length = 32 := U256.length_toBytes w
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.plan
  refine h.set hf ?_ ?_ h.records ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (((Same.write (.inl ?_)).trans (Same.write (.inl ?_))).trans (Same.write (.inl ?_))).trans
      (Same.write (.inl ?_)) <;> omega
  · refine (((Same.write (.inr ?_)).trans (Same.write (.inr ?_))).trans (Same.write (.inr ?_))).trans
      (Same.write (.inr ?_)) <;> rw [hl] <;> omega
  all_goals simp (disch := omega) only [wordAt_other, wordAt_same, a4, a5, a6]

/-- Whether an action is a swap's. -/
theorem isSwap_enter {k : Nat} {ret : U256} (hk : k < 256) :
    Enter prog ctx 146 ⟨k.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨yes (k = 33 ∨ k = 34) :: s, m⟩) := by
  steps [code 146, kind_byte hk, kind_byte' hk, yes_eq (show k < 2 ^ 256 by omega) (show 33 < 2 ^ 256 by omega),
    yes_eq (show k < 2 ^ 256 by omega) (show 34 < 2 ^ 256 by omega), yes_not, yes_eq_zero]
  by_cases h : k = 33
  · simp only [h, true_or, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
  · simp only [h, false_or, not_false_eq_true, ite_true, ite_false, not_true_eq_false]

/-- An action whose law is in a contract of its own. -/
def HasLaw (k : Nat) : Prop := (26 ≤ k ∧ k ≤ 31) ∨ k = 33 ∨ k = 34

instance {k : Nat} : Decidable (HasLaw k) := by unfold HasLaw; infer_instance

/-- **The new balances**, stored, and the question whether the action has a law of its own. -/
theorem store_balances {laws pos o a ret : U256} {n k ap n0 n1 n2 : Nat} (hf : Free m f)
    (hk : k < 256) (hap : ap < 2)
    (h : Planned m M f p f' r bal0 bal1 bal2 1 applies recipient units signer charge poster pay rs)
    (h1 : ¬ HasLaw k → ∀ M',
      Planned m M' f p f' r n0 n1 n2 1 ap recipient units signer charge poster pay rs →
      Enter prog ctx 56 ⟨laws :: Nat.toU256 224 :: pos :: n.toU256 :: o :: a :: ret :: p.toU256 :: s, M'⟩ Q)
    (h2 : HasLaw k → ∀ M',
      Planned m M' f p f' r n0 n1 n2 1 ap recipient units signer charge poster pay rs →
      Ends prog ctx t_293e_c55
        ⟨laws :: Nat.toU256 224 :: pos :: n.toU256 :: o :: a :: ret :: p.toU256 :: s, M'⟩ Q) :
    Then prog ctx t_28b3_c54 Q (.returned ⟨n2.toU256 :: n1.toU256 :: n0.toU256 :: ap.toU256 ::
      k.toU256 :: laws :: Nat.toU256 224 :: pos :: n.toU256 :: o :: a :: ret :: p.toU256 :: s, M⟩) := by
  have c0 := hf.low
  have c1 := h.low
  have c2 := h.high
  have c3 := h.grown.free.top
  have at_x {q' : St} : Ends prog ctx t_28dd_c56 q' Q ↔ Enter prog ctx 56 q' Q :=
    (Enter.of (show prog[56]? = some t_28dd_c56 from rfl)).symm
  have at_y {q' : St} : Ends prog ctx t_28d7_c55 q' Q ↔ Enter prog ctx 55 q' Q :=
    (Enter.of (show prog[55]? = some t_28d7_c55 from rfl)).symm
  have last : ∀ N, Planned m N f p f' r n0 n1 n2 1 ap recipient units signer charge poster pay rs → ∀ j,
      Enter prog ctx 55 ⟨j :: yes (HasLaw k) :: laws :: Nat.toU256 224 :: pos :: n.toU256 :: o ::
        a :: ret :: p.toU256 :: s, N⟩ Q := fun N hN j => by
    by_cases hl : HasLaw k
    · have := h2 hl N hN
      revert this
      steps [code 55, yes_eq_zero, hl, not_true_eq_false, ite_false]
      exact id
    · steps [code 55, yes_eq_zero, hl, not_false_eq_true, ite_true, ↓at_x]
      exact h1 hl N hN
  steps_mem [isRoom_enter hk, isSwap_enter hk, ↓at_x, ↓at_y]
  have e : (Nat.toU256 (if ap = 0 then 1 else 0)).eqCheck 0 = ap.toU256 := by
    obtain rfl | rfl : ap = 0 ∨ ap = 1 := by omega
    all_goals decide +kernel
  rw [e]
  have hN : Planned m _ f p f' r n0 n1 n2 1 ap recipient units signer charge poster pay rs :=
    h.stored hf (n0 := n0) (n1 := n1) (n2 := n2) (ap := ap)
  simp only [yes_not, yes_eq_zero, not_not]
  by_cases hroom : 26 ≤ k ∧ k ≤ 31
  · rw [ite_eq_left hroom, yes_congr (show (26 ≤ k ∧ k ≤ 31) ↔ HasLaw k from ⟨.inl, fun _ => hroom⟩)]
    exact last _ hN _
  · rw [ite_eq_right hroom, yes_congr (show (k = 33 ∨ k = 34) ↔ HasLaw k from
      ⟨.inr, fun h => h.resolve_left hroom⟩)]
    exact last _ hN _

/-- **The end of `planStep`** where the law applies: the signer has to be able to pay. -/
theorem finish_plan {j1 j2 j3 o a ret : U256} {n : Nat} {A : Prop} [Decidable A] (hf : Free m f)
    (h : Planned m M f p f' r bal0 bal1 bal2 1 (if A then 1 else 0) recipient units signer charge poster pay rs)
    (ht : f' + 2 ^ 33 < 2 ^ 64) (hn : n < 2 ^ 63) (hcd : ctx.calldata.length < 2 ^ 32)
    (hsig : ∀ {M : Memory} {ret : U256} {s : List U256} {Q : Res → Prop},
      Enter prog ctx 114 ⟨(a + Nat.toU256 64) :: ret :: s, M⟩ Q ↔ Q (.returned ⟨signer.toU256 :: s, M⟩))
    (b1 : recipient < 2 ^ 64) (b2 : units < 2 ^ 64) (b3 : signer < 2 ^ 64) (b4 : charge < 2 ^ 256)
    (hr : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z))
    (hz : A → (∀ c, ¬ BudgetHeld ctx o n signer c) → ∀ z, Q (.reverted z))
    (hQ : ∀ M' f'' c, f'' ≤ f' + 2 ^ 32 + 64 → (A → BudgetHeld ctx o n signer c) →
      Planned m M' f p f'' r bal0 bal1 bal2 1
        (if A ∧ charge ≤ c + (if recipient = signer then units else 0) then 1 else 0)
        recipient units signer charge poster pay rs → Q (.returned ⟨p.toU256 :: s, M'⟩)) :
    Enter prog ctx 56 ⟨j1 :: j2 :: j3 :: n.toU256 :: o :: a :: ret :: p.toU256 :: s, M⟩ Q := by
  have c0 := hf.low
  have c1 := h.low
  have c2 := h.high
  have c3 := h.plan.applies
  steps_mem [code 56, c3, yes_eq_zero, yes_not, not_not, hsig, low64 b3, low64' b3]
  have g1 {j k : Nat} := h.grow hf (h.grown.free.extend (a := j) (n := k))
  by_cases hA : A
  swap
  · rw [ite_eq_left hA]
    refine hQ _ f' 0 (by omega) (fun h => absurd h hA) ?_
    have := (g1 (j := p + 192) (k := 32)).applied (ap := 0) hf
    simpa only [yes, hA, false_and, ite_false] using this
  rw [ite_eq_right (not_not.2 hA)]
  have hz' := hz hA
  have g2 := g1 (j := p + 192) (k := 32)
  generalize M.extend (p + 192) 32 = N at g2
  have hN := g2.grown.free
  have hNb := g2.plan.budget
  refine opened_enter hn (fun h z => ?_) (fun h z => ?_) fun i hi hd => ?_
  · steps [hr h z]
  · steps [hz' (fun c ⟨j, hj, _⟩ => h j hj.1 hj.2.1) z]
  obtain ⟨hl1, hl2⟩ := hd.value_le hcd
  steps_mem [hNb]
  have g3 := g2.grow hf (hN.extend (a := p + 96) (n := 32))
  refine copy_enter (p := f') g3.grown.free hcd (by omega) hl1 hl2 (fun hc z => ?_) fun m1 f1 g4 hf1 hv => ?_
  · steps [hr (fun hf => hc (hf i hi.1).inside) z]
  have hv' : Held m1 f1 f' (valueAt ctx o i) := hv
  have g5 := g3.grow hf g4
  steps []
  refine canPay_enter g5.grown.free hv' g5.moves (by omega) (by have := g5.high; omega) b1 b2 b3 b4
    (fun hc z => ?_) fun m2 c g6 hc hd => ?_
  · steps [hz' (fun c ⟨j, hj, hv⟩ => by
      rw [first_same hj hi, decodeNat_none hc] at hv; cases hv) z]
  have g7 := g5.grow hf g6
  steps_mem [code 57, yes_not, not_not]
  have := hQ _ f1 c hf1 (fun _ => ⟨i, hi, hd⟩) (g7.applied hf)
  simpa only [yes, hA, true_and] using this

end Planned

end Knomosis.StepVMRoot
