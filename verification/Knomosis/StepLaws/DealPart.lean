-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealJuror

/-!
Knomosis.StepLaws.DealPart: what each party gets when a deal ends (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.Deals LegalKernel.Governance LegalKernel.Authority
open LegalKernel.Swaps (sizeLimit)
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' M : Memory} {s : List U256} {ret D : U256} {xs : List UInt8} {f f' C O : Nat} {P : Nat → Nat}
  {v : Nat → List UInt8} {c : DealCells} {now : Turn} {signer : ActorId} {d d' : Deal} {j J : JuryRound}

/-- How many ballots a round can hold. -/
theorem cast_lt (j : JuryRound) : j.cast < 2 ^ 65 := by
  have h2 := j.forPayer.toNat_lt; have h3 := j.forPayee.toNat_lt
  show _ + _ < _; omega

/-- What the first jury was paid is far below a word. -/
theorem fee_lt (bd : Deal.fieldsBounded d) {j : JuryRound} : d.pay < 2 ^ 112 ∧ d.pay * j.cast < 2 ^ 180 := by
  have h1 : d.pay < 2 ^ 112 := pay_lt bd
  have h4 := cast_lt j
  exact ⟨h1, Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' h1 h4) (by decide)⟩

/-- What a side owes of the jury's pay `F`, by who lost (`Deal.owes`). -/
def owed (l : Option Side) (F : Nat) (b : Side) : Nat :=
  match l with
  | some l => if l = b then F else 0
  | none => match b with
    | .payee => F / 2
    | .payer => F - F / 2

/-- A deposit is small. -/
theorem deposit_lt {a b : Nat} (ha : a < 2 ^ 112) (hb : b < 2 ^ 112) : 3 * max b (a / 30) < 2 ^ 114 := by omega

/-- Half of a fee. -/
theorem half {n : Nat} (h : n < 2 ^ 180) : n.toU256 >>> 1 = (n / 2).toU256 := by
  rw [word_shr (by omega), Nat.shiftRight_eq_div_pow, Nat.pow_one]

/-- **What the payer has left**, before its part of the jury's pay. -/
theorem change_enter {a p A S H : Nat} (h1 : m.wordAt a = A.toU256) (h2 : m.wordAt (p + 32) = S.toU256) (ha : a < 2 ^ 65) (hp : p < 2 ^ 65)
    (hA : A < 2 ^ 112) (hS : S < 2 ^ 112) (hH : H < 2 ^ 114)
    (hQ : ∀ M, Looked m M → Q (.returned ⟨(A - S + H).toU256 :: s, M⟩)) : Enter prog ctx 293 ⟨a.toU256 :: Nat.toU256 32 :: p.toU256 :: H.toU256 :: ret :: s, m⟩ Q := by
  steps_mem [code 293, h1, h2, yes_gt, yes_not, yes_eq_zero, not_not]
  by_cases h : S < A
  · rw [ite_eq_left h]
    refine (minus_enter (by omega) (by omega)).2 ?_
    steps_mem []
    refine (sum_enter (by omega)).2 ?_
    exact hQ _ (by only_read)
  · rw [ite_eq_right h]
    refine (sum_enter (by omega)).2 ?_
    rw [show A - S = 0 by omega] at hQ
    exact hQ _ (by only_read)

/-- **The payer's part**, when it owes `L`. -/
theorem owing_enter {a p A S H L : Nat} (h1 : m.wordAt a = A.toU256) (h2 : m.wordAt (p + 32) = S.toU256) (ha : a < 2 ^ 65) (hp : p < 2 ^ 65)
    (hA : A < 2 ^ 112) (hS : S < 2 ^ 112) (hH : H < 2 ^ 114) (hL : L < 2 ^ 180)
    (hQ : ∀ M, Looked m M → Q (.returned ⟨(A - S + H - L).toU256 :: s, M⟩)) :
    Enter prog ctx 294 ⟨L.toU256 :: Nat.toU256 32 :: p.toU256 :: H.toU256 :: Nat.toU256 0x4701 :: a.toU256 :: ret :: s, m⟩ Q := by
  steps_mem [code 294]
  refine change_enter h1 h2 ha hp hA hS hH fun M l => ?_
  steps_mem [yes_gt, yes_not, yes_eq_zero, not_not, code 44]
  by_cases h : L < A - S + H
  · rw [ite_eq_left h]
    refine (minus_enter (by omega) (by omega)).2 ?_
    steps_mem []
    exact hQ _ l
  · rw [ite_eq_right h]
    rw [show A - S + H - L = 0 by omega] at hQ
    exact hQ _ l

/-- **The payer's part.** -/
theorem payer_part {p A S H F B : Nat} {l : Option Side} (w1 : m.wordAt (O + 128 + 160) = A.toU256) (w2 : m.wordAt (O + 128 + 256) = B.toU256)
    (h1 : m.wordAt (p + 32) = S.toU256) (h2 : m.wordAt (p + 64) = (l.elim 0 sideWord).toU256) (ho : O < 2 ^ 64) (hp : p < 2 ^ 64) (hB : B < 2 ^ 112)
    (hA : A < 2 ^ 112) (hS : S < 2 ^ 112) (hF : F < 2 ^ 180) (eH : H = 3 * max B (A / 30))
    (hQ : ∀ M, Looked m M → Q (.returned ⟨(A - S + H - owed l F .payer).toU256 :: s, M⟩)) :
    Enter prog ctx 173 ⟨Nat.toU256 0 :: (O + 128).toU256 :: F.toU256 :: p.toU256 :: ret :: s, m⟩ Q := by
  have hH := deposit_lt hA hB
  rw [← eH] at hH
  have at290 {q : St} : Ends prog ctx t_4742_c173 q Q ↔ Enter prog ctx 294 q Q := (code 294).symm
  cases l with
  | none =>
    replace h2 : m.wordAt (p + 64) = Nat.toU256 0 := h2
    steps_mem [code 173, deposit_enter hA hB, ← eH, w1, w2, h1, h2, half hF, sided_enter]
    refine (minus_enter (by omega) (by omega)).2 ?_
    steps_mem [↓at290]
    exact owing_enter (by simp only [wordAt_extend]; exact w1) (by simp only [wordAt_extend]; exact h1) (by omega) (by omega) hA hS hH (by omega) fun M l => hQ M (.trans (by only_read) l)
  | some b =>
    cases b with
    | payer =>
      replace h2 : m.wordAt (p + 64) = Nat.toU256 1 := h2
      have last {M : Memory} (l : Looked m M) : if F < A - S + H then
          Enter prog ctx 263 ⟨(A - S + H).toU256 :: F.toU256 :: Nat.toU256 2086 :: ret :: s, M⟩ (Then prog ctx t_0826_c173 Q)
          else Q (.returned ⟨Nat.toU256 0 :: s, M⟩) := by
        have hQ : Q (.returned ⟨(A - S + H - F).toU256 :: s, M⟩) := hQ M l
        split
        · refine (minus_enter (by omega) (by omega)).2 ?_
          steps_mem []
          exact hQ
        · rwa [show A - S + H - F = 0 by omega] at hQ
      steps_mem [code 173, deposit_enter hA hB, ← eH, w1, w2, h1, h2, half hF, sided_enter, yes_gt, yes_not, yes_eq_zero, not_not]
      by_cases h : S < A
      · rw [ite_eq_left h]
        refine (minus_enter (by omega) (by omega)).2 ?_
        steps_mem []
        refine (sum_enter (by omega)).2 ?_
        steps_mem [yes_gt, yes_not, yes_eq_zero, not_not, code 44]
        exact last (by only_read)
      · rw [ite_eq_right h]
        refine (sum_enter (by omega)).2 ?_
        steps_mem [yes_gt, yes_not, yes_eq_zero, not_not, code 44]
        rw [show A - S = 0 by omega] at last
        exact last (by only_read)
    | payee =>
      replace h2 : m.wordAt (p + 64) = Nat.toU256 2 := h2
      steps_mem [code 173, deposit_enter hA hB, ← eH, w1, w2, h1, h2, half hF, sided_enter, ↓at290]
      exact owing_enter (L := 0) (by simp only [wordAt_extend]; exact w1) (by simp only [wordAt_extend]; exact h1) (by omega) (by omega) hA hS hH (by omega) fun M l => hQ M (.trans (by only_read) l)

/-- **The payee's part.** -/
theorem payee_part {p A S H F B W : Nat} {l : Option Side} (w1 : m.wordAt (O + 128 + 160) = A.toU256) (w2 : m.wordAt (O + 128 + 256) = B.toU256)
    (w3 : m.wordAt (O + 128 + 416) = W.toU256) (hW : W < 2 ^ 256)
    (h1 : m.wordAt (p + 32) = S.toU256) (h2 : m.wordAt (p + 64) = (l.elim 0 sideWord).toU256) (ho : O < 2 ^ 64) (hp : p < 2 ^ 64) (hB : B < 2 ^ 112)
    (hA : A < 2 ^ 112) (hS : S < 2 ^ 112) (hF : F < 2 ^ 180) (eH : H = 3 * max B (A / 30))
    (hQ : ∀ M, Looked m M → Q (.returned ⟨(S + (if W = 0 then 0 else H) - owed l F .payee).toU256 :: s, M⟩)) :
    Enter prog ctx 173 ⟨Nat.toU256 1 :: (O + 128).toU256 :: F.toU256 :: p.toU256 :: ret :: s, m⟩ Q := by
  have hH := deposit_lt hA hB
  rw [← eH] at hH
  have z (n : Nat) (hn : n < 2 ^ 256) : (Nat.toU256 0).eqCheck (n.toU256.eqCheck 0) = 0 ↔ n = 0 := by
    rw [zero_test hn]
    by_cases h : n = 0
    · simp only [h, StepVMRoot.yes, ite_true, iff_true]; decide +kernel
    · simp only [h, StepVMRoot.yes, ite_false, iff_false]; decide +kernel
  have at165 {q : St} : Ends prog ctx t_4559_c171 q Q ↔ Enter prog ctx 171 q Q := (code 171).symm
  have tail {M : Memory} {T : Nat} (l' : Looked m M) (hT : T < 2 ^ 115) (hh : T = S + (if W = 0 then 0 else H)) :
      Ends prog ctx t_4666_c173 ⟨T.toU256 :: Nat.toU256 64 :: F.toU256 :: p.toU256 :: ret :: s, M⟩ Q := by
    have h2 := (l'.wordAt _).trans h2
    rw [← hh] at hQ
    cases l with
    | none =>
      replace h2 : M.wordAt (p + 64) = Nat.toU256 0 := h2
      steps_mem [h2, half hF, sided_enter, ↓at165, code 172]
      exact (less_enter (by omega) (by omega)).2 (hQ _ (l'.trans (by only_read)))
    | some b =>
      cases b with
      | payer =>
        replace h2 : M.wordAt (p + 64) = Nat.toU256 1 := h2
        steps_mem [h2, half hF, sided_enter, ↓at165, code 172]
        exact (less_enter (by omega) (by omega)).2 (hQ _ (l'.trans (by only_read)))
      | payee =>
        replace h2 : M.wordAt (p + 64) = Nat.toU256 2 := h2
        have hQ : ∀ M, Looked m M → Q (.returned ⟨(T - F).toU256 :: s, M⟩) := hQ
        steps_mem [h2, half hF, sided_enter, yes_gt, yes_not, yes_eq_zero, not_not, code 44]
        by_cases h : F < T
        · rw [ite_eq_left h]
          refine (minus_enter (by omega) (by omega)).2 ?_
          steps_mem []
          exact hQ _ (l'.trans (by only_read))
        · rw [ite_eq_right h]
          rw [show T - F = 0 by omega] at hQ
          exact hQ _ (l'.trans (by only_read))
  steps_mem [code 173, deposit_enter hA hB, ← eH, w1, w2, w3, h1, sided_enter, z W hW]
  by_cases h : W = 0
  · rw [ite_eq_left h]
    refine (sum_enter (by omega)).2 (tail (by only_read) (by omega) (by rw [ite_eq_left h]))
  · rw [ite_eq_right h]
    refine (sum_enter (by omega)).2 (tail (by only_read) (by omega) (by rw [ite_eq_right h]))

/-- **`_part`** for what is left of the bond. -/
theorem bond_part {p : U256} (w : Desk m f C P v O c) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (hf : f + 2 ^ 10 < 2 ^ 64)
    (hQ : ∀ M, Looked m M → Q (.returned ⟨d.bondLeft.toU256 :: s, M⟩)) :
    Enter prog ctx 275 ⟨(O + 128).toU256 :: p :: Nat.toU256 2 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  steps_mem [code 275]
  refine pay_enter w hd bd (by omega) fun M l => ?_
  obtain ⟨u, R⟩ := (l.desk w).appeal hd
  have W := (l.desk w).dealWords hd
  cases h : d.appeal with
  | none =>
    rw [h] at R
    replace R : M.wordAt (O + 896) = Nat.toU256 0 := R 0 (by rw [roundWords_length]; omega)
    steps_mem [W, R, sided_enter, code 44]
    refine cast (congrArg (fun n : Nat => Q (.returned ⟨n.toU256 :: s, _⟩)) ?_) (hQ _ (l.trans (by only_read)))
    simp only [Deal.bondLeft, h, Option.elim_none]
  | some r =>
    rw [h] at R
    have R0 := round_words R
    steps_mem [W, R0, sided_enter]
    have sz {n : Nat} (h : n < 2 ^ 115) : n < 2 ^ 256 := Nat.lt_trans h (by decide)
    have b1 := bond_lt bd
    have w1 := l.desk w
    refine bond_enter (.extend (.extend w1)) hd bd (by omega) fun M1 l1 => ?_
    steps_mem []
    refine bond_enter (l1.desk (.extend (.extend w1))) hd bd (by omega) fun M2 l2 => ?_
    have W2 := ((l.trans (.trans (by only_read) (l1.trans l2))).desk w).dealWords hd
    steps_mem [W2, word_div (b := 15) (sz b1) (by decide) (by decide)]
    have l3 := l.trans (.trans (by only_read) (l1.trans l2))
    obtain ⟨u', R'⟩ := (l3.desk w).appeal hd
    rw [h] at R'
    refine cast_enter (by omega) (.same R' .extend) fun M3 l4 => ?_
    steps_mem []
    have b3 : d.bond / 15 * r.1.cast < 2 ^ 180 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) b1) (cast_lt r.1)) (by decide)
    have b3 : d.bond / 15 * r.1.cast < 2 ^ 256 := Nat.lt_trans b3 (by decide)
    refine (mul_enter b3 (sz (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) b1))).2 ?_
    steps_mem [yes_gt (sz b1) b3, yes_not, yes_eq_zero, not_not, code 44]
    have e : d.bondLeft = d.bond - d.bond / 15 * r.1.cast := by simp only [Deal.bondLeft, h, Option.elim_some]; rfl
    rw [e] at hQ
    have hQ := hQ _ (l3.trans (.trans (by only_read) l4))
    by_cases h : d.bond / 15 * r.1.cast < d.bond
    · rw [ite_eq_left h]
      refine (minus_enter (sz b1) (Nat.le_of_lt h)).2 ?_
      steps_mem []
      exact hQ
    · rw [ite_eq_right h]
      rwa [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h)] at hQ

/-- **`_part`** for a side. -/
theorem party_part {r : Deal.Result} {p : Nat} (w : Desk m f C P v O c) (hd : c.deal = some d) (bd : Deal.fieldsBounded d) (hf : f + 2 ^ 10 < 2 ^ 64)
    (h1 : m.wordAt (p + 32) = r.share.toU256) (h2 : m.wordAt (p + 64) = (r.loser.elim 0 sideWord).toU256) (hp : p < 2 ^ 64) (hr : r.share < 2 ^ 112) {i : Nat} (hi : i < 2)
    (hQ : ∀ M, Looked m M → Q (.returned ⟨(if i = 0 then (d.split r).1 else (d.split r).2.1).toU256 :: s, M⟩)) :
    Enter prog ctx 275 ⟨(O + 128).toU256 :: p.toU256 :: i.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have hA : d.terms.amount < 2 ^ 112 := bd.1.2.1
  have hB : d.terms.minPay < 2 ^ 112 := bd.1.2.2.2
  have at164 {q : St} : Ends prog ctx t_4620_c173 q Q ↔ Enter prog ctx 173 q Q := (code 173).symm
  have go {M : Memory} (l : Looked m M) {F : Nat} (e : F = d.firstFee) (hF : F < 2 ^ 180) :
      Enter prog ctx 173 ⟨i.toU256 :: (O + 128).toU256 :: F.toU256 :: p.toU256 :: ret :: s, M⟩ Q := by
    have W := (l.desk w).dealWords hd
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · refine payer_part W.2.2.2.2.2.1 W.2.2.2.2.2.2.2.2.1 ((l.wordAt _).trans h1) ((l.wordAt _).trans h2) (by omega) hp hB hA hr hF rfl fun M' l' => ?_
      have hQ := hQ M' (l.trans l')
      rw [ite_eq_left rfl] at hQ
      subst e
      exact hQ
    · refine payee_part W.2.2.2.2.2.1 W.2.2.2.2.2.2.2.2.1 W.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_ ((l.wordAt _).trans h1) ((l.wordAt _).trans h2) (by omega) hp hB hA hr hF rfl fun M' l' => ?_
      · cases h : d.byPayee with
        | none => exact Nat.two_pow_pos _
        | some x => exact Nat.lt_trans (Nat.succ_lt_succ (bd.2.2 x h)) (by decide)
      · have hQ := hQ M' (l.trans l')
        rw [ite_eq_right (by decide)] at hQ
        subst e
        have e : d.payeeDeposit = if offerWord d.byPayee = 0 then 0 else 3 * max d.terms.minPay (d.terms.amount / 30) := by
          unfold Deal.payeeDeposit
          cases d.byPayee <;> rfl
        rw [← e]
        exact hQ
  steps_mem [code 275]
  refine pay_enter w hd bd (by omega) fun M l => ?_
  obtain ⟨u, R⟩ := (l.desk w).first hd
  have W := (l.desk w).dealWords hd
  have hi' : i.toU256.eqCheck (Nat.toU256 2) = Nat.toU256 0 := by rw [yes_eq (by omega) (by omega)]; exact yes_isnt (by omega)
  cases h : d.first with
  | none =>
    rw [h] at R
    replace R : M.wordAt (O + 704) = Nat.toU256 0 := R 0 (by rw [roundWords_length]; omega)
    steps_mem [W, R, sided_enter (n := i) (by omega), hi', ↓at164]
    exact go (l.trans (by only_read)) (by simp only [Deal.firstFee, h, Option.elim_none, Nat.mul_zero]) (by omega)
  | some r =>
    rw [h] at R
    have R0 := round_words R
    steps_mem [W, R0, sided_enter (n := i) (by omega), hi']
    refine cast_enter (by omega) (.same R .extend) fun M' l' => ?_
    steps_mem []
    have b := fee_lt bd (j := r)
    refine (mul_enter (Nat.lt_trans b.2 (by decide)) (Nat.lt_trans b.1 (by decide))).2 ?_
    steps_mem [↓at164]
    exact go (l.trans (.trans (by only_read) l')) (by simp only [Deal.firstFee, h, Option.elim_some]) b.2

end Knomosis.StepLaws
