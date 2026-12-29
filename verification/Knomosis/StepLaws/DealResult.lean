-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealWork

/-!
Knomosis.StepLaws.DealResult: how a deal ends, as the contract computes it
(MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.Deals LegalKernel.Governance LegalKernel.Authority
open LegalKernel.Swaps (sizeLimit)
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f f' C O : Nat} {P : Nat → Nat}
  {v : Nat → List UInt8} {c : DealCells} {now : Turn} {signer : ActorId} {d d' : Deal}

/-- The words the compiler reaches the other way round. -/
theorem Desk.dealWords' (w : Desk m f C P v O c) (h : c.deal = some d) : m.wordAt (96 + (O + 128)) = d.terms.payee.toNat.toU256 ∧
    m.wordAt (192 + (O + 128)) = d.terms.fallback.toU256 ∧ m.wordAt (384 + (O + 128)) = (offerWord d.byPayer).toU256 ∧
    m.wordAt (416 + (O + 128)) = (offerWord d.byPayee).toU256 := by
  obtain ⟨-, -, -, h1, -, -, h2, -, -, -, -, -, h3, h4, -⟩ := w.dealWords h
  exact ⟨by rw [Nat.add_comm]; exact h1, by rw [Nat.add_comm]; exact h2, by rw [Nat.add_comm]; exact h3, by rw [Nat.add_comm]; exact h4⟩

/-- Memory that was only read since. -/
inductive Looked (m : Memory) : Memory → Prop
  /-- Nothing yet. -/
  | refl : Looked m m
  /-- Once more. -/
  | extend {M : Memory} {a n : Nat} : Looked m M → Looked m (M.extend a n)

/-- Memory was only read. -/
macro "only_read" : tactic => `(tactic| ((repeat refine Looked.extend ?_); exact Looked.refl))

/-- Its words are the same. -/
theorem Looked.wordAt {M : Memory} (h : Looked m M) (a : Nat) : M.wordAt a = m.wordAt a := by
  induction h with
  | refl => rfl
  | extend _ ih => rw [wordAt_extend, ih]

/-- So is what a law works on. -/
theorem Looked.desk {M : Memory} (h : Looked m M) (w : Desk m f C P v O c) : Desk M f C P v O c := by
  induction h with
  | refl => exact w
  | extend _ ih => exact ih.extend

/-- One after the other. -/
theorem Looked.trans {M M' : Memory} (h : Looked m M) (h' : Looked M M') : Looked m M' := by
  induction h' with
  | refl => exact h
  | extend _ ih => exact ih.extend

/-- Reading more allocates nothing. -/
theorem Looked.grown {M M' : Memory} {p p' : Nat} (h : Looked M M') (g : Grown m M p p') : Grown m M' p p' := by
  induction h with
  | refl => exact g
  | extend _ ih => exact ih.look

/-- **`_sideOf`**. -/
theorem side_looked (w : Desk m f C P v O c) (hd : c.deal = some d) (hf : f < 2 ^ 64)
    (hQ : ∀ M, Looked m M → Q (.returned ⟨((d.sideOf signer).elim 0 sideWord).toU256 :: s, M⟩)) :
    Enter prog ctx 260 ⟨(O + 128).toU256 :: signer.toNat.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high
  have W := w.dealWords hd
  have l1 := signer.toNat_lt; have l2 := d.terms.agent.toNat_lt; have l3 := d.terms.payee.toNat_lt
  have e : (d.sideOf signer).elim 0 sideWord = if signer.toNat = d.terms.agent.toNat then 1 else if signer.toNat = d.terms.payee.toNat then 2 else 0 := by
    simp only [Deal.sideOf, ← UInt64.toNat_inj]
    split
    · rfl
    · split <;> rfl
  rw [e] at hQ
  steps_mem [code 260, W, w.dealWords' hd, low64 l1, low64 l2, low64' l2, low64 l3, low64' l3, yes_eq, yes_eq_zero, sub_zero]
  by_cases h1 : signer.toNat = d.terms.agent.toNat
  · rw [ite_eq_left h1] at hQ
    rw [ite_eq_right (not_not.2 h1)]
    exact hQ _ (by only_read)
  · rw [ite_eq_right h1] at hQ
    rw [ite_eq_left h1]
    by_cases h2 : signer.toNat = d.terms.payee.toNat
    · rw [ite_eq_left h2] at hQ
      rw [ite_eq_left h2.symm]
      exact hQ _ (by only_read)
    · rw [ite_eq_right h2] at hQ
      rw [ite_eq_right (Ne.symm h2)]
      exact hQ _ (by only_read)

/-- **`_sideOf`**, with what a law works on. -/
theorem sideOf_enter (w : Desk m f C P v O c) (hd : c.deal = some d) (hf : f < 2 ^ 64)
    (hQ : ∀ M, Desk M f C P v O c → Q (.returned ⟨((d.sideOf signer).elim 0 sideWord).toU256 :: s, M⟩)) :
    Enter prog ctx 260 ⟨(O + 128).toU256 :: signer.toNat.toU256 :: ret :: s, m⟩ Q :=
  side_looked w hd hf fun M l => hQ M (l.desk w)

/-- **One less**, checked. -/
theorem pred_enter {n : Nat} (h : n < 2 ^ 256) (h1 : 0 < n) : Enter prog ctx 277 ⟨n.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(n - 1).toU256 :: s, m⟩) := by
  steps_mem [code 277, sub_lit h1 h, gt_zero]
  exact iff_of_eq (ite_eq_left (by omega))

/-- **A subtraction**, checked. -/
theorem minus_enter {a b : Nat} (h : a < 2 ^ 256) (h1 : b ≤ a) : Enter prog ctx 263 ⟨a.toU256 :: b.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(a - b).toU256 :: s, m⟩) := by
  steps_mem [code 263, word_sub h1 h, gt_zero]
  exact iff_of_eq (ite_eq_left (by omega))

/-- A number that names a side, or none. -/
theorem sided_enter {n : Nat} (h : n < 3) : Enter prog ctx 261 ⟨n.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨s, m⟩) := by
  steps_mem [code 261, yes_gt, yes_not, yes_eq_zero, not_not, h]

/-- **`_other`**. -/
theorem other_enter {b : Side} : Enter prog ctx 269 ⟨(sideWord b).toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(sideWord b.other).toU256 :: s, m⟩) := by
  cases b <;> steps_mem [code 269, sideWord, Side.other, sided_enter]

/-- **`deposit`**. -/
theorem deposit_enter {a b : Nat} (ha : a < 2 ^ 112) (hb : b < 2 ^ 112) :
    Enter prog ctx 252 ⟨a.toU256 :: b.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(3 * max b (a / 30)).toU256 :: s, m⟩) := by
  obtain ⟨m1, m2⟩ := lit_mul (c := 3) (a := b) (by omega) (by omega)
  obtain ⟨m3, m4⟩ := lit_mul (c := 3) (a := a / 30) (by omega) (by omega)
  have hd : a.toU256 / Nat.toU256 30 = (a / 30).toU256 := word_div (by omega) (by omega) (by omega)
  steps_mem [code 252, code 169, hd, m1, m2, m3, m4, yes_gt, yes_not, yes_eq_zero, not_not, sub_zero]
  by_cases h : a / 30 < b
  · rw [ite_eq_left h, Nat.max_eq_left (by omega)]
  · rw [ite_eq_right h, Nat.max_eq_right (by omega)]

/-! ### The result -/

/-- A result in memory: whether it is final, the payee's part, and who lost. -/
def resultWords : Option Deal.Result → List Nat
  | none => [0, 0, 0]
  | some r => [1, r.share, r.loser.elim 0 sideWord]

/-- Three words there. -/
theorem three_words {M : Memory} {x y z : Nat} (h0 : M.wordAt f = x.toU256) (h1 : M.wordAt (f + 32) = y.toU256) (h2 : M.wordAt (f + 64) = z.toU256) :
    Row M f [x, y, z] := by
  intro i hi
  have hi' : i < 3 := hi
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  exacts [h0, h1, h2]

/-- A word written in what is new. -/
theorem _root_.Knomosis.StepVMRoot.Grown.poke {a : Nat} {w : U256} (g : Grown m m' f f') (h1 : f ≤ a) (hf : 128 ≤ f) :
    Grown m (m'.write a w.toBytes) f f' :=
  ⟨⟨(wordAt_other (by omega)).trans g.free.ptr, g.free.low, g.free.top, (wordAt_other (by omega)).trans g.free.zero⟩, g.le,
    g.same.trans (.word (by omega))⟩

/-- **A result that is not final says nothing else.** -/
theorem final_enter {M : Memory} {done : Prop} [Decidable done] {r : Deal.Result} (g : Grown m M f (f + 96)) (h0 : M.wordAt f = StepVMRoot.yes done)
    (h1 : M.wordAt (f + 32) = r.share.toU256) (h2 : M.wordAt (f + 64) = (r.loser.elim 0 sideWord).toU256) (hf : 128 ≤ f) {res : Option Deal.Result} (e : res = if done then some r else none)
    (hQ : ∀ M', Grown m M' f (f + 96) → Row M' f (resultWords res) → Q (.returned ⟨f.toU256 :: s, M'⟩)) :
    Enter prog ctx 163 ⟨f.toU256 :: (f + 32).toU256 :: (f + 64).toU256 :: ret :: f.toU256 :: s, M⟩ Q := by
  subst e
  have ht := g.free.top
  steps_mem [code 163, h0, yes_not, yes_eq_zero, not_not]
  by_cases h : done
  · rw [ite_eq_left h] at hQ ⊢
    refine hQ _ g.look (three_words ?_ ?_ ?_)
    all_goals rw [wordAt_extend]
    exacts [h0.trans (by simp only [StepVMRoot.yes, h, ite_true]), h1, h2]
  · rw [ite_eq_right h] at hQ ⊢
    refine hQ _ ?_ (three_words ?_ ?_ ?_)
    · exact (g.look.poke (by omega) hf).poke (by omega) hf
    all_goals simp (disch := omega) only [wordAt_extend, wordAt_other, wordAt_same]
    exact h0.trans (by simp only [StepVMRoot.yes, h, ite_false])

/-- A round's words, where there is one. -/
theorem round_words {p u : Nat} {r : JuryRound} (h : Row m p (roundWords u (some r))) : m.wordAt p = Nat.toU256 1 ∧ m.wordAt (p + 32) = r.start.toNat.toU256 ∧
    m.wordAt (p + 64) = r.forPayer.toNat.toU256 ∧ m.wordAt (p + 96) = r.forPayee.toNat.toU256 ∧
    m.wordAt (p + 128) = (r.decided.elim u (·.1.toNat)).toU256 ∧ m.wordAt (p + 160) = (r.decided.elim 0 (sideWord ·.2)).toU256 := by
  have l : (roundWords u (some r)).length = 6 := rfl
  exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega)⟩

/-- The first round. -/
theorem Desk.first (w : Desk m f C P v O c) (h : c.deal = some d) : ∃ u, Row m (O + 704) (roundWords u d.first) := by
  have a := w.opened.deal; rw [h] at a; exact a.first

/-- The appeal's. -/
theorem Desk.appeal (w : Desk m f C P v O c) (h : c.deal = some d) : ∃ u, Row m (O + 896) (roundWords u (d.appeal.map (·.1))) := by
  have a := w.opened.deal; rw [h] at a; exact a.appeal

/-- What the winner offered, less one. -/
theorem offer_less (o : Option Amount) : offerWord o - 1 = o.getD 0 ∧ (offerWord o ≤ 1 → o.getD 0 = 0) := by
  cases o with
  | none => exact ⟨rfl, fun _ => rfl⟩
  | some a => exact ⟨rfl, fun h => Nat.le_zero.1 (Nat.le_of_succ_le_succ h)⟩

/-- **The winner's offer** is the payee's part. -/
theorem rule_enter {M : Memory} {done : Prop} [Decidable done] {b : Side} (g : Grown m M f (f + 96)) (h0 : M.wordAt f = StepVMRoot.yes done)
    (hO : O + 1408 ≤ f) (hf : 128 ≤ O) (h1 : M.wordAt (384 + (O + 128)) = (offerWord d.byPayer).toU256)
    (h2 : M.wordAt (416 + (O + 128)) = (offerWord d.byPayee).toU256) (b1 : offerWord d.byPayer < 2 ^ 256) (b2 : offerWord d.byPayee < 2 ^ 256)
    {res : Option Deal.Result} (e : res = if done then some (d.rule b) else none)
    (hQ : ∀ M', Grown m M' f (f + 96) → Row M' f (resultWords res) → Q (.returned ⟨f.toU256 :: s, M'⟩)) :
    Enter prog ctx 165 ⟨(O + 128).toU256 :: (sideWord b).toU256 :: Nat.toU256 0x440f :: f.toU256 :: (f + 32).toU256 :: (f + 64).toU256 :: ret :: f.toU256 :: s, M⟩ Q := by
  have ht := g.free.top
  have hb : sideWord b < 3 := by cases b <;> decide
  have hb' : sideWord b.other < 3 := by cases b <;> decide
  have last {M : Memory} {x : Nat} (g : Grown m M f (f + 96)) (h0 : M.wordAt f = StepVMRoot.yes done) (hx : x = (d.offer b).getD 0) :
      Enter prog ctx 163 ⟨f.toU256 :: (f + 32).toU256 :: (f + 64).toU256 :: ret :: f.toU256 :: s,
        (M.write (f + 32) x.toU256.toBytes).write (f + 64) (sideWord b.other).toU256.toBytes⟩ Q := by
    subst hx
    refine final_enter ((g.poke (by omega) (by omega)).poke (by omega) (by omega)) ?_ ?_ ?_ (by omega) e hQ
    all_goals simp (disch := omega) only [wordAt_other, wordAt_same]
    · exact h0
    all_goals rfl
  have none {M : Memory} {o : Option Amount} (g : Grown m M f (f + 96)) (h0 : M.wordAt f = StepVMRoot.yes done) (h : ¬ 1 < offerWord o) (e : o = d.offer b) :
      Enter prog ctx 292 ⟨Nat.toU256 0 :: (sideWord b).toU256 :: Nat.toU256 0x440f :: f.toU256 :: (f + 32).toU256 :: (f + 64).toU256 :: ret :: f.toU256 :: s, M⟩ Q := by
    steps_mem [code 292, other_enter, sided_enter]
    exact last g h0 (by rw [← e, (offer_less o).2 (by omega)])
  have some {M : Memory} {o : Option Amount} (g : Grown m M f (f + 96)) (h0 : M.wordAt f = StepVMRoot.yes done) (ho : offerWord o < 2 ^ 256)
      (h : 1 < offerWord o) (e : o = d.offer b) :
      Enter prog ctx 277 ⟨(offerWord o).toU256 :: Nat.toU256 17416 :: (sideWord b).toU256 :: Nat.toU256 0x440f :: f.toU256 :: (f + 32).toU256 ::
        (f + 64).toU256 :: ret :: f.toU256 :: s, M⟩ (Then prog ctx t_4408_c166 Q) := by
    refine (pred_enter ho (by omega)).2 ?_
    steps_mem [other_enter, sided_enter]
    exact last g h0 (by rw [← e, (offer_less o).1])
  cases b with
  | payer =>
    steps_mem [code 165, sideWord, sided_enter, h1, yes_gt, yes_not, yes_eq_zero, not_not]
    split
    · next h => exact some g.look ((wordAt_extend ..).trans h0) b1 h rfl
    · next h => exact none g.look ((wordAt_extend ..).trans h0) h rfl
  | payee =>
    steps_mem [code 165, code 166, sideWord, sided_enter, h2, yes_gt, yes_not, yes_eq_zero, not_not]
    split
    · next h => exact some g.look ((wordAt_extend ..).trans h0) b2 h rfl
    · next h => exact none g.look ((wordAt_extend ..).trans h0) h rfl

/-- Three words are written in free memory. -/
local macro "grew" F:term : tactic =>
  `(tactic| exact Free.grow $F (by omega) (by omega) (by simp (disch := omega) only [wordAt_extend, wordAt_other, wordAt_same]) (by unwritten))

/-- What was written last there. -/
local macro "there" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := omega) only [wordAt_extend, wordAt_other, wordAt_same, $ls,*])

/-- What a test wrote. -/
theorem yes_is {p : Prop} [Decidable p] (h : p) : StepVMRoot.yes p = Nat.toU256 1 := congrArg Nat.toU256 (ite_eq_left h)

/-- What a test wrote. -/
theorem yes_isnt {p : Prop} [Decidable p] (h : ¬ p) : StepVMRoot.yes p = Nat.toU256 0 := congrArg Nat.toU256 (ite_eq_right h)

/-- **No case began**: a side that does not answer loses, and offers that both came meet. -/
theorem quiet_enter (w : Desk m f C P v O c) (hd : c.deal = some d) (hb : Deal.fieldsBounded d) (hf : f + 2 ^ 10 < 2 ^ 64) (h1 : d.first = none)
    (hQ : ∀ M, Grown m M f (f + 96) → Row M f (resultWords (d.result now)) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 250 ⟨(O + 128).toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have W := w.dealWords hd
  have W' := w.dealWords' hd
  obtain ⟨u1, R⟩ := w.first hd
  have F := w.table.free
  have r5 := room_ok (f := f) (n := 96) (by omega)
  have l1 := d.terms.last.toNat_lt; have l2 := now.toNat_lt; have l3 := d.offered.toNat_lt
  rw [h1] at R
  have R0 : m.wordAt (O + 704) = Nat.toU256 0 := R 0 (by rw [roundWords_length]; omega)
  have o0 : offerWord none = 0 := rfl
  have os (a : Amount) : offerWord (some a) = a + 1 := rfl
  have b112 {n : Nat} (h : n < sizeLimit) : n < 2 ^ 112 := h
  have nz {a : Nat} (h : a < 2 ^ 112) : (a + 1).toU256.eqCheck 0 = Nat.toU256 0 := by
    rw [zero_test (by omega)]; simp only [StepVMRoot.yes, Nat.add_one_ne_zero, ite_false]
  have n1 : (d.offered.toNat + 720 < d.offered.toNat) = False := eq_false (by omega)
  have n2 (n k : Nat) : (n < n - k) = False := eq_false (by omega)
  have f1 : flagWord true = 1 := rfl
  have f0 : flagWord false = 0 := rfl
  cases h2 : d.byPayer with
  | none =>
    cases h3 : d.byPayee with
    | none =>
      rw [h2, h3, o0] at W W'
      have e : d.result now = if ¬ now.toNat < d.terms.last.toNat then some ⟨if d.accepted then d.terms.fallback else 0, none⟩ else none := by
        simp only [Deal.result, h1, h2, h3, Nat.not_lt]
      rw [e] at hQ
      cases h4 : d.accepted with
      | true =>
        rw [h4, f1] at W
        rw [h4] at hQ
        steps_mem [code 250, W, W', R0, F.ptr, r5, low64 l1, yes_gt, yes_not, code 161, code 162, code 163, yes_eq_zero, not_not]
        split
        · next h =>
          rw [ite_eq_left h] at hQ
          exact hQ _ (by grew F) (three_words (by there []; exact yes_is h) (by there []; rfl) (by there []; rfl))
        · next h =>
          rw [ite_eq_right h] at hQ
          exact hQ _ (by grew F) (three_words (by there []; exact yes_isnt h) (by there []) (by there []))
      | false =>
        rw [h4, f0] at W
        rw [h4] at hQ
        steps_mem [code 250, W, W', R0, F.ptr, r5, low64 l1, yes_gt, yes_not, code 161, code 162, code 163, yes_eq_zero, not_not]
        split
        · next h =>
          rw [ite_eq_left h] at hQ
          exact hQ _ (by grew F) (three_words (by there []; exact yes_is h) (by there []; rfl) (by there []; rfl))
        · next h =>
          rw [ite_eq_right h] at hQ
          exact hQ _ (by grew F) (three_words (by there []; exact yes_isnt h) (by there []) (by there []))
    | some b =>
      rw [h2, h3, o0, os] at W W'
      have ba := b112 (hb.2.2 b h3)
      have sum {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := sum_enter (ctx := ctx) (m := M) (x := 0) (y := b + 1) (ret := r) (s := s') (Q := Q') (by omega)
      steps_mem [code 250, W, W', R0, F.ptr, r5, low64 l3, yes_gt, yes_not, code 161, code 164, nz, sum, gt_zero, sub_lit, Nat.zero_add, Nat.add_zero, n1, n2, yes_eq_zero, not_false_eq_true]
      have e : d.result now = if ¬ now.toNat < d.offered.toNat + 720 then some ⟨b, none⟩ else none := by
        simp only [Deal.result, h1, h2, h3, Nat.not_lt]; rfl
      refine final_enter (done := ¬ now.toNat < d.offered.toNat + 720) (r := ⟨b, none⟩) (by grew F) ?_ ?_ ?_ (by omega) e hQ
      · there []
      · there [Nat.add_sub_cancel]
      · there []; rfl
  | some a =>
    cases h3 : d.byPayee with
    | none =>
      rw [h2, h3, o0, os] at W W'
      have ba := b112 (hb.2.1 a h2)
      have sum {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := sum_enter (ctx := ctx) (m := M) (x := a + 1) (y := 0) (ret := r) (s := s') (Q := Q') (by omega)
      steps_mem [code 250, W, W', R0, F.ptr, r5, low64 l3, yes_gt, yes_not, code 161, code 164, nz, sum, gt_zero, sub_lit, Nat.zero_add, Nat.add_zero, n1, n2, yes_eq_zero, not_false_eq_true]
      have e : d.result now = if ¬ now.toNat < d.offered.toNat + 720 then some ⟨a, none⟩ else none := by
        simp only [Deal.result, h1, h2, h3, Nat.not_lt]; rfl
      refine final_enter (done := ¬ now.toNat < d.offered.toNat + 720) (r := ⟨a, none⟩) (by grew F) ?_ ?_ ?_ (by omega) e hQ
      · there []
      · there [Nat.add_sub_cancel]
      · there []; rfl
    | some b =>
      rw [h2, h3, os, os] at W W'
      have ba := b112 (hb.2.1 a h2)
      have bb := b112 (hb.2.2 b h3)
      have sum {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := sum_enter (ctx := ctx) (m := M) (x := a + 1) (y := b + 1) (ret := r) (s := s') (Q := Q') (by omega)
      steps_mem [code 250, W, W', R0, F.ptr, r5, low64 l3, yes_gt, yes_not, code 161, code 164, nz, sum, gt_zero, sub_lit, Nat.zero_add, Nat.add_zero, n1, n2, yes_eq_zero, not_false_eq_true]
      have e : d.result now = if True then some ⟨(b + a) / 2, none⟩ else none := by simp only [Deal.result, h1, h2, h3, ite_true]
      have half {n : Nat} (hn : n < 2 ^ 256) : n.toU256 >>> 1 = (n / 2).toU256 :=
        (word_shr hn).trans (congrArg Nat.toU256 (Nat.shiftRight_one n))
      refine final_enter (done := True) (r := ⟨(b + a) / 2, none⟩) (by grew F) ?_ ?_ ?_ (by omega) e hQ
      · there []; rfl
      · there [half]; exact congrArg Nat.toU256 (by omega)
      · there []; rfl

/-- **`_cast`**. -/
theorem cast_enter {p u : Nat} {j : JuryRound} (hp : p + 192 < 2 ^ 64) (R : Row m p (roundWords u (some j))) (hQ : ∀ M, Looked m M → Q (.returned ⟨j.cast.toU256 :: s, M⟩)) :
    Enter prog ctx 265 ⟨p.toU256 :: ret :: s, m⟩ Q := by
  have R := round_words R
  have l1 := j.forPayer.toNat_lt; have l2 := j.forPayee.toNat_lt
  steps_mem [code 265, R, low64 l1, low64 l2, low64' l1, low64' l2]
  refine (sum_enter (x := j.forPayer.toNat) (y := j.forPayee.toNat) (by omega)).2 ?_
  steps_mem []
  exact hQ _ (by only_read)

/-- **A jury has the case.** -/
theorem jury_enter {r : JuryRound} (w : Desk m f C P v O c) (hd : c.deal = some d) (hb : Deal.fieldsBounded d) (hf : f + 2 ^ 10 < 2 ^ 64) (h1 : d.first = some r)
    (hQ : ∀ M, Grown m M f (f + 96) → Row M f (resultWords (d.result now)) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 250 ⟨(O + 128).toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have W := w.dealWords hd
  have W' := w.dealWords' hd
  obtain ⟨u1, R⟩ := w.first hd
  obtain ⟨u2, A⟩ := w.appeal hd
  have F := w.table.free
  have r5 := room_ok (f := f) (n := 96) (by omega)
  have l1 := r.start.toNat_lt; have l2 := now.toNat_lt
  have n1 (n k : Nat) : (n + k < n) = False := eq_false (by omega)
  have b112 {n : Nat} (h : n < sizeLimit + 1) : n < 2 ^ 256 := Nat.lt_trans h (by decide)
  have of {o : Option Amount} (h : ∀ x ∈ o, x < sizeLimit) : offerWord o < 2 ^ 256 := by
    cases o with
    | none => exact Nat.two_pow_pos _
    | some a => exact b112 (Nat.succ_lt_succ (h a rfl))
  rw [h1] at R
  have R := round_words R
  cases h2 : r.decided with
  | none =>
    rw [h2] at R
    simp only [Option.elim_none] at R
    steps_mem [code 250, W, W', R, F.ptr, r5, sided_enter, low64 l1, yes_gt, yes_not, n1, yes_eq_zero, not_false_eq_true]
    have e : d.result now = if ¬ now.toNat < r.start.toNat + 2400 then some ⟨d.terms.fallback, none⟩ else none := by
      simp only [Deal.result, h1, h2, Nat.not_lt]; rfl
    refine final_enter (done := ¬ now.toNat < r.start.toNat + 2400) (r := ⟨d.terms.fallback, none⟩) (by grew F) ?_ ?_ ?_ (by omega) e hQ
    · there []
    · there []
    · there []; rfl
  | some x =>
    obtain ⟨u, b⟩ := x
    have l3 := u.toNat_lt
    have hb3 : sideWord b < 3 := by cases b <;> decide
    have hb0 : (sideWord b).toU256 ≠ 0 := by cases b <;> decide +kernel
    rw [h2] at R
    simp only [Option.elim_some] at R
    cases h3 : d.appeal with
    | none =>
      rw [h3] at A
      have A0 : m.wordAt (O + 896) = Nat.toU256 0 := A 0 (by rw [roundWords_length]; omega)
      steps_mem [code 250, W, W', R, A0, F.ptr, r5, sided_enter hb3, hb0, low64 l3, yes_gt, yes_not, n1, yes_eq_zero, not_false_eq_true]
      have e : d.result now = if ¬ now.toNat < u.toNat + 240 then some (d.rule b) else none := by
        simp only [Deal.result, h1, h2, h3, Nat.not_lt]; rfl
      have go := rule_enter (ctx := ctx) (Q := Q) (m := m) (s := s) (ret := ret) (f := f) (O := O) (d := d) (b := b) (done := ¬ now.toNat < u.toNat + 240)
        (M := (((((((((((((m.extend 64 32).write 64 (f + 96).toU256.toBytes).write f (Nat.toU256 0).toBytes).write (f + 32) (Nat.toU256 0).toBytes).write
          (f + 64) (Nat.toU256 0).toBytes).extend (O + 128 + 480) 32).extend (O + 704) 32).extend (O + 704 + 160) 32).extend (O + 704 + 160) 32).extend
          (O + 128 + 512) 32).extend (O + 896) 32).extend (O + 704 + 128) 32).write f (StepVMRoot.yes ¬ now.toNat < u.toNat + 240).toBytes))
        (by grew F) (by there []) (by omega) (by omega) (by there [W']) (by there [W']) (of hb.2.1) (of hb.2.2) e hQ
      rw [code 165] at go
      revert go
      steps_mem [W', sided_enter hb3]
      exact id
    | some y =>
      obtain ⟨r', z⟩ := y
      rw [h3] at A
      have A0 : Row m (O + 896) (roundWords u2 (some r')) := A
      have A := round_words A0
      have l4 := r'.start.toNat_lt
      cases h4 : r'.decided with
      | none =>
        rw [h4] at A
        simp only [Option.elim_none] at A
        steps_mem [code 250, W, W', R, A, F.ptr, r5, sided_enter hb3, hb0, sided_enter, low64 l4, yes_gt, yes_not, n1, yes_eq_zero, not_false_eq_true]
        have e : d.result now = if ¬ now.toNat < r'.start.toNat + 2400 then some (d.rule b) else none := by
          simp only [Deal.result, h1, h2, h3, h4, Nat.not_lt]; rfl
        exact rule_enter (done := ¬ now.toNat < r'.start.toNat + 2400) (by grew F) (by there []) (by omega) (by omega) (by there [W']) (by there [W']) (of hb.2.1)
          (of hb.2.2) e hQ
      | some x' =>
        obtain ⟨u', b'⟩ := x'
        have hb3' : sideWord b' < 3 := by cases b' <;> decide
        have hb0' : (sideWord b').toU256 ≠ 0 := by cases b' <;> decide +kernel
        rw [h4] at A
        simp only [Option.elim_some] at A
        have l5 := u'.toNat_lt
        have lt {k : Nat} (h : k < 2 ^ 256) := yes_lt (a := now.toNat) (b := k) (by omega) h
        have e : d.result now = if u'.toNat + 240 ≤ now.toNat ∨ 15 ≤ r'.cast ∨ r'.start.toNat + 2400 ≤ now.toNat then some (d.rule b') else none := by
          simp only [Deal.result, h1, h2, h3, h4]; rfl
        steps_mem [code 250, W, W', R, A, F.ptr, r5, sided_enter hb3, hb0, sided_enter hb3', hb0', low64 l5, low64 l4, yes_gt, lt, yes_not, n1, yes_eq_zero, not_false_eq_true, not_not]
        have cl : r'.cast < 2 ^ 65 := by
          have := r'.forPayer.toNat_lt; have := r'.forPayee.toNat_lt
          show _ + _ < _; omega
        have b15 : (Nat.toU256 r'.cast).ltCheck (Nat.toU256 15) = StepVMRoot.yes (r'.cast < 15) := yes_lt (by omega) (by decide)
        split
        · next h =>
          rw [ite_eq_left (Or.inl (by omega))] at e
          exact rule_enter (done := True) (by grew F) (by there []; exact yes_is h) (by omega) (by omega) (by there [W']) (by there [W']) (of hb.2.1)
            (of hb.2.2) (e.trans (ite_eq_left trivial).symm) hQ
        · next h =>
          refine cast_enter (u := u2) (j := r') (by omega) ?_ fun M l => ?_
          · refine A0.same (Same.part (Grown.same (p := f) (p' := f + 96) ?_) (by omega) (by rw [roundWords_length]; omega))
            grew F
          steps_mem [code 250, code 167, code 168, l.wordAt, wordAt_extend, W, W', A, b15, low64 l4, yes_gt, lt, yes_not, n1, yes_eq_zero, not_false_eq_true, not_not, sided_enter hb3', hb0']
          split
          · next h' =>
            rw [ite_eq_left (Or.inr (Or.inl (by omega)))] at e
            exact rule_enter (done := True) ((l.grown (by grew F)).poke (by omega) (by omega)).look.look (by there []; exact yes_is h') (by omega) (by omega)
              (by there [l.wordAt, W']) (by there [l.wordAt, W']) (of hb.2.1) (of hb.2.2) (e.trans (ite_eq_left trivial).symm) hQ
          · next h' =>
            have e' : d.result now = if ¬ now.toNat < r'.start.toNat + 2400 then some (d.rule b') else none :=
              e.trans (ite_congr (propext ⟨fun h => by omega, fun h => by omega⟩) (fun _ => rfl) fun _ => rfl)
            exact rule_enter (done := ¬ now.toNat < r'.start.toNat + 2400) ((l.grown (by grew F)).look.look.poke (by omega) (by omega)).look.look (by there [])
              (by omega) (by omega) (by there [l.wordAt, W']) (by there [l.wordAt, W']) (of hb.2.1) (of hb.2.2) e' hQ

/-- **`_result`** is how the deal ends. -/
theorem result_enter (w : Desk m f C P v O c) (hd : c.deal = some d) (hb : Deal.fieldsBounded d) (hf : f + 2 ^ 10 < 2 ^ 64)
    (hQ : ∀ M, Grown m M f (f + 96) → Row M f (resultWords (d.result now)) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 250 ⟨(O + 128).toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  cases h1 : d.first with
  | none => exact quiet_enter w hd hb hf h1 hQ
  | some r => exact jury_enter w hd hb hf h1 hQ

/-! ### How far the offers are apart -/

/-- **`_less`** in 165 and its kin: the difference, or nothing. -/
theorem less_enter {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : Enter prog ctx 171 ⟨a.toU256 :: b.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(b - a).toU256 :: s, m⟩) := by
  steps_mem [code 171, code 44, yes_gt, yes_not, yes_eq_zero, not_not]
  by_cases h : a < b
  · rw [ite_eq_left h]
    refine (minus_enter hb (by omega)).trans ?_
    steps_mem []
  · rw [ite_eq_right h, Nat.sub_eq_zero_of_le (by omega)]

/-- **`_gap`**, whatever wrote the offers. -/
theorem gap_enter {p : Nat} (h1 : m.wordAt (p + 384) = (offerWord d.byPayer).toU256) (h2 : m.wordAt (p + 416) = (offerWord d.byPayee).toU256)
    (hp : p + 576 < 2 ^ 64) (hb : Deal.fieldsBounded d) (hQ : ∀ M, Looked m M → Q (.returned ⟨d.gap.toU256 :: s, M⟩)) :
    Enter prog ctx 254 ⟨p.toU256 :: ret :: s, m⟩ Q := by
  have of {o : Option Amount} (h : ∀ x ∈ o, x < sizeLimit) : offerWord o < 2 ^ 256 := by
    cases o with
    | none => exact Nat.two_pow_pos _
    | some a => exact Nat.lt_trans (Nat.succ_lt_succ (h a rfl)) (by decide)
  have b1 := of hb.2.1
  have b2 := of hb.2.2
  have g1 := offer_less d.byPayer
  have g2 := offer_less d.byPayee
  have e : d.gap = d.byPayee.getD 0 - d.byPayer.getD 0 := rfl
  have half {M : Memory} {x : Nat} (hM : Looked m M) (hx : x < 2 ^ 256) (h2 : x = d.byPayee.getD 0) :
      Enter prog ctx 170 ⟨p.toU256 :: Nat.toU256 384 :: x.toU256 :: ret :: s, M⟩ Q := by
    have h1 : M.wordAt (p + 384) = _ := (hM.wordAt _).trans h1
    by_cases h : 1 < offerWord d.byPayer
    · steps_mem [code 170, h1, yes_gt, yes_not, yes_eq_zero, not_not, h]
      refine (pred_enter b1 (by omega)).2 ?_
      have go := less_enter (ctx := ctx) (Q := Q) (m := M.extend (p + 384) 32) (s := s) (ret := ret) (a := offerWord d.byPayer - 1) (b := x) (by omega) hx
      rw [code 171] at go
      revert go
      steps_mem []
      intro go
      refine go.2 ?_
      rw [h2, g1.1, ← e]
      exact hQ _ hM.extend
    · steps_mem [code 170, code 172, h1, yes_gt, yes_not, yes_eq_zero, not_not, h, less_enter]
      have e' : x - 0 = d.gap := by rw [e, h2, g1.2 (by omega)]
      rw [e']
      exact hQ _ hM.extend
  by_cases h : 1 < offerWord d.byPayee
  · steps_mem [code 254, h2, yes_gt, yes_not, yes_eq_zero, not_not, h]
    refine (pred_enter b2 (by omega)).2 ?_
    have go := half (M := m.extend (p + 416) 32) (x := offerWord d.byPayee - 1) (.extend .refl) (by omega) g2.1
    rw [code 170] at go
    revert go
    steps_mem []
    exact id
  · steps_mem [code 254, h2, yes_gt, yes_not, yes_eq_zero, not_not, h]
    exact half (.extend .refl) (Nat.two_pow_pos _) (g2.2 (by omega)).symm

end Knomosis.StepLaws
