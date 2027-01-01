-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Balances

/-!
Knomosis.StepVMRoot.Payments: `StepPlan._payOut`, from the deployed bytes: whoever
pays for a deal action is debited the whole, and up to three receivers are
credited in turn (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof
open LegalKernel.Encoding

/-- Where the account of place `i` first stands. -/
def firstPlace (acc : Nat → Nat) (i : Nat) : Nat := Nat.find (⟨i, rfl⟩ : ∃ a, acc a = acc i)

theorem firstPlace_spec (acc : Nat → Nat) (i : Nat) : acc (firstPlace acc i) = acc i :=
  Nat.find_spec (⟨i, rfl⟩ : ∃ a, acc a = acc i)

theorem firstPlace_le (acc : Nat → Nat) (i : Nat) : firstPlace acc i ≤ i := Nat.find_min' _ rfl

/-- The balances after `k` credits in turn, from place `i` on: each lands where its account first
stands.  None where one does not fit. -/
def creditsTo (acc cr : Nat → Nat) : Nat → Nat → (Nat → Nat) → Option (Nat → Nat)
  | 0, _, l => some l
  | k + 1, i, l =>
    if l (firstPlace acc i) + cr i < 2 ^ 256 then
      creditsTo acc cr k (i + 1) (Function.update l (firstPlace acc i) (l (firstPlace acc i) + cr i))
    else none

/-- What is left of `rest` after `k` debits, from place `i` on.  None where it runs out. -/
def debitsOf (cr : Nat → Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, rest => some rest
  | k + 1, i, rest => if rest < cr i then none else debitsOf cr k (i + 1) (rest - cr i)

/-- **What a payment to `n` receivers leaves**: whether it applies, and the balances. -/
def paidOut (n : Nat) (acc cr b : Nat → Nat) : Nat × (Nat → Nat) :=
  match (debitsOf cr n 1 (b 0)).bind fun rest => creditsTo acc cr n 1 (Function.update b 0 rest) with
  | some l => (1, fun i => if i ≤ n then l (firstPlace acc i) else b i)
  | none => (0, b)

variable {ctx : Env} {Q : Res → Prop} {m m' M : Memory} {s : List U256} {ret d : U256}
  {xs : List UInt8} {f g C n : Nat} {acc cr b l p : Nat → Nat}

/-- **The place of one of four.** -/
theorem place4_enter {a i : Nat} (hi : i < 4) :
    Enter prog ctx 191 ⟨a.toU256 :: i.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(a + 32 * i).toU256 :: s, m⟩) := by
  steps_mem [code 191, yes_lt, yes_not, yes_eq_zero, hi, not_true_eq_false, not_not, word_shl]
  rw [show 2 ^ 5 * i + a = a + 32 * i by omega]

/-- **The cells of the payer and the receivers**, from the second place of the step's writes on. -/
structure Payees (m : Memory) (f C n : Nat) (acc : Nat → Nat) : Prop where
  /-- The step writes them. -/
  len : ∃ N, m.wordAt C = N.toU256 ∧ n + 1 < N ∧ C + 32 + 32 * N ≤ f
  /-- They are past the words that the compiler keeps for itself. -/
  low : 160 ≤ C
  /-- Each is at a place in use, and names an account. -/
  cell : ∀ i ≤ n, ∃ q, m.wordAt (C + 64 + 32 * i) = q.toU256 ∧ 160 ≤ q ∧ q + 96 ≤ f ∧
    m.wordAt (q + 64) = (acc i).toU256
  /-- An account is a number of few bytes. -/
  small : ∀ i ≤ n, acc i < 2 ^ 256

/-- What the loops keep: the places at `f + 128`, what is left at `f + 256`. -/
structure Paying (m M : Memory) (f : Nat) (p l : Nat → Nat) : Prop where
  /-- Free memory. -/
  free : Free M (f + 384)
  /-- Everything else. -/
  same : Same m M 96 (f + 32)
  /-- Where each account first stands. -/
  places : Four M (f + 128) p
  /-- The balances so far. -/
  left : Four M (f + 256) l

theorem Paying.extend {a k : Nat} (h : Paying m M f p l) : Paying m (M.extend a k) f p l :=
  ⟨h.free.extend.free, h.same.trans Same.extend, fun i hi => (wordAt_extend ..).trans (h.places i hi),
    fun i hi => (wordAt_extend ..).trans (h.left i hi)⟩

/-- **What a payment leaves in memory.** -/
def Paid (m : Memory) (f g : Nat) (v : Nat → Nat) (Q : Res → Prop) (r : Nat) (s : List U256) : Prop :=
  ∀ M f', Free M f' → f ≤ f' → f' ≤ f + 384 → Four M g v →
    (∀ a k, 96 ≤ a → a + k ≤ f → a + k ≤ g ∨ g + 128 ≤ a → Same m M a k) → Q (.returned ⟨r.toU256 :: s, M⟩)

/-- The last loop: each balance is what is left where its account first stands. -/
theorem store_loop (hf : f + 384 < 2 ^ 64) (h288 : 160 ≤ g) (hg : g + 128 ≤ f) (hn : n < 4)
    (hp : ∀ i ≤ n, p i = firstPlace acc i)
    (hQ : Paid m f g (fun i => if i ≤ n then l (firstPlace acc i) else b i) Q 1 s) :
    ∀ (k i : Nat) (M : Memory), i + k = n + 1 → Free M (f + 384) → Four M (f + 128) p → Four M (f + 256) l →
      Four M g (fun j => if j < i then l (firstPlace acc j) else b j) →
      (∀ a k, 96 ≤ a → a + k ≤ f → a + k ≤ g ∨ g + 128 ≤ a → Same m M a k) →
      Enter prog ctx 210 ⟨i.toU256 :: (f + 128).toU256 :: (f + 256).toU256 :: g.toU256 :: n.toU256 :: ret :: s, M⟩ Q := by
  intro k
  induction k with
  | zero =>
    intro i M hi h1 h2 h3 h4 h5
    obtain rfl : i = n + 1 := by omega
    rw [code 210]
    steps_mem [yes_gt, yes_not, yes_eq_zero, show ¬ ¬ n < n + 1 by omega]
    exact hQ M _ h1 (by omega) (by omega) (fun j hj => by
      rw [h4 j hj]; simp only [Nat.lt_succ_iff]) h5
  | succ k ih =>
    intro i M hi h1 h2 h3 h4 h5
    have hfi := firstPlace_le acc i
    have at_loop {q : St} : Ends prog ctx t_2a73_c210 q Q ↔ Enter prog ctx 210 q Q :=
      (Enter.of (show prog[210]? = some t_2a73_c210 from rfl)).symm
    have e1 := h2 i (by omega)
    rw [hp i (by omega)] at e1
    have e2 := h3 (firstPlace acc i) (by omega)
    rw [code 210]
    steps_mem [yes_gt, yes_not, yes_eq_zero, show ¬ n < i by omega, not_not, not_false_eq_true, place4_enter, e1, e2,
      next_enter, ↓at_loop]
    refine ih (i + 1) _ (by omega) ⟨?_, by omega, by omega, ?_⟩ (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
      (fun a k h6 h7 h8 => ?_)
    · simp (disch := omega) only [wordAt_other, wordAt_extend, h1.ptr]
    · simp (disch := omega) only [wordAt_other, wordAt_extend, h1.zero]
    · simp (disch := omega) only [wordAt_other, wordAt_extend, h2 j hj]
    · simp (disch := omega) only [wordAt_other, wordAt_extend, h3 j hj]
    · by_cases hj' : j = i
      · subst hj'
        simp (disch := omega) only [wordAt_same, Nat.lt_succ_self, ↓reduceIte]
      · simp (disch := omega) only [wordAt_other, wordAt_extend, h4 j hj,
          show (j < i + 1) = (j < i) from propext (by omega)]
    · refine (h5 a k h6 h7 h8).trans ?_
      same_mem

/-- The place an account first stands at, once every place before was passed. -/
theorem firstPlace_eq {i a : Nat} (h1 : acc a = acc i) (h2 : ∀ j < a, acc j ≠ acc i) : firstPlace acc i = a :=
  Nat.le_antisymm (Nat.find_min' _ h1) (Nat.not_lt.1 fun h => h2 _ h (firstPlace_spec acc i))

/-- The place before the account's: the search goes on. -/
theorem pass_place {i a : Nat} (hf : f + 384 < 2 ^ 64) (hi : i < 4) (ha : a < i)
    (h : Paying m M f (fun j => if j < i then firstPlace acc j else if j = i then a else 0) l)
    (hQ : ∀ M, Paying m M f (fun j => if j < i then firstPlace acc j else if j = i then a + 1 else 0) l →
      Enter prog ctx 211 ⟨g.toU256 :: n.toU256 :: C.toU256 :: f.toU256 :: ret :: (f + 256).toU256 :: i.toU256 ::
        (f + 128).toU256 :: s, M⟩ Q) :
    Enter prog ctx 191 ⟨(f + 128).toU256 :: i.toU256 :: Nat.toU256 11020 :: Nat.toU256 11026 :: g.toU256 :: n.toU256 ::
      C.toU256 :: f.toU256 :: ret :: (f + 256).toU256 :: i.toU256 :: (f + 128).toU256 :: s, M⟩ (Then prog ctx t_2b0c_c211 Q) := by
  have at_find {q : St} : Ends prog ctx t_2abb_c211 q Q ↔ Enter prog ctx 211 q Q :=
    (Enter.of (show prog[211]? = some t_2abb_c211 from rfl)).symm
  have e1 : M.wordAt (f + 128 + 32 * i) = a.toU256 := by
    rw [h.places i hi]; simp only [Nat.lt_irrefl, ↓reduceIte]
  steps_mem [place4_enter, e1, next_enter, ↓at_find]
  refine hQ _ ⟨⟨?_, by omega, by omega, ?_⟩, ?_, fun j h4 => ?_, fun j h4 => ?_⟩
  · simp (disch := omega) only [wordAt_other, wordAt_extend, h.free.ptr]
  · simp (disch := omega) only [wordAt_other, wordAt_extend, h.free.zero]
  · refine h.same.trans ?_
    same_mem
  · by_cases e : j = i
    · subst e; simp (disch := omega) only [wordAt_same, Nat.lt_irrefl, ↓reduceIte]
    · simp (disch := omega) only [wordAt_other, wordAt_extend, h.places j h4, e, ↓reduceIte]
  · simp (disch := omega) only [wordAt_other, wordAt_extend, h.left j h4]

/-- The account's place: the balance there is credited. -/
theorem credit_place {i a : Nat} (hl : 128 ≤ f) (hf : f + 384 < 2 ^ 64) (hi : i < 4)
    (hc : Four m f cr) (bc : ∀ i < 4, cr i < 2 ^ 256) (bl : ∀ i < 4, l i < 2 ^ 256)
    (h0 : ¬ l (firstPlace acc i) + cr i < 2 ^ 256 → ∀ M, Paying m M f (fun j => if j ≤ i then firstPlace acc j else 0) l →
      Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (hQ : l (firstPlace acc i) + cr i < 2 ^ 256 → ∀ M, Paying m M f (fun j => if j ≤ i then firstPlace acc j else 0)
        (Function.update l (firstPlace acc i) (l (firstPlace acc i) + cr i)) →
      Enter prog ctx 212 ⟨C.toU256 :: f.toU256 :: (i + 1).toU256 :: (f + 128).toU256 :: (f + 256).toU256 :: g.toU256 ::
        n.toU256 :: ret :: s, M⟩ Q) (he : acc i = acc a) (hj : ∀ j < a, acc j ≠ acc i)
    (h : Paying m M f (fun j => if j < i then firstPlace acc j else if j = i then a else 0) l) :
    Enter prog ctx 191 ⟨(f + 128).toU256 :: i.toU256 :: Nat.toU256 11061 :: Nat.toU256 11068 :: i.toU256 :: f.toU256 ::
      C.toU256 :: (f + 128).toU256 :: (f + 256).toU256 :: g.toU256 :: n.toU256 :: ret :: s, M⟩ (Then prog ctx t_2b35_c211 Q) := by
  obtain rfl := firstPlace_eq he.symm hj
  have hp : (fun j => if j < i then firstPlace acc j else if j = i then firstPlace acc i else 0) =
      fun j => if j ≤ i then firstPlace acc j else 0 := by
    funext j
    by_cases h1 : j < i
    · simp only [h1, Nat.le_of_lt h1, ↓reduceIte]
    · by_cases h2 : j = i
      · subst h2; simp only [Nat.lt_irrefl, Nat.le_refl, ↓reduceIte]
      · simp only [h1, h2, show ¬ j ≤ i by omega, ↓reduceIte]
  rw [hp] at h
  have h4 := firstPlace_le acc i
  have e1 : M.wordAt (f + 128 + 32 * i) = (firstPlace acc i).toU256 := by
    rw [h.places i (by omega)]; simp only [Nat.le_refl, ↓reduceIte]
  have e2 := h.left (firstPlace acc i) (by omega)
  have e3 : M.wordAt (f + 32 * i) = (cr i).toU256 := by
    exact (h.same.wordAt (by omega) (by omega)).trans (hc _ (by omega))
  have c1 := bl (firstPlace acc i) (by omega)
  have c2 := bc i (by omega)
  steps_mem [place4_enter, e1, e2, e3, yes_wraps, yes_eq_zero, not_not]
  generalize firstPlace acc i = a at *
  by_cases hs : l a + cr i < 2 ^ 256
  · rw [ite_eq_left hs]
    steps_mem [sum_enter hs, place4_enter, e1, next_enter]
    refine hQ hs _ ⟨⟨?_, by omega, by omega, ?_⟩, ?_, fun j h5 => ?_, fun j h5 => ?_⟩
    · simp (disch := omega) only [wordAt_other, wordAt_extend, h.free.ptr]
    · simp (disch := omega) only [wordAt_other, wordAt_extend, h.free.zero]
    · refine h.same.trans ?_
      same_mem
    · simp (disch := omega) only [wordAt_other, wordAt_extend, h.places j h5]
    · by_cases e : j = a
      · subst e; simp (disch := omega) only [wordAt_same, Function.update_self]
      · simp (disch := omega) only [wordAt_other, wordAt_extend, h.left j h5, Function.update_of_ne e]
  · rw [ite_eq_right hs]
    exact h0 hs _ (by (repeat refine Paying.extend ?_); exact h)

set_option hygiene false in
/-- A turn of the search: the two accounts are read, and compared. -/
local macro "search_turn" : tactic => `(tactic| (
  have at_find {q : St} : Ends prog ctx t_2abb_c211 q Q ↔ Enter prog ctx 211 q Q :=
    (Enter.of (show prog[211]? = some t_2abb_c211 from rfl)).symm
  obtain ⟨q1, a1, a2, a3, a4⟩ := hC.cell a (by omega)
  obtain ⟨q2, b1, b2, b3, b4⟩ := hC.cell i hi
  have w {j : Nat} (h2 : 96 ≤ j) (h3 : j + 32 ≤ f + 128) : M.wordAt j = m.wordAt j :=
    h.same.wordAt h2 (by omega)
  have e1 : M.wordAt (f + 128 + 32 * i) = a.toU256 := by
    rw [h.places i (by omega)]; simp only [Nat.lt_irrefl, ↓reduceIte]
  have it {M : Memory} {j : Nat} {r : U256} {s' : List U256} {Q' : Res → Prop} (hM : M.wordAt C = N.toU256) (hj : j < N) :=
    item_enter (ctx := ctx) (ret := r) (s := s') (Q := Q') (show C + 32 + 32 * N < 2 ^ 64 by omega) hj hM
  have wN : M.wordAt C = N.toU256 := (w (by omega) (by omega)).trans hN
  have s1 := hC.small a (by omega)
  have s2 := hC.small i hi
  rw [code 211]
  steps_mem [place4_enter, e1, yes_gt, yes_not, yes_eq_zero, show ¬ a + 1 < a by omega, not_false_eq_true]
  rw [it (by rw [wordAt_extend, wN]) (by omega)]
  steps_mem [w, show C + 32 + 32 * (a + 1) = C + 64 + 32 * a by omega, a1, yes_gt, yes_eq_zero,
    show ¬ i + 1 < i by omega, not_false_eq_true]
  rw [it (by simp only [wordAt_extend, wN]) (by omega)]
  steps_mem [w, show C + 32 + 32 * (i + 1) = C + 64 + 32 * i by omega, b1, a4, b4, yes_eq, yes_eq_zero, ↓at_find]))

/-- One turn of the loop over the receivers: the place where the account first stands is found, and the
balance there is credited. -/
theorem credit_loop {i : Nat} (hf : f + 384 < 2 ^ 64) (hC : Payees m f C n acc) (hn : n < 4) (hi : i ≤ n) (h1 : 1 ≤ i)
    (hc : Four m f cr) (bc : ∀ i < 4, cr i < 2 ^ 256) (bl : ∀ i < 4, l i < 2 ^ 256)
    (h0 : ¬ l (firstPlace acc i) + cr i < 2 ^ 256 → ∀ M, Paying m M f (fun j => if j ≤ i then firstPlace acc j else 0) l →
      Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (hQ : l (firstPlace acc i) + cr i < 2 ^ 256 → ∀ M, Paying m M f (fun j => if j ≤ i then firstPlace acc j else 0)
        (Function.update l (firstPlace acc i) (l (firstPlace acc i) + cr i)) →
      Enter prog ctx 212 ⟨C.toU256 :: f.toU256 :: (i + 1).toU256 :: (f + 128).toU256 :: (f + 256).toU256 :: g.toU256 ::
        n.toU256 :: ret :: s, M⟩ Q) :
    ∀ (k a : Nat) (M : Memory), a + k = i → (∀ j < a, acc j ≠ acc i) →
      Paying m M f (fun j => if j < i then firstPlace acc j else if j = i then a else 0) l →
      Enter prog ctx 211 ⟨g.toU256 :: n.toU256 :: C.toU256 :: f.toU256 :: ret :: (f + 256).toU256 :: i.toU256 ::
        (f + 128).toU256 :: s, M⟩ Q := by
  obtain ⟨N, hN, hNn, hNf⟩ := hC.len
  have hC0 := hC.low
  intro k
  induction k with
  | zero =>
    intro a M ha hj h
    search_turn
    obtain rfl : a = i := by omega
    rw [ite_eq_right (not_not.2 rfl)]
    exact credit_place (by omega) hf (by omega) hc bc bl h0 hQ rfl hj (by (repeat refine Paying.extend ?_); exact h)
  | succ k ih =>
    intro a M ha hj h
    search_turn
    by_cases hc' : acc i = acc a
    · rw [ite_eq_right (not_not.2 hc')]
      exact credit_place (by omega) hf (by omega) hc bc bl h0 hQ hc' hj (by (repeat refine Paying.extend ?_); exact h)
    · rw [ite_eq_left hc']
      refine pass_place hf (by omega) (by omega) (by (repeat refine Paying.extend ?_); exact h) fun M h => ih (a + 1) M (by omega) (fun j hj' => ?_) h
      by_cases e : j = a
      · subst e; exact fun e => hc' e.symm
      · exact hj j (by omega)

/-- What a payment that does not apply leaves. -/
theorem Paying.none (h : Paying m M f p l) (h288 : 160 ≤ g) (hg : g + 128 ≤ f) (hb : Four m g b)
    (hQ : Paid m f g b Q 0 s) : Q (.returned ⟨Nat.toU256 0 :: s, M⟩) :=
  hQ M _ h.free (by omega) (by omega) (fun i hi => (h.same.wordAt (by omega) (by omega)).trans (hb i hi))
    fun a k h1 h2 _ => h.same.part (by omega) (by omega)

/-- Credits leave numbers that fit a word. -/
theorem update_fits (bl : ∀ i < 4, l i < 2 ^ 256) {a v : Nat} (hv : v < 2 ^ 256) :
    ∀ i < 4, Function.update l a v i < 2 ^ 256 := by
  intro i hi
  by_cases h : i = a
  · subst h; rwa [Function.update_self]
  · rw [Function.update_of_ne h]; exact bl i hi

/-- **The loop over the receivers**, and then the one that stores the balances. -/
theorem receivers_loop (hf : f + 384 < 2 ^ 64) (h288 : 160 ≤ g) (hg : g + 128 ≤ f) (hC : Payees m f C n acc)
    (hn : n < 4) (hc : Four m f cr) (bc : ∀ i < 4, cr i < 2 ^ 256) (hb : Four m g b) :
    ∀ (k i : Nat) (l : Nat → Nat) (M : Memory), i + k = n + 1 → 1 ≤ i → (∀ i < 4, l i < 2 ^ 256) →
      Paying m M f (fun j => if j < i then firstPlace acc j else 0) l →
      (∀ l', creditsTo acc cr k i l = some l' →
        Paid m f g (fun i => if i ≤ n then l' (firstPlace acc i) else b i) Q 1 s) →
      (creditsTo acc cr k i l = none → Paid m f g b Q 0 s) →
      Enter prog ctx 212 ⟨C.toU256 :: f.toU256 :: i.toU256 :: (f + 128).toU256 :: (f + 256).toU256 :: g.toU256 ::
        n.toU256 :: ret :: s, M⟩ Q := by
  have at_store {q : St} : Ends prog ctx t_2a73_c212 q Q ↔ Enter prog ctx 210 q Q :=
    (Enter.of (show prog[210]? = some t_2a73_c212 from rfl)).symm
  have at_find {q : St} : Ends prog ctx t_2abb_c212 q Q ↔ Enter prog ctx 211 q Q :=
    (Enter.of (show prog[211]? = some t_2abb_c212 from rfl)).symm
  intro k
  induction k with
  | zero =>
    intro i l M hi h1 bl h hQ _
    obtain rfl : i = n + 1 := by omega
    rw [code 212]
    steps_mem [yes_gt, yes_not, yes_eq_zero, show ¬ ¬ n < n + 1 by omega, ↓at_store]
    refine store_loop hf h288 hg hn (p := fun j => if j < n + 1 then firstPlace acc j else 0) (l := l)
      (fun i hi => by simp only [show i < n + 1 by omega, ↓reduceIte]) (hQ l rfl) (n + 1) 0 M (by omega) h.free h.places h.left
      (fun j hj => ?_) fun a k h1 h2 _ => h.same.part (by omega) (by omega)
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact (h.same.wordAt (by omega) (by omega)).trans (hb j hj)
  | succ k ih =>
    intro i l M hi h1 bl h hQ h0
    rw [code 212]
    steps_mem [yes_gt, yes_not, yes_eq_zero, show ¬ n < i by omega, not_not, ↓at_find]
    have hp1 : (fun j => if j ≤ i then firstPlace acc j else 0) = fun j => if j < i + 1 then firstPlace acc j else 0 := by
      funext j; simp only [Nat.lt_succ_iff]
    refine credit_loop (l := l) hf hC hn (by omega) h1 hc bc bl (fun hs M h => ?_) (fun hs M h => ?_) i 0 M (by omega)
      (fun j hj => absurd hj (Nat.not_lt_zero j)) ?_
    · exact h.none h288 hg hb (h0 (by rw [creditsTo, ite_eq_right hs]))
    · rw [hp1] at h
      refine ih (i + 1) _ M (by omega) (by omega) (update_fits bl hs) h (fun l' e => hQ l' ?_) fun e => h0 ?_
      all_goals rwa [creditsTo, ite_eq_left hs]
    · have : (fun j => if j < i then firstPlace acc j else if j = i then 0 else 0) =
          fun j => if j < i then firstPlace acc j else 0 := by funext j; simp only [ite_self]
      rw [this]; exact h

/-- **The loop over the debits**, and all that follows it. -/
theorem debits_loop (hf : f + 384 < 2 ^ 64) (h288 : 160 ≤ g) (hg : g + 128 ≤ f) (hC : Payees m f C n acc)
    (hn : n < 4) (hc : Four m f cr) (bc : ∀ i < 4, cr i < 2 ^ 256) (hb : Four m g b) (bb : ∀ i < 4, b i < 2 ^ 256)
    (hl : ctx.calldata.length < 2 ^ 256) (hQ : ∀ v, paidOut n acc cr b = v → Paid m f g v.2 Q v.1 s) :
    ∀ (k i rest : Nat) (M : Memory), i + k = n + 1 → 1 ≤ i → rest < 2 ^ 256 → Grown m M (f + 128) (f + 128) →
      debitsOf cr k i rest = debitsOf cr n 1 (b 0) →
      Enter prog ctx 214 ⟨i.toU256 :: f.toU256 :: C.toU256 :: rest.toU256 :: Nat.toU256 128 :: g.toU256 :: n.toU256 ::
        ret :: s, M⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_2a66_c214 q Q ↔ Enter prog ctx 212 q Q :=
    (Enter.of (show prog[212]? = some t_2a66_c214 from rfl)).symm
  intro k
  induction k with
  | zero =>
    intro i rest M hi h1 br h he
    obtain rfl : i = n + 1 := by omega
    rw [code 214]
    have ptr : M.wordAt 64 = (f + 128).toU256 := h.free.ptr
    have hr {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
      room_enter (ctx := ctx) (m := M) (n := 128) (ret := r) (s := s') (Q := Q') (p := f + 128) (by omega)
    have ok := room_ok (f := f + 256) (n := 128) (by omega)
    steps_mem [yes_gt, yes_not, yes_eq_zero, show n < n + 1 by omega, not_true_eq_false, not_false_eq_true, ptr, hr,
      wordAt_copied, ok, ↓at_loop]
    have gb {i : Nat} (hi : i < 4) : M.wordAt (g + 32 * i) = (b i).toU256 :=
      (h.same.wordAt (by omega) (by omega)).trans (hb i hi)
    have g1 : M.wordAt (g + 32) = _ := gb (i := 1) (by omega)
    have g2 : M.wordAt (g + 64) = _ := gb (i := 2) (by omega)
    have g3 : M.wordAt (g + 96) = _ := gb (i := 3) (by omega)
    rw [g1, g2, g3]
    have hv := hQ _ rfl
    rw [paidOut, ← he, debitsOf, Option.bind_some] at hv
    refine receivers_loop hf h288 hg hC hn hc bc hb n 1 (Function.update b 0 rest) _ (by omega) (Nat.le_refl _)
      (update_fits bb br) ⟨⟨?_, by omega, by omega, ?_⟩, ?_, fun j hj => ?_, fun j hj => ?_⟩
      (fun l' e => by rw [e] at hv; exact hv)
      (fun e => by rw [e] at hv; exact hv)
    · simp (disch := omega) only [wordAt_other, wordAt_extend, wordAt_same]
    · simp (disch := omega) only [wordAt_other, wordAt_extend, wordAt_copied, h.free.zero]
    · refine (h.same.part (b := 96) (k := f + 32) (by omega) (by omega)).trans ?_
      same_mem
    · have : (if j < 1 then firstPlace acc j else 0) = 0 := by
        have := firstPlace_le acc j
        split <;> omega
      rw [this]
      simp (disch := omega) only [wordAt_other, wordAt_extend, wordAt_zeroed]; rfl
    · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      all_goals simp (disch := omega) only [wordAt_other, wordAt_extend, wordAt_same, Function.update_self,
        Function.update_of_ne, Nat.reduceMul, Nat.add_zero]
  | succ k ih =>
    intro i rest M hi h1 br h he
    have e : M.wordAt (f + 32 * i) = (cr i).toU256 := (h.same.wordAt (by omega) (by omega)).trans (hc _ (by omega))
    have c := bc i (by omega)
    rw [code 214]
    steps_mem [yes_gt, yes_not, yes_eq_zero, show ¬ n < i by omega, not_not, place4_enter, e]
    rw [debitsOf] at he
    by_cases hs : rest < cr i
    · rw [ite_eq_right (not_not.2 hs)]
      rw [ite_eq_left hs] at he
      have := hQ (0, b) (by rw [paidOut, ← he]; rfl)
      refine this _ (f + 128) h.free.extend.free (by omega) (by omega) (fun i hi => ?_) fun a k h1 h2 _ => ?_
      · rw [wordAt_extend]; exact (h.same.wordAt (by omega) (by omega)).trans (hb i hi)
      · exact (h.same.part (by omega) (by omega)).trans Same.extend
    · rw [ite_eq_left hs]
      rw [ite_eq_right hs] at he
      steps_mem [less_enter (Nat.not_lt.1 hs) br, next_enter]
      exact ih (i + 1) _ _ (by omega) (by omega) (by omega) h.extend.extend he

/-- **The payment itself**, once the credits are known. -/
theorem paying_enter (hf : f + 384 < 2 ^ 64) (h288 : 160 ≤ g) (hg : g + 128 ≤ f) (hC : Payees m f C n acc)
    (hn : n < 4) (hc : Four m f cr) (bc : ∀ i < 4, cr i < 2 ^ 256) (hb : Four m g b) (bb : ∀ i < 4, b i < 2 ^ 256)
    (hl : ctx.calldata.length < 2 ^ 256) (hF : Free m (f + 128))
    (hQ : Paid m f g (paidOut n acc cr b).2 Q (paidOut n acc cr b).1 s) :
    Enter prog ctx 67 ⟨C.toU256 :: f.toU256 :: Nat.toU256 128 :: g.toU256 :: n.toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_2a0c_c67 q Q ↔ Enter prog ctx 214 q Q :=
    (Enter.of (show prog[214]? = some t_2a0c_c67 from rfl)).symm
  have g0 : m.wordAt g = (b 0).toU256 := hb 0 (by omega)
  rw [code 67]
  steps_mem [g0, ↓at_loop]
  exact debits_loop hf h288 hg hC hn hc bc hb bb hl (fun v e => by subst e; exact hQ) n 1 (b 0) _ (by omega)
    (Nat.le_refl _) (bb 0 (by omega)) ⟨hF.extend.free, Nat.le_refl _, Same.extend⟩ rfl

/-- **The credits**, one after another, from the second place of four on. -/
def credits (cs : List Nat) (i : Nat) : Nat := (0 :: cs).getD i 0

/-- **The payment**, once the credits are written behind what was in use. -/
theorem pay_from {cs : List Nat} (h1 : Grown m M f (f + 128)) (hf : f + 384 < 2 ^ 64) (h288 : 160 ≤ g) (hg : g + 128 ≤ f)
    (hC : Payees m f C cs.length acc) (hn : cs.length < 4) (hc : Four M f (credits cs))
    (bc : ∀ c ∈ cs, c < 2 ^ 256) (hb : Four m g b) (bb : ∀ i < 4, b i < 2 ^ 256) (hl : ctx.calldata.length < 2 ^ 256)
    (hQ : Paid m f g (paidOut cs.length acc (credits cs) b).2 Q (paidOut cs.length acc (credits cs) b).1 s) :
    Enter prog ctx 67 ⟨C.toU256 :: f.toU256 :: Nat.toU256 128 :: g.toU256 :: cs.length.toU256 :: ret :: s, M⟩ Q := by
  obtain ⟨N, a1, a2, a3⟩ := hC.len
  have a4 := hC.low
  have hC' : Payees M f C cs.length acc := by
    refine ⟨⟨N, (h1.same.wordAt (by omega) (by omega)).trans a1, a2, a3⟩, a4, fun i hi => ?_, hC.small⟩
    obtain ⟨q, a, b, c, e⟩ := hC.cell i hi
    exact ⟨q, (h1.same.wordAt (by omega) (by omega)).trans a, b, c, (h1.same.wordAt (by omega) (by omega)).trans e⟩
  refine paying_enter hf h288 hg hC' hn hc (fun i _ => ?_) (fun i hi => (h1.same.wordAt (by omega) (by omega)).trans (hb i hi))
    bb hl h1.free fun M' f' a b c d e => hQ M' f' a b c d fun a k h2 h3 h4 =>
      (h1.same.part (by omega) (by omega)).trans (e a k h2 h3 h4)
  match i with
  | 0 => exact Nat.two_pow_pos 256
  | i + 1 =>
    show cs.getD i 0 < 2 ^ 256
    rw [List.getD_eq_getElem?_getD]
    cases h : cs[i]? with
    | none => exact Nat.two_pow_pos 256
    | some c => exact bc c (List.mem_of_getElem? h)

/-- **`openPool`, `setPlace` and `accept`** pay nobody. -/
theorem payOut_none {k : Nat} (hk : k = 35 ∨ k = 36 ∨ k = 38) :
    Enter prog ctx 187 ⟨k.toU256 :: d :: xs.length.toU256 :: C.toU256 :: g.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨Nat.toU256 1 :: s, m⟩) := by
  rcases hk with rfl | rfl | rfl <;> steps_lit [code 187, code 65, code 66]

/-- Room for the four credits. -/
theorem credits_new (hF : Free m f) (hf : f + 384 < 2 ^ 64) :
    Grown m (((m.extend 64 32).write 64 (f + 128).toU256.toBytes).write f
      (ctx.calldata.sliceD ctx.calldata.length 128 0)) f (f + 128) ∧
    Four (((m.extend 64 32).write 64 (f + 128).toU256.toBytes).write f
      (ctx.calldata.sliceD ctx.calldata.length 128 0)) f fun _ => 0 := by
  have h0 := hF.low
  refine ⟨hF.grow (by omega) (by omega) ?_ ?_, fun i hi => ?_⟩
  · simp (disch := omega) only [wordAt_copied, wordAt_same]
  · same_mem
  · rw [wordAt_zeroed (by omega) (by omega)]; rfl

/-- A credit is written. -/
theorem credits_put {v : Nat → Nat} {i x : Nat} (hi : i < 4) (hf : 128 ≤ f) (h : Grown m M f (f + 128)) (hc : Four M f v) :
    Grown m (M.write (f + 32 * i) x.toU256.toBytes) f (f + 128) ∧
    Four (M.write (f + 32 * i) x.toU256.toBytes) f (Function.update v i x) := by
  refine ⟨⟨⟨?_, h.free.low, h.free.top, ?_⟩, h.le, ?_⟩, fun j hj => ?_⟩
  · rw [wordAt_other (by omega)]; exact h.free.ptr
  · rw [wordAt_other (by omega)]; exact h.free.zero
  · refine h.same.trans ?_
    same_mem
  · by_cases e : j = i
    · subst e; rw [wordAt_same rfl, Function.update_self]
    · rw [wordAt_other (by omega), Function.update_of_ne e]; exact hc j hj

section One

variable {amt : Nat}

/-- One credit. -/
theorem credits_one : Function.update (fun _ => 0) 1 amt = credits [amt] := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | i + 2 => rfl

/-- **An offer, a ballot and an appeal** pay one receiver. -/
theorem payOut_one {k o : Nat} (hk : (k = 39 ∧ o = 101) ∨ (k = 40 ∧ o = 90) ∨ (k = 41 ∧ o = 27)) (h : BytesIn ctx d xs)
    (hx : Has xs o (encodeAmount amt)) (ha : amt < 2 ^ 256) (hF : Free m f)
    (hf : f + 384 < 2 ^ 64) (h288 : 160 ≤ g) (hg : g + 128 ≤ f)
    (hC : Payees m f C 1 acc) (hb : Four m g b) (bb : ∀ i < 4, b i < 2 ^ 256) (hl : ctx.calldata.length < 2 ^ 256)
    (hQ : Paid m f g (paidOut 1 acc (credits [amt]) b).2 Q (paidOut 1 acc (credits [amt]) b).1 s) :
    Enter prog ctx 187 ⟨k.toU256 :: d :: xs.length.toU256 :: C.toU256 :: g.toU256 :: ret :: s, m⟩ Q := by
  have hr {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 128) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  obtain ⟨g1, c1⟩ := credits_new (ctx := ctx) hF hf
  obtain ⟨g2, c2⟩ := credits_put (i := 1) (x := amt) (by omega) (by omega) g1 c1
  rw [credits_one] at c2
  have fin := pay_from (cs := [amt]) (ret := ret) g2 hf h288 hg hC (by simp only [List.length_cons, List.length_nil]; omega) c2 (by simpa using ha) hb bb hl hQ
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    steps_mem [code 187, code 65, code 66, code 209, hF.ptr, hr, readAmount_enter h hx ha]
    exact fin

/-- **A deal's opening**: the payer pays the court. -/
theorem payOut_open {res amount minPay : Nat} (h : BytesIn ctx d xs)
    (h1 : Has xs 50 (Encodable.encode (T := Nat) res)) (b1 : res < 2 ^ 64)
    (h2 : Has xs 95 (encodeAmount amount)) (b2 : amount < LegalKernel.Swaps.sizeLimit)
    (h3 : Has xs 170 (encodeAmount minPay)) (b3 : minPay < LegalKernel.Swaps.sizeLimit) (hF : Free m f)
    (hf : f + 384 < 2 ^ 64) (h288 : 160 ≤ g) (hg : g + 128 ≤ f)
    (hC : Payees m f C 1 acc) (hb : Four m g b) (bb : ∀ i < 4, b i < 2 ^ 256) (hl : ctx.calldata.length < 2 ^ 256)
    (hQ : Paid m f g (paidOut 1 acc (credits [amount + 3 * max minPay (amount / 30)]) b).2 Q
      (paidOut 1 acc (credits [amount + 3 * max minPay (amount / 30)]) b).1 s) :
    Enter prog ctx 187 ⟨Nat.toU256 37 :: d :: xs.length.toU256 :: C.toU256 :: g.toU256 :: ret :: s, m⟩ Q := by
  have hr {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 128) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  obtain ⟨g1, c1⟩ := credits_new (ctx := ctx) hF hf
  obtain ⟨g2, c2⟩ := credits_put (i := 1) (x := amount + 3 * max minPay (amount / 30)) (by omega) (by omega) g1 c1
  rw [credits_one] at c2
  have fin := pay_from (cs := [amount + 3 * max minPay (amount / 30)]) (ret := ret) g2 hf h288 hg hC (by simp only [List.length_cons, List.length_nil]; omega) c2
    (by have b2' : amount < 2 ^ 112 := b2
        have b3' : minPay < 2 ^ 112 := b3
        simp only [List.mem_singleton, forall_eq]; omega) hb bb hl hQ
  have hs := h.short
  have hh := h.high
  have hl3 := (gather_amount h h3 (Nat.lt_trans b3 (by decide))).2.2
  have hgt : (Nat.toU256 9).gtCheck xs.length.toU256 = 0 :=
    U256.gtCheck_eq_zero_of_toNat_le (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  have hsub : ~~~ Nat.toU256 8 + xs.length.toU256 = (xs.drop 9).length.toU256 := eq_word (by
    rw [show ~~~ Nat.toU256 8 = Nat.toU256 (2 ^ 256 - 9) by decide +kernel, U256.toNat_add,
      toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq, List.length_drop]; omega)
  have hd : Nat.toU256 9 + d = d + Nat.toU256 9 :=
    U256.toNat_inj _ _ (by rw [U256.toNat_add, U256.toNat_add, Nat.add_comm])
  have ho {M : Memory} {ret' : U256} {s' : List U256} {Q' : Res → Prop} :=
    opening_enter (ctx := ctx) (m := M) (ret := ret') (s := s') (Q := Q') (h.drop (o := 9) (by omega)) (Has.drop (o := 9) h1) b1
    (Has.drop (o := 9) h2) b2 (Has.drop (o := 9) h3) b3
  have at_pay {q : St} : Ends prog ctx t_2a06_c67 q Q ↔ Enter prog ctx 67 q Q :=
    (Enter.of (show prog[67]? = some t_2a06_c67 from rfl)).symm
  steps_mem [code 187, code 65, code 66, hF.ptr, hr, hgt, hsub, hd, ho, ↓at_pay]
  exact fin

end One

/-- **A deal's closing** pays the payee, the payer and the court's pool. -/
theorem payOut_close {x y z : Nat} (h : BytesIn ctx d xs) (h1 : Has xs 45 (encodeAmount x)) (b1 : x < 2 ^ 256)
    (h2 : Has xs 78 (encodeAmount y)) (b2 : y < 2 ^ 256) (h3 : Has xs 111 (encodeAmount z)) (b3 : z < 2 ^ 256)
    (hF : Free m f) (hf : f + 384 < 2 ^ 64) (h288 : 160 ≤ g) (hg : g + 128 ≤ f)
    (hC : Payees m f C 3 acc) (hb : Four m g b) (bb : ∀ i < 4, b i < 2 ^ 256) (hl : ctx.calldata.length < 2 ^ 256)
    (hQ : Paid m f g (paidOut 3 acc (credits [x, y, z]) b).2 Q (paidOut 3 acc (credits [x, y, z]) b).1 s) :
    Enter prog ctx 187 ⟨Nat.toU256 42 :: d :: xs.length.toU256 :: C.toU256 :: g.toU256 :: ret :: s, m⟩ Q := by
  have hr {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 128) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  obtain ⟨g1, c1⟩ := credits_new (ctx := ctx) hF hf
  obtain ⟨g2, c2⟩ := credits_put (i := 1) (x := x) (by omega) (by omega) g1 c1
  obtain ⟨g3, c3⟩ := credits_put (i := 2) (x := y) (by omega) (by omega) g2 c2
  obtain ⟨g4, c4⟩ := credits_put (i := 3) (x := z) (by omega) (by omega) g3 c3
  have e : Function.update (Function.update (Function.update (fun _ => 0) 1 x) 2 y) 3 z = credits [x, y, z] := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | i + 4 => rfl
  rw [e] at c4
  have fin := pay_from (cs := [x, y, z]) (ret := ret) g4 hf h288 hg hC (by simp only [List.length_cons, List.length_nil]; omega) c4
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨b1, b2, b3⟩) hb bb hl hQ
  have z0 : Nat.toU256 0 - Nat.toU256 33 * Nat.toU256 0 / Nat.toU256 33 = 0 := by decide +kernel
  have z1 : Nat.toU256 1 - Nat.toU256 33 * Nat.toU256 1 / Nat.toU256 33 = 0 := by decide +kernel
  have z2 : Nat.toU256 2 - Nat.toU256 33 * Nat.toU256 2 / Nat.toU256 33 = 0 := by decide +kernel
  have p0 : Nat.toU256 45 + Nat.toU256 33 * Nat.toU256 0 = Nat.toU256 45 := by decide +kernel
  have p1 : Nat.toU256 45 + Nat.toU256 33 * Nat.toU256 1 = Nat.toU256 78 := by decide +kernel
  have p2 : Nat.toU256 45 + Nat.toU256 33 * Nat.toU256 2 = Nat.toU256 111 := by decide +kernel
  steps_mem [code 187, code 65, code 66, code 208, hF.ptr, hr, readAmount_enter h h1 b1, readAmount_enter h h2 b2,
    readAmount_enter h h3 b3, place4_enter, z0, z1, z2, p0, p1, p2, lit_gt]
  exact fin

end Knomosis.StepVMRoot
