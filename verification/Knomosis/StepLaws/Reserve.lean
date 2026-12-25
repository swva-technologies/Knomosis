-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.Made

/-! # What the reserve held -/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {k n signer pos : Nat} {xs : Bytes}
  {cs : Nat → Raw × Bytes}

/-- Cell `i` is the reserve's balance of resource `r`. -/
def Reserved (cs : Nat → Raw × Bytes) (r i : Nat) : Prop :=
  (cs i).1.1.toNat = 0 ∧ (cs i).1.2.1 = r.toU256 ∧ (cs i).1.2.2 = Nat.toU256 3

/-- **The search** for the reserve's balance, from cell `i`. -/
theorem search_enter {r l : Nat} (h : Question ctx k xs signer pos cs n) (hl : l = xs.length) (hn : n ≤ 64)
    (hj : ∀ i < n, (cs i).1.1.toNat < 256) (no : (∀ i < n, ¬ Reserved cs r i) → Q (.returned ⟨~~~ Nat.toU256 0 :: s, m⟩))
    (yes : ∀ j < n, Reserved cs r j → (∀ i < j, ¬ Reserved cs r i) → Q (.returned ⟨j.toU256 :: s, m⟩)) :
    ∀ d i, d + i = n → (∀ j < i, ¬ Reserved cs r j) →
      Enter prog ctx 125 ⟨i.toU256 :: (cellsAt l).toU256 :: r.toU256 :: n.toU256 :: ret :: s, m⟩ Q := by
  subst hl
  have hs := h.short
  intro d
  induction d with
  | zero =>
    intro i hd hi
    obtain rfl : i = n := by omega
    steps_mem [code 125]
    rw [ite_eq_left (by rw [ite_eq_right (Nat.lt_irrefl _)]; decide)]
    exact no hi
  | succ d ih =>
    intro i hd hi
    have hin : i < n := by omega
    have hhigh := h.high i hin
    have kind {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := byte_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
      ((h.cellKind i hin).trans (toU256_toNat _).symm) (by omega) (hj i hin)
    have kA : wordOf ctx (cellPlace xs.length cs n i + 32) = _ := h.keyA i hin
    have kB : wordOf ctx (cellPlace xs.length cs n i + 64) = _ := h.keyB i hin
    have nx {r' : U256} {s' : List U256} {Q' : Res → Prop} := next_enter (ctx := ctx) (m := m) (ret := r') (s := s') (Q := Q') (i := i) (by omega)
    steps [code 125]
    rw [ite_eq_right (by rw [lt_zero (by omega) (by omega)]; omega)]
    steps_mem [h.opened hin, kind, kind_byte' (hj i hin), kA, kB, nx]
    rw [Nat.add_comm 1 i]
    have z0 : Nat.toU256 0 = (0 : U256) := by decide +kernel
    have next (hr : ¬ Reserved cs r i) := ih (i + 1) (by omega) fun j hj' => (Nat.lt_succ_iff_lt_or_eq.1 hj').elim (hi j) fun e => e ▸ hr
    have other {a b : U256} (hab : a ≠ b) : a.eqCheck b = 0 := U256.eqCheck_eq_zero_iff.2 hab
    have same {a : U256} : ¬ a.eqCheck a = 0 := fun e => U256.eqCheck_eq_zero_iff.1 e rfl
    by_cases h0 : (cs i).1.1.toNat = 0
    · simp only [h0, z0, ite_eq_right same]
      by_cases h1 : (cs i).1.2.1 = r.toU256
      · by_cases h2 : (cs i).1.2.2 = Nat.toU256 3
        · steps_mem [code 70, code 71, h.opened hin, kB, nx, h1, h2, ite_eq_right same]
          exact yes i hin ⟨h0, h1, h2⟩ hi
        · steps_mem [code 70, code 71, h.opened hin, kB, nx, h1, other h2, ite_eq_right same, ite_true]
          rw [Nat.add_comm 1 i]
          exact next fun h => h2 h.2.2
      · steps_mem [code 70, code 71, h.opened hin, kB, nx, other h1, ite_true]
        rw [Nat.add_comm 1 i]
        exact next fun h => h1 h.2.1
    · have hk : (cs i).1.1.toNat.toU256.eqCheck 0 = 0 :=
        other fun e => h0 (by rw [toU256_toNat] at e; rw [e]; rfl)
      rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk]
      exact next fun h => h0 h.1

/-- **The search** from the first cell. -/
theorem found_enter {r l : Nat} (h : Question ctx k xs signer pos cs n) (hl : l = xs.length) (hn : n ≤ 64)
    (hj : ∀ i < n, (cs i).1.1.toNat < 256) (no : (∀ i < n, ¬ Reserved cs r i) → Q (.returned ⟨~~~ Nat.toU256 0 :: s, m⟩))
    (yes : ∀ j < n, Reserved cs r j → (∀ i < j, ¬ Reserved cs r i) → Q (.returned ⟨j.toU256 :: s, m⟩)) :
    Enter prog ctx 121 ⟨(cellsAt l).toU256 :: n.toU256 :: r.toU256 :: ret :: s, m⟩ Q := by
  have at125 {q : St} : Ends prog ctx t_242f_c121 q Q ↔ Enter prog ctx 125 q Q := (code 125).symm
  refine (code 121).2 ?_
  steps [↓at125]
  exact search_enter h hl hn hj no yes n 0 (by omega) fun j hj => absurd hj (by omega)

/-- The reserve held `x` of resource `r`, by the first cell that says so. -/
def Owns (cs : Nat → Raw × Bytes) (n r x : Nat) : Prop :=
  ∃ j < n, Reserved cs r j ∧ (∀ i < j, ¬ Reserved cs r i) ∧ amountOf (cs j).2 = some x

/-- The first cell is one cell. -/
theorem Owns.unique {r x y : Nat} (h : Owns cs n r x) (h' : Owns cs n r y) : x = y := by
  obtain ⟨i, -, h1, h2, h3⟩ := h
  obtain ⟨j, -, h1', h2', h3'⟩ := h'
  obtain rfl : i = j := by
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd h1 (h2' _ h)
    · exact h
    · exact absurd h1' (h2 _ h)
  exact Option.some.inj (h3.symm.trans h3')

/-- Memory that has grown, then changed only past what is in use. -/
theorem grown_after {M : Memory} {f f' : Nat} (hf : Free m f) (g : Grown m m' f f') (hs : Same m' M 0 f') : Grown m M f f' := by
  have := g.free.low; have := g.le; have := hf.low
  exact ⟨⟨(hs.wordAt (by omega) (by omega)).trans g.free.ptr, g.free.low, g.free.top, (hs.wordAt (by omega) (by omega)).trans g.free.zero⟩,
    g.le, g.same.trans (hs.part (by omega) (by omega))⟩

/-- **`_less`** of a word from another. -/
theorem less_words {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (h : y ≤ x) :
    Enter prog ctx 116 ⟨x.toU256 :: y.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(x - y).toU256 :: s, m⟩) := by
  have e : x.toU256 - y.toU256 = (x - y).toU256 := eq_word (by
    rw [U256.toNat_sub, toNat_word hx, toNat_word hy, Nat.lowBits_eq]; omega)
  steps [code 116, e]
  rw [ite_eq_left (by rw [gt_zero (by omega) hx]; omega)]

/-- **The cell of the reserve's balance.** -/
theorem owned_enter {r x l : Nat} (h : Question ctx k xs signer pos cs n) (hl : l = xs.length) (hn : n ≤ 64)
    (hj : ∀ i < n, (cs i).1.1.toNat < 256) (ho : Owns cs n r x) (hQ : ∀ j < n, amountOf (cs j).2 = some x → Q (.returned ⟨j.toU256 :: s, m⟩)) :
    Enter prog ctx 121 ⟨(cellsAt l).toU256 :: n.toU256 :: r.toU256 :: ret :: s, m⟩ Q := by
  obtain ⟨j, h1, h2, h3, h4⟩ := ho
  refine found_enter h hl hn hj (fun hno => absurd h2 (hno j h1)) fun i hi hr hf => ?_
  obtain rfl : i = j := by
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd hr (h3 _ h)
    · exact h
    · exact absurd h2 (hf _ h)
  exact hQ i hi h4

end Knomosis.StepLaws
