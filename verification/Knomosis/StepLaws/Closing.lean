-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.Prices

/-!
Knomosis.StepLaws.Closing: how `KnomosisStepLaws` closes the pool's last
round (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws
open Knomosis.StepVMRoot hiding prog code
open LegalKernel.Encoding LegalKernel.Swaps

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f p r : Nat} {q : Pool}

/-- **The pool in memory** at `p`, its round at `r`, where free memory begins at `f`. -/
structure PoolAt (m : Memory) (f p r : Nat) (q : Pool) : Prop where
  /-- The pool. -/
  pool : Four m p q.number.toNat r q.owedX q.owedY
  /-- Its last round. -/
  last : Four m r q.round.x q.round.y q.round.tx q.round.ty
  /-- The pool is past the reserved words. -/
  low : 128 ≤ p
  /-- The round is after the pool. -/
  after : p + 128 ≤ r
  /-- Both are in use. -/
  high : r + 128 ≤ f

/-- The pool stays when memory does. -/
theorem PoolAt.same (h : PoolAt m f p r q) (hs : Same m m' p (f - p)) : PoolAt m' f p r q := by
  have := h.low; have := h.after; have := h.high
  exact ⟨h.pool.same (hs.part (by omega) (by omega)), h.last.same (hs.part (by omega) (by omega)), h.low, h.after, h.high⟩

/-- What a round is paid is a word. -/
theorem payment_lt {a num den : Nat} (ha : a < 2 ^ 112) (hn : num < 2 ^ 128) : a * num * paidBps / (den * bpsDenominator) < 2 ^ 254 := by
  have h1 : a * num < 2 ^ 240 := by
    rw [show 2 ^ 240 = 2 ^ 112 * 2 ^ 128 from rfl]; exact Nat.mul_lt_mul'' ha hn
  refine Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ?_
  simp only [paidBps]; omega

set_option maxRecDepth 4000 in
/-- **`_close`**, by its words. -/
theorem close_words {u x y tx ty ox oy : Nat} (hf : Free m f) (hff : f + 128 < 2 ^ 64) (hp : Four m p u r ox oy) (hr : Four m r x y tx ty)
    (h1 : 128 ≤ p) (h2 : p + 128 ≤ r) (h3 : r + 128 ≤ f) (bx : x < 2 ^ 112) (by' : y < 2 ^ 112) (btx : tx < 2 ^ 112) (bty : ty < 2 ^ 112)
    (box : ox < 2 ^ 256) (boy : oy < 2 ^ 256) {outX outY : Nat} (hX : outX = ty * (x + 2 * tx) * paidBps / ((y + 2 * ty) * bpsDenominator))
    (hY : outY = tx * (y + 2 * ty) * paidBps / ((x + 2 * tx) * bpsDenominator))
    (no : ¬ (ox + outX < 2 ^ 256 ∧ oy + outY < 2 ^ 256) → ∀ M, Like m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes : ox + outX < 2 ^ 256 → oy + outY < 2 ^ 256 → ∀ M, Free M (f + 128) → Four M p u f (ox + outX) (oy + outY) → Four M f 0 0 0 0 →
      Same m M 96 (p - 96) → Same m M (p + 128) (f - (p + 128)) → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 112 ⟨p.toU256 :: ret :: s, m⟩ Q := by
  have oX := payment_lt (a := ty) (num := x + 2 * tx) (den := y + 2 * ty) (by omega) (by omega)
  have oY := payment_lt (a := tx) (num := y + 2 * ty) (den := x + 2 * tx) (by omega) (by omega)
  rw [← hX] at oX
  rw [← hY] at oY
  steps_mem [code 112, hp.two, hr.four]
  refine price_enter hr.extend.extend (by omega) (by omega) (by omega) (by omega) (by omega) fun M1 l1 => ?_
  have k1 : Like m M1 := fun i a b => (l1 i a b).trans ((Same.extend.trans Same.extend) i a b)
  steps_mem [payment_enter (ctx := ctx) (show ty < 2 ^ 112 by omega) (show x + 2 * tx < 2 ^ 128 by omega) (show y + 2 * ty < 2 ^ 128 by omega),
    (hr.like k1 (by omega)).three, ← hX]
  refine price_enter (hr.like k1 (by omega)).extend (by omega) (by omega) (by omega) (by omega) (by omega) fun M2 l2 => ?_
  have k2 : Like m M2 := fun i a b => (l2 i a b).trans (k1.extend i a b)
  have p2 := hp.like k2 (by omega)
  steps_mem [payment_enter (ctx := ctx) (show tx < 2 ^ 112 by omega) (show y + 2 * ty < 2 ^ 128 by omega) (show x + 2 * tx < 2 ^ 128 by omega),
    p2.three, p2.four, ← hY, yes_wraps box (show outX < 2 ^ 256 by omega), yes_wraps boy (show outY < 2 ^ 256 by omega), yes_not, yes_eq_zero, not_not]
  by_cases hx : ox + outX < 2 ^ 256
  swap
  · rw [ite_eq_left hx, ite_eq_right hx]
    steps [code 22]
    exact no (fun h => hx h.1) _ k2.extend
  rw [ite_eq_right (not_not.2 hx)]
  refine (code 60).2 ?_
  by_cases hy : oy + outY < 2 ^ 256
  swap
  · steps [yes_eq_zero]
    rw [ite_eq_right (not_not.2 hy)]
    steps [code 22]
    exact no (fun h => hy h.2) _ k2.extend.extend
  have k3 : Like m ((M2.extend (p + 64) 32).extend (p + 96) 32) := k2.extend.extend
  generalize (M2.extend (p + 64) 32).extend (p + 96) 32 = M3 at *
  have p3 := hp.like k3 (by omega)
  have f3 := k3.free hf
  steps_mem [yes_eq_zero, not_not.2 hy, sum_enter hx, sum_enter hy, p3.four, f3.ptr, four_enter hff]
  rw [ite_eq_left not_false]
  clear no l1 l2 k1 k2 p2
  refine yes hx hy _ ⟨?_, by omega, hff, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ ((k3.part (by omega) (by omega)).trans ?_)
    ((k3.part (by omega) (by omega)).trans ?_)
  · simp (disch := omega) only [wordAt_other, wordAt_same]
  · simp (disch := omega) only [wordAt_other, wordAt_extend]; exact f3.zero
  · simp (disch := omega) only [wordAt_other, wordAt_extend]; exact p3.one
  all_goals first | simp (disch := omega) only [wordAt_other, wordAt_same, wordAt_extend] | unwritten

/-- **`_close`**: what the last round owes is owed, or a debt does not fit. -/
theorem close_enter (hf : Free m f) (hff : f + 128 < 2 ^ 64) (h : PoolAt m f p r q) (hq : Pool.fieldsBounded q)
    (no : ¬ q.close.fits → ∀ M, Like m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes : q.close.fits → ∀ M, Free M (f + 128) → PoolAt M (f + 128) p f q.close → Same m M 96 (p - 96) → Same m M (p + 128) (f - (p + 128)) →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 112 ⟨p.toU256 :: ret :: s, m⟩ Q := by
  have := h.low; have := h.after; have := h.high
  obtain ⟨⟨bx, by', btx, bty⟩, box, boy⟩ := hq
  exact close_words hf hff h.pool h.last h.low h.after h.high bx by' btx bty box boy rfl rfl no fun a b M g1 g2 g3 g4 g5 =>
    yes ⟨a, b⟩ M g1 ⟨g2, g3, h.low, by omega, Nat.le_refl _⟩ g4 g5

end Knomosis.StepLaws
