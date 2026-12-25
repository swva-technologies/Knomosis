-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Enacting
import Knomosis.StepLaws.Reading

/-!
Knomosis.StepLaws.Prices: a round's price, what an order is paid at it, and
whether the round may hold its orders, as `KnomosisStepLaws` computes them
(MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws
open Knomosis.StepVMRoot hiding prog code
open LegalKernel.Swaps

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f p : Nat}

/-- Memory that holds the same everywhere: only its size may differ. -/
abbrev Like (m M : Memory) : Prop := Same m M 0 (2 ^ 64)

/-- A longer memory holds the same. -/
theorem Like.extend {M : Memory} {a b : Nat} (h : Like m M) : Like m (M.extend a b) := h.trans Same.extend

/-- Free memory is the same. -/
theorem Like.free (h : Like m m') (hf : Free m f) : Free m' f :=
  ⟨(h.wordAt (by omega) (by omega)).trans hf.ptr, hf.low, hf.top, (h.wordAt (by omega) (by omega)).trans hf.zero⟩

/-- Nothing has been written. -/
theorem Like.grown (h : Like m m') (hf : Free m f) : Grown m m' f f :=
  ⟨h.free hf, Nat.le_refl _, h.part (by omega) (by have := hf.top; have := hf.low; omega)⟩

/-- Four numbers are the same. -/
theorem Four.like {a b c d : Nat} (h : Four m p a b c d) (hs : Like m m') (hp : p + 128 ≤ 2 ^ 64) : Four m' p a b c d :=
  h.same (hs.part (by omega) (by omega))

/-- They do not move when memory grows. -/
theorem Four.extend {a b c d k l : Nat} (h : Four m p a b c d) : Four (m.extend k l) p a b c d := h.same Same.extend

/-- Twice a number, as the compiler writes and checks it. -/
theorem double {a : Nat} (h : a < 2 ^ 255) : a.toU256 <<< 1 = (2 * a).toU256 ∧ a.toU256 - (a.toU256.and (Nat.toU256 1 <<< 255 - Nat.toU256 1)) = 0 := by
  constructor
  · refine eq_word ?_
    rw [U256.toNat_shiftLeft, toNat_word (by omega), Nat.shiftLeft_eq]; omega
  · have : a.toU256.and (Nat.toU256 1 <<< 255 - Nat.toU256 1) = a.toU256 := by
      refine eq_word ?_
      rw [show Nat.toU256 1 <<< 255 - Nat.toU256 1 = Nat.toU256 (2 ^ 255 - 1) by decide +kernel, U256.toNat_and, toNat_word (by omega),
        toNat_word (by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
    rw [this, U256.sub_self]

/-- **`_price`**: the price is a fraction. -/
theorem price_enter {x y tx ty : Nat} (h : Four m p x y tx ty) (hp : p + 128 < 2 ^ 64) (hx : x < 2 ^ 114) (hy : y < 2 ^ 114) (htx : tx < 2 ^ 114)
    (hty : ty < 2 ^ 114) (hQ : ∀ M, Like m M → Q (.returned ⟨(x + 2 * tx).toU256 :: (y + 2 * ty).toU256 :: s, M⟩)) :
    Enter prog ctx 114 ⟨p.toU256 :: ret :: s, m⟩ Q := by
  obtain ⟨d1, d2⟩ := double (a := tx) (by omega)
  obtain ⟨d3, d4⟩ := double (a := ty) (by omega)
  steps_mem [code 114, h.two, h.four, h.one, h.three, d1, d2, d3, d4, sum_enter (show y + 2 * ty < 2 ^ 256 by omega), sum_enter (show x + 2 * tx < 2 ^ 256 by omega)]
  exact hQ _ (by untouched)

/-- **`_payment`**: an amount at a price, less the fee, rounded down. -/
theorem payment_enter {a num den : Nat} (ha : a < 2 ^ 112) (hn : num < 2 ^ 128) (hd : den < 2 ^ 128) :
    Enter prog ctx 115 ⟨a.toU256 :: num.toU256 :: den.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(a * num * paidBps / (den * bpsDenominator)).toU256 :: s, m⟩) := by
  have h1 : a * num < 2 ^ 240 := by
    rw [show 2 ^ 240 = 2 ^ 112 * 2 ^ 128 from rfl]; exact Nat.mul_lt_mul'' ha hn
  steps [code 115, mul_enter (show a * num < 2 ^ 256 by omega) (by omega)]
  by_cases h0 : den = 0
  · subst h0
    rw [ite_eq_left (by decide), Nat.zero_mul, Nat.div_zero]
  have hw : ¬ Nat.toU256 den = 0 := by rw [← word_zero, word_inj (by omega) (by omega)]; exact h0
  have hw' : ¬ den * 10000 = 0 := by omega
  rw [ite_eq_right hw, Nat.toU256_mul_toU256, Nat.toU256_mul_toU256, word_div (by omega) (by omega) h0, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h0),
    U256.sub_self, ite_eq_left rfl, zero_test (show den * 10000 < 2 ^ 256 by omega), ite_eq_left (yes_eq_zero.2 hw'),
    word_div (by omega) (by omega) hw', zero_test (show a * num < 2 ^ 256 by omega), flag_eq (Nat.toU256 9970), yes_or, yes_not, ite_eq_left]
  · rfl
  rw [yes_eq_zero, not_not]
  by_cases h1 : a * num = 0
  · exact .inl h1
  · exact .inr (by rw [word_div (by omega) (by omega) h1, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h1)])

/-- A flag that stands, or the next one. -/
theorem either {c d : Prop} [Decidable c] [Decidable d] {A : U256 → Prop} (h : A (yes (c ∨ d))) : if c then A (yes c) else A (yes d) := by
  by_cases hc : c
  · rwa [ite_eq_left hc, yes_iff (show c ↔ c ∨ d by simp only [hc, true_or])]
  · rwa [ite_eq_right hc, yes_iff (show d ↔ c ∨ d by simp only [hc, false_or])]

/-- A product by a literal, as the compiler writes and checks it. -/
theorem lit_mul {c a : Nat} (hc : c ≠ 0) (h : c * a < 2 ^ 256) : c.toU256 * a.toU256 = (c * a).toU256 ∧
    (c * a).toU256 / c.toU256 = a.toU256 := by
  have : c ≤ c * a ∨ a = 0 := (Nat.eq_zero_or_pos a).symm.imp_left (Nat.le_mul_of_pos_right c)
  refine ⟨Nat.toU256_mul_toU256 .., ?_⟩
  rcases this with h1 | rfl
  · rw [word_div h (by omega) hc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hc)]
  · have : (c * 0).toU256 = (0 : U256) := by rw [Nat.mul_zero]; rfl
    refine eq_word ?_
    rw [this]
    by_cases h0 : c.toU256 = 0
    · rw [h0]; rfl
    · rw [U256.toNat_div h0]; exact Nat.zero_div _

/-- **`_sound`**: whether the round may hold its orders. -/
theorem sound_enter {x y tx ty : Nat} (h : Four m p x y tx ty) (hp : p + 128 < 2 ^ 64) (hx : x < 2 ^ 112) (hy : y < 2 ^ 112) (htx : tx < 2 ^ 113)
    (hty : ty < 2 ^ 113) (hQ : ∀ M, Like m M → Q (.returned ⟨yes (Round.sound ⟨x, y, tx, ty⟩) :: s, M⟩)) :
    Enter prog ctx 123 ⟨p.toU256 :: ret :: s, m⟩ Q := by
  have a61 {q : St} : Ends prog ctx t_1fdf_c61 q Q ↔ Enter prog ctx 61 q Q := (code 61).symm
  have a62 {q : St} : Ends prog ctx t_1fe6_c62 q Q ↔ Enter prog ctx 62 q Q := (code 62).symm
  have a63 {q : St} : Ends prog ctx t_1fed_c63 q Q ↔ Enter prog ctx 63 q Q := (code 63).symm
  have hw : Nat.toU256 1 <<< 112 = Nat.toU256 (2 ^ 112) := by decide +kernel
  refine (code 123).2 ?_
  steps []
  refine price_enter h hp (by omega) (by omega) (by omega) (by omega) fun M1 l1 => ?_
  have k1 := h.like l1 (by omega)
  steps_mem [k1.one, k1.two, yes_lt (show x < 2 ^ 256 by omega) (show 1000 < 2 ^ 256 by omega),
    yes_lt (show y < 2 ^ 256 by omega) (show 1000 < 2 ^ 256 by omega), yes_not, yes_eq_zero, not_not, ↓a61]
  have e {M M' : Memory} (l : Like m M) (l' : Like m M') (go : ∀ M, Like m M → Enter prog ctx 63 ⟨yes ((x < 1000 ∨ y < 1000) ∨ ¬ y + 2 * ty < 2 ^ 112 ∨
      ¬ x + 2 * tx < 2 ^ 112) :: (x + 2 * tx).toU256 :: (y + 2 * ty).toU256 :: p.toU256 :: ret :: s, M⟩ Q) :
    if x < 1000 then Enter prog ctx 61 ⟨yes (x < 1000) :: (x + 2 * tx).toU256 :: (y + 2 * ty).toU256 :: p.toU256 :: ret :: s, M⟩ Q
      else Enter prog ctx 61 ⟨yes (y < 1000) :: (x + 2 * tx).toU256 :: (y + 2 * ty).toU256 :: p.toU256 :: ret :: s, M'⟩ Q := by
    have e2 {M : Memory} {c : Prop} [Decidable c] (l : Like m M) (go : Enter prog ctx 63 ⟨yes (c ∨ ¬ y + 2 * ty < 2 ^ 112 ∨
        ¬ x + 2 * tx < 2 ^ 112) :: (x + 2 * tx).toU256 :: (y + 2 * ty).toU256 :: p.toU256 :: ret :: s, M⟩ Q) :
        Enter prog ctx 61 ⟨yes c :: (x + 2 * tx).toU256 :: (y + 2 * ty).toU256 :: p.toU256 :: ret :: s, M⟩ Q := by
      refine (code 61).2 ?_
      steps [↓a62, hw, yes_lt (show y + 2 * ty < 2 ^ 256 by omega) (show 2 ^ 112 < 2 ^ 256 by omega), yes_not, yes_eq_zero, not_not]
      refine either (A := fun w => Enter prog ctx 62 ⟨w :: _, M⟩ Q) ((code 62).2 ?_)
      steps [↓a63, hw, yes_lt (show x + 2 * tx < 2 ^ 256 by omega) (show 2 ^ 112 < 2 ^ 256 by omega), yes_not, yes_eq_zero, not_not]
      refine either (A := fun w => Enter prog ctx 63 ⟨w :: _, M⟩ Q) ?_
      rwa [yes_iff or_assoc]
    by_cases hc : x < 1000
    · rw [ite_eq_left hc, yes_iff (show x < 1000 ↔ x < 1000 ∨ y < 1000 by simp only [hc, true_or])]
      exact e2 l (go M l)
    · rw [ite_eq_right hc, yes_iff (show y < 1000 ↔ x < 1000 ∨ y < 1000 by simp only [hc, false_or])]
      exact e2 l' (go M' l')
  refine e l1.extend l1.extend.extend fun M2 l2 => ?_
  have k2 := h.like l2 (by omega)
  by_cases hB : (x < 1000 ∨ y < 1000) ∨ ¬ y + 2 * ty < 2 ^ 112 ∨ ¬ x + 2 * tx < 2 ^ 112
  · have hs : ¬ Round.sound ⟨x, y, tx, ty⟩ := fun h => by
      obtain ⟨h1, h2, h3, h4, -⟩ := h
      simp only [Round.num, Round.den, sizeLimit, minimumLiquidity] at h1 h2 h3 h4
      omega
    refine (code 63).2 ?_
    steps [yes_eq_zero]
    rw [ite_eq_right (not_not.2 hB)]
    steps [code 13]
    rw [show Nat.toU256 0 = yes (Round.sound ⟨x, y, tx, ty⟩) by simp only [yes, hs, ite_false]]
    exact hQ _ l2
  · refine (code 63).2 ?_
    have hn : y + 2 * ty < 2 ^ 112 := by omega
    have hd : x + 2 * tx < 2 ^ 112 := by omega
    have b1 : 100 * (y + 2 * ty) * x < 2 ^ 240 := by
      rw [show 2 ^ 240 = 2 ^ 128 * 2 ^ 112 from rfl]; exact Nat.mul_lt_mul'' (by omega) hx
    have b2 : y * (x + 2 * tx) < 2 ^ 224 := by
      rw [show 2 ^ 224 = 2 ^ 112 * 2 ^ 112 from rfl]; exact Nat.mul_lt_mul'' hy hd
    obtain ⟨m1, m2⟩ := lit_mul (c := 100) (a := y + 2 * ty) (by decide) (by omega)
    obtain ⟨m3, m4⟩ := lit_mul (c := 98) (a := y * (x + 2 * tx)) (by decide) (by omega)
    obtain ⟨m5, m6⟩ := lit_mul (c := 102) (a := y * (x + 2 * tx)) (by decide) (by omega)
    steps_mem [yes_eq_zero, m1, m2, k2.one, k2.two, mul_enter (show 100 * (y + 2 * ty) * x < 2 ^ 256 by omega) (by omega),
      mul_enter (show y * (x + 2 * tx) < 2 ^ 256 by omega) (by omega), m3, m4, m5, m6]
    rw [ite_eq_left hB, U256.sub_self, ite_eq_left rfl]
    rw [U256.sub_self, ite_eq_left rfl, ite_eq_left rfl, yes_lt (by omega) (by omega), yes_gt (by omega) (by omega), yes_not, yes_not]
    have hb : Round.sound ⟨x, y, tx, ty⟩ ↔ 98 * (y * (x + 2 * tx)) ≤ 100 * (y + 2 * ty) * x ∧ 100 * (y + 2 * ty) * x ≤ 102 * (y * (x + 2 * tx)) := by
      simp only [Round.sound, Round.inBand, Round.num, Round.den, sizeLimit, minimumLiquidity, Nat.mul_assoc]
      generalize y * (x + 2 * tx) = u, (y + 2 * ty) * x = w
      constructor
      · exact fun h => h.2.2.2.2
      · exact fun h => ⟨by omega, by omega, by omega, by omega, h⟩
    have l3 := (l2.extend (a := p) (b := 32)).extend (a := p + 32) (b := 32)
    by_cases h98 : 98 * (y * (x + 2 * tx)) ≤ 100 * (y + 2 * ty) * x
    · rw [ite_eq_right (by rw [yes_eq_zero, not_not]; omega),
        yes_iff (show ¬ 102 * (y * (x + 2 * tx)) < 100 * (y + 2 * ty) * x ↔ Round.sound ⟨x, y, tx, ty⟩ by rw [hb]; omega)]
      exact hQ _ l3
    · rw [ite_eq_left (by rw [yes_eq_zero, not_not]; omega),
        yes_iff (show ¬ 100 * (y + 2 * ty) * x < 98 * (y * (x + 2 * tx)) ↔ Round.sound ⟨x, y, tx, ty⟩ by rw [hb]; omega)]
      exact hQ _ l3

end Knomosis.StepLaws
