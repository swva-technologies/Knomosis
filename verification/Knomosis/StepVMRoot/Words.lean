-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.Evm.Bits
import Knomosis.StepVMRoot.Functions

/-!
Knomosis.StepVMRoot.Words: `SmtMultiVerifier.reverseBytes` and `msb`, from
the deployed bytes (MV.1b).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm

/-- `SmtMultiVerifier.reverseBytes`. -/
abbrev reverseFn : Nat := 160

/-- `SmtMultiVerifier.msb`. -/
abbrev msbFn : Nat := 162

/-- `reverseBytes` returns a word whose bits are its argument's, byte by byte from the other end. -/
theorem reverse_exists (x : U256) : ∃ y : U256,
    (∀ {ctx : CallContext} {ret : U256} {s : List U256} {m : Memory} {Q : Res → Prop},
      Enter prog ctx reverseFn ⟨x :: ret :: s, m⟩ Q ↔ Q (.returned ⟨y :: s, m⟩)) ∧
    ∀ i < 256, y.toNat.testBit i = x.toNat.testBit (8 * (31 - i / 8) + i % 8) := by
  apply Exists.intro
  apply And.intro
  · intro ctx ret s m Q
    steps [code reverseFn]
    exact Iff.rfl
  · apply Src.perm
    · repeat first
        | with_reducible exact Src.var _
        | with_reducible apply Src.or
        | with_reducible apply Src.and
        | with_reducible apply Src.shl
        | with_reducible apply Src.shr
    · decide +kernel

/-- The word with its bytes reversed. -/
noncomputable def reverse (x : U256) : U256 := (reverse_exists x).choose

/-- **`reverseBytes` returns `reverse`.** -/
theorem reverse_enter {x : U256} {ctx : CallContext} {ret : U256} {s : List U256} {m : Memory}
    {Q : Res → Prop} : Enter prog ctx reverseFn ⟨x :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨reverse x :: s, m⟩) := (reverse_exists x).choose_spec.1

/-- The bits of `reverse`. -/
theorem testBit_reverse (x : U256) : ∀ i < 256,
    (reverse x).toNat.testBit i = x.toNat.testBit (8 * (31 - i / 8) + i % 8) :=
  (reverse_exists x).choose_spec.2

/-- The highest set bit of `x` is one of the `2 ^ k` from `r` on. -/
def Found (x k r : Nat) : Prop := 2 ^ k ∣ r ∧ r + 2 ^ k ≤ 256 ∧ 2 ^ r ≤ x ∧ x < 2 ^ (r + 2 ^ k)

/-- One step of `msb` looks at the upper half of them. -/
theorem Found.halve {x : U256} {k r : Nat} (h : Found x.toNat (k + 1) r) :
    ∃ r', Found x.toNat k r' ∧
      ((x >>> (Nat.toU256 r).toNat).gtCheck (Nat.toU256 (2 ^ 2 ^ k - 1)) <<< k).or (Nat.toU256 r) =
        Nat.toU256 r' := by
  obtain ⟨⟨q, hq⟩, h1, h2, h3⟩ := h
  have hk : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hsmall : 2 ^ 2 ^ k < 2 ^ 256 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hk8 : k < 256 := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  have hgt : Nat.toU256 (2 ^ 2 ^ k - 1) < x >>> (Nat.toU256 r).toNat ↔ 2 ^ (r + 2 ^ k) ≤ x.toNat := by
    rw [U256.lt_iff_toNat_lt_toNat, U256.toNat_shiftRight, toNat_word (by omega),
      toNat_word (show r < 2 ^ 256 by omega), Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mul_comm,
      ← Nat.le_div_iff_mul_le (Nat.two_pow_pos r)]
    have := Nat.two_pow_pos (2 ^ k)
    omega
  by_cases hc : 2 ^ (r + 2 ^ k) ≤ x.toNat
  · refine ⟨r + 2 ^ k, ⟨?_, by omega, hc, by rwa [Nat.add_assoc, ← Nat.two_mul, ← hk]⟩, ?_⟩
    · exact ⟨2 * q + 1, by
        rw [hq, hk, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm]⟩
    · rw [show U256.gtCheck _ _ = Nat.toU256 1 from by
        unfold U256.gtCheck; simp only [hgt.2 hc, ite_true]; decide +kernel]
      apply eq_word
      rw [U256.toNat_or, U256.toNat_shiftLeft, toNat_word (by omega), toNat_word (by omega),
        Nat.shiftLeft_eq, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk8), Nat.or_comm, hq,
        Nat.two_pow_add_eq_or_of_lt (by omega)]
  · refine ⟨r, ⟨Nat.dvd_trans ⟨2, by rw [hk, Nat.mul_comm]⟩ ⟨q, hq⟩, by omega, h2, by omega⟩, ?_⟩
    rw [U256.gtCheck_eq_zero_iff.2 (fun h => hc (hgt.1 h))]
    apply eq_word
    rw [U256.toNat_or, U256.toNat_shiftLeft, toNat_word (show r < 2 ^ 256 by omega)]
    change 0 <<< k % 2 ^ 256 ||| r = r
    rw [Nat.zero_shiftLeft, Nat.zero_mod, Nat.zero_or]

/-- **`msb`** is the place of the highest set bit. -/
theorem msb_enter {x : U256} (hx : x ≠ 0) {ctx : CallContext} {ret : U256} {s : List U256}
    {m : Memory} {Q : Res → Prop} : Enter prog ctx msbFn ⟨x :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨x.toNat.log2.toU256 :: s, m⟩) := by
  have h0 : Found x.toNat 8 0 := by
    refine ⟨⟨0, rfl⟩, by decide, ?_, U256.toNat_lt x⟩
    exact Nat.pos_of_ne_zero fun h => hx (U256.toNat_inj _ _ h)
  obtain ⟨r7, h7, e7⟩ := h0.halve
  obtain ⟨r6, h6, e6⟩ := h7.halve
  obtain ⟨r5, h5, e5⟩ := h6.halve
  obtain ⟨r4, h4, e4⟩ := h5.halve
  obtain ⟨r3, h3, e3⟩ := h4.halve
  obtain ⟨r2, h2, e2⟩ := h3.halve
  obtain ⟨r1, h1, e1⟩ := h2.halve
  obtain ⟨r, ⟨-, -, hr, hr'⟩, e⟩ := h1.halve
  have hlog : x.toNat.log2 = r :=
    (Nat.log2_eq_iff (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos r) hr))).2 ⟨hr, hr'⟩
  have shr_zero (w : U256) : w >>> (Nat.toU256 0).toNat = w :=
    U256.toNat_inj _ _ (by rw [U256.toNat_shiftRight]; rfl)
  have or_zero (w : U256) : w.or (Nat.toU256 0) = w :=
    U256.toNat_inj _ _ (by rw [U256.toNat_or]; exact Nat.or_zero _)
  have shl_zero (w : U256) : w <<< 0 = w :=
    U256.toNat_inj _ _ (by
      rw [U256.toNat_shiftLeft, Nat.shiftLeft_zero, Nat.mod_eq_of_lt w.toNat_lt])
  rw [shr_zero, or_zero] at e7
  rw [shl_zero] at e
  steps [code msbFn, show Nat.toU256 1 <<< 64 - Nat.toU256 1 = Nat.toU256 (2 ^ 2 ^ 6 - 1) by
    decide +kernel]
  rw [hlog, ← e, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]
  exact Iff.rfl

end Knomosis.StepVMRoot
