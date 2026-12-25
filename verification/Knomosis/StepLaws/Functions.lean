-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.Lift.KnomosisStepLaws.Cert
import Knomosis.StepVMRoot.Contract

/-!
Knomosis.StepLaws.Functions: where the functions of `KnomosisStepLaws` are in
its lifted program, and the small ones (MV.1e).

The numbers are the entries of the generated certificate, so they move when
the bytes do.  Nothing trusts them: a proof about the wrong function fails.
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding
open Knomosis.StepVMRoot hiding prog code

/-- The lifted program of the deployed bytes. -/
abbrev prog : List SFunc := Lift.KnomosisStepLaws.cert.prog

/-- Entering the function at `k` runs the code there. -/
theorem code (k : Nat) (h : k < prog.length := by decide +kernel) {ctx : CallContext} {s : St}
    {Q : Res → Prop} : Enter prog ctx k s Q ↔ Ends prog ctx prog[k] s Q := enter h

variable {ctx : CallContext} {Q : Res → Prop} {m : Memory} {s : List U256}

/-- The code ends one way: what ends in `r` ends in nothing else. -/
theorem known {k : Nat} {q : St} {r : Res} (h : Enter prog ctx k q (· = r)) : Enter prog ctx k q Q ↔ Q r := by
  obtain ⟨g, hg, n, _, hn, rfl⟩ := h
  constructor
  · rintro ⟨g', hg', n', r', hn', hq⟩
    cases hg.symm.trans hg'
    have h1 := run_le hn (Nat.le_max_left n n')
    rw [run_le hn' (Nat.le_max_right n n')] at h1
    cases h1; exact hq
  · exact fun hq => ⟨g, hg, n, _, hn, hq⟩

/-! ### Tests -/

/-- Two small numbers make one word only where they are equal. -/
theorem word_inj {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : a.toU256 = b.toU256 ↔ a = b :=
  ⟨fun h => by simpa only [toNat_word ha, toNat_word hb] using congrArg U256.toNat h, congrArg _⟩

/-- A test between small numbers. -/
theorem lt_zero {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : a.toU256.ltCheck b.toU256 = 0 ↔ b ≤ a := by
  rw [U256.ltCheck_eq_zero_iff, U256.lt_iff_toNat_lt_toNat, toNat_word ha, toNat_word hb]; omega

/-- A test between small numbers. -/
theorem gt_zero {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : a.toU256.gtCheck b.toU256 = 0 ↔ a ≤ b := by
  rw [U256.gtCheck_eq_zero_iff, U256.lt_iff_toNat_lt_toNat, toNat_word ha, toNat_word hb]; omega

/-- A test between small numbers. -/
theorem eq_zero {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : a.toU256.eqCheck b.toU256 = 0 ↔ a ≠ b := by
  rw [U256.eqCheck_eq_zero_iff, ne_eq, word_inj ha hb]

/-- The compiler's test for a difference. -/
theorem sub_zero {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : a.toU256 - b.toU256 = 0 ↔ a = b := by
  rw [sub_eq_zero_iff, word_inj ha hb]

/-! ### Small functions -/

/-- **`reverseBytes`** is the step contract's. -/
theorem reverse_enter {x ret : U256} :
    Enter prog ctx 105 ⟨x :: ret :: s, m⟩ Q ↔ Q (.returned ⟨reverse x :: s, m⟩) := by
  have key : ∃ y : U256, (Enter prog ctx 105 ⟨x :: ret :: s, m⟩ Q ↔ Q (.returned ⟨y :: s, m⟩)) ∧
      ∀ i < 256, y.toNat.testBit i = x.toNat.testBit (8 * (31 - i / 8) + i % 8) := by
    apply Exists.intro
    apply And.intro
    · steps [code 105]
      exact Iff.rfl
    · apply Src.perm
      · repeat first
          | with_reducible exact Src.var _
          | with_reducible apply Src.or
          | with_reducible apply Src.and
          | with_reducible apply Src.shl
          | with_reducible apply Src.shr
      · decide +kernel
  obtain ⟨y, h1, h2⟩ := key
  have : y = reverse x := by
    refine U256.toNat_inj _ _ (Nat.eq_of_testBit_eq fun i => ?_)
    by_cases hi : i < 256
    · rw [h2 i hi, testBit_reverse x i hi]
    · have hp : 2 ^ 256 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (U256.toNat_lt _) hp),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (U256.toNat_lt _) hp)]
  rw [h1, this]

/-- **One more**, checked. -/
theorem next_enter {i : Nat} {ret : U256} (h : i + 1 < 2 ^ 256) :
    Enter prog ctx 98 ⟨i.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(i + 1).toU256 :: s, m⟩) := by
  have hn : i.toU256.eqCheck (~~~ Nat.toU256 0) = 0 := U256.eqCheck_eq_zero_iff.mpr fun e => by
    have e := congrArg U256.toNat e
    rw [toNat_word (by omega), show (~~~ Nat.toU256 0).toNat = 2 ^ 256 - 1 by decide +kernel] at e
    omega
  steps [code 98, hn, ite_true, Nat.toU256_add_toU256, Nat.add_comm 1 i]

/-- **A sum**, checked. -/
theorem sum_enter {x y : Nat} {ret : U256} (h : x + y < 2 ^ 256) :
    Enter prog ctx 101 ⟨x.toU256 :: y.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(x + y).toU256 :: s, m⟩) := by
  steps [code 101, Nat.toU256_add_toU256, (gt_zero (a := x) (b := x + y) (by omega) (by omega)).2 (by omega), ite_true]

/-- **An array's item**, when there is one. -/
theorem item_enter {a i n : Nat} {ret : U256} (ha : a + 32 + 32 * n < 2 ^ 64) (hi : i < n)
    (hn : m.wordAt a = n.toU256) :
    Enter prog ctx 99 ⟨a.toU256 :: i.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(a + 32 + 32 * i).toU256 :: s, m.extend a 32⟩) := by
  have hlt : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 n) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
  steps [code 99, toNat_word (show a < 2 ^ 256 by omega), hn]
  rw [ite_eq_left (by rwa [U256.eqCheck_eq_zero_iff]), word_shl (by omega),
    Nat.toU256_add_toU256, Nat.toU256_add_toU256,
    show 2 ^ 5 * i + a + 32 = a + 32 + 32 * i by omega]

/-- **One of the seven values.** -/
theorem slot_enter {a i : Nat} {ret : U256} (hi : i < 7) :
    Enter prog ctx 95 ⟨a.toU256 :: i.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(a + 32 * i).toU256 :: s, m⟩) := by
  have hlt : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 7) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
  steps [code 95]
  rw [ite_eq_left (by rwa [U256.eqCheck_eq_zero_iff]), word_shl (by omega),
    Nat.toU256_add_toU256, show 2 ^ 5 * i + a = a + 32 * i by omega]

/-- **Room for `n` bytes** at `p`, where free memory began: whole words of it. -/
theorem room_enter {p n : Nat} {ret : U256} (hp : p + n + 31 < 2 ^ 64) :
    Enter prog ctx 72 ⟨p.toU256 :: n.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨s, m.write 64 (p + (n + 31) / 32 * 32).toU256.toBytes⟩) := by
  have h : Nat.toU256 p + (Nat.toU256 (n + 31)).and (~~~ Nat.toU256 31) =
      (p + (n + 31) / 32 * 32).toU256 := by
    refine eq_word ?_
    rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, word_and_comm,
      U256.toNat_add, U256.toNat_and, toNat_word (by omega), toNat_word (by omega),
      toNat_word (by omega), and_block (by omega) (by omega), Nat.lowBits_eq]
    omega
  have h1 : (Nat.toU256 (p + (n + 31) / 32 * 32)).gtCheck
      (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by
    rw [gt_mask64, toNat_word (by omega)]
    omega
  steps [code 72, Nat.toU256_add_toU256, h]
  rw [h1, (lt_zero (by omega) (by omega)).2 (by omega), ite_eq_left (by decide +kernel)]

/-- **An array's size.** -/
theorem size_enter {n : Nat} {ret : U256} (hn : n < 2 ^ 32) :
    Enter prog ctx 97 ⟨n.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(32 * n + 32).toU256 :: s, m⟩) := by
  have h1 : (Nat.toU256 n).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by
    rw [gt_mask64, toNat_word (by omega)]; omega
  steps [code 97, h1, ite_true, word_shl (show n * 2 ^ 5 < 2 ^ 256 by omega), Nat.toU256_add_toU256,
    show 32 + 2 ^ 5 * n = 32 * n + 32 by omega]

end Knomosis.StepLaws
