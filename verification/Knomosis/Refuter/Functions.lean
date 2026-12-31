-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Lift.KnomosisRefuter.Cert
import Knomosis.Refuter.Reader
import Knomosis.StepLaws.Only

/-!
Knomosis.Refuter.Functions: where the functions of `KnomosisRefuter` are in its
lifted program, and the small ones (MV.2d).

The numbers are the entries of the generated certificate, so they move when
the bytes do.  Nothing trusts them: a proof about the wrong function fails.
-/

namespace Knomosis.Refuter

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisRefuter
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code room_enter size_enter sum_enter known reverse_enter next_enter item_enter

/-- The lifted program of the bytes deployed with the immutable values `im`. -/
abbrev prog (im : Nat → U256) : List SFunc := (Lift.KnomosisRefuter.cert im).prog

variable {im : Nat → U256} {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256}

/-- Entering the function at `k` runs the code there. -/
theorem code (k : Nat) (h : k < 172 := by decide) {s : St} :
    Enter (prog im) ctx k s Q ↔ Ends (prog im) ctx ((prog im)[k]'h) s Q := enter h

/-- Step through the parts of the code that are named, and no further. -/
macro "steps_in" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := omega) only [evm_step, -endsUnfold, lit_lt, lit_zero, lit_and, lit_sub, lit_eqCheck, lit_isZero,
    Nat.reduceLT, Nat.reduceAnd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceEqDiff, ↓reduceIte, one_ne_zero, zero_ne_one,
    OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, Nat.toU256_add_toU256, Nat.reduceAdd,
    toNat_word, wordAt_extend, wordAt_other, wordAt_same, $ls,*])

/-- The code of function `k` is the term `t`. -/
macro "fn" k:num t:ident : term => `(Enter.of (show (prog _)[$k]? = some $t from rfl))

/-- **A difference**, checked. -/
theorem minus_enter {x y : Nat} {ret : U256} (h : y ≤ x) (hx : x < 2 ^ 256) :
    Enter (prog im) ctx 26 ⟨x.toU256 :: y.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(x - y).toU256 :: s, m⟩) := by
  steps_in [fn 26 t_13a3_c26, t_13a3_c26, StepVMRoot.word_sub h hx, gt_zero (a := x - y) (b := x) (by omega) hx, show x - y ≤ x by omega, t_13af_c26]

/-- **A sum**, checked. -/
theorem sum_enter {x y : Nat} {ret : U256} (h : x + y < 2 ^ 256) :
    Enter (prog im) ctx 89 ⟨x.toU256 :: y.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(x + y).toU256 :: s, m⟩) := by
  steps_in [fn 89 t_1254_c89, t_1254_c89, gt_zero (a := x) (b := x + y) (by omega) h, show x ≤ x + y by omega, t_1260_c89]

/-- **`_reverse`**: the bytes of a word in reverse. -/
theorem reverse_enter {x ret : U256} :
    Enter (prog im) ctx 143 ⟨x :: ret :: s, m⟩ Q ↔ Q (.returned ⟨reverse x :: s, m⟩) := by
  have key : ∃ y : U256, (Enter (prog im) ctx 143 ⟨x :: ret :: s, m⟩ Q ↔ Q (.returned ⟨y :: s, m⟩)) ∧
      ∀ i < 256, y.toNat.testBit i = x.toNat.testBit (8 * (31 - i / 8) + i % 8) := by
    apply Exists.intro
    apply And.intro
    · steps [code 143]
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

end Knomosis.Refuter
