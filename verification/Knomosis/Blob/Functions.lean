-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Blob.Spec
import Knomosis.Lift.BlobActionSource.Cert
import Knomosis.StepLaws.Only

/-!
Knomosis.Blob.Functions: where the functions of `BlobActionSource` are in its
lifted program, the small ones, and scalars as words (MV.2b).

The numbers are the entries of the generated certificate, so they move when
the bytes do.  Nothing trusts them: a proof about the wrong function fails.
-/

namespace Knomosis.Blob

open Jaune Blanc.Lift Knomosis.Evm Lift.BlobActionSource
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code room_enter size_enter sum_enter known

/-- The lifted program of the bytes deployed with the immutable values `im`. -/
abbrev prog (im : Nat → U256) : List SFunc := (Lift.BlobActionSource.cert im).prog

variable {im : Nat → U256} {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256}

/-- Entering the function at `k` runs the code there. -/
theorem code (k : Nat) (h : k < 47 := by decide) {s : St} :
    Enter (prog im) ctx k s Q ↔ Ends (prog im) ctx ((prog im)[k]'h) s Q := enter h

/-- Step through the parts of the code that are named, and no further. -/
macro "steps_in" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := omega) only [evm_step, -endsUnfold, lit_lt, lit_zero, lit_and, lit_sub, lit_eqCheck, lit_isZero,
    Nat.reduceLT, Nat.reduceAnd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceEqDiff, ↓reduceIte, one_ne_zero, zero_ne_one,
    OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, Nat.toU256_add_toU256, Nat.reduceAdd,
    toNat_word, wordAt_extend, wordAt_other, wordAt_same, $ls,*])

/-- The code of function `k` is the term `t`. -/
macro "fn" k:num t:ident : term => `(Enter.of (show (prog _)[$k]? = some $t from rfl))

/-! ### Scalars as words -/

/-- A scalar's word. -/
def sw (a : Scalar) : U256 := a.val.toU256

/-- The order, as the code has it. -/
abbrev orderWord : U256 := Nat.toU256 order

theorem order_lt : order < 2 ^ 256 := by decide +kernel

instance : NeZero order := ⟨by decide +kernel⟩

theorem toNat_sw (a : Scalar) : (sw a).toNat = a.val := toNat_word (a.val_lt.trans order_lt)

theorem sw_lt (a : Scalar) : (sw a).toNat < order := toNat_sw a ▸ a.val_lt

@[simp] theorem cast_sw (a : Scalar) : ((sw a).toNat : Scalar) = a := by rw [toNat_sw, ZMod.natCast_zmod_val]

/-- The word of a number below the order. -/
theorem sw_natCast {n : Nat} (h : n < order) : sw (n : Scalar) = n.toU256 := by
  rw [sw, ZMod.val_natCast, Nat.mod_eq_of_lt h]

theorem sw_zero : sw 0 = Nat.toU256 0 := by rw [sw, ZMod.val_zero]

theorem sw_one : sw 1 = Nat.toU256 1 := by
  rw [← Nat.cast_one, sw_natCast (by decide +kernel)]

theorem orderWord_ne : orderWord ≠ 0 := by decide +kernel

/-- **`MULMOD` is the product of scalars.** -/
theorem mulmod_eq (x y : U256) : U256.mulmod x y orderWord = sw ((x.toNat : Scalar) * (y.toNat : Scalar)) := by
  refine eq_word ?_
  rw [U256.toNat_mulmod orderWord_ne, toNat_word order_lt, ← Nat.cast_mul, ZMod.val_natCast]

/-- **`ADDMOD` is the sum of scalars.** -/
theorem addmod_eq (x y : U256) : U256.addmod x y orderWord = sw ((x.toNat : Scalar) + (y.toNat : Scalar)) := by
  refine eq_word ?_
  rw [U256.toNat_addmod orderWord_ne, toNat_word order_lt, ← Nat.cast_add, ZMod.val_natCast]

/-- What is left of the order is the negative. -/
theorem order_sub (a : Scalar) : ((orderWord - sw a).toNat : Scalar) = -a := by
  have h := sw_lt a
  have h1 : (orderWord - sw a).toNat = order - (sw a).toNat := by
    rw [U256.toNat_sub, toNat_word order_lt, Nat.lowBits_eq]
    have := order_lt; omega
  rw [h1, Nat.cast_sub h.le, cast_sw, ZMod.natCast_self, zero_sub]

/-- What the code finds outside itself: the order of the scalars among its own bytes, and the trusted setup
at the address that the constructor wrote into it. -/
structure Placed (im : Nat → U256) (ctx : Env) (setup : ByteArray) : Prop where
  /-- The order, read with `CODECOPY`. -/
  order : ctx.code.sliceD 3713 32 0 = orderWord.toBytes
  /-- The setup, read with `EXTCODECOPY`. -/
  setup : ctx.codes (im 0) = some setup

/-! ### Small functions -/

/-- **A sum**, checked. -/
theorem sum_enter {x y : Nat} {ret : U256} (h : x + y < 2 ^ 256) :
    Enter (prog im) ctx 21 ⟨x.toU256 :: y.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(x + y).toU256 :: s, m⟩) := by
  steps [code 21, Nat.toU256_add_toU256, Nat.add_comm y x, gt_zero (a := x) (b := x + y) (by omega) (by omega),
    show x ≤ x + y by omega, ite_true]

/-- **An array's size.** -/
theorem size_enter {n : Nat} {ret : U256} (hn : n < 2 ^ 32) :
    Enter (prog im) ctx 23 ⟨n.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(32 * n + 32).toU256 :: s, m⟩) := by
  steps [code 23, gt_zero (a := n) (b := 18446744073709551615) (by omega) (by omega), show n ≤ 18446744073709551615 by omega,
    ite_true, word_shl (show n * 2 ^ 5 < 2 ^ 256 by omega), Nat.toU256_add_toU256, show 32 + 2 ^ 5 * n = 32 * n + 32 by omega]

/-- **A place among 32 words.** -/
theorem index_enter {a i : Nat} {ret : U256} (hi : i < 32) (ha : a + 1024 < 2 ^ 256) :
    Enter (prog im) ctx 30 ⟨a.toU256 :: i.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(a + 32 * i).toU256 :: s, m⟩) := by
  have hlt : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 32) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
  steps [code 30]
  rw [ite_eq_left (by rwa [U256.eqCheck_eq_zero_iff]), word_shl (by omega),
    Nat.toU256_add_toU256, show 2 ^ 5 * i + a = a + 32 * i by omega]

end Knomosis.Blob
