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
import Knomosis.StepLaws.Records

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

/-! ### Memory -/

/-- The same memory, but for the two words that Solidity keeps for scratch. -/
def Scratch (m M : Memory) : Prop := ∀ j, 32 ≤ j → M.byteAt j = m.byteAt j

theorem Scratch.refl : Scratch m m := fun _ _ => rfl

theorem Scratch.trans {m1 m2 : Memory} (h : Scratch m m1) (h' : Scratch m1 m2) : Scratch m m2 :=
  fun j hj => (h' j hj).trans (h j hj)

/-- Any part of it above the scratch space is the same. -/
theorem Scratch.same {M : Memory} (h : Scratch m M) {a n : Nat} (ha : 32 ≤ a) : Same m M a n :=
  fun j h1 _ => h j (by omega)

theorem Scratch.wordAt {M : Memory} (h : Scratch m M) {a : Nat} (ha : 32 ≤ a) : M.wordAt a = m.wordAt a :=
  (h.same (n := 32) ha).wordAt (Nat.le_refl _) (Nat.le_refl _)

theorem scratch_extend {M : Memory} {a n : Nat} : Scratch m (M.extend a n) ↔ Scratch m M := Iff.rfl

theorem scratch_word {M : Memory} {w : U256} : Scratch m (M.write 0 w.toBytes) ↔ Scratch m M := by
  have h (j : Nat) (hj : 32 ≤ j) : (M.write 0 w.toBytes).byteAt j = M.byteAt j :=
    Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega)
  exact forall₂_congr fun j hj => by rw [h j hj]

/-- The same memory, but for the scratch space and the `n` bytes from `a` on. -/
def Only (m M : Memory) (a n : Nat) : Prop := ∀ j, 32 ≤ j → j < a ∨ a + n ≤ j → M.byteAt j = m.byteAt j

variable {M : Memory} {a n : Nat}

theorem Only.refl : Only m m a n := fun _ _ _ => rfl

theorem Scratch.only (h : Scratch m M) : Only m M a n := fun j hj _ => h j hj

theorem Only.trans {m1 m2 : Memory} (h : Only m m1 a n) (h' : Only m1 m2 a n) : Only m m2 a n :=
  fun j h1 h2 => (h' j h1 h2).trans (h j h1 h2)

/-- In less space, so in more. -/
theorem Only.mono (h : Only m M a n) {b k : Nat} (h1 : b ≤ a) (h2 : a + n ≤ b + k) : Only m M b k :=
  fun j h3 h4 => h j h3 (by omega)

/-- What lies apart from it is the same. -/
theorem Only.same (h : Only m M a n) {b k : Nat} (hb : 32 ≤ b) (hd : b + k ≤ a ∨ a + n ≤ b) : Same m M b k :=
  fun j h1 h2 => h j (by omega) (by omega)

theorem Only.wordAt (h : Only m M a n) {b : Nat} (hb : 32 ≤ b) (hd : b + 32 ≤ a ∨ a + n ≤ b) : M.wordAt b = m.wordAt b :=
  (h.same (k := 32) hb hd).wordAt (Nat.le_refl _) (Nat.le_refl _)

theorem only_extend {b k : Nat} : Only m (M.extend b k) a n ↔ Only m M a n := Iff.rfl

theorem only_refl : Only m m a n ↔ True := iff_true_intro .refl

/-- A write in the scratch space or in the part that may change can be left out. -/
theorem only_write {b : Nat} {xs : Bytes} (h : b + xs.length ≤ 32 ∨ a ≤ b ∧ b + xs.length ≤ a + n) :
    Only m (M.write b xs) a n ↔ Only m M a n := by
  refine forall₃_congr fun j h1 h2 => ?_
  rw [show (M.write b xs).byteAt j = M.byteAt j by
    rcases Nat.lt_or_ge j b with h3 | h3
    · exact Memory.byteAt_write_of_lt h3
    · exact Memory.byteAt_write_of_ge (by omega)]

theorem only_word {b : Nat} {w : U256} (h : b + 32 ≤ 32 ∨ a ≤ b ∧ b + 32 ≤ a + n) :
    Only m (M.write b w.toBytes) a n ↔ Only m M a n := only_write (by rwa [U256.length_toBytes])

/-- What the code finds outside itself: the order of the scalars among its own bytes, and the trusted setup
at the address that the constructor wrote into it. -/
structure Placed (im : Nat → U256) (ctx : Env) (setup : ByteArray) : Prop where
  /-- The order, read with `CODECOPY`. -/
  order : ctx.code.sliceD 3713 32 0 = orderWord.toBytes
  /-- The setup, read with `EXTCODECOPY`. -/
  setup : ctx.codes ((Nat.toU256 1 <<< 160 - Nat.toU256 1).and (im 0)) = some setup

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
