-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.Records

/-!
Knomosis.StepLaws.Only: memory that is the same but for one place (MV.2b, MV.2d).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Knomosis.StepVMRoot

variable {m : Memory}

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

end Knomosis.StepLaws
