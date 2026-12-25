-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Climb

/-!
Knomosis.StepVMRoot.Cells: how the walk's cells lie in memory, and the
compiler's helpers that reach them (MV.1b).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256}

/-- Growing memory changes no word. -/
@[evm_step] theorem wordAt_extend (m : Memory) (a n i : Nat) :
    (m.extend a n).wordAt i = m.wordAt i :=
  Memory.wordAt_eq_of_agreeOn fun _ _ _ => Memory.byteAt_extend ..

/-- A word that was read or written before: past the writes elsewhere, by address. -/
macro "read_word" : tactic => `(tactic| repeat first
  | rw [Memory.wordAt_write_self]
  | rw [Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)]
  | rw [wordAt_extend])

/-- The `n` bytes from `a` on are the same in both memories. -/
def Same (m m' : Memory) (a n : Nat) : Prop := ∀ j, a ≤ j → j < a + n → m'.byteAt j = m.byteAt j

/-- So is a word among them. -/
theorem Same.wordAt {a n i : Nat} (h : Same m m' a n) (h1 : a ≤ i) (h2 : i + 32 ≤ a + n) :
    m'.wordAt i = m.wordAt i :=
  Memory.wordAt_eq_of_agreeOn fun j hj hj' => h j (by omega) (by omega)

/-- Three words in a row: a `Cell` of the contract. -/
def Holds (m : Memory) (a : Nat) (x y z : U256) : Prop :=
  m.wordAt a = x ∧ m.wordAt (a + 32) = y ∧ m.wordAt (a + 64) = z

/-- They stay when their bytes do. -/
theorem Holds.same {a : Nat} {x y z : U256} (h : Holds m a x y z) (hs : Same m m' a 96) :
    Holds m' a x y z :=
  ⟨(hs.wordAt (by omega) (by omega)).trans h.1, (hs.wordAt (by omega) (by omega)).trans h.2.1,
    (hs.wordAt (by omega) (by omega)).trans h.2.2⟩

/-- What is written elsewhere leaves them the same. -/
theorem Same.write {a n b : Nat} {xs : Bytes} (h : a + n ≤ b ∨ b + xs.length ≤ a) :
    Same m (m.write b xs) a n := fun j h1 h2 => by
  rcases h with h | h
  · exact Memory.byteAt_write_of_lt (by omega)
  · exact Memory.byteAt_write_of_ge (by omega)

/-- One change after the other. -/
theorem Same.trans {m'' : Memory} {a n : Nat} (h : Same m m' a n) (h' : Same m' m'' a n) :
    Same m m'' a n := fun j h1 h2 => (h' j h1 h2).trans (h j h1 h2)

/-- A word written elsewhere is no change. -/
theorem Same.word {a n b : Nat} {w : U256} (h : a + n ≤ b ∨ b + 32 ≤ a) :
    Same m (m.write b w.toBytes) a n := .write (by rwa [U256.length_toBytes])

/-- Growing memory is no change. -/
theorem Same.extend {a n b k : Nat} : Same m (m.extend b k) a n := fun _ _ _ =>
  Memory.byteAt_extend ..

/-- Part of what is the same is the same. -/
theorem Same.part {a n b k : Nat} (h : Same m m' a n) (h1 : a ≤ b) (h2 : b + k ≤ a + n) :
    Same m m' b k := fun j h3 h4 => h j (by omega) (by omega)

/-! ### The compiler's helpers -/

/-- The place of an array's item. -/
abbrev itemFn : Nat := 133

/-- **An array's item**, when there is one. -/
theorem item_enter {a i n : Nat} {ret : U256} (ha : a + 32 + 32 * n < 2 ^ 64) (hi : i < n)
    (hn : m.wordAt a = n.toU256) :
    Enter prog ctx itemFn ⟨a.toU256 :: i.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(a + 32 + 32 * i).toU256 :: s, m.extend a 32⟩) := by
  have hlt : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 n) = 0 :=
    U256.ltCheck_ne_zero_of_toNat_lt (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  steps [code itemFn, toNat_word (show a < 2 ^ 256 by omega), hn]
  rw [ite_eq_left (by rwa [U256.eqCheck_eq_zero_iff]), word_shl (by omega),
    Nat.toU256_add_toU256, Nat.toU256_add_toU256,
    show 2 ^ 5 * i + a + 32 = a + 32 + 32 * i by omega]

/-- A new `Cell`'s place in memory. -/
abbrev allocFn : Nat := 118

/-- **Room for a cell** at `p`, where free memory began. -/
theorem alloc_enter {p : Nat} {ret : U256} (hp : p + 96 < 2 ^ 64) :
    Enter prog ctx allocFn ⟨p.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨s, m.write 64 (p + 96).toU256.toBytes⟩) := by
  steps [code allocFn, Nat.toU256_add_toU256]
  have h1 : (Nat.toU256 (p + 96)).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by
    refine U256.gtCheck_eq_zero_of_toNat_le ?_
    rw [show Nat.toU256 1 <<< 64 - Nat.toU256 1 = Nat.toU256 (2 ^ 64 - 1) by decide +kernel,
      toNat_word (by omega), toNat_word (by omega)]
    omega
  have h2 : (Nat.toU256 (p + 96)).ltCheck (Nat.toU256 p) = 0 := by
    refine U256.ltCheck_eq_zero_of_toNat_le ?_
    rw [toNat_word (by omega), toNat_word (by omega)]
    omega
  rw [h1, h2, ite_eq_left (by decide +kernel)]

end Knomosis.StepVMRoot
