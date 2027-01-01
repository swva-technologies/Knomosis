-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.LawGate.Functions

/-!
Knomosis.LawGate.Reads: the readers of `CBEDecode` that this contract shares
with the older laws' (MV.1e).
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisLawGate LegalKernel.Encoding
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {d ret : U256} {xs : List UInt8} {o : Nat}

/-- **A number after its tag**, or no answer. -/
theorem readUint_enter (h : BytesIn ctx d xs) (ho : o ≤ xs.length) (no : (¬ ∃ n, Tagged xs o 0 8 n) → ∀ z, Q (.reverted z))
    (yes : ∀ n, Tagged xs o 0 8 n → Q (.returned ⟨(o + 9).toU256 :: n.toU256 :: s, m⟩)) :
    Enter prog ctx 55 ⟨d :: xs.length.toU256 :: o.toU256 :: ret :: s, m⟩ Q :=
  Iff.mpr as_laws (StepLaws.readUint_enter h ho no yes)

/-- **A string's head**, or no answer. -/
theorem readHead_enter (h : BytesIn ctx d xs) (ho : o ≤ xs.length) (no : (¬ ∃ n, Tagged xs o 2 8 n) → ∀ z, Q (.reverted z))
    (yes : ∀ n, Tagged xs o 2 8 n → Q (.returned ⟨(o + 9).toU256 :: n.toU256 :: s, m⟩)) :
    Enter prog ctx 92 ⟨d :: xs.length.toU256 :: o.toU256 :: ret :: s, m⟩ Q :=
  Iff.mpr as_laws (StepLaws.readHead_enter h ho no yes)

/-- The compiler's loop over the bytes of a number, one for each place that inlines it. -/
macro "gather_loop" n:num fn:num name:ident : command => `(
  /-- The loop over the bytes of a number. -/
  theorem $name {ctx : Env} {Q : Res → Prop} {m : Memory} {w : U256} {s : List U256} (k : Nat) : ∀ i, i + k = $n →
      (Enter prog ctx $fn ⟨w :: i.toU256 :: gather w i :: s, m⟩ Q ↔ Enter prog ctx $fn ⟨w :: Nat.toU256 $n :: gather w $n :: s, m⟩ Q) := by
    induction k with
    | zero =>
      intro i hi
      have hn : i = $n := by omega
      subst hn
      exact Iff.rfl
    | succ k ih =>
      intro i hi
      rw [← ih (i + 1) (by omega), gather, code $fn]
      generalize gather w i = g
      have hlt : ¬ i.toU256.ltCheck (Nat.toU256 $n) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
      have h8 : (i.toU256 <<< 3).toNat = 8 * i := by
        rw [U256.toNat_shiftLeft, toNat_word (by omega), Nat.shiftLeft_eq]; omega
      steps [hlt, ↓reduceIte, Nat.toU256_add_toU256, h8, toNat_word (show i < 2 ^ 256 by omega)])

gather_loop 32 94 gather_word

end Knomosis.LawGate
