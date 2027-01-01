-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.Evm.Shared
import Knomosis.Lift.KnomosisLawGate.Cert
import Knomosis.StepLaws.SwapLaw

/-!
Knomosis.LawGate.Functions: where the functions of `KnomosisLawGate` are in
its lifted program, and which of them the other two contracts have too
(MV.1e).

The numbers are the entries of the generated certificate, so they move when
the bytes do.  Nothing trusts them: a proof about the wrong function fails.
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisLawGate LegalKernel.Encoding
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code

/-- The lifted program of the deployed bytes. -/
abbrev prog : List SFunc := Lift.KnomosisLawGate.cert.prog

/-- Entering the function at `k` runs the code there. -/
theorem code (k : Nat) (h : k < prog.length := by decide +kernel) {ctx : Env} {s : St}
    {Q : Res → Prop} : Enter prog ctx k s Q ↔ Ends prog ctx prog[k] s Q := enter h

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256}

/-! ### Functions of the other contracts -/

/-- The functions of the older laws' contract that are in this one. -/
def laws : List Shared.Pair :=
  [(15, 8, [true, true, true, false, true], 1),
    (65, 15, [true, true, false], 1),
    (22, 21, [true, false], 1),
    (26, 37, [true, true, true, true, true, true, true, false], 1),
    (52, 45, [true, true, true, true, false], 1),
    (147, 48, [true, true, true, true, false], 2),
    (148, 49, [true, true, true, true, false], 2),
    (149, 50, [true, true, false], 2),
    (195, 54, [true, true, true, true, true, true], 0),
    (200, 55, [true, true, true, false], 2),
    (201, 56, [true, false], 1),
    (202, 57, [true, true, false], 1),
    (226, 59, [true, true, false], 0),
    (196, 60, [true, false], 1),
    (197, 61, [true, true, false], 2),
    (203, 64, [true, true, true, false], 1),
    (214, 67, [true, true, true, false], 1),
    (221, 68, [true, true, false], 1),
    (246, 77, [true, false], 1),
    (236, 79, [true, false], 1),
    (227, 80, [false], 1),
    (233, 88, [true, true, false], 1),
    (25, 91, [true, true, false], 1),
    (294, 92, [true, true, true, false], 2),
    (303, 93, [true, true, true, false], 1),
    (198, 96, [true, false], 1),
    (304, 98, [true, true, true, true, false], 2),
    (323, 99, [true, false], 1),
    (324, 100, [true, true, false], 1),
    (342, 108, [true, true, true, true, false], 2),
    (302, 109, [false], 1)]

/-- The functions of the step contract that are in this one. -/
def step : List Shared.Pair :=
  [(151, 59, [true, true, false], 0),
    (119, 60, [true, false], 1),
    (120, 61, [true, true, false], 2),
    (150, 64, [true, true, true, false], 1),
    (197, 68, [true, true, false], 1),
    (126, 76, [true, false], 1),
    (145, 77, [true, false], 1),
    (137, 78, [true, true, false], 1),
    (128, 83, [true, false], 1),
    (171, 82, [true, false], 1),
    (132, 84, [true, false], 1),
    (173, 85, [true, false], 1),
    (175, 86, [true, false], 1),
    (213, 88, [true, true, false], 1),
    (177, 89, [true, false], 1),
    (136, 91, [true, true, false], 1),
    (146, 93, [true, true, true, false], 1),
    (229, 99, [true, false], 1)]

/-- The other way round. -/
def back (T : List Shared.Pair) : List Shared.Pair := T.map fun p => (p.2.1, p.1, p.2.2)

/-- What holds of a shared function holds of both. -/
theorem shared {A : List SFunc} {T : List Shared.Pair} (V : Shared.Valid A prog T) (V' : Shared.Valid prog A (back T)) {p : Shared.Pair} {k k' : Nat}
    (hp : T.find? (fun p => p.1 == k' && p.2.1 == k) = some p) (hl : p.2.2.1.length ≤ s.length) :
    Enter prog ctx k ⟨s, m⟩ Q ↔ Enter A ctx k' ⟨s, m⟩ Q := by
  have h := List.mem_of_find?_eq_some hp
  have h1 := List.find?_some hp
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact ⟨Shared.enter V' (List.mem_map_of_mem h) hl, Shared.enter V h hl⟩

/-- **A function of the older laws' contract.** -/
theorem as_laws {k k' : Nat} {p : Shared.Pair} (hp : laws.find? (fun p => p.1 == k' && p.2.1 == k) = some p := by rfl)
    (hl : p.2.2.1.length ≤ s.length := by simp) : Enter prog ctx k ⟨s, m⟩ Q ↔ Enter StepLaws.prog ctx k' ⟨s, m⟩ Q :=
  shared (Shared.valid_of (by decide +kernel)) (Shared.valid_of (by decide +kernel)) hp hl

/-- **A function of the step contract.** -/
theorem as_step {k k' : Nat} {p : Shared.Pair} (hp : step.find? (fun p => p.1 == k' && p.2.1 == k) = some p := by rfl)
    (hl : p.2.2.1.length ≤ s.length := by simp) : Enter prog ctx k ⟨s, m⟩ Q ↔ Enter StepVMRoot.prog ctx k' ⟨s, m⟩ Q :=
  shared (Shared.valid_of (by decide +kernel)) (Shared.valid_of (by decide +kernel)) hp hl

variable {ret : U256}

/-- **A sum**, checked. -/
theorem sum_enter {x y : Nat} (h : x + y < 2 ^ 256) :
    Enter prog ctx 91 ⟨x.toU256 :: y.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(x + y).toU256 :: s, m⟩) :=
  Iff.trans as_laws (StepLaws.sum_enter h)

/-- **A letter's place** in a list, when there is one. -/
theorem letter_enter {a i n : Nat} (ha : a + 32 + n < 2 ^ 64) (hi : i < n) (hn : m.wordAt a = n.toU256) :
    Enter prog ctx 100 ⟨a.toU256 :: i.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(32 + (i + a)).toU256 :: s, m.extend a 32⟩) :=
  Iff.trans as_laws (StepLaws.letter_enter ha hi hn)

/-- **One of sixteen.** -/
theorem slot_enter {a i : Nat} (hi : i < 16) :
    Enter prog ctx 68 ⟨a.toU256 :: i.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(a + 32 * i).toU256 :: s, m⟩) :=
  Iff.trans as_laws (StepLaws.slot_enter hi)

/-- **Room for `n` bytes** at `p`, where free memory began: whole words of it. -/
theorem room_enter {p n : Nat} (hp : p + n + 31 < 2 ^ 64) :
    Enter prog ctx 59 ⟨p.toU256 :: n.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨s, m.write 64 (p + (n + 31) / 32 * 32).toU256.toBytes⟩) :=
  Iff.trans as_laws (StepLaws.room_enter hp)

/-- **An array's size.** -/
theorem size_enter {n : Nat} (hn : n < 2 ^ 32) :
    Enter prog ctx 99 ⟨n.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(32 * n + 32).toU256 :: s, m⟩) :=
  Iff.trans as_laws (StepLaws.size_enter hn)

/-- **One of an array's words.** -/
theorem item_enter {a i n : Nat} (ha : a + 32 + 32 * n < 2 ^ 256) (hi : i < n) (hn : m.wordAt a = n.toU256) :
    Enter prog ctx 78 ⟨a.toU256 :: i.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(a + 32 + 32 * i).toU256 :: s, m.extend a 32⟩) := by
  have hlt : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 n) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
  steps [code 78, toNat_word (show a < 2 ^ 256 by omega), hn]
  rw [ite_eq_left (by rwa [U256.eqCheck_eq_zero_iff]), word_shl (by omega), Nat.toU256_add_toU256, Nat.toU256_add_toU256,
    show 2 ^ 5 * i + a + 32 = a + 32 + 32 * i by omega]

end Knomosis.LawGate
