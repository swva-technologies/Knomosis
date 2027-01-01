-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.Running

/-! # An order -/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open LegalKernel.Swaps LegalKernel.FaultProof.StepVMCoherence

variable {e2 e3 e4 : U256}

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f k n signer pos p r : Nat} {xs : Bytes}
  {cs : Nat → Raw × Bytes}

/-- Whether the pool has no round, or an older one than `now`. -/
def Stale (v : Nat → List UInt8) (q : Pool) (now : UInt64) : Prop := (v 4).length = 0 ∨ q.number.toNat < now.toNat

/-- It can be told. -/
instance {v : Nat → List UInt8} {q : Pool} {now : UInt64} : Decidable (Stale v q now) := by unfold Stale; infer_instance

set_option maxHeartbeats 800000 in
/-- **An order's first tests.** -/
theorem order_begins {number source paid least l w C a orders : Nat} {now : UInt64} {q : Pool} {P : Nat → Nat} {v : Nat → List UInt8}
    (R : RequestAt m w ⟨number, source, signer, paid, least⟩) (hw : w < 2 ^ 63) (hn : number < 2 ^ 64) (hs : source < 2 ^ 64)
    (hsg : signer < 2 ^ 64) (hq : m.wordAt p = q.number.toNat.toU256) (hp : p < 2 ^ 64) (hC : C + 160 ≤ p)
    (hP : m.wordAt (C + 128) = (P 4).toU256) (hP' : P 4 + 32 ≤ p) (hv : m.wordAt (P 4) = (v 4).length.toU256) (hvl : (v 4).length < 2 ^ 32)
    (no : ¬ (number = now.toNat ∧ source ≤ 1 ∧ signer ≠ 3) → ∀ M, Like m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (go : number = now.toNat → source ≤ 1 → signer ≠ 3 → ∀ M, Like m M →
      Enter prog ctx 37 ⟨yes (Stale v q now) :: now.toNat.toU256 :: (cellsAt l).toU256 :: n.toU256 :: pricing w a p C source orders ret s, M⟩ Q) :
    Enter prog ctx 211 ⟨C.toU256 :: p.toU256 :: orders.toU256 :: a.toU256 :: w.toU256 :: now.toNat.toU256 ::
      (cellsAt l).toU256 :: n.toU256 :: ret :: s, m⟩ Q := by
  have := q.number.toNat_lt; have := now.toNat_lt
  have at50 {M q} : Ends prog ctx t_1736_c37 ⟨q, M⟩ Q ↔ Enter prog ctx 37 ⟨q, M⟩ Q := (code 37).symm
  obtain ⟨r1, r2, r3, -, -⟩ := R
  steps_mem [code 211, r1, r2, r3, low64 (show now.toNat < 2 ^ 64 by omega), low64 hsg, low64' hsg, low64 (show q.number.toNat < 2 ^ 64 by omega), ↓at50, yes_eq, yes_lt, yes_gt, zero_test, yes_not, yes_eq_zero,
    sub_zero, hP, hv, hq, not_not, code 35, code 36, code 45]
  have ended {M : Memory} (hM : Like m M) (h1 : number = now.toNat) (h2 : ¬ 1 < source) (h3 : ¬ signer = 3) : (if (v 4).length = 0 then
      Enter prog ctx 37 ⟨yes ((v 4).length = 0) :: now.toNat.toU256 :: (cellsAt l).toU256 :: n.toU256 :: pricing w a p C source orders ret s, M⟩ Q
      else Enter prog ctx 37 ⟨yes (q.number.toNat < now.toNat) :: now.toNat.toU256 :: (cellsAt l).toU256 :: n.toU256 :: pricing w a p C source orders ret s,
        M.extend p 32⟩ Q) := by
    split
    · next h =>
      rw [← yes_iff (p := Stale v q now) (q := (v 4).length = 0) ⟨fun _ => h, .inl⟩]
      exact go h1 (by omega) h3 _ hM
    · next h =>
      rw [← yes_iff (p := Stale v q now) (q := q.number.toNat < now.toNat) ⟨fun e => e.resolve_left h, .inr⟩]
      exact go h1 (by omega) h3 _ hM.extend
  by_cases h1 : number = now.toNat
  swap
  · simp only [h1, not_false_eq_true, ite_true, ite_false]
    exact no (fun e => h1 e.1) _ fun _ _ _ => rfl
  by_cases h2 : 1 < source
  · simp only [h1, h2, not_true, ite_true, ite_false]
    exact no (fun e => absurd e.2.1 (by omega)) _ fun _ _ _ => rfl
  by_cases h3 : signer = 3
  · simp only [h1, h2, h3, not_true, not_false_eq_true, ite_true, ite_false]
    exact no (fun e => e.2.2 h3) _ fun _ _ _ => rfl
  simp only [h1, h2, h3, not_true, not_false_eq_true, ite_true, ite_false]
  exact ended (fun _ _ _ => rfl) h1 h2 h3

end Knomosis.StepLaws
