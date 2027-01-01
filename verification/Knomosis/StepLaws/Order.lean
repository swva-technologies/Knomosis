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

/-- The stack while an order is tested. -/
def testing (l n w a now C p source orders : Nat) (ret : U256) (s : List U256) : List U256 :=
  (cellsAt l).toU256 :: n.toU256 :: w.toU256 :: a.toU256 :: now.toU256 :: C.toU256 :: p.toU256 :: source.toU256 :: orders.toU256 :: ret :: s

/-- **Whether the pool's round is over.** -/
theorem stale_enter {source l w C a orders : Nat} {now : UInt64} {q : Pool} {P : Nat → Nat} {v : Nat → List UInt8} {c : Prop} [Decidable c]
    (hq : m.wordAt p = q.number.toNat.toU256)
    (hP : m.wordAt (C + 128) = (P 4).toU256) (hp : p < 2 ^ 63) (hC : C + 160 ≤ p) (hP' : P 4 + 32 ≤ p) (hv : m.wordAt (P 4) = (v 4).length.toU256)
    (hvl : (v 4).length < 2 ^ 32)
    (no : c → ∀ M, Like m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (go : ¬ c → ∀ M, Like m M →
      Enter prog ctx 37 ⟨yes (Stale v q now) :: now.toNat.toU256 :: (cellsAt l).toU256 :: n.toU256 :: pricing w a p C source orders ret s, M⟩ Q) :
    Enter prog ctx 36 ⟨yes c :: testing l n w a now.toNat C p source orders ret s, m⟩ Q := by
  have := q.number.toNat_lt; have := now.toNat_lt
  have at50 {M q} : Ends prog ctx t_1736_c37 ⟨q, M⟩ Q ↔ Enter prog ctx 37 ⟨q, M⟩ Q := (code 37).symm
  by_cases hc : c
  · steps_mem [code 36, testing, hc, yes_is, code 45]
    exact no hc _ fun _ _ _ => rfl
  steps_mem [code 36, testing, yes_isnt hc, hP, hv, hq, ↓at50, yes_eq, yes_lt, yes_gt, zero_test, yes_not, yes_eq_zero, not_not,
    low64 (show q.number.toNat < 2 ^ 64 by omega)]
  split
  · next h =>
    rw [← yes_iff (p := Stale v q now) (q := (v 4).length = 0) ⟨fun _ => h, .inl⟩]
    exact go hc _ fun _ _ _ => rfl
  · next h =>
    rw [← yes_iff (p := Stale v q now) (q := q.number.toNat < now.toNat) ⟨fun e => e.resolve_left h, .inr⟩]
    exact go hc _ fun _ _ _ => rfl

/-- **Whether the order is of a resource that swaps know.** -/
theorem resource_enter {source number paid least l w C a orders : Nat} {now : UInt64} {c : Prop} [Decidable c]
    (R : RequestAt m w ⟨number, source, signer, paid, least⟩) (hw : w < 2 ^ 63) (hsg : signer < 2 ^ 64)
    (no : c → ∀ M, Like m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (go : ¬ c → ∀ M, Like m M → Enter prog ctx 36 ⟨yes (signer = 3) :: testing l n w a now.toNat C p source orders ret s, M⟩ Q) :
    Enter prog ctx 35 ⟨yes c :: testing l n w a now.toNat C p source orders ret s, m⟩ Q := by
  obtain ⟨-, -, r3, -, -⟩ := R
  have at36 {M q} : Ends prog ctx t_1722_c36 ⟨q, M⟩ Q ↔ Enter prog ctx 36 ⟨q, M⟩ Q := (code 36).symm
  by_cases hc : c
  · steps_mem [code 35, testing, hc, yes_is, ↓at36]
    refine (code 36).2 ?_
    steps_mem [code 45]
    exact no hc _ fun _ _ _ => rfl
  steps_mem [code 35, testing, yes_isnt hc, r3, low64 hsg, low64' hsg, yes_eq, ↓at36]
  exact go hc _ fun _ _ _ => rfl

/-- **An order's first tests.** -/
theorem order_begins {number source paid least l w C a orders : Nat} {now : UInt64} {q : Pool} {P : Nat → Nat} {v : Nat → List UInt8}
    (R : RequestAt m w ⟨number, source, signer, paid, least⟩) (hw : w < 2 ^ 63) (hn : number < 2 ^ 64) (hs : source < 2 ^ 64)
    (hsg : signer < 2 ^ 64) (hq : m.wordAt p = q.number.toNat.toU256) (hp : p < 2 ^ 63) (hC : C + 160 ≤ p)
    (hP : m.wordAt (C + 128) = (P 4).toU256) (hP' : P 4 + 32 ≤ p) (hv : m.wordAt (P 4) = (v 4).length.toU256) (hvl : (v 4).length < 2 ^ 32)
    (no : ¬ (number = now.toNat ∧ source ≤ 1 ∧ signer ≠ 3) → ∀ M, Like m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (go : number = now.toNat → source ≤ 1 → signer ≠ 3 → ∀ M, Like m M →
      Enter prog ctx 37 ⟨yes (Stale v q now) :: now.toNat.toU256 :: (cellsAt l).toU256 :: n.toU256 :: pricing w a p C source orders ret s, M⟩ Q) :
    Enter prog ctx 211 ⟨C.toU256 :: p.toU256 :: orders.toU256 :: a.toU256 :: w.toU256 :: now.toNat.toU256 ::
      (cellsAt l).toU256 :: n.toU256 :: ret :: s, m⟩ Q := by
  have := now.toNat_lt
  have at35 {M q} : Ends prog ctx t_171b_c35 ⟨q, M⟩ Q ↔ Enter prog ctx 35 ⟨q, M⟩ Q := (code 35).symm
  obtain ⟨r1, r2, r3, r4, r5⟩ := R
  have third {M : Memory} (hM : Like m M) (h1 : number = now.toNat) (h2 : ¬ 1 < source) :
      Enter prog ctx 36 ⟨yes (signer = 3) :: testing l n w a now.toNat C p source orders ret s, M⟩ Q := by
    refine stale_enter (P := P) (v := v) (q := q) ((hM.wordAt (by omega) (by omega)).trans hq) ((hM.wordAt (by omega) (by omega)).trans hP) (by omega) hC hP' ((hM.wordAt (by omega) (by omega)).trans hv) hvl
      (fun h M2 l2 => no (fun e => e.2.2 h) _ (hM.trans l2)) fun h M2 l2 => go h1 (by omega) h _ (hM.trans l2)
  by_cases h1 : number = now.toNat
  · steps_mem [code 211, r1, r2, low64 (show now.toNat < 2 ^ 64 by omega), low64 hsg, ↓at35, yes_eq, yes_gt, h1, yes_is]
    exact resource_enter (now := now) ⟨r1, r2, r3, r4, r5⟩ hw hsg (fun h => no fun e => absurd e.2.1 (by omega)) fun h M hM => third hM h1 h
  · steps_mem [code 211, r1, r2, low64 (show now.toNat < 2 ^ 64 by omega), low64 hsg, ↓at35, yes_eq, yes_gt, yes_isnt h1]
    exact resource_enter (now := now) (c := True) ⟨r1, r2, r3, r4, r5⟩ hw hsg (fun _ => no fun e => h1 e.1) fun h => absurd trivial h

end Knomosis.StepLaws
