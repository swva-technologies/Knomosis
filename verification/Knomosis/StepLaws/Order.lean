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

/-- **The 8-byte field** after the first. -/
theorem second_field {d ret : U256} {n : Nat} (h : BytesIn ctx d xs) (hx : Has xs 8 (uint64BE n).data.toList) (hn : n < 2 ^ 64) :
    Enter prog ctx 280 ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨n.toU256 :: s, m⟩) := by
  have h1 := h.high
  have h2 := h.short
  have hl := hx.length (by simp [uint64BE])
  rw [show (uint64BE n).data.toList.length = 8 from rfl] at hl
  have hg : (Nat.toU256 16).gtCheck (Nat.toU256 xs.length) = 0 :=
    U256.gtCheck_eq_zero_of_toNat_le (by
      rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  have hw := top_field h hx hn
  have ha : (Nat.toU256 8 + d).toNat = d.toNat + 8 := by
    rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega
  steps [code 280, hg, ite_true, ha, hw]

/-- **The 8-byte field** at the start. -/
theorem first_field {d ret : U256} {n : Nat} (h : BytesIn ctx d xs) (hx : Has xs 0 (uint64BE n).data.toList) (hn : n < 2 ^ 64) :
    Enter prog ctx 301 ⟨d :: xs.length.toU256 :: e2 :: e3 :: e4 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨n.toU256 :: s, m⟩) := by
  have h1 := h.high
  have h2 := h.short
  have hl := hx.length (by simp [uint64BE])
  rw [show (uint64BE n).data.toList.length = 8 from rfl] at hl
  have hg : (Nat.toU256 8).gtCheck (Nat.toU256 xs.length) = 0 :=
    U256.gtCheck_eq_zero_of_toNat_le (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  have hw := top_field h hx hn
  rw [Nat.add_zero] at hw
  steps [code 301, hg, ite_true, hw]

/-- **The fields of an order.** -/
structure OrderFields (xs : Bytes) (number source paid least : Nat) : Prop where
  /-- The round. -/
  number : Has xs 0 (uint64BE number).data.toList
  /-- What it pays in. -/
  source : Has xs 8 (uint64BE source).data.toList
  /-- How much. -/
  paid : Has xs 16 (uint256BE paid).data.toList
  /-- The least it accepts. -/
  least : Has xs 48 (uint256BE least).data.toList
  /-- There is no more. -/
  size : xs.length = 80

/-- Whether the pool has no round, or an older one than `now`. -/
def Stale (v : Nat → List UInt8) (q : Pool) (now : UInt64) : Prop := (v 4).length = 0 ∨ q.number.toNat < now.toNat

/-- It can be told. -/
instance {v : Nat → List UInt8} {q : Pool} {now : UInt64} : Decidable (Stale v q now) := by unfold Stale; infer_instance

/-- **An order's first tests.** -/
theorem order_begins {number source paid least C a orders : Nat} {now : UInt64} {q : Pool} {P : Nat → Nat} {v : Nat → List UInt8}
    (hx : BytesIn ctx (Nat.toU256 420) xs) (F : OrderFields xs number source paid least) (hn : number < 2 ^ 64) (hs : source < 2 ^ 64)
    (hsg : signer < 2 ^ 64) (hq : m.wordAt p = q.number.toNat.toU256) (hp : p < 2 ^ 64) (hC : C + 160 ≤ p)
    (hP : m.wordAt (C + 128) = (P 4).toU256) (hP' : P 4 + 32 ≤ p) (hv : m.wordAt (P 4) = (v 4).length.toU256) (hvl : (v 4).length < 2 ^ 32)
    (no : ¬ (number = now.toNat ∧ source ≤ 1 ∧ signer ≠ 3) → Q (.returned ⟨Nat.toU256 0 :: s, m⟩))
    (go : number = now.toNat → source ≤ 1 → signer ≠ 3 → ∀ M, (∀ f, Free m f → Grown m M f f) → Like m M →
      Enter prog ctx 37 ⟨yes (Stale v q now) :: now.toNat.toU256 :: (cellsAt xs.length).toU256 :: n.toU256 :: pricing xs.length a p C source orders ret s, M⟩ Q) :
    Enter prog ctx 211 ⟨C.toU256 :: p.toU256 :: orders.toU256 :: a.toU256 :: Nat.toU256 420 :: xs.length.toU256 :: signer.toU256 :: now.toNat.toU256 ::
      (cellsAt xs.length).toU256 :: n.toU256 :: ret :: s, m⟩ Q := by
  have := q.number.toNat_lt; have := now.toNat_lt
  have at50 {M q} : Ends prog ctx t_1736_c37 ⟨q, M⟩ Q ↔ Enter prog ctx 37 ⟨q, M⟩ Q := (code 37).symm
  steps_mem [code 211, second_field hx F.source hs, first_field hx F.number hn, low64, low64', ↓at50, yes_eq, yes_lt, yes_gt, zero_test, yes_not, yes_eq_zero,
    sub_zero, hP, hv, hq, not_not, code 35, code 36]
  have ended (h1 : number = now.toNat) (h2 : ¬ 1 < source) (h3 : ¬ signer = 3) : (if (v 4).length = 0 then
      Enter prog ctx 37 ⟨yes ((v 4).length = 0) :: now.toNat.toU256 :: (cellsAt xs.length).toU256 :: n.toU256 :: pricing xs.length a p C source orders ret s,
        (m.extend (C + 128) 32).extend (P 4) 32⟩ Q
      else Enter prog ctx 37 ⟨yes (q.number.toNat < now.toNat) :: now.toNat.toU256 :: (cellsAt xs.length).toU256 :: n.toU256 :: pricing xs.length a p C source orders ret s,
        ((m.extend (C + 128) 32).extend (P 4) 32).extend p 32⟩ Q) := by
    split
    · next h =>
      rw [← yes_iff (p := Stale v q now) (q := (v 4).length = 0) ⟨fun _ => h, .inl⟩]
      exact go h1 (by omega) h3 _ (fun _ hf => hf.extend.trans hf hf.extend.free.extend) (fun _ _ _ => rfl)
    · next h =>
      rw [← yes_iff (p := Stale v q now) (q := q.number.toNat < now.toNat) ⟨fun e => e.resolve_left h, .inr⟩]
      exact go h1 (by omega) h3 _ (fun _ hf => (hf.extend.trans hf hf.extend.free.extend).extend) (fun _ _ _ => rfl)
  by_cases h1 : number = now.toNat
  swap
  · simp only [h1, not_false_eq_true, ite_true, ite_false]
    exact no fun e => h1 e.1
  by_cases h2 : 1 < source
  · simp only [h1, h2, not_true, ite_true, ite_false]
    exact no fun e => absurd e.2.1 (by omega)
  by_cases h3 : signer = 3
  · simp only [h1, h2, h3, not_true, not_false_eq_true, ite_true, ite_false]
    exact no fun e => e.2.2 h3
  simp only [h1, h2, h3, not_true, not_false_eq_true, ite_true, ite_false]
  exact ended h1 h2 h3

end Knomosis.StepLaws
