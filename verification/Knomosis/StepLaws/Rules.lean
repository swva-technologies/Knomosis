-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Records
import Knomosis.StepLaws.Words
import LegalKernel.Encoding.Governance

/-!
Knomosis.StepLaws.Rules: voting rules in an action's fields and in a room's
record (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance
open Knomosis.StepVMRoot hiding prog code

variable {ctx : CallContext} {Q : Res → Prop} {m : Memory} {s : List U256} {d ret : U256} {xs : List UInt8}

/-- The voting rule at `o` in a string. -/
structure RuleAt (xs : List UInt8) (o : Nat) (r : VoteRule) : Prop where
  /-- The quorum. -/
  quorum : Num xs o r.quorumBps.toNat
  /-- The threshold. -/
  threshold : Num xs (o + 9) r.thresholdBps.toNat
  /-- The least approvals. -/
  least : Num xs (o + 18) r.minApprovals.toNat
  /-- The turns to vote in. -/
  window : Num xs (o + 27) r.window.toNat
  /-- The turns to wait. -/
  delay : Num xs (o + 36) r.delay.toNat
  /-- The turns to enact in. -/
  grace : Num xs (o + 45) r.grace.toNat

/-- A number stands where its bytes do. -/
theorem num_of {o : Nat} {n : UInt64} {b : List UInt8} (h : Has xs o (Encodable.encode n ++ b)) :
    Num xs o n.toNat ∧ Has xs (o + 9) b :=
  ⟨⟨n.toNat_lt, h.left⟩, by have := h.right; rwa [show (Encodable.encode n).length = 9 from num_length n.toNat] at this⟩

/-- A rule's 54 bytes. -/
theorem rule_length (r : VoteRule) : (Encodable.encode r).length = 54 := by
  change (num _ ++ (num _ ++ (num _ ++ (num _ ++ (num _ ++ num _))))).length = 54
  simp only [List.length_append, num_length]

/-- A rule stands where its bytes do. -/
theorem rule_of {o : Nat} {r : VoteRule} {b : List UInt8} (h : Has xs o (Encodable.encode r ++ b)) :
    RuleAt xs o r ∧ Has xs (o + 54) b := by
  refine ⟨?_, by have := h.right; rwa [rule_length] at this⟩
  have h : Has xs o (Encodable.encode r.quorumBps ++ (Encodable.encode r.thresholdBps ++
    (Encodable.encode r.minApprovals ++ (Encodable.encode r.window ++
      (Encodable.encode r.delay ++ Encodable.encode r.grace))))) := h.left
  obtain ⟨h1, h⟩ := num_of h
  obtain ⟨h2, h⟩ := num_of h
  obtain ⟨h3, h⟩ := num_of h
  obtain ⟨h4, h⟩ := num_of h
  obtain ⟨h5, h⟩ := num_of h
  exact ⟨h1, h2, h3, h4, h5, ⟨r.grace.toNat_lt, h⟩⟩

/-- A valid rule, in numbers. -/
theorem valid_iff {r : VoteRule} : r.valid = true ↔ r.quorumBps.toNat ≤ 10000 ∧ r.thresholdBps.toNat ≤ 10000 ∧
    0 < r.window.toNat ∧ 0 < r.grace.toNat := by
  simp only [VoteRule.valid, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, and_assoc]
  rfl

/-- **`_ruleValid`** at one of its two places. -/
local macro "rule_reader" name:ident fn:num o:num a:num b:num : command => `(
  /-- **`_ruleValid`** of the rule there. -/
  theorem $name {r : VoteRule} (h : BytesIn ctx d xs) (hr : RuleAt xs $o r) :
      Enter prog ctx $fn ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨yes (r.valid = true) :: s, m⟩) := by
    have l1 := hr.quorum.1
    have l2 := hr.threshold.1
    have l3 := hr.window.1
    have l4 := hr.grace.1
    simp only [Nat.reduceMul] at l1 l2 l3 l4
    steps [code $fn, readUint_at h hr.quorum, readUint_at h hr.threshold, readUint_at h hr.window, readUint_at h hr.grace,
      code $a, code $b, code 66, low64 l1, low64 l2, low64 l3, low64 l4, low64' l1, low64' l2, low64' l3, low64' l4,
      yes_gt (show r.quorumBps.toNat < 2 ^ 256 by omega) (show 10000 < 2 ^ 256 by omega),
      yes_gt (show r.thresholdBps.toNat < 2 ^ 256 by omega) (show 10000 < 2 ^ 256 by omega)]
    have z1 : r.window.toNat.toU256.eqCheck 0 = yes (r.window.toNat = 0) := yes_eq (b := 0) (by omega) (by omega)
    have z2 : r.grace.toNat.toU256.eqCheck 0 = yes (r.grace.toNat = 0) := yes_eq (b := 0) (by omega) (by omega)
    have hv := valid_iff (r := r)
    simp only [z1, z2, yes_not, yes_eq_zero, not_not, word_zero, ite_true]
    by_cases c1 : 10000 < r.quorumBps.toNat
    · simp only [c1, not_true_eq_false, ite_true, ite_false, yes_congr (iff_of_false id (show ¬ r.valid = true by rw [hv]; omega))]
    by_cases c2 : 10000 < r.thresholdBps.toNat
    · simp only [c1, c2, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
        yes_congr (iff_of_false id (show ¬ r.valid = true by rw [hv]; omega))]
    by_cases c3 : r.window.toNat = 0
    · simp only [c1, c2, c3, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
        yes_congr (iff_of_false id (show ¬ r.valid = true by rw [hv]; omega))]
    simp only [c1, c2, c3, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
      yes_congr (show (¬ r.grace.toNat = 0 ↔ r.valid = true) by rw [hv]; omega)])

rule_reader rule97_enter 103 97 64 65
rule_reader rule151_enter 104 151 68 69

end Knomosis.StepLaws
