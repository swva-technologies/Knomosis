-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Tally

/-!
Knomosis.StepLaws.Cancelling: the law that cancels a proposal, from the
deployed bytes (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {d ret : U256} {xs : List UInt8}
  {f C : Nat} {P : Nat → Nat} {now : Turn} {signer : ActorId} {c : RoomCells}

set_option maxRecDepth 4000 in
/-- **`_cancel`** is the law. -/
theorem cancel_enter {room proposal : UInt64} (t : Table m f C P c.values)
    (hr : ∀ r, c.room = some r → r.charterHash.size = 32) (hp : ∀ p, c.proposal = some p → Effect.fieldsBounded p.effect)
    (hf : f + 2 ^ 20 < 2 ^ 64) (hQ : Lawful Q s f C c (roomLaw now signer c (.cancelProposal room proposal))) :
    Enter prog ctx 305 ⟨C.toU256 :: signer.toNat.toU256 :: ret :: s, m⟩ Q := by
  have hlow := t.low
  have hhigh := t.high
  obtain ⟨hp0, hlen0, hhi0, hlo0⟩ := t.length (i := 0) (by omega)
  obtain ⟨hp2, hlen2, hhi2, hlo2⟩ := t.length (i := 2) (by omega)
  rw [Nat.mul_zero, Nat.add_zero] at hp0
  have ls := signer.toNat_lt
  have hl0 : (c.values 0).length < 2 ^ 256 := by have := t.free.top; omega
  have hl2 : (c.values 2).length < 2 ^ 256 := by have := t.free.top; omega
  cases hroom : c.room with
  | none =>
    have hz : (c.values 0).length = 0 := room_empty.2 hroom
    steps_mem [code 305, code 42, code 25, hp0, hp2, hlen0, hz]
    refine hQ.no ?_ t.extend.extend.extend (by omega)
    simp only [roomLaw, RoomAction.rule, hroom]; rfl
  | some r =>
  cases hprop : c.proposal with
  | none =>
    have hz : (c.values 0).length ≠ 0 := by rw [ne_eq, show (c.values 0).length = 0 ↔ _ from room_empty, hroom]; simp
    have hz2 : (c.values 2).length = 0 := proposal_empty.2 hprop
    steps_mem [code 305, code 42, code 25, hp0, hp2, hlen0, hlen2, hz, hz2, zero_test hl0]
    refine hQ.no ?_ t.extend.extend.extend.extend (by omega)
    simp only [roomLaw, RoomAction.rule, hroom, hprop]; rfl
  | some p =>
    obtain ⟨A, B, hA, -, -, h9, hv⟩ := room_split r (hr r hroom)
    have hv0 : c.values 0 = A ++ (num r.members.toNat ++ B) := by
      change cellBytes c.room = _
      rw [hroom, ← hv]
    have hv2 : c.values 2 = cellBytes (some p) := congrArg cellBytes hprop
    obtain ⟨e1, e2⟩ := effect_length (hp p hprop)
    have hz : (c.values 0).length ≠ 0 := by rw [hv0, List.length_append, hA]; omega
    have hz2 : (c.values 2).length = (Encodable.encode p.effect).length + 108 := by rw [hv2, proposal_length]
    have w9 := num_word (t.held 0 (by omega)).str (hv0 ▸ num_front h9)
    have wo := num_word (t.held 2 (by omega)).str (hv2 ▸ tally_at p 11 (by omega))
    have wt := num_word (t.held 2 (by omega)).str (hv2 ▸ proposal_bytes p ▸ num_front (effect_tag p.effect))
    generalize hE : (Encodable.encode p.effect).length = e at *
    have hl3 : e + 108 < 2 ^ 256 := by omega
    have l1 := e1
    steps_mem [code 305, hp0, hp2, hlen0, hlen2, hz2, zero_test hl0, zero_test hl3, hz, yes_false, yes_not, not_false_eq_true]
    rw [show P 2 + 33 + (e + 9 * 11) = P 2 + (e + 108) + 24 by omega] at wo
    have wo : _ = p.outcome.ctorIdx := wo
    rw [Nat.add_zero] at wt
    have lo := outcome_lt p.outcome
    have lt := effectTag_lt p.effect
    have ls' := r.steward.toNat_lt
    steps_mem [code 42, hp0, hlen2, hz2, sub_lit, yes_gt, yes_lt, yes_eq_zero, reverse_enter, and_mask, and_mask', w9, low64 ls, yes_eq,
      show ¬ e + 108 < e + 108 - 108 by omega, show ¬ e + 108 - 9 < e + 108 - 108 by omega, not_false_eq_true, yes_not, wo, zero_test]
    have no (g : ¬ (signer = r.steward ∧ p.outcome = .pending ∧ p.effect.cancellable)) :
        roomLaw now signer c (.cancelProposal room proposal) = none := by
      simp only [roomLaw, RoomAction.rule, hroom, hprop, Option.bind_eq_bind, Option.bind_some, g, guard, ite_false]; rfl
    by_cases g1 : signer.toNat = r.steward.toNat
    on_goal 2 =>
      simp only [g1, not_false_eq_true, not_true_eq_false, ite_true, ite_false]
      steps_mem [code 45]
      exact hQ.no (no fun g => g1 (by rw [g.1])) t.extend.extend.extend.extend.extend.extend.extend (by omega)
    simp only [g1, not_true_eq_false, ite_false]
    have g1 := UInt64.toNat_inj.1 g1
    by_cases g2 : p.outcome.ctorIdx = 0
    on_goal 2 =>
      simp only [g2, not_false_eq_true]
      steps_mem [code 43, code 44, yes_eq_zero, yes_not]
      simp only [not_true_eq_false, not_false_eq_true, ite_true, ite_false]
      steps_mem [code 45]
      exact hQ.no (no fun g => g2 (outcome_zero.2 g.2.1)) t.extend.extend.extend.extend.extend.extend.extend.extend (by omega)
    simp only [g2, not_true_eq_false]
    steps_mem [code 43, code 44, yes_eq_zero, yes_not, reverse_enter, and_mask, wt, yes_eq, lit_sub', not_not]
    by_cases g3 : effectTag p.effect = 1
    · simp only [g3, not_true_eq_false, ite_false]
      steps_mem [code 45]
      exact hQ.no (no fun g => effectTag_one.1 g3 g.2.2) t.extend.extend.extend.extend.extend.extend.extend.extend.extend (by omega)
    simp only [g3, not_false_eq_true, ite_true]
    have g3 : p.effect.cancellable := by simpa using mt effectTag_one.2 g3
    refine hQ.yes (c' := { c with proposal := some { p with outcome := .cancelled } }) (P := P) (f' := f) ?_ ?_ (by omega)
    · simp only [roomLaw, RoomAction.rule, hroom, hprop, Option.bind_eq_bind, Option.bind_some, g1, outcome_zero.1 g2, g3, and_self, guard, ite_true]; rfl
    rw [show RoomCells.values _ = upd c.values 2 (Encodable.encode p.effect ++ nums ((tally p).set 11 2)) from funext fun i => by
      match i with
      | 2 => exact proposal_bytes _
      | 0 | 1 | 3 | _ + 4 => rfl]
    exact t.extend.extend.extend.extend.extend.extend.extend.extend.extend.tally (j := 2) (by omega) (by rw [hv2, proposal_bytes])
      (by rw [tally_length]; omega) (by omega) (by omega) (by simp only [wordAt_extend]; rfl)

end Knomosis.StepLaws
