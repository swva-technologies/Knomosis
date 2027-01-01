-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.LawGate.Index
import Knomosis.LawGate.Stored

/-!
Knomosis.LawGate.Pause: the steward's law on a room's agent, in `KnomosisLawGate` (MV.1e).
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisLawGate LegalKernel LegalKernel.Encoding LegalKernel.Authority LegalKernel.Agents LegalKernel.Governance LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {ret d n : U256} {f W q : Nat}
  {P R : Nat → Nat} {v : Nat → Bytes} {gs : Nat → List Field}

set_option maxRecDepth 8000 in
/-- **`AgentSteps.run` on a pause.** -/
theorem pause_enter {room : RoomId} {paused : Bool} {signer turn now : UInt64} {held : Amount} {get : RecordReader} (T : Table m f 128 P v) (Rw : Rows m f W R gs)
    (D : Words m 640 W q [.num room.toNat, .flag paused.toNat]) (hf : f ≤ 2 ^ 34)
    (h0 : gs 0 = (get (.room room)).elim [] recordFields) (h12 : gs 12 = (get (.law (.agent room))).elim [] agentFields)
    (v12 : v 12 = recordBytes (get (.law (.agent room))))
    (no : AgentAction.apply now signer held get (.pauseAgent room paused) = none → ∀ M, Table M f 128 P v → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes_ : ∀ L, AgentAction.apply now signer held get (.pauseAgent room paused) = some L → ∀ M, Table M f 128 P (upd v 12 (recordBytes (k := .law (.agent room)) (L (.agent room)))) →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 63 ⟨Nat.toU256 128 :: W.toU256 :: Nat.toU256 45 :: q.toU256 :: signer.toNat.toU256 :: turn.toNat.toU256 :: d :: n :: ret :: s, m⟩ Q := by
  have w12 := Rw.words 12 (by decide)
  have w0 := Rw.words 0 (by decide)
  have p12 := Rw.ptr 12 (by decide)
  have p0 : m.wordAt W = (R 0).toU256 := Rw.ptr 0 (by decide)
  have t12 : m.wordAt 512 = (P 12).toU256 := T.ptr 12 (by decide)
  have hW := Rw.low
  have hW' := Rw.high
  have e12 := w12.end_ (by omega)
  have e0 := w0.end_ (by omega)
  have ed := D.end_ (by omega)
  have hP := (T.held 12 (by decide)).high
  have lt {x y : Nat} (h : y + 32 + 32 * x ≤ f) : y < 2 ^ 256 := by omega
  cases hg : get (.law (.agent room)) with
  | none =>
    have l12 : (gs 12).length = 0 := by rw [h12, hg]; rfl
    steps_mem [code 63, p12, toNat_word (lt e12), w12.count, l12]
    exact no (by simp [AgentAction.apply, hg]) _ T.extend.extend
  | some g =>
  rw [hg] at h12 v12
  have l12 : (gs 12).length = 8 := by rw [h12]; rfl
  have g1 : m.wordAt (64 + R 12) = _ := w12.word (k := 1) (by rw [h12]; rfl) rfl (by omega)
  have f1 : m.wordAt (64 + q) = _ := D.word (k := 1) rfl rfl (by omega)
  cases hr : get (.room room) with
  | none =>
    have l0 : (gs 0).length = 0 := by rw [h0, hr]; rfl
    steps_mem [code 63, p12, p0, toNat_word (lt e12), toNat_word (lt e0), w12.count, l12, w0.count, l0]
    steps [code 15]
    exact no (by simp [AgentAction.apply, hr]) _ T.extend.extend.extend.extend
  | some r =>
  rw [hr] at h0
  have l0 : (gs 0).length = 17 := by rw [h0]; rfl
  have c0 : m.wordAt (R 0) = Nat.toU256 17 := by rw [w0.count, l0]
  have c12 : m.wordAt (R 12) = Nat.toU256 8 := by rw [w12.count, l12]
  have cq : m.wordAt q = Nat.toU256 2 := D.count
  have := signer.toNat_lt
  have := r.steward.toNat_lt
  rw [l0] at e0
  rw [l12] at e12
  simp only [List.length_cons, List.length_nil] at ed
  have g0 : m.wordAt (64 + R 0) = _ := w0.word (k := 1) (by rw [h0]; rfl) rfl (by omega)
  steps_mem [code 63, p12, p0, toNat_word (lt e12), toNat_word (lt e0), c12, c0, code 76, g0, g1, f1, cq,
    low64 signer.toNat_lt, low64' signer.toNat_lt, yes_eq (show signer.toNat < 2 ^ 256 by omega) (show r.steward.toNat < 2 ^ 256 by omega)]
  by_cases hs : signer = r.steward
  · subst hs
    rw [yes_is rfl, show (Nat.toU256 1).eqCheck 0 = Nat.toU256 0 by decide +kernel]
    steps_mem [code 13, code 76, c12, cq, g1, f1]
    by_cases hp : g.paused = paused
    · subst hp
      steps_mem [code 14, code 15]
      rw [ite_eq_right (by rw [yes_eq (by cases g.paused <;> decide) (by cases g.paused <;> decide), yes_is rfl]; decide +kernel)]
      exact no (by simp [AgentAction.apply, hg, hr]) _ (by simpa only [table_extend] using T)
    · rw [yes_eq (by cases paused <;> decide) (by cases g.paused <;> decide), yes_isnt (by revert hp; cases g.paused <;> cases paused <;> decide)]
      steps_mem [code 14, code 76, cq, f1, reverse_bytes, t12]
      have hpl : paused.toNat < 2 ^ 64 := by cases paused <;> decide
      rw [low64 hpl]
      have e : recordBytes (k := .law (.agent room)) (some g) = num g.account.toNat ++ (num g.paused.toNat ++ ((agentFields g).drop 2).flatMap Field.bytes) := agent_bytes g
      have e' : recordBytes (k := .law (.agent room)) (some { g with paused }) = num g.account.toNat ++ (num paused.toNat ++ ((agentFields g).drop 2).flatMap Field.bytes) := agent_bytes _
      refine yes_ _ (by simp [AgentAction.apply, hg, hr, hp]; rfl) _ ?_
      dsimp only
      rw [e']
      exact number_stored (by simpa only [table_extend] using T) (by decide) hpl (v12.trans e) (by rw [num_length]) (by simp only [wordAt_extend])
  · rw [yes_isnt fun h => hs (UInt64.toNat_inj.1 h), show (Nat.toU256 0).eqCheck 0 = Nat.toU256 1 by decide +kernel]
    steps_mem [code 13, code 15]
    exact no (by simp [AgentAction.apply, hg, hr, hs]) _ (by simpa only [table_extend] using T)

end Knomosis.LawGate
