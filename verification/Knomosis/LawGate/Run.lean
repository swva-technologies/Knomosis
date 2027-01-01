-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.LawGate.Trade
import Knomosis.LawGate.Shares

/-!
Knomosis.LawGate.Run: what a room's agent, its steward and its members ask for, in `KnomosisLawGate` (MV.1e).
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisLawGate LegalKernel LegalKernel.Encoding LegalKernel.Authority LegalKernel.Agents LegalKernel.Governance LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {ret d : U256} {f W q k pos n sg : Nat}
  {P R : Nat → Nat} {v : Nat → Bytes} {gs : Nat → List Field} {xs : Bytes} {cs : Nat → Raw × Bytes} {fit : Prop} [Decidable fit]

/-- The words of an action's fields. -/
def actionWords : AgentAction → List Field
  | .spend room number resource recipient amount => [.num room.toNat, .num number.toNat, .num resource.toNat, .num recipient.toNat, .amount amount]
  | .trade room round source amount least => tradeFields room round source amount least
  | .pauseAgent room paused => [.num room.toNat, .flag paused.toNat]
  | .payShare room member resource amount => [.num room.toNat, .num member.toNat, .num resource.toNat, .amount amount]
  | .returnShares room resource amount => [.num room.toNat, .num resource.toNat, .amount amount]

/-- **The records that an action declares**, as they stand in memory. -/
def Stored (get : RecordReader) (ks : List RecordKey) (v : Nat → Bytes) (gs : Nat → List Field) : Prop :=
  ∀ k ∈ ks, v (k.kind - 15) = recordBytes (get k) ∧ gs (k.kind - 15) = (get k).elim [] (recordWords k) ∧ ∀ x, get k = some x → k.codec.Fits x

/-- **The values afterwards**: the records that the action writes, and the others as they were. -/
def Written (v w : Nat → Bytes) (ks : List LawKey) (L : LawValues) : Prop :=
  (∀ k ∈ ks, w (k.kind - 15) = recordBytes (k := .law k) (L k)) ∧ ∀ i, (∀ k ∈ ks, k.kind - 15 ≠ i) → w i = v i

/-- Rows that were only read. -/
theorem rows_extend {c n : Nat} : Rows (m.extend c n) f W R gs ↔ Rows m f W R gs :=
  ⟨fun h => ⟨h.low, h.high, fun i hi => (wordAt_extend ..).symm.trans (h.ptr i hi), fun i hi => words_extend.1 (h.words i hi)⟩,
    fun h => ⟨h.low, h.high, fun i hi => (wordAt_extend ..).trans (h.ptr i hi), fun i hi => words_extend.2 (h.words i hi)⟩⟩

set_option maxRecDepth 8000 in
/-- **What only an agent does**: it is the agent of the room, and it is not paused. -/
theorem agent_enter {signer now : UInt64} {kind : Nat} (hk : kind = 43 ∨ kind = 44) {o : Option Agent} (T : Table m f 128 P v) (Rw : Rows m f W R gs) (hf : f ≤ 2 ^ 33)
    (h12 : gs 12 = o.elim [] agentFields) {a b : U256}
    (no : (∀ g, o = some g → ¬ (signer = g.account ∧ g.paused = false)) → ∀ M, Table M f 128 P v → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes_ : ∀ g, o = some g → signer = g.account → g.paused = false → ∀ M, (∀ a, M.wordAt a = m.wordAt a) → Table M f 128 P v → Rows M f W R gs →
      if kind = 43 then Enter prog ctx 74 ⟨Nat.toU256 128 :: (R 13).toU256 :: q.toU256 :: now.toNat.toU256 :: Nat.toU256 2425 :: ret :: s, M⟩ (Then prog ctx t_0979_c12 Q)
      else Enter prog ctx 75 ⟨Nat.toU256 128 :: (R 12).toU256 :: q.toU256 :: now.toNat.toU256 :: a :: b :: Nat.toU256 2425 :: ret :: s, M⟩ (Then prog ctx t_0979_c12 Q)) :
    Enter prog ctx 63 ⟨Nat.toU256 128 :: W.toU256 :: kind.toU256 :: q.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: a :: b :: ret :: s, m⟩ Q := by
  have w12 := Rw.words 12 (by decide)
  have p12 := Rw.ptr 12 (by decide)
  have p13 := Rw.ptr 13 (by decide)
  have hW := Rw.low
  have hW' := Rw.high
  have e12 := w12.end_ (by omega)
  cases o with
  | none =>
    have c12 : m.wordAt (R 12) = Nat.toU256 0 := by rw [w12.count, h12]; rfl
    rcases hk with rfl | rfl <;> steps_mem [code 63, p12, toNat_word (show R 12 < 2 ^ 256 by omega), c12] <;> exact no nofun _ (by simpa only [table_extend] using T)
  | some g =>
  have w12 : Words m (W + 512) f (R 12) (agentFields g) := by rw [h12] at w12; exact w12
  have e12 : R 12 + 32 + 32 * 8 ≤ f := w12.end_ (by omega)
  have c12 : m.wordAt (R 12) = Nat.toU256 8 := w12.count
  have g0 : m.wordAt (32 + R 12) = _ := w12.word (k := 0) rfl rfl (by omega)
  have g1 : m.wordAt (64 + R 12) = _ := w12.word (k := 1) rfl rfl (by omega)
  have l1 := signer.toNat_lt
  have l2 := g.account.toNat_lt
  have l3 : g.paused.toNat < 2 := by cases g.paused <;> decide
  rcases hk with rfl | rfl
  all_goals
    answer [code 63, p12, toNat_word (show R 12 < 2 ^ 256 by omega), c12, code 84, g0, low64 l1, low64' l1]
    by_cases k1 : signer.toNat = g.account.toNat
    swap
    · answer [k1]
      exact no (fun g' e h => by cases e; exact k1 (by rw [h.1])) _ (by simpa only [table_extend] using T)
    answer [k1, code 76, c12, g1]
    by_cases k2 : g.paused.toNat = 0
    swap
    · answer [k2, code 12]
      exact no (fun g' e h => by cases e; exact k2 (by rw [h.2]; rfl)) _ (by simpa only [table_extend] using T)
    answer [k2, code 12, p12, p13]
    exact yes_ g rfl (UInt64.toNat_inj.1 k1) (by revert k2; cases g.paused <;> decide) _ (fun _ => by simp only [wordAt_extend]) (by simpa only [table_extend] using T) (by simpa only [rows_extend] using Rw)

set_option maxRecDepth 8000 in
/-- **`AgentSteps.run`.** -/
theorem run_enter {a : AgentAction} {signer now : UInt64} {held : Amount} {get : RecordReader} (h : Question ctx k xs sg pos cs n fit)
    (hk : ∀ i < n, ∃ j < 256, (cs i).1.1 = j.toU256) (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (T : Table m f 128 P v) (Rw : Rows m f W R gs) (hf : f ≤ 2 ^ 33)
    (D : Words m 640 W q (actionWords a)) (ha : Encoding.Action.fieldsBounded (.agent a))
    (S : Stored get ((Action.agent a).lawWrites.map .law ++ (Action.agent a).lawReads) v gs)
    (bad : ∀ room round source amount least, a = .trade room round source amount least →
      (∀ i x, FirstCell cs n (Nat.toU256 0, source.toNat.toU256, (treasuryOf room).toNat.toU256) i → amountOf (cs i).2 ≠ some x) → ∀ z, Q (.reverted z))
    (bal : ∀ room round source amount least, a = .trade room round source amount least →
      ∀ i x, FirstCell cs n (Nat.toU256 0, source.toNat.toU256, (treasuryOf room).toNat.toU256) i → amountOf (cs i).2 = some x → held = x)
    (no : AgentAction.apply now signer held get a = none → ∀ M f' P' w, f' ≤ 2 ^ 34 → Table M f' 128 P' w → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes_ : ∀ L, AgentAction.apply now signer held get a = some L → ∀ M f' P' w, f' ≤ 2 ^ 34 + 128 → Table M f' 128 P' w → Written v w (Action.agent a).lawWrites L →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 63 ⟨Nat.toU256 128 :: W.toU256 :: (kindOf (.agent a)).toU256 :: q.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 ::
      (cellsAt xs.length).toU256 :: n.toU256 :: ret :: s, m⟩ Q := by
  cases a with
  | pauseAgent room paused =>
    obtain ⟨v12, h12, -⟩ := S (.law (.agent room)) (by simp [Action.lawWrites])
    obtain ⟨-, h0, -⟩ := S (.room room) (by simp [Action.lawReads])
    exact pause_enter T Rw D (by omega) h0 h12 v12 (fun e M hM => no e M _ _ _ (by omega) hM) fun L e M hM => yes_ L e M _ _ _ (by omega) hM
      ⟨fun k hk => by obtain rfl := List.mem_singleton.1 hk; rfl, fun i hi => ite_eq_right fun e => hi _ (List.mem_singleton.2 rfl) e.symm⟩
  | spend room number resource recipient amount =>
    obtain ⟨v13, h13, b13⟩ := S (.law (.allowance room number)) (by simp [Action.lawWrites])
    obtain ⟨-, h12, -⟩ := S (.law (.agent room)) (by simp [Action.lawReads])
    have D' := D
    unfold actionWords at D'
    have hW := Rw.low
    have hW' := Rw.high
    have w13 := Rw.words 13 (by decide)
    replace h13 : gs 13 = _ := h13
    rw [h13] at w13
    refine agent_enter (.inl rfl) T Rw hf h12 (fun hno M hM => no ?_ _ _ _ _ (by omega) hM) fun g hg hs hpa M hM TM RM => ?_
    · cases hg : get (.law (.agent room)) with
      | none => simp [AgentAction.apply, hg]
      | some g =>
        have := hno g hg
        cases ho : get (.law (.allowance room number)) with
        | none => simp [AgentAction.apply, hg, ho]
        | some a => simp only [AgentAction.apply, hg, ho, Option.bind_eq_bind, Option.bind_some, guard]; rw [if_neg fun h => this ⟨h.1, h.2.1⟩]; rfl
    rw [if_pos rfl]
    refine spend_enter TM ⟨fun t n e => (hM _).trans (D'.listed t n e), (hM _).trans D'.size, D'.place⟩ ha (by omega) (by omega) hW (h13 ▸ RM.words 13 (by decide)) v13 b13
      (fun hno M hM => ?_) fun a ho hyes M hM => ?_
    · steps []
      refine no ?_ _ _ _ _ (by omega) hM
      cases ho : get (.law (.allowance room number)) with
      | none => simp [AgentAction.apply, hg, ho]
      | some a =>
        have := hno a ho
        simp only [AgentAction.apply, hg, ho, Option.bind_eq_bind, Option.bind_some, guard]; rw [if_neg fun h => this h.2.2]; rfl
    · steps []
      refine yes_ _ (by simp only [AgentAction.apply, hg, ho, Option.bind_eq_bind, Option.bind_some, guard]; rw [if_pos ⟨hs, hpa, hyes⟩]; rfl) _ _ _ _ (by omega) hM ?_
      exact ⟨fun k hk => by obtain rfl := List.mem_singleton.1 hk; rfl, fun i hi => ite_eq_right fun e => hi _ (List.mem_singleton.2 rfl) e.symm⟩
  | trade room round source amount least =>
    obtain ⟨v12, h12, b12⟩ := S (.law (.agent room)) (by simp [Action.lawWrites])
    have D' := D
    unfold actionWords tradeFields at D'
    have hW := Rw.low
    have hW' := Rw.high
    have hb := bal _ _ _ _ _ rfl
    refine agent_enter (.inr rfl) T Rw hf h12 (fun hno M hM => no ?_ _ _ _ _ (by omega) hM) fun g hg hs hpa M hM TM RM => ?_
    · cases hg : get (.law (.agent room)) with
      | none => simp [AgentAction.apply, hg]
      | some g =>
        have := hno g hg
        simp only [AgentAction.apply, hg, Option.bind_eq_bind, Option.bind_some, guard]; rw [if_neg fun h => this ⟨h.1, h.2.1⟩]; rfl
    rw [if_neg (by decide)]
    replace h12 : gs 12 = _ := h12
    rw [hg] at h12 v12
    have w12 := RM.words 12 (by decide)
    rw [h12] at w12
    refine trade_enter h hk hlen TM hf ⟨fun t n e => (hM _).trans (D'.listed t n e), (hM _).trans D'.size, D'.place⟩ w12 v12 (by omega) hW
      ha.1 (b12 g hg) (fun e => bad _ _ _ _ _ rfl e) (fun i x hi hx hno M f' hf' hM => ?_) fun i x hi hx hyes M f' hf' hM => ?_
    · steps []
      refine no ?_ _ _ _ _ (by omega) hM
      obtain rfl := hb i x hi hx
      simp only [AgentAction.apply, hg, Option.bind_eq_bind, Option.bind_some, guard]; rw [if_neg fun h => hno h.2.2]; rfl
    · steps []
      obtain rfl := hb i x hi hx
      refine yes_ _ (by simp only [AgentAction.apply, hg, Option.bind_eq_bind, Option.bind_some, guard]; rw [if_pos ⟨hs, hpa, hyes⟩]; rfl) _ _ _ _ (by omega) hM ?_
      exact ⟨fun k hk => by obtain rfl := List.mem_singleton.1 hk; rfl, fun i hi => ite_eq_right fun e => hi _ (List.mem_singleton.2 rfl) e.symm⟩
  | payShare room member resource amount =>
    obtain ⟨v14, h14, b14⟩ := S (.law (.shares room)) (by simp [Action.lawWrites])
    obtain ⟨-, h15, -⟩ := S (.law (.lastShare room member)) (by simp [Action.lawWrites])
    obtain ⟨-, h1, -⟩ := S (.role room member) (by simp [Action.lawReads])
    have hW' := Rw.high
    have D' := D
    unfold actionWords at D'
    have p14 := Rw.ptr 14 (by decide)
    have w14 := Rw.words 14 (by decide)
    have e14 := w14.end_ (by have := Rw.low; omega)
    replace h14 : gs 14 = _ := h14
    rw [show kindOf (.agent (.payShare room member resource amount)) = 46 from rfl]
    cases hp : get (.law (.shares room)) with
    | none =>
      have c14 : m.wordAt (R 14) = Nat.toU256 0 := by rw [w14.count, h14, hp]; rfl
      answer [code 63, p14, toNat_word (show W + 448 < 2 ^ 256 by omega), toNat_word (show R 14 < 2 ^ 256 by omega), c14]
      exact no (by simp [AgentAction.apply, hp]) _ f _ _ (by omega) (by simpa only [table_extend] using T)
    | some p =>
      have c14 : m.wordAt (R 14) = Nat.toU256 6 := by rw [w14.count, h14, hp]; rfl
      answer [code 63, p14, toNat_word (show W + 448 < 2 ^ 256 by omega), toNat_word (show R 14 < 2 ^ 256 by omega), c14]
      rw [hp] at h14 v14
      refine share_enter (by simpa only [table_extend] using T) (by simpa only [rows_extend] using Rw) (by simpa only [words_extend] using D') (by omega) ha (b14 p hp) h1 h14 h15 v14
        (fun hno M hM => ?_) fun t ht hyes M f' P' hf' hM => ?_
      · steps [code 16]
        refine no ?_ _ _ _ _ (by omega) hM
        cases ho : get (.role room member) with
        | none => simp [AgentAction.apply, hp, ho]
        | some t =>
          have := hno t ho
          simp only [MayShare] at this
          simp [AgentAction.apply, hp, ho, this]
      · steps [code 16]
        have hy : t < p.opened ∧ get (.law (.lastShare room member)) ≠ some p.number ∧ now ≤ p.last ∧ resource = p.resource ∧ amount = p.each := hyes
        refine yes_ _ (by simp only [AgentAction.apply, hp, ht, Option.bind_eq_bind, Option.bind_some, guard]; rw [if_pos hy]; rfl) _ _ _ _ (by omega) hM ?_
        refine ⟨fun k hk => ?_, fun i hi => ?_⟩
        · rcases List.mem_cons.1 hk with rfl | hk
          · rfl
          · obtain rfl := List.mem_singleton.1 hk; rfl
        · have h1 : (i ≠ 14) := (hi (.shares room) (by simp [Action.lawWrites])).symm
          have h2 : (i ≠ 15) := (hi (.lastShare room member) (by simp [Action.lawWrites])).symm
          simp only [upd, h1, h2, ite_false]
  | returnShares room resource amount =>
    obtain ⟨v14, h14, b14⟩ := S (.law (.shares room)) (by simp [Action.lawWrites])
    have hW' := Rw.high
    have D' := D
    unfold actionWords at D'
    have p14 := Rw.ptr 14 (by decide)
    have w14 := Rw.words 14 (by decide)
    have e14 := w14.end_ (by have := Rw.low; omega)
    replace h14 : gs 14 = _ := h14
    rw [show kindOf (.agent (.returnShares room resource amount)) = 47 from rfl]
    cases hp : get (.law (.shares room)) with
    | none =>
      have c14 : m.wordAt (R 14) = Nat.toU256 0 := by rw [w14.count, h14, hp]; rfl
      answer [code 63, p14, toNat_word (show W + 448 < 2 ^ 256 by omega), toNat_word (show R 14 < 2 ^ 256 by omega), c14]
      exact no (by simp [AgentAction.apply, hp]) _ f _ _ (by omega) (by simpa only [table_extend] using T)
    | some p =>
      have c14 : m.wordAt (R 14) = Nat.toU256 6 := by rw [w14.count, h14, hp]; rfl
      answer [code 63, p14, toNat_word (show W + 448 < 2 ^ 256 by omega), toNat_word (show R 14 < 2 ^ 256 by omega), c14]
      rw [hp] at h14 v14
      refine return_enter (by simpa only [table_extend] using T) (by simpa only [rows_extend] using Rw) (by simpa only [words_extend] using D') (by omega) ha (b14 p hp) h14
        (fun hno M hM => ?_) fun hyes M f' P' hf' hM => ?_
      · steps [code 107, code 16]
        exact no (by simp only [AgentAction.apply, hp]; simpa using hno) _ _ _ _ (by omega) hM
      · steps [code 107, code 16]
        refine yes_ (fun _ => none) (by simp [AgentAction.apply, hp, hyes]) _ _ _ _ (by omega) hM ?_
        exact ⟨fun k hk => by obtain rfl := List.mem_singleton.1 hk; rfl, fun i hi => ite_eq_right fun e => hi _ (List.mem_singleton.2 rfl) e.symm⟩

end Knomosis.LawGate
