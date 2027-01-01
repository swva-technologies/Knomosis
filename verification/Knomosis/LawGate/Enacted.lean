-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.LawGate.Enact

/-!
Knomosis.LawGate.Enacted: `AgentSteps.enact` is `enactLaw`, in `KnomosisLawGate` (MV.1e).
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisLawGate LegalKernel LegalKernel.Encoding LegalKernel.Authority LegalKernel.Agents LegalKernel.Governance LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {ret : U256} {f W : Nat}
  {P R : Nat → Nat} {v : Nat → Bytes} {gs : Nat → List Field} {xs : Bytes}

/-- **`AgentSteps.enact`** is the rule for what an enacted effect writes. -/
theorem enact_enter {D : Nat} {room : RoomId} {number : ProposalId} {effect : Effect} {now : UInt64} {get : RecordReader} (hg : Gated (.room (.enact room number effect)))
    (hb : Effect.fieldsBounded effect) (hx : xs = Encoding.Codec.roomAction.encodeFields (.enact room number effect)) (h : BytesIn ctx D.toU256 xs) (hD : D < 2 ^ 32)
    (T : Table m f 128 P v) (Rw : Rows m f W R gs) (hf : f ≤ 2 ^ 33)
    (S : Stored get ((Action.room (.enact room number effect)).lawWrites.map .law ++ (Action.room (.enact room number effect)).lawReads) v gs)
    (no : enactLaw now room number get effect = none → ∀ M f' P' w, f' ≤ 2 ^ 34 → Table M f' 128 P' w → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes_ : ∀ L, enactLaw now room number get effect = some L → ∀ M f' P' w, f' ≤ 2 ^ 34 + 128 → Table M f' 128 P' w →
      Written v w (Action.room (.enact room number effect)).lawWrites L → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 62 ⟨Nat.toU256 128 :: W.toU256 :: D.toU256 :: xs.length.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have one {i : Nat} {x : Bytes} {k : LawKey} {L : LawValues} (hi : k.kind - 15 = i) (e : x = recordBytes (k := .law k) (L k)) : Written v (upd v i x) [k] L :=
    ⟨fun l hl => by obtain rfl := List.mem_singleton.1 hl; rw [← e, ← hi]; exact ite_eq_left rfl, fun j hj => ite_eq_right fun e => hj _ (List.mem_singleton.2 rfl) (hi.trans e.symm)⟩
  cases effect with
  | agent account trades =>
    obtain ⟨v12, h12, -⟩ := S (.law (.agent room)) (by simp [Action.lawWrites])
    have lT : (((agentFields ⟨account, false, trades, 0⟩).drop 2 |>.take 5).flatMap Field.bytes).length = 141 := by
      simp only [agentFields, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.take, List.drop, List.length_append, Field.bytes, num_length, amount_length]
    have e : xs = num room.toNat ++ (num number.toNat ++ (num 4 ++ (num account.toNat ++ ((agentFields ⟨account, false, trades, 0⟩).drop 2 |>.take 5).flatMap Field.bytes))) := by
      rw [hx]
      simp only [agentFields, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.take, List.drop]; rfl
    have hl : xs.length = 177 := by rw [e]; simp only [List.length_append, num_length, lT]
    rw [has_all] at e
    simp only [has_both, num_length, Nat.zero_add, Nat.reduceAdd] at e
    obtain ⟨⟨-, -, t4, tA, tT⟩, -⟩ := e
    unfold Has at tA tT
    rw [num_length] at tA
    rw [lT] at tT
    exact newAgent_enter (room := room) T Rw h hl hD (by omega) ⟨by decide, t4⟩ tA tT h12 fun M P' f' hf' hM =>
      yes_ _ rfl M f' P' _ (by omega) hM (one rfl rfl)
  | allowance n terms =>
    have lT : (((allowanceFields ⟨terms, 0, 0, 0⟩).take 6).flatMap Field.bytes).length = 102 := by
      simp only [allowanceFields, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.take, List.length_append, Field.bytes, num_length, amount_length]
    have e : xs = num room.toNat ++ (num number.toNat ++ (num 5 ++ (num n.toNat ++ ((allowanceFields ⟨terms, 0, 0, 0⟩).take 6).flatMap Field.bytes))) := by
      rw [hx]
      simp only [allowanceFields, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.take]; rfl
    have hl : xs.length = 138 := by rw [e]; simp only [List.length_append, num_length, lT]
    have tP : Tagged xs 87 6 32 terms.perPeriod := (allowance_fields (room := room) (number := number) (n := n) hb.2 hx).1
    rw [has_all] at e
    simp only [has_both, num_length, Nat.zero_add, Nat.reduceAdd] at e
    obtain ⟨⟨-, -, t5, -, tT⟩, -⟩ := e
    unfold Has at tT
    rw [lT, List.take_of_length_le (by rw [List.length_drop]; omega)] at tT
    refine newAllowance_enter (room := room) (number := n) T h hl hD (by omega) ⟨by decide, t5⟩ tP tT fun M P' f' hf' hM => yes_ _ rfl M f' P' _ (by omega) hM (one rfl rfl)
  | shares resource each count window =>
    have hb : each < 2 ^ 256 := hb
    obtain ⟨-, h2, -⟩ := S (.proposal room number) (by simp [Action.lawReads])
    obtain ⟨-, h14, -⟩ := S (.law (.shares room)) (by simp [Action.lawWrites])
    have e : xs = num room.toNat ++ (num number.toNat ++ (num 6 ++ ((num resource.toNat ++ encodeAmount each) ++ (num count.toNat ++ num window.toNat)))) := by
      rw [hx]; simp only [List.append_assoc]; rfl
    have lB : (num resource.toNat ++ encodeAmount each).length = 42 := by simp only [List.length_append, num_length, amount_length]
    have hl : xs.length = 87 := by rw [e]; simp only [List.length_append, num_length, amount_length]
    generalize hB : num resource.toNat ++ encodeAmount each = B at *
    rw [has_all] at e
    simp only [has_both, num_length, lB, Nat.zero_add, Nat.reduceAdd] at e
    obtain ⟨⟨-, tN, t6, tB, tC, tW⟩, -⟩ := e
    unfold Has at tN tB tC
    rw [num_length] at tN tC
    rw [lB] at tB
    refine newShares_enter (room := room) (number := number) T Rw h hl hD (by omega) ⟨by decide, t6⟩ ⟨window.toNat_lt, tW⟩ tN (tB.trans hB.symm) tC h2 h14
      (fun hn M hM => no ?_ M f _ _ (by omega) hM) fun p hp hs hlt M P' f' hf' hM =>
        yes_ (fun | .shares _ => some ⟨number, resource, each, p.opened, count, now + window⟩ | _ => none) ?_ M f' P' _ (by omega) hM ?_
    · cases hp : get (.proposal room number) with
      | none => simp only [enactLaw, hp]; rfl
      | some p => simp only [enactLaw, hp, Option.bind_eq_bind, Option.bind_some, guard]; rw [if_neg (hn p hp)]; rfl
    · simp only [enactLaw, hp, Option.bind_eq_bind, Option.bind_some, guard]; rw [if_pos ⟨hs, hlt⟩]; rfl
    · exact one rfl rfl
  | _ => exact hg.elim

end Knomosis.LawGate
