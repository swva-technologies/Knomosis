-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Answer

/-!
Knomosis.StepLaws.Room: `KnomosisStepLaws` on a room action, from its call to
its answer (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance
open LegalKernel.Authority
open Knomosis.StepVMRoot hiding prog code

variable {ctx : CallContext} {Q : Res → Prop} {pos n : Nat} {signer : ActorId} {xs : Bytes} {cs : Nat → Raw × Bytes}

set_option maxRecDepth 8000 in
/-- **A room action.**  The answer is the law on the seven values that the cells give, and there is none if one
of the cells cannot be a room's. -/
theorem room_run {a : RoomAction} (h : Question ctx a.tag xs signer.toNat pos cs n) (hv : ctx.value = 0) (hn : n ≤ 64) (hpos : pos < 2 ^ 64)
    (hx : xs = Encoding.RoomAction.encodeFields a) (ha : RoomAction.fieldsBounded a)
    (hj : ∀ i < n, ∃ j ≤ 18, (cs i).1.1 = j.toU256) (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (no : ∀ i < n, 15 ≤ (cs i).1.1.toNat → ¬ Stored (cs i).1.1.toNat (cs i).2 → ∀ z, Q (.reverted z))
    (hQ : (∀ i < n, 15 ≤ (cs i).1.1.toNat → Stored (cs i).1.1.toNat (cs i).2) → ∃ c : RoomCells, valuesOf cs n = c.values ∧
      c.Fits (enactedEffect a) ∧ ∀ (o : Option RoomCells), o = roomLaw (turnOf pos) signer c a →
        (reply (o.isSome = true) (o.getD c).values).length < 2 ^ 40 → Q (.finished (reply (o.isSome = true) (o.getD c).values))) :
    Enter prog ctx 0 ⟨[], .empty⟩ Q := by
  have hk : a.tag < 33 := by cases a <;> simp [RoomAction.tag]
  have hsw : ¬ (a.tag = 33 ∨ a.tag = 34) := by omega
  refine entry_enter h hv (by omega) fun M w t => ?_
  rw [first_enter rfl]
  refine cells_enter h hn (fun i hi => ?_) hlen (fun i hi _ => no i hi) (fun st M f P hf t => ?_) n 0 352 _ M rfl (by omega) t (fun _ h => absurd h (Nat.not_lt_zero _))
  · obtain ⟨j, h1, h2⟩ := hj i hi
    exact ⟨j, by omega, fun _ => h1, h2⟩
  obtain ⟨c, hc, fit, hQ⟩ := hQ fun i hi => st i hi hsw
  rw [hc] at t
  have hs := h.short
  refine (code 96).2 ?_
  have hlt : (Nat.toU256 n).ltCheck (Nat.toU256 n) = 0 := by rw [lt_zero (by omega) (by omega)]
  have fields {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := string_enter (ctx := ctx) (m := M) (ret := r) (s := s')
    (Q := Q') (b := 100) (o := 256) hs h.fields (by omega) h.size h.inside
  steps [asked]
  rw [ite_eq_left hlt, ite_eq_right (by rw [yes_not, yes_eq_zero, not_not]; exact hsw)]
  steps [byte_enter h.kind (by decide) (show a.tag < 256 by omega), Nat.toU256_add_toU256, Nat.reduceAdd, fields,
    account_enter h.signer (by decide) signer.toNat_lt]
  refine rooms_enter t hx ha fit h.bytes hpos (by omega) fun m' f' P' t' hf' => ?_
  steps []
  exact answer_enter t' (by omega) (fun i hi => by have := (t'.held i hi).high; omega) (hQ _ rfl)

end Knomosis.StepLaws
