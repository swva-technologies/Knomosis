-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Opening

/-!
Knomosis.StepVMRoot.WriteTags: which action writes a cell of each kind (MV.1c).
-/

namespace Knomosis.StepVMRoot

open LegalKernel LegalKernel.FaultProof LegalKernel.Encoding LegalKernel.Authority

variable {st : LedgerAction} {id : Nat}

/-- The poster's budget leads. -/
theorem write_cells (st : LedgerAction) (id : Nat) :
    verifierWriteCells st id = .budget st.terms.poster :: tailCells st.action st.signer id := by
  unfold verifierWriteCells tailCells
  cases st.action <;> rfl

/-- Sorts out where a cell can stand. -/
local macro "sort_cells" h:ident : tactic => `(tactic| (
  rw [write_cells] at $h:ident
  unfold tailCells at $h:ident
  cases e : st.action with
  | room a => rw [e] at $h:ident; rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩ <;>
      simp [Action.writeCells, RoomAction.writeCells] at $h:ident <;> try exact $h
  | deal a => rw [e] at $h:ident; cases a <;> simp [Action.writeCells, DealAction.writeCells, paymentCells,
      Deals.DealAction.payment?, DealAction.writes] at $h:ident <;> try exact $h
  | swap a => rw [e] at $h:ident; cases a <;> simp [Action.writeCells, SwapAction.writeCells] at $h:ident <;> try exact $h
  | agent a => rw [e] at $h:ident; cases a <;> simp [Action.writeCells, AgentAction.writeCells, paymentCells, Agents.AgentAction.payment?,
      SwapAction.writeCells, Action.lawWrites] at $h:ident <;> try exact $h
  | _ => rw [e] at $h:ident; simp [Action.writeCells] at $h:ident <;> try simp_all))

/-- A nonce. -/
theorem writes_nonce {x : ActorId} (h : .nonce x ∈ verifierWriteCells st id) : x = st.signer := by
  sort_cells h

/-- A key. -/
theorem writes_registry {x : ActorId} (h : .registry x ∈ verifierWriteCells st id) : ∃ key, st.action = .replaceKey x key := by
  sort_cells h

/-- A policy. -/
theorem writes_policy {x : ActorId} (h : .localPolicy x ∈ verifierWriteCells st id) :
    (∃ p, st.action = .declareLocalPolicy p) ∨ st.action = .revokeLocalPolicy := by
  sort_cells h

/-- The counter of deposits. -/
theorem writes_deposits (h : .bridgeNextDeposit ∈ verifierWriteCells st id) :
    (∃ r x v dep, st.action = .deposit r x v dep) ∨ ∃ x u p dep q, st.action = .depositWithFee x u p dep q := by
  sort_cells h

/-- A withdrawal's record. -/
theorem writes_pending {w : Nat} (h : .bridgePending w ∈ verifierWriteCells st id) :
    w = id ∧ ∃ r x v rcp fee, st.action = .withdraw r x v rcp fee := by
  sort_cells h

/-- The counter of withdrawals. -/
theorem writes_counter (h : .bridgeNextWdId ∈ verifierWriteCells st id) : ∃ r x v rcp fee, st.action = .withdraw r x v rcp fee := by
  sort_cells h

/-- No balance stands later than the fourth place. -/
theorem no_late_balance {a : Action} {signer : ActorId} {r : ResourceId} {u : ActorId} :
    .balance r u ∉ (tailCells a signer id).drop 4 := by
  intro h
  unfold tailCells at h
  cases a with
  | room a => rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩ <;>
      simp [Action.writeCells, RoomAction.writeCells] at h
  | deal a => cases a <;> simp [Action.writeCells, DealAction.writeCells, paymentCells,
      Deals.DealAction.payment?, DealAction.writes] at h
  | swap a => cases a <;> simp [Action.writeCells, SwapAction.writeCells] at h
  | agent a => cases a <;> simp [Action.writeCells, AgentAction.writeCells, paymentCells, Agents.AgentAction.payment?,
      SwapAction.writeCells, Action.lawWrites] at h
  | _ => simp [Action.writeCells] at h

/-- A balance is among the first four of the rest. -/
theorem writes_balance {r : ResourceId} {u : ActorId} (h : .balance r u ∈ verifierWriteCells st id) :
    ∃ j < 4, (tailCells st.action st.signer id)[j]? = some (.balance r u) := by
  rw [write_cells] at h
  have h := (List.mem_cons.1 h).resolve_left nofun
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
  refine ⟨j, Decidable.byContradiction fun hj' => no_late_balance (a := st.action) (signer := st.signer) (id := id) (r := r) (u := u) (List.mem_iff_getElem?.2 ⟨j - 4, ?_⟩), hj⟩
  rw [List.getElem?_drop, show 4 + (j - 4) = j by omega]; exact hj

/-- A balance that is that early is written. -/
theorem early_balance {j : Nat} {r : ResourceId} {u : ActorId} (hj : j < 4)
    (h : (verifierCells st id)[j + 1]? = some (.balance r u)) :
    (tailCells st.action st.signer id)[j]? = some (.balance r u) := by
  unfold verifierCells at h
  rw [write_cells, List.cons_append, List.getElem?_cons_succ] at h
  by_cases hl : j < (tailCells st.action st.signer id).length
  · rwa [List.getElem?_append_left hl] at h
  · exfalso
    unfold tailCells at h hl
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    cases e : st.action with
    | room a =>
      rw [e] at h hl
      rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩ <;> rcases hj' with rfl | rfl | rfl | rfl <;>
        simp [Action.writeCells, RoomAction.writeCells, Action.readCells, RoomAction.readCells] at h hl
    | swap a =>
      rw [e] at h hl
      cases a <;> simp [Action.writeCells, SwapAction.writeCells] at hl <;> omega
    | agent a =>
      rw [e] at h hl
      cases a <;> rcases hj' with rfl | rfl | rfl | rfl <;>
        simp [Action.writeCells, AgentAction.writeCells, paymentCells, Agents.AgentAction.payment?,
      SwapAction.writeCells, Action.lawWrites, Action.readCells, AgentAction.readCells] at h hl
    | deal a =>
      rw [e] at h hl
      cases a <;> rcases hj' with rfl | rfl | rfl | rfl <;>
        simp [Action.writeCells, DealAction.writeCells, paymentCells, Deals.DealAction.payment?,
          DealAction.writes, Action.readCells] at h hl
    | _ =>
      rw [e] at h hl
      rcases hj' with rfl | rfl | rfl | rfl <;> simp [Action.writeCells, Action.readCells] at h hl

end Knomosis.StepVMRoot
