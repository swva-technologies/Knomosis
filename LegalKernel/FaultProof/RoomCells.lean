-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Authority.GovernanceGate
import LegalKernel.FaultProof.CellStore
import LegalKernel.FaultProof.StepVariants

/-!
# LegalKernel.FaultProof.RoomCells — a room action and its cells

Genesis Plan §8.11.  A room action touches the cells it declares and
looks at the cells it declares, nothing else.  So a verifier that opened
those cells can run the ledger's own rule on them
(`nextGovernance_congr`), and a cell it did not open has not moved
(`cellDatum_nextGovernance_of_not_written`).

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Governance

/-- What the rooms hold at a cell; nothing at a cell of another kind. -/
def roomDatum (g : GovernanceState) : CellTag → CellDatum
  | .room r         => .room g.rooms[r]?
  | .role r a       => .role g.roles[(r, a)]?
  | .proposal r n   => .proposal g.proposals[(r, n)]?
  | .vote r n a     => .vote g.votes[((r, n), a)]?
  | _               => .counter 0

/-- The cells the rooms fill. -/
def _root_.LegalKernel.FaultProof.CellTag.isRoom : CellTag → Bool
  | .room _ | .role _ _ | .proposal _ _ | .vote _ _ _ => true
  | _ => false

/-- A state's room cells are its rooms' cells. -/
theorem cellDatum_eq_roomDatum (es : ExtendedState) {t : CellTag} (h : t.isRoom = true) :
    cellDatum es t = roomDatum es.governance t := by
  cases t <;> first | rfl | cases h

/-- So states that hold the same at a cell have the same rooms there. -/
theorem roomDatum_of_cellDatum {es es' : ExtendedState} {t : CellTag}
    (h : cellDatum es t = cellDatum es' t) :
    roomDatum es.governance t = roomDatum es'.governance t := by
  cases t <;> first | rfl | exact h

/-- States have the same room at a cell if they have the same record there. -/
theorem roomDatum_eq_iff {g g' : GovernanceState} (k : Sigma roomTables.Key) :
    roomDatum g (roomCell k) = roomDatum g' (roomCell k) ↔
      roomTables.get g k.1 k.2 = roomTables.get g' k.1 k.2 := by
  rcases k with ⟨_ | _ | _ | _, k⟩
  · exact CellDatum.room.injEq .. ▸ Iff.rfl
  · exact CellDatum.role.injEq .. ▸ Iff.rfl
  · exact CellDatum.proposal.injEq .. ▸ Iff.rfl
  · exact CellDatum.vote.injEq .. ▸ Iff.rfl

/-- What holds of the cells of records, and wherever there is no room, holds
    of every cell. -/
theorem roomCell_cases {P : CellTag → Prop} (h : ∀ k, P (roomCell k))
    (h' : ∀ t : CellTag, t.isRoom = false → P t) (t : CellTag) : P t := by
  cases t <;> first
    | exact h' _ rfl
    | exact h ⟨.room, _⟩
    | exact h ⟨.role, _, _⟩
    | exact h ⟨.proposal, _, _⟩
    | exact h ⟨.vote, (_, _), _⟩

/-- Every state has the same at a cell that holds no room. -/
theorem roomDatum_other (g g' : GovernanceState) {t : CellTag} (h : t.isRoom = false) :
    roomDatum g t = roomDatum g' t := by
  cases t <;> first | rfl | cases h

/-- A room action writes room cells and balances, and a deal it opens. -/
theorem not_mem_roomAction_writeCells {t : CellTag} (signer : ActorId) (a : RoomAction)
    (h_room : t.isRoom = false) (h_balance : ∀ r x, t ≠ .balance r x)
    (h_deal : ∀ d, t ≠ .deal d) : t ∉ RoomAction.writeCells signer a := by
  rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩ <;> cases t <;>
    simp_all [RoomAction.writeCells, RoomAction.writes, RoomAction.payment?, roomCell, CellTag.isRoom]

/-- And it reads room cells only. -/
theorem not_mem_roomAction_readCells {t : CellTag} (signer : ActorId) (a : RoomAction)
    (h_room : t.isRoom = false) : t ∉ RoomAction.readCells signer a := by
  cases a <;> cases t <;>
    simp_all [RoomAction.readCells, RoomAction.reads, roomCell, CellTag.isRoom]

/-- **A room action leaves the cells it does not declare alone**, as every
    law does (`Lex.Law.get_run`). -/
theorem roomDatum_apply_of_not_written {now : Turn} {signer : ActorId} {g g' : GovernanceState}
    {a : RoomAction} (h : a.apply now signer g = some g') {t : CellTag}
    (ht : t ∉ RoomAction.writeCells signer a) : roomDatum g' t = roomDatum g t := by
  induction t using roomCell_cases with
  | h' t hr => exact roomDatum_other _ _ hr
  | h k =>
    exact (roomDatum_eq_iff k).mpr (Lex.Law.get_run h fun hk =>
      ht (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hk))))

/-! ## The rooms after any action -/

/-- **A step moves no room cell its action does not declare.** -/
theorem roomDatum_nextGovernance_of_not_written (now : Turn) (a : Action) (signer : ActorId)
    (g : GovernanceState) {t : CellTag} (ht : t ∉ a.writeCells signer) :
    roomDatum ((nextGovernance now a signer g).getD g) t = roomDatum g t := by
  cases a with
  | room ra =>
    cases h : ra.apply now signer g with
    | none => simp only [nextGovernance, h, Option.getD_none]
    | some g' =>
      simp only [nextGovernance, h, Option.getD_some]
      exact roomDatum_apply_of_not_written h fun hm => ht (List.mem_append_left _ hm)
  | _ => simp only [nextGovernance]; split <;> rfl

/-- **The rooms after a step are a function of the cells it opens**, as every
    law's outcome is of the records it names (`Lex.Law.run_congr`): from
    two states that agree on them it is taken or refused together, and
    the cells it writes come out the same. -/
theorem nextGovernance_congr (now : Turn) (a : Action) (signer : ActorId)
    {g g' : GovernanceState}
    (h : ∀ t ∈ a.writeCells signer ++ a.readCells signer, roomDatum g t = roomDatum g' t) :
    (nextGovernance now a signer g).isSome = (nextGovernance now a signer g').isSome ∧
      ∀ t ∈ a.writeCells signer,
        roomDatum ((nextGovernance now a signer g).getD g) t
          = roomDatum ((nextGovernance now a signer g').getD g') t := by
  cases a with
  | room ra =>
    obtain ⟨h_some, h_same⟩ := (ra.law now signer).run_congr (s := g) (s' := g') fun k hk =>
      (roomDatum_eq_iff k).mp (h _ (by
        simp only [Action.writeCells, Action.readCells, RoomAction.writeCells,
          RoomAction.readCells, List.mem_append, List.mem_cons] at hk ⊢
        exact hk.imp (fun hk => .inl (.inl (.inr (List.mem_map_of_mem hk))))
          fun hk => .inr (.inr (List.mem_map_of_mem hk))))
    refine ⟨h_some, fun t ht => ?_⟩
    replace h := h t (List.mem_append_left _ ht)
    clear ht
    induction t using roomCell_cases with
    | h' t hr => exact roomDatum_other _ _ hr
    | h k => exact (roomDatum_eq_iff k).mpr (h_same _ _ ((roomDatum_eq_iff k).mp h))
  | _ =>
    simp only [nextGovernance]
    split
    · exact ⟨rfl, fun t ht => h t (List.mem_append_left _ ht)⟩
    · exact ⟨rfl, fun t ht => h t (List.mem_append_left _ ht)⟩

end FaultProof
end LegalKernel
