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

/-- A room action writes room cells and balances, and a deal it opens. -/
theorem not_mem_roomAction_writeCells {t : CellTag} (signer : ActorId) (a : RoomAction)
    (h_room : t.isRoom = false) (h_balance : ∀ r x, t ≠ .balance r x)
    (h_deal : ∀ d, t ≠ .deal d) : t ∉ RoomAction.writeCells signer a := by
  rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩ <;>
    cases t <;> simp_all [RoomAction.writeCells, CellTag.isRoom]

/-- And it reads room cells only, but for the pool of a deal it opens. -/
theorem not_mem_roomAction_readCells {t : CellTag} (signer : ActorId) (a : RoomAction)
    (h_room : t.isRoom = false) (h_pool : ∀ p, t ≠ .juryPool p) :
    t ∉ RoomAction.readCells signer a := by
  rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩ <;>
    cases t <;> simp_all [RoomAction.readCells, CellTag.isRoom]

/-- **A room action leaves the cells it does not declare alone.** -/
theorem roomDatum_apply_of_not_written {now : Turn} {signer : ActorId} {g g' : GovernanceState}
    {a : RoomAction} (h : a.apply now signer g = some g') {t : CellTag}
    (ht : t ∉ RoomAction.writeCells signer a) : roomDatum g' t = roomDatum g t := by
  have insert_ne {κ α : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
      (m : Std.TreeMap κ α cmp) {k k' : κ} (v : α) (hk : k' ≠ k) : (m.insert k v)[k']? = m[k']? := by
    rw [Std.TreeMap.getElem?_insert, ite_eq_right fun he => hk (Std.LawfulEqCmp.eq_of_compare he).symm]
  have erase_ne {κ α : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
      (m : Std.TreeMap κ α cmp) {k k' : κ} (hk : k' ≠ k) : (m.erase k)[k']? = m[k']? := by
    rw [Std.TreeMap.getElem?_erase, ite_eq_right fun he => hk (Std.LawfulEqCmp.eq_of_compare he).symm]
  rcases a with _ | ⟨_, _, _ | _⟩ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩
  all_goals
    simp only [RoomAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard,
      Option.pure_def, Option.some.injEq] at h
    simp only [RoomAction.writeCells, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    repeat (first | subst h | obtain ⟨_, h⟩ := h)
    cases t <;> first
      | rfl
      | exact congrArg _ (insert_ne _ _ (by simpa using ht))
      | exact congrArg _ (erase_ne _ (by simpa using ht))

/-- **A room action is a function of the cells it declares**: two states
    that agree on them take it or refuse it together, and agree on them
    afterwards. -/
theorem roomDatum_apply_congr (now : Turn) (signer : ActorId) {g g' : GovernanceState}
    (a : RoomAction)
    (h : ∀ t ∈ RoomAction.writeCells signer a ++ RoomAction.readCells signer a,
      roomDatum g t = roomDatum g' t) :
    ∀ t ∈ RoomAction.writeCells signer a ++ RoomAction.readCells signer a,
      (a.apply now signer g).map (roomDatum · t) = (a.apply now signer g').map (roomDatum · t) := by
  rcases a with _ | ⟨_, _, _ | _⟩ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩ <;>
    simp only [RoomAction.writeCells, RoomAction.readCells, roomDatum, List.cons_append,
      List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, CellDatum.room.injEq, CellDatum.role.injEq,
      CellDatum.proposal.injEq, CellDatum.vote.injEq, true_and] at h ⊢ <;>
    simp [RoomAction.apply, GovernanceState.room?, GovernanceState.role?,
      GovernanceState.proposal?, GovernanceState.vote?, h, Option.map_bind, Function.comp_def]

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

/-- **The rooms after a step are a function of the cells it opens**: from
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
    have key := roomDatum_apply_congr now signer ra (g := g) (g' := g') fun t ht => h t (by
      simp only [Action.writeCells, Action.readCells, List.mem_append, List.mem_cons] at ht ⊢
      rcases ht with ht | ht
      · exact .inl (.inl ht)
      · exact .inr (.inr (.inr ht)))
    have h_some : (ra.apply now signer g).isSome = (ra.apply now signer g').isSome := by
      obtain ⟨t, ht⟩ : ∃ t, t ∈ RoomAction.writeCells signer ra := by
        rcases ra with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩ <;> exact ⟨_, List.mem_cons_self⟩
      simpa using congrArg Option.isSome (key t (List.mem_append_left _ ht))
    refine ⟨h_some, fun t ht => ?_⟩
    simp only [nextGovernance]
    by_cases hw : t ∈ RoomAction.writeCells signer ra
    · have := key t (List.mem_append_left _ hw)
      cases h₁ : ra.apply now signer g <;> cases h₂ : ra.apply now signer g' <;>
        simp only [h₁, h₂, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq,
          Option.getD_none, Option.getD_some] at this ⊢
      · exact h t (List.mem_append_left _ ht)
      · exact this
    · simp only [Action.writeCells, List.mem_append, hw, false_or, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> rfl
  | _ =>
    simp only [nextGovernance]
    split
    · exact ⟨rfl, fun t ht => h t (List.mem_append_left _ ht)⟩
    · exact ⟨rfl, fun t ht => h t (List.mem_append_left _ ht)⟩

end FaultProof
end LegalKernel
