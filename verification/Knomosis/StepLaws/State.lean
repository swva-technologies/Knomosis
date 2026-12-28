-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.RoomLaw

/-!
Knomosis.StepLaws.State: the law on the opened cells is the ledger's own law
on its state (MV.1e).
-/

namespace Knomosis.StepLaws

open LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance LegalKernel.Authority

variable {now : Turn} {signer : ActorId} {g : GovernanceState} {ds : Deals.DealState}

/-- What the opened cells of a room action hold in a state. -/
def roomCellsOf (g : GovernanceState) (ds : Deals.DealState) (signer : ActorId) : RoomAction → RoomCells
  | .openRoom room .. => ⟨g.room? room, none, none, none, none⟩
  | .setRole room actor _ => ⟨g.room? room, g.role? room actor, none, none, none⟩
  | .propose room n _ => ⟨g.room? room, g.role? room signer, g.proposal? room n, none, none⟩
  | .castVote room n _ => ⟨none, g.role? room signer, g.proposal? room n, g.vote? room n signer, none⟩
  | .cancelProposal room n => ⟨g.room? room, none, g.proposal? room n, none, none⟩
  | .enact room n (.payout ..) => ⟨none, none, g.proposal? room n, none, none⟩
  | .enact room n (.deal ..) => ⟨none, none, g.proposal? room n, none, ds.deal? (treasuryOf room, n)⟩
  | .enact room n _ => ⟨g.room? room, none, g.proposal? room n, none, none⟩

/-- Two tests of one fact, with what follows each. -/
theorem guard_map {α β : Type} {p q : Prop} [Decidable p] [Decidable q] {x : Option α} {y : Option β} {k : α → β} (h : p ↔ q)
    (hx : q → x.map k = y) : ((guard p : Option Unit).bind fun _ => x).map k = (guard q : Option Unit).bind fun _ => y := by
  by_cases hq : q
  · simp only [guard, h, hq, ite_true]; exact hx hq
  · simp only [guard, h, hq, ite_false]; rfl

/-- **What an action does to the deals** is what `roomDeal` does to the deal's cell. -/
theorem deal_cells (a : RoomAction) :
    (nextDeals now (.room a) signer ds).map (fun ds' => (roomCellsOf g ds' signer a).deal) =
      roomDeal now (roomCellsOf g ds signer a).deal a := by
  rcases a with _ | _ | _ | _ | _ | ⟨room, n, _ | _ | _ | terms⟩ <;> try rfl
  simp only [nextDeals, roomDeal, openedDeal, roomCellsOf, Deals.DealState.openDeal]
  by_cases h : terms.payer = treasuryOf room
  · by_cases h1 : terms.valid = true <;> by_cases h2 : now < terms.last <;> by_cases h3 : (treasuryOf room, n) ∈ ds.deals <;>
      simp [guard, h, h1, h2, h3, Deals.DealState.deal?] <;> split <;> rfl
  · simp [h]

/-- **The law on the opened cells** is the ledger's law of the action. -/
theorem apply_cells (a : RoomAction) :
    (a.apply now signer g).map (roomCellsOf · ds signer a) = roomLaw now signer (roomCellsOf g ds signer a) a := by
  cases a with
  | openRoom room reg st h x r1 r2 =>
    refine guard_map Iff.rfl fun _ => ?_
    simp [roomCellsOf, GovernanceState.room?]
  | setRole room actor b =>
    cases b <;> simp only [RoomAction.apply, roomLaw, roomCellsOf, Option.bind_eq_bind] <;> cases hr : g.room? room with
    | none => rfl
    | some r =>
      refine guard_map Iff.rfl fun _ => ?_
      simp [GovernanceState.room?, GovernanceState.role?]
  | propose room n x =>
    simp only [RoomAction.apply, roomLaw, roomCellsOf, Option.bind_eq_bind]
    cases hr : g.room? room with
    | none => rfl
    | some r =>
      refine guard_map Iff.rfl fun _ => ?_
      simp only [GovernanceState.room?] at hr
      simp [GovernanceState.room?, GovernanceState.role?, GovernanceState.proposal?, hr]
  | castVote room n x =>
    simp only [RoomAction.apply, roomLaw, roomCellsOf, Option.bind_eq_bind]
    cases hr : g.role? room signer with
    | none => rfl
    | some r =>
    cases hp : g.proposal? room n with
    | none => rfl
    | some p =>
      refine guard_map Iff.rfl fun _ => ?_
      simp only [GovernanceState.role?] at hr
      simp [GovernanceState.role?, GovernanceState.proposal?, GovernanceState.vote?, hr]
  | cancelProposal room n =>
    simp only [RoomAction.apply, roomLaw, roomCellsOf, Option.bind_eq_bind]
    cases hr : g.room? room with
    | none => rfl
    | some r =>
    cases hp : g.proposal? room n with
    | none => rfl
    | some p =>
      refine guard_map Iff.rfl fun _ => ?_
      simp only [GovernanceState.room?] at hr
      simp [GovernanceState.room?, GovernanceState.proposal?, hr]
  | enact room n x =>
    cases x <;> simp only [RoomAction.apply, roomLaw, roomCellsOf, Option.bind_eq_bind] <;> cases hp : g.proposal? room n with
    | none => rfl
    | some p =>
      refine guard_map Iff.rfl fun _ => ?_
      first
        | (simp [GovernanceState.proposal?]; done)
        | (cases hr : g.room? room with
           | none => rfl
           | some r => simp [GovernanceState.room?, GovernanceState.proposal?])

end Knomosis.StepLaws
