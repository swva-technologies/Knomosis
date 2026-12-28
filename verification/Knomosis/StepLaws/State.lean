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
def roomCellsOf (g : GovernanceState) (ds : Deals.DealState) (signer : ActorId) (a : RoomAction) : RoomCells :=
  ⟨a.load signer g, match a with
    | .enact room n (.deal _) => ds.deal? (treasuryOf room, n)
    | _ => none⟩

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
  rw [RoomAction.apply_eq, Option.map_map]
  cases h : a.rule now signer (a.load signer g) with
  | none => simp only [roomLaw, roomCellsOf, h]; rfl
  | some c =>
    simp only [roomLaw, roomCellsOf, h, Option.map_some, Function.comp_apply, Option.some.injEq, RoomCells.mk.injEq, and_true]
    rcases a with _ | ⟨_, _, _ | _⟩ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩ <;>
      simp only [RoomAction.rule, RoomAction.load, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some, Option.pure_def, Option.some.injEq] at h <;>
      (repeat (first | subst h | obtain ⟨_, h⟩ := h)) <;>
      simp [RoomAction.load, RoomAction.writes, Lex.Law.store, roomTables, GovernanceState.room?, GovernanceState.role?,
        GovernanceState.proposal?, GovernanceState.vote?]

end Knomosis.StepLaws
