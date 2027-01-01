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

variable {now : Turn} {signer : ActorId} {g : GovernanceState} {ds : Deals.DealState} {w : Nat → List UInt8}

/-- What the opened cells of a room action hold in a state, where the other values are `w`. -/
def roomCellsOf (g : GovernanceState) (ds : Deals.DealState) (signer : ActorId) (w : Nat → List UInt8) : RoomAction → RoomCells
  | .openRoom room .. => ⟨g.room? room, none, none, none, none, none, w⟩
  | .setRole room actor _ => ⟨g.room? room, g.role? room actor, none, none, none, none, w⟩
  | .propose room n _ => ⟨g.room? room, g.role? room signer, g.proposal? room n, none, none, none, w⟩
  | .castVote room n _ => ⟨none, g.role? room signer, g.proposal? room n, g.vote? room n signer, none, none, w⟩
  | .cancelProposal room n => ⟨g.room? room, none, g.proposal? room n, none, none, none, w⟩
  | .enact room n (.payout ..) | .enact room n (.agent ..) | .enact room n (.allowance ..) | .enact room n (.shares ..) => ⟨none, none, g.proposal? room n, none, none, none, w⟩
  | .enact room n (.deal t) => ⟨none, none, g.proposal? room n, none, ds.pool? t.pool, ds.deal? (treasuryOf room, n), w⟩
  | .enact room n (.charter ..) | .enact room n (.officers ..) => ⟨g.room? room, none, g.proposal? room n, none, none, none, w⟩

/-- Two tests of one fact, with what follows each. -/
theorem guard_map {α β : Type} {p q : Prop} [Decidable p] [Decidable q] {x : Option α} {y : Option β} {k : α → β} (h : p ↔ q)
    (hx : q → x.map k = y) : ((guard p : Option Unit).bind fun _ => x).map k = (guard q : Option Unit).bind fun _ => y := by
  by_cases hq : q
  · simp only [guard, h, hq, ite_true]; exact hx hq
  · simp only [guard, h, hq, ite_false]; rfl

/-- **What opening a deal does to the cells** is what `begunDeal` says; the pool's stays. -/
theorem begun_cells (now : Turn) (n : UInt64) (t : Deals.DealTerms) (ds : Deals.DealState) :
    (ds.openDeal now n t).map (fun ds' => (ds'.pool? t.pool, ds'.count? signer, ds'.deal? (t.payer, n))) =
      (begunDeal now (ds.pool? t.pool) (ds.deal? (t.payer, n)) t).map fun d => (ds.pool? t.pool, ds.count? signer, some d) := by
  simp only [Deals.DealState.openDeal, begunDeal, Option.bind_eq_bind]
  cases hp : ds.pool? t.pool with
  | none => rfl
  | some p =>
    simp only [Option.bind_some]
    by_cases h : t.valid ∧ now < t.last ∧ ds.deal? (t.payer, n) = none ∧ t.resource = p.resource ∧ t.amount ≤ p.maxDeal
    · simp only [Deals.DealState.pool?] at hp
      simp [guard, h, Deals.DealState.pool?, Deals.DealState.count?, Deals.DealState.deal?, hp]
    · simp only [guard, h, ite_false]; rfl

/-- **What an action does to the deals** is what `roomDeal` does to the deal's cell; the pool's stays. -/
theorem deal_cells (a : RoomAction) :
    (nextDeals now (.room a) signer ds).map (fun ds' => ((roomCellsOf g ds' signer w a).pool, (roomCellsOf g ds' signer w a).deal)) =
      (roomDeal now (roomCellsOf g ds signer w a).pool (roomCellsOf g ds signer w a).deal a).map ((roomCellsOf g ds signer w a).pool, ·) := by
  rcases a with _ | _ | _ | _ | _ | ⟨room, n, _ | _ | _ | terms | _ | _ | _⟩ <;> try rfl
  simp only [nextDeals, roomDeal, openedDeal, roomCellsOf]
  by_cases h : terms.payer = treasuryOf room
  · have b := congrArg (Option.map fun x => (x.1, x.2.2)) (begun_cells (signer := signer) now n terms ds)
    simp only [h, ite_true, Option.map_map] at b ⊢
    exact b
  · simp [h]

/-- **The law on the opened cells** is the ledger's law of the action. -/
theorem apply_cells (a : RoomAction) :
    (a.apply now signer g).map (roomCellsOf · ds signer w a) = roomLaw now signer (roomCellsOf g ds signer w a) a := by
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
