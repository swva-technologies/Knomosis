-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.State

/-!
Knomosis.StepLaws.DealLaw: the laws of deals and juries on the cells that a
step opens, and why they are the ledger's (MV.1e).
-/

namespace Knomosis.StepLaws

open LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance LegalKernel.Authority LegalKernel.Deals

/-- What the cells of a deal action hold. -/
structure DealCells where
  /-- The jury pool. -/
  pool : Option JuryPool
  /-- The place in it. -/
  place : Option Place
  /-- How many deals the signer opened. -/
  count : Option UInt64
  /-- The deal. -/
  deal : Option Deal
  /-- The signer's ballot. -/
  ballot : Option Side
  deriving DecidableEq

/-- No cell holds anything. -/
def DealCells.empty : DealCells := ⟨none, none, none, none, none⟩

/-- The sixteen values of the contract. -/
def DealCells.values (c : DealCells) : Nat → List UInt8
  | 7 => cellBytes c.pool
  | 8 => cellBytes c.place
  | 9 => cellBytes c.count
  | 10 => cellBytes c.deal
  | 11 => cellBytes c.ballot
  | _ => []

/-- **The law of a deal action** (`DealAction.apply`), on the cells that its step opens. -/
def dealLaw (now : Turn) (signer : ActorId) (c : DealCells) : DealAction → Option DealCells
  | .openPool _ resource maxDeal => do
    guard (c.pool = none)
    return { c with pool := some ⟨signer, 0, resource, maxDeal⟩ }
  | .setPlace _ place juror => do
    let p ← c.pool
    if juror = 0 then
      let m ← c.place
      if signer = m.actor ∧ m.left = none then
        return { c with place := some { m with left := some now } }
      else
        guard (signer = p.keeper ∧ m.removed = none)
        return { c with place := some { m with removed := some now } }
    else
      guard (signer = p.keeper ∧ place = p.places ∧ place.toNat + 1 < 2 ^ 64)
      return { c with pool := some { p with places := place + 1 }, place := some ⟨juror, now, none, none⟩ }
  | .openDeal number t => do
    guard (signer = t.payer ∧ number = c.count.getD 0 ∧ number.toNat + 1 < 2 ^ 64)
    let d ← begunDeal now c.pool c.deal t
    return { c with deal := some d, count := some (number + 1) }
  | .accept _ => do
    let d ← c.deal
    guard (signer = d.terms.payee ∧ d.accepted = false ∧ now < d.terms.last)
    return { c with deal := some { d with accepted := true } }
  | .offer _ share _ resource deposit => do
    let d ← c.deal
    let side ← d.sideOf signer
    guard (d.accepted ∧ d.result now = none ∧ d.offer side = none ∧ share ≤ d.terms.amount ∧
      resource = d.terms.resource ∧ deposit = (if side = .payee then d.terms.deposit else 0))
    return { c with deal := some (d.afterOffer side now share) }
  | .ballot deal pool onAppeal seat place period random choice resource pay => do
    let d ← c.deal
    let r ← d.round onAppeal
    let m ← c.place
    guard (pool = d.terms.pool ∧ d.result now = none ∧ (onAppeal ∨ d.appeal = none) ∧
      resource = d.terms.resource ∧ pay = d.jurorPay onAppeal ∧
      period.toNat = r.drawPeriod ∧ r.drawPeriod * drawTurns ≤ now.toNat ∧
      seat.toNat < r.seats onAppeal now ∧ r.cast < jurySize onAppeal ∧
      d.places ≠ 0 ∧ pick random deal onAppeal seat % d.places.toNat = place.toNat ∧
      m.actor = signer ∧ m.sits d.opened r.start ∧ d.sideOf signer = none ∧ signer ≠ d.terms.payer ∧ c.ballot = none)
    return { c with deal := some (d.afterBallot onAppeal (r.vote onAppeal now choice)), ballot := some choice }
  | .appeal _ resource bond => do
    let d ← c.deal
    let side ← d.sideOf signer
    let r ← d.first
    let (_, winner) ← r.decided
    guard (side = winner.other ∧ d.appeal = none ∧ d.result now = none ∧ resource = d.terms.resource ∧ bond = d.bond)
    return { c with deal := some { d with appeal := some (.begin now, signer) } }
  | .close _ resource payee appellant toPayer toPayee toAppellant => do
    let d ← c.deal
    let res ← (d.result now).or (if d.first = none then (d.sideOf signer).map d.giveUp else none)
    guard (resource = d.terms.resource ∧ payee = d.terms.payee ∧
      appellant = d.appellant ∧ (toPayer, toPayee, toAppellant) = d.split res)
    return { c with deal := none }

variable {now : Turn} {signer : ActorId} {ds : DealState}

/-- What the opened cells of a deal action hold in a state. -/
def dealCellsOf (ds : DealState) (signer : ActorId) : DealAction → DealCells
  | .openPool pool _ _ => ⟨ds.pool? pool, none, none, none, none⟩
  | .setPlace pool place _ => ⟨ds.pool? pool, ds.place? pool place, none, none, none⟩
  | .openDeal n t => ⟨ds.pool? t.pool, none, ds.count? signer, ds.deal? (t.payer, n), none⟩
  | .accept d | .offer d _ _ _ _ | .appeal d _ _ | .close d _ _ _ _ _ _ => ⟨none, none, none, ds.deal? d, none⟩
  | .ballot d pool _ _ place _ _ _ _ _ => ⟨none, ds.place? pool place, none, ds.deal? d, ds.ballot? d signer⟩

/-- **The law on the opened cells** is the ledger's law of the action. -/
theorem apply_dealCells (a : DealAction) :
    (a.apply now signer ds).map (dealCellsOf · signer a) = dealLaw now signer (dealCellsOf ds signer a) a := by
  cases a with
  | openPool p x y =>
    refine guard_map Iff.rfl fun _ => ?_
    simp [dealCellsOf, DealState.pool?]
  | setPlace p i j =>
    simp only [DealAction.apply, dealLaw, dealCellsOf, Option.bind_eq_bind]
    cases hp : ds.pool? p with
    | none => rfl
    | some q =>
      simp only [Option.bind_some]
      split
      · cases hm : ds.place? p i with
        | none => rfl
        | some m =>
          simp only [Option.bind_some]
          simp only [DealState.pool?] at hp
          split
          · simp [DealState.pool?, DealState.place?, hp]
          · refine guard_map Iff.rfl fun _ => ?_
            simp [DealState.pool?, DealState.place?, hp]
      · refine guard_map Iff.rfl fun _ => ?_
        simp [DealState.pool?, DealState.place?]
  | openDeal n t =>
    simp only [DealAction.apply, dealLaw, dealCellsOf, Option.bind_eq_bind]
    refine guard_map Iff.rfl fun _ => ?_
    have b := begun_cells (signer := signer) now n t ds
    cases ho : ds.openDeal now n t with
    | none =>
      rw [ho] at b
      cases hb : begunDeal now (ds.pool? t.pool) (ds.deal? (t.payer, n)) t with
      | none => rfl
      | some e => rw [hb] at b; cases b
    | some ds' =>
      rw [ho] at b
      cases hb : begunDeal now (ds.pool? t.pool) (ds.deal? (t.payer, n)) t with
      | none => rw [hb] at b; cases b
      | some e =>
        rw [hb] at b
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, DealState.pool?, DealState.count?, DealState.deal?] at b
        simp [DealState.pool?, DealState.count?, DealState.deal?, b.1, b.2.2]
  | accept d =>
    simp only [DealAction.apply, dealLaw, dealCellsOf, Option.bind_eq_bind]
    cases hd : ds.deal? d with
    | none => rfl
    | some e =>
      refine guard_map Iff.rfl fun _ => ?_
      simp [DealState.deal?]
  | offer d share file r dep =>
    simp only [DealAction.apply, dealLaw, dealCellsOf, Option.bind_eq_bind]
    cases hd : ds.deal? d with
    | none => rfl
    | some e =>
    simp only [Option.bind_some]
    cases hs : e.sideOf signer with
    | none => rfl
    | some z =>
      refine guard_map Iff.rfl fun _ => ?_
      simp [DealState.deal?]
  | ballot d p b seat i per rnd ch r v =>
    simp only [DealAction.apply, dealLaw, dealCellsOf, Option.bind_eq_bind]
    cases hd : ds.deal? d with
    | none => rfl
    | some e =>
    simp only [Option.bind_some]
    cases hs : e.round b with
    | none => rfl
    | some z =>
    cases hp : ds.place? p i with
    | none => rfl
    | some q =>
      refine guard_map Iff.rfl fun _ => ?_
      simp only [DealState.place?] at hp
      simp [DealState.place?, DealState.deal?, DealState.ballot?, hp]
  | appeal d r v =>
    simp only [DealAction.apply, dealLaw, dealCellsOf, Option.bind_eq_bind]
    cases hd : ds.deal? d with
    | none => rfl
    | some e =>
    simp only [Option.bind_some]
    cases hs : e.sideOf signer with
    | none => rfl
    | some z =>
    simp only [Option.bind_some]
    cases hr : e.first with
    | none => rfl
    | some q =>
    simp only [Option.bind_some]
    cases hw : q.decided with
    | none => rfl
    | some w =>
      refine guard_map Iff.rfl fun _ => ?_
      simp [DealState.deal?]
  | close d r pe ap x y z =>
    simp only [DealAction.apply, dealLaw, dealCellsOf, Option.bind_eq_bind]
    cases hd : ds.deal? d with
    | none => rfl
    | some e =>
    simp only [Option.bind_some]
    cases hs : (e.result now).or (if e.first = none then (e.sideOf signer).map e.giveUp else none) with
    | none => rfl
    | some res =>
      refine guard_map Iff.rfl fun _ => ?_
      simp [DealState.deal?]

end Knomosis.StepLaws
