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

/-- The twelve values of the contract. -/
def DealCells.values (c : DealCells) : Nat → List UInt8
  | 7 => cellBytes c.pool
  | 8 => cellBytes c.place
  | 9 => cellBytes c.count
  | 10 => cellBytes c.deal
  | 11 => cellBytes c.ballot
  | _ => []

/-- **A deal opened** with these terms, on its cell (`DealState.openDeal`). -/
def begunDeal (now : Turn) (d : Option Deal) (t : DealTerms) : Option Deal :=
  if t.valid ∧ now < t.last ∧ d = none then some ⟨t, false, none, none, 0, none, none⟩ else none

/-- A room opens it the same way, if it pays. -/
theorem openedDeal_eq (now : Turn) (room : RoomId) (d : Option Deal) (t : DealTerms) :
    openedDeal now room d t = if t.payer = treasuryOf room then begunDeal now d t else none := by
  unfold openedDeal begunDeal
  by_cases h : t.payer = treasuryOf room <;> simp [h]

/-- **The law of a deal action** (`DealAction.apply`), on the cells that its step opens. -/
def dealLaw (now : Turn) (signer : ActorId) (c : DealCells) : DealAction → Option DealCells
  | .openPool _ maxDeal maxOpen => do
    guard (c.pool = none)
    return { c with pool := some ⟨signer, 0, maxDeal, maxOpen, 0⟩ }
  | .setPlace _ place juror => do
    let p ← c.pool
    if juror = 0 then
      let m ← c.place
      guard ((signer = p.keeper ∨ signer = m.actor) ∧ m.left = none)
      return { c with place := some { m with left := some now } }
    else
      guard (signer = p.keeper ∧ place.toNat + 1 < 2 ^ 64 ∧ (place = p.places ∨ c.place.any (·.free now)))
      return { c with pool := some { p with places := max p.places (place + 1) }, place := some ⟨juror, now, none⟩ }
  | .openDeal number t => do
    guard (signer = t.payer ∧ number = c.count.getD 0 ∧ number.toNat + 1 < 2 ^ 64)
    let d ← begunDeal now c.deal t
    return { c with deal := some d, count := some (number + 1) }
  | .accept _ pool => do
    let d ← c.deal
    let p ← c.pool
    guard (pool = d.terms.pool ∧ signer = d.terms.payee ∧ d.accepted = false ∧ now < d.terms.last ∧
      d.terms.amount ≤ p.maxDeal ∧ p.opened + d.terms.amount ≤ p.maxOpen)
    return { c with deal := some { d with accepted := true }, pool := some { p with opened := p.opened + d.terms.amount } }
  | .offer _ pool share _ resource deposit => do
    let d ← c.deal
    let side ← d.sideOf signer
    let p ← c.pool
    guard (pool = d.terms.pool ∧ d.accepted ∧ d.result now = none ∧ d.offer side = none ∧ share ≤ d.terms.amount ∧
      resource = d.terms.resource ∧ deposit = (if side = .payee then d.terms.deposit else 0))
    return { c with deal := some (d.afterOffer side now p.places share) }
  | .ballot deal pool onAppeal seat place period random choice resource pay => do
    let d ← c.deal
    let r ← d.round onAppeal
    let m ← c.place
    guard (pool = d.terms.pool ∧ d.result now = none ∧ (onAppeal ∨ d.appeal = none) ∧
      resource = d.terms.resource ∧ pay = d.pay ∧
      period.toNat = r.drawPeriod ∧ r.drawPeriod * drawTurns ≤ now.toNat ∧
      seat.toNat < r.seats onAppeal now ∧ r.cast < jurySize onAppeal ∧
      r.places ≠ 0 ∧ pick random deal onAppeal seat % r.places.toNat = place.toNat ∧
      m.actor = signer ∧ m.sits r.start ∧ d.sideOf signer = none ∧ signer ≠ d.terms.payer ∧ c.ballot = none)
    return { c with deal := some (d.afterBallot onAppeal (r.vote onAppeal now choice)), ballot := some choice }
  | .appeal _ pool resource bond => do
    let d ← c.deal
    let side ← d.sideOf signer
    let r ← d.first
    let (_, winner) ← r.decided
    let p ← c.pool
    guard (pool = d.terms.pool ∧ side = winner.other ∧ d.appeal = none ∧ d.result now = none ∧
      resource = d.terms.resource ∧ bond = d.bond)
    return { c with deal := some { d with appeal := some (.begin now p.places, signer) } }
  | .close _ pool resource payee appellant toPayer toPayee toAppellant => do
    let d ← c.deal
    let res ← (d.result now).or (if d.first = none then (d.sideOf signer).map d.giveUp else none)
    guard (pool = d.terms.pool ∧ resource = d.terms.resource ∧ payee = d.terms.payee ∧
      appellant = d.appellant ∧ (toPayer, toPayee, toAppellant) = d.split res)
    if d.accepted then
      let p ← c.pool
      return { c with deal := none, pool := some { p with opened := p.opened - d.terms.amount } }
    else return { c with deal := none }

variable {now : Turn} {signer : ActorId} {ds : DealState}

/-- What the opened cells of a deal action hold in a state. -/
def dealCellsOf (ds : DealState) (signer : ActorId) : DealAction → DealCells
  | .openPool pool _ _ => ⟨ds.pool? pool, none, none, none, none⟩
  | .setPlace pool place _ => ⟨ds.pool? pool, ds.place? pool place, none, none, none⟩
  | .openDeal n t => ⟨none, none, ds.count? signer, ds.deal? (t.payer, n), none⟩
  | .accept d pool | .offer d pool _ _ _ _ | .appeal d pool _ _ | .close d pool _ _ _ _ _ _ =>
    ⟨ds.pool? pool, none, none, ds.deal? d, none⟩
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
          refine guard_map Iff.rfl fun _ => ?_
          simp only [DealState.pool?] at hp
          simp [DealState.pool?, DealState.place?, hp]
      · refine guard_map Iff.rfl fun _ => ?_
        simp [DealState.pool?, DealState.place?]
  | openDeal n t =>
    simp only [DealAction.apply, dealLaw, dealCellsOf, Option.bind_eq_bind]
    refine guard_map Iff.rfl fun _ => ?_
    simp only [DealState.openDeal, begunDeal]
    by_cases h : t.valid ∧ now < t.last ∧ ds.deal? (t.payer, n) = none
    · obtain ⟨h1, h2, h3⟩ := h
      have h3' : (t.payer, n) ∉ ds.deals := by simpa [DealState.deal?] using h3
      simp [guard, h1, h2, h3', DealState.deal?, DealState.count?]
    · simp only [guard, h, ite_false]; rfl
  | accept d p =>
    simp only [DealAction.apply, dealLaw, dealCellsOf, Option.bind_eq_bind]
    cases hd : ds.deal? d with
    | none => rfl
    | some e =>
    cases hp : ds.pool? p with
    | none => rfl
    | some q =>
      refine guard_map Iff.rfl fun _ => ?_
      simp [DealState.pool?, DealState.deal?]
  | offer d p share file r dep =>
    simp only [DealAction.apply, dealLaw, dealCellsOf, Option.bind_eq_bind]
    cases hd : ds.deal? d with
    | none => rfl
    | some e =>
    simp only [Option.bind_some]
    cases hs : e.sideOf signer with
    | none => rfl
    | some z =>
    cases hp : ds.pool? p with
    | none => rfl
    | some q =>
      refine guard_map Iff.rfl fun _ => ?_
      simp only [DealState.pool?] at hp
      simp [DealState.pool?, DealState.deal?, hp]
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
  | appeal d p r v =>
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
    cases hp : ds.pool? p with
    | none => rfl
    | some q =>
      refine guard_map Iff.rfl fun _ => ?_
      simp only [DealState.pool?] at hp
      simp [DealState.pool?, DealState.deal?, hp]
  | close d p r pe ap x y z =>
    simp only [DealAction.apply, dealLaw, dealCellsOf, Option.bind_eq_bind]
    cases hd : ds.deal? d with
    | none => rfl
    | some e =>
    simp only [Option.bind_some]
    cases hs : (e.result now).or (if e.first = none then (e.sideOf signer).map e.giveUp else none) with
    | none => rfl
    | some res =>
      refine guard_map Iff.rfl fun _ => ?_
      split
      · cases hp : ds.pool? p with
        | none => simp only [DealState.pool?] at hp ⊢; simp [hp]
        | some q => simp only [DealState.pool?] at hp ⊢; simp [hp, DealState.deal?]
      · cases hp : ds.pool? p <;> simp only [DealState.pool?] at hp ⊢ <;> simp [hp, DealState.deal?]

end Knomosis.StepLaws
