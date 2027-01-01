-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Governance.State
import LegalKernel.Laws.AmountBound

/-!
# The six room actions, and what each does to the rooms

Genesis Plan §8.11; design `docs/planning/governance_laws_design.md`.

`RoomAction.apply` is the law of all six: the rooms after the action, or
`none` where it does not apply.  `nextGovernance`
(`Authority/GovernanceGate.lean`) runs it for a signed action.  A payout
also moves money, by the ordinary transfer law out of `treasuryOf room`,
and so does a deal, whose record `nextDeals` writes.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Governance

open LegalKernel.Bridge (EthAddress)

/-- What an account may do to a room. -/
inductive RoomAction
  /-- Open a room, with no members. -/
  | openRoom (room : RoomId) (registrar steward : ActorId) (charterHash : ByteArray)
      (exitAddress : EthAddress) (charterRule payoutRule : VoteRule)
  /-- The registrar admits an account, or removes it. -/
  | setRole (room : RoomId) (actor : ActorId) (member : Bool)
  /-- A member opens proposal `number`. -/
  | propose (room : RoomId) (number : ProposalId) (effect : Effect)
  /-- A member votes. -/
  | castVote (room : RoomId) (number : ProposalId) (choice : Choice)
  /-- The steward stops a proposal. -/
  | cancelProposal (room : RoomId) (number : ProposalId)
  /-- Anyone applies the effect of a proposal that passed.  The effect is
      repeated so that the cells the step writes follow from the action. -/
  | enact (room : RoomId) (number : ProposalId) (effect : Effect)
  deriving Repr, DecidableEq

/-- The frozen kind of a room action. -/
def RoomAction.tag : RoomAction → Nat
  | .openRoom ..       => 26
  | .setRole ..        => 27
  | .propose ..        => 28
  | .castVote ..       => 29
  | .cancelProposal .. => 30
  | .enact ..          => 31

/-! ## The treasury -/

/-- Accounts from here up belong to rooms, and no key is ever written for
    one. -/
def firstTreasury : UInt64 := 0x8000000000000000

/-- The account that holds a room's money: the room's number with the top
    bit set, so it is a treasury whatever the number. -/
def treasuryOf (room : RoomId) : ActorId := firstTreasury ||| room

/-- Rooms are numbered below this, so that each has two accounts. -/
def roomLimit : UInt64 := 0x4000000000000000

/-- The account that holds what a room has set aside for its members. -/
def setAsideOf (room : RoomId) : ActorId := treasuryOf (roomLimit ||| room)

/-- The room that an account from `firstTreasury` up belongs to. -/
def roomOf (account : ActorId) : RoomId := account &&& (roomLimit - 1)

/-- Every treasury is in the treasuries' half of the accounts. -/
theorem firstTreasury_le_treasuryOf (room : RoomId) : firstTreasury ≤ treasuryOf room := by
  rw [UInt64.le_iff_toNat_le, treasuryOf, UInt64.toNat_or]
  exact Nat.left_le_or

/-- So an account in the other half is no treasury. -/
theorem treasuryOf_ne {a : ActorId} (h : a < firstTreasury) (room : RoomId) :
    treasuryOf room ≠ a :=
  fun he => absurd (he ▸ firstTreasury_le_treasuryOf room) (UInt64.not_le.mpr h)

/-- The payment an action makes: the resource, the treasury, the recipient
    and the amount. -/
def RoomAction.payment? : RoomAction → Option (ResourceId × ActorId × ActorId × Amount)
  | .enact room _ (.payout resource recipient amount) =>
    some (resource, treasuryOf room, recipient, amount)
  | .enact room _ (.deal terms) =>
    some (terms.resource, treasuryOf room, Bridge.courtActor, terms.amount + terms.deposit)
  | .enact room _ (.shares resource each count _) =>
    some (resource, treasuryOf room, setAsideOf room, each * count.toNat)
  | _ => none

/-- A payment comes out of a treasury. -/
theorem RoomAction.payment?_ne {a : RoomAction} {r : ResourceId} {treasury recipient : ActorId}
    {amount : Amount} (h : a.payment? = some (r, treasury, recipient, amount)) {other : ActorId}
    (hother : other < firstTreasury) : treasury ≠ other := by
  rcases a with _ | _ | _ | _ | _ | ⟨room, _, _ | _ | _ | _ | _ | _ | _⟩ <;>
    cases h <;> exact treasuryOf_ne hother room

/-! ## Rules and tallies -/

/-- Slots in a turn (`docs/planning/blob_da_design.md` §5). -/
def slotsPerTurn : Nat := 3272

/-- Slots in a segment, the part of a turn that a claim has a root after.  The
    queue's part of a turn and every batch take whole ones
    (`ClaimClock.SEGMENT_SLOTS`). -/
def segmentSlots : Nat := 4

/-- The turn of a log position. -/
def turnOf (idx : Nat) : Turn := UInt64.ofNat (idx / slotsPerTurn)

/-- A position's turn, as a number. -/
theorem turnOf_toNat {idx : Nat} (h : idx < 2 ^ 64) : (turnOf idx).toNat = idx / slotsPerTurn := by
  unfold turnOf
  rw [UInt64.toNat_ofNat_of_lt']
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h

/-- Both shares are shares, and there is a turn to vote in and one to
    enact in. -/
def VoteRule.valid (r : VoteRule) : Bool :=
  r.quorumBps ≤ 10000 && r.thresholdBps ≤ 10000 && 0 < r.window && 0 < r.grace

/-- The rules an effect writes are valid, a budget has periods, and a payment
    to all members is an amount and is for all of them. -/
def Effect.valid (members : UInt64) : Effect → Bool
  | .charter _ _ charterRule payoutRule => charterRule.valid && payoutRule.valid
  | .allowance _ terms => terms.perPeriod = 0 || 0 < terms.period
  | .shares _ each count _ =>
    count = members && 0 < count && 0 < each && each * count.toNat < Laws.maxAmount
  | .officers .. | .payout .. | .deal _ | .agent .. => true

/-- The steward may stop any proposal but one that would replace it or the
    registrar: otherwise the seat would be permanent. -/
def Effect.cancellable : Effect → Bool
  | .officers .. => false
  | .charter .. | .payout .. | .deal _ | .agent .. | .allowance .. | .shares .. => true

/-- The rule a proposal with this effect is voted under. -/
def Room.ruleFor (r : Room) : Effect → VoteRule
  | .payout .. | .deal _ | .agent .. | .allowance .. | .shares .. => r.payoutRule
  | .charter .. | .officers .. => r.charterRule

/-- The room after an enacted effect.  Those under the payout rule leave it
    alone. -/
def Room.enact (r : Room) : Effect → Room
  | .charter charterHash exitAddress charterRule payoutRule =>
    { r with charterHash, exitAddress, charterRule, payoutRule }
  | .officers registrar steward => { r with registrar, steward }
  | .payout .. | .deal _ | .agent .. | .allowance .. | .shares .. => r

/-- Enough members voted, and enough of them approved. -/
def Proposal.passes (p : Proposal) : Bool :=
  p.rule.quorumBps.toNat * p.electorate.toNat
      ≤ 10000 * (p.count .approve + p.count .reject + p.count .abstain) &&
    p.rule.thresholdBps.toNat * (p.count .approve + p.count .reject)
      < 10000 * p.count .approve &&
    p.rule.minApprovals.toNat ≤ p.count .approve

/-- The first turn after the vote. -/
def Proposal.closes (p : Proposal) : Nat := p.opened.toNat + p.rule.window.toNat

/-- `now` is one of the turns the proposal may be enacted in. -/
def Proposal.enactable (p : Proposal) (now : Turn) : Bool :=
  p.closes + p.rule.delay.toNat ≤ now.toNat &&
    now.toNat < p.closes + p.rule.delay.toNat + p.rule.grace.toNat

/-- One more vote. -/
def Proposal.addVote (p : Proposal) : Choice → Proposal
  | .approve => { p with approve := p.approve + 1 }
  | .reject  => { p with reject := p.reject + 1 }
  | .abstain => { p with abstain := p.abstain + 1 }

/-! ## The laws -/

/-- **The rooms after `signer` does this in turn `now`**, or `none` where
    the action does not apply.  A counter that is full refuses the step
    that would wrap it. -/
def RoomAction.apply (now : Turn) (signer : ActorId) (g : GovernanceState) :
    RoomAction → Option GovernanceState
  | .openRoom room registrar steward charterHash exitAddress charterRule payoutRule => do
    guard (room < roomLimit ∧ g.room? room = none ∧ charterRule.valid ∧ payoutRule.valid)
    let r := { registrar, steward, charterHash, exitAddress, members := 0, charterRule, payoutRule }
    return { g with rooms := g.rooms.insert room r }
  | .setRole room actor true => do
    let r ← g.room? room
    guard (signer = r.registrar ∧ g.role? room actor = none ∧ r.members.toNat + 1 < 2 ^ 64)
    return { g with
      rooms := g.rooms.insert room { r with members := r.members + 1 }
      roles := g.roles.insert (room, actor) now }
  | .setRole room actor false => do
    let r ← g.room? room
    guard (signer = r.registrar ∧ g.role? room actor ≠ none)
    return { g with
      rooms := g.rooms.insert room { r with members := r.members - 1 }
      roles := g.roles.erase (room, actor) }
  | .propose room number effect => do
    let r ← g.room? room
    guard (g.role? room signer ≠ none ∧ g.proposal? room number = none ∧ effect.valid r.members)
    let p := { effect, rule := r.ruleFor effect, opened := now, electorate := r.members,
               approve := 0, reject := 0, abstain := 0, outcome := .pending }
    return { g with proposals := g.proposals.insert (room, number) p }
  | .castVote room number choice => do
    let joined ← g.role? room signer
    let p ← g.proposal? room number
    guard (joined < p.opened ∧ p.outcome = .pending ∧ now.toNat < p.closes ∧
      g.vote? room number signer = none ∧ p.count choice + 1 < 2 ^ 64)
    return { g with
      proposals := g.proposals.insert (room, number) (p.addVote choice)
      votes := g.votes.insert ((room, number), signer) choice }
  | .cancelProposal room number => do
    let r ← g.room? room
    let p ← g.proposal? room number
    guard (signer = r.steward ∧ p.outcome = .pending ∧ p.effect.cancellable)
    return { g with proposals := g.proposals.insert (room, number) { p with outcome := .cancelled } }
  | .enact room number effect => do
    let p ← g.proposal? room number
    guard (p.effect = effect ∧ p.outcome = .pending ∧ p.passes ∧ p.enactable now)
    let proposals := g.proposals.insert (room, number) { p with outcome := .enacted }
    match effect with
    | .payout .. | .deal _ | .agent .. | .allowance .. | .shares .. => return { g with proposals }
    | .charter .. | .officers .. =>
      let r ← g.room? room
      return { g with proposals, rooms := g.rooms.insert room (r.enact effect) }

end Governance
end LegalKernel
