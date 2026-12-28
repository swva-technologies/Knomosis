-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Governance.State
import LegalKernel.Lex.Tables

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
  | _ => none

/-- A payment comes out of a treasury. -/
theorem RoomAction.payment?_ne {a : RoomAction} {r : ResourceId} {treasury recipient : ActorId}
    {amount : Amount} (h : a.payment? = some (r, treasury, recipient, amount)) {other : ActorId}
    (hother : other < firstTreasury) : treasury ≠ other := by
  rcases a with _ | _ | _ | _ | _ | ⟨room, _, _ | _ | _ | _⟩ <;>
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

/-- Both shares are shares, and there is a turn to vote in and one to
    enact in. -/
def VoteRule.valid (r : VoteRule) : Bool :=
  r.quorumBps ≤ 10000 && r.thresholdBps ≤ 10000 && 0 < r.window && 0 < r.grace

/-- The rules an effect writes are valid. -/
def Effect.valid : Effect → Bool
  | .charter _ _ charterRule payoutRule => charterRule.valid && payoutRule.valid
  | .officers _ _ | .payout _ _ _ | .deal _ => true

/-- The steward may stop any proposal but one that would replace it or the
    registrar: otherwise the seat would be permanent. -/
def Effect.cancellable : Effect → Bool
  | .officers _ _ => false
  | .charter _ _ _ _ | .payout _ _ _ | .deal _ => true

/-- The rule a proposal with this effect is voted under. -/
def Room.ruleFor (r : Room) : Effect → VoteRule
  | .payout _ _ _ | .deal _ => r.payoutRule
  | .charter _ _ _ _ | .officers _ _ => r.charterRule

/-- The room after an enacted effect.  A payout and a deal leave it
    alone. -/
def Room.enact (r : Room) : Effect → Room
  | .charter charterHash exitAddress charterRule payoutRule =>
    { r with charterHash, exitAddress, charterRule, payoutRule }
  | .officers registrar steward => { r with registrar, steward }
  | .payout _ _ _ | .deal _ => r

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

/-! ## The tables -/

/-- The four tables of `GovernanceState`. -/
inductive RoomTable
  /-- The rooms. -/
  | room
  /-- The members. -/
  | role
  /-- The proposals. -/
  | proposal
  /-- The votes. -/
  | vote
  deriving DecidableEq

/-- What the records of one room action hold. -/
structure RoomRow where
  /-- The room. -/
  room : Option Room
  /-- When the account in question joined. -/
  role : Option Turn
  /-- The proposal. -/
  proposal : Option Proposal
  /-- The signer's vote. -/
  vote : Option Choice

/-- The rooms, as tables. -/
def roomTables : Lex.Tables GovernanceState RoomTable RoomRow where
  Key
    | .room => RoomId
    | .role => RoomId × ActorId
    | .proposal => RoomId × ProposalId
    | .vote => (RoomId × ProposalId) × ActorId
  Val
    | .room => Room
    | .role => Turn
    | .proposal => Proposal
    | .vote => Choice
  get g
    | .room, k => g.rooms[k]?
    | .role, k => g.roles[k]?
    | .proposal, k => g.proposals[k]?
    | .vote, k => g.votes[k]?
  put g
    | .room, k, v => { g with rooms := v.elim (g.rooms.erase k) (g.rooms.insert k) }
    | .role, k, v => { g with roles := v.elim (g.roles.erase k) (g.roles.insert k) }
    | .proposal, k, v => { g with proposals := v.elim (g.proposals.erase k) (g.proposals.insert k) }
    | .vote, k, v => { g with votes := v.elim (g.votes.erase k) (g.votes.insert k) }
  col c
    | .room => c.room
    | .role => c.role
    | .proposal => c.proposal
    | .vote => c.vote
  row c := ⟨c .room, c .role, c .proposal, c .vote⟩
  get_put s i k v := by cases i <;> simp only [Lex.getElem?_put, Std.ReflCmp.compare_self, ite_true]
  get_put_ne s i k v j k' h := by
    cases i <;> cases j <;> first
      | rfl
      | (simp only [Lex.getElem?_put]
         rw [ite_eq_right fun he => h (by rw [Std.LawfulEqCmp.eq_of_compare he])])

/-! ## The laws -/

/-- The records a room action writes. -/
def RoomAction.writes (signer : ActorId) : RoomAction → List (Sigma roomTables.Key)
  | .openRoom room .. => [⟨.room, room⟩]
  | .setRole room actor _ => [⟨.room, room⟩, ⟨.role, room, actor⟩]
  | .propose room n _ | .cancelProposal room n | .enact room n (.payout ..) | .enact room n (.deal _) =>
    [⟨.proposal, room, n⟩]
  | .castVote room n _ => [⟨.proposal, room, n⟩, ⟨.vote, (room, n), signer⟩]
  | .enact room n _ => [⟨.room, room⟩, ⟨.proposal, room, n⟩]

/-- Those it reads and does not write. -/
def RoomAction.reads (signer : ActorId) : RoomAction → List (Sigma roomTables.Key)
  | .propose room _ _ => [⟨.role, room, signer⟩, ⟨.room, room⟩]
  | .castVote room _ _ => [⟨.role, room, signer⟩]
  | .cancelProposal room _ => [⟨.room, room⟩]
  | .openRoom .. | .setRole .. | .enact .. => []

/-- **What a room action does to its records** in turn `now`, or `none`
    where it does not apply.  A counter that is full refuses the step that
    would wrap it. -/
def RoomAction.rule (now : Turn) (signer : ActorId) (c : RoomRow) : RoomAction → Option RoomRow
  | .openRoom room registrar steward charterHash exitAddress charterRule payoutRule => do
    guard (room < firstTreasury ∧ c.room = none ∧ charterRule.valid ∧ payoutRule.valid)
    return { c with room := some { registrar, steward, charterHash, exitAddress, members := 0,
                                   charterRule, payoutRule } }
  | .setRole _ _ true => do
    let r ← c.room
    guard (signer = r.registrar ∧ c.role = none ∧ r.members.toNat + 1 < 2 ^ 64)
    return { c with room := some { r with members := r.members + 1 }, role := some now }
  | .setRole _ _ false => do
    let r ← c.room
    guard (signer = r.registrar ∧ c.role ≠ none)
    return { c with room := some { r with members := r.members - 1 }, role := none }
  | .propose _ _ effect => do
    let r ← c.room
    guard (c.role ≠ none ∧ c.proposal = none ∧ effect.valid)
    return { c with proposal := some { effect, rule := r.ruleFor effect, opened := now,
                                       electorate := r.members, approve := 0, reject := 0,
                                       abstain := 0, outcome := .pending } }
  | .castVote _ _ choice => do
    let joined ← c.role
    let p ← c.proposal
    guard (joined < p.opened ∧ p.outcome = .pending ∧ now.toNat < p.closes ∧
      c.vote = none ∧ p.count choice + 1 < 2 ^ 64)
    return { c with proposal := some (p.addVote choice), vote := some choice }
  | .cancelProposal _ _ => do
    let r ← c.room
    let p ← c.proposal
    guard (signer = r.steward ∧ p.outcome = .pending ∧ p.effect.cancellable)
    return { c with proposal := some { p with outcome := .cancelled } }
  | .enact _ _ effect => do
    let p ← c.proposal
    guard (p.effect = effect ∧ p.outcome = .pending ∧ p.passes ∧ p.enactable now)
    let c := { c with proposal := some { p with outcome := .enacted } }
    match effect with
    | .payout _ _ _ | .deal _ => return c
    | _ =>
      let r ← c.room
      return { c with room := some (r.enact effect) }

/-- A room action, as a law over the four tables. -/
def RoomAction.law (now : Turn) (signer : ActorId) (a : RoomAction) : Lex.Law roomTables :=
  ⟨a.writes signer, a.reads signer, a.rule now signer⟩

/-- **The rooms after `signer` does this in turn `now`**, or `none` where
    the action does not apply. -/
def RoomAction.apply (now : Turn) (signer : ActorId) (g : GovernanceState) (a : RoomAction) :
    Option GovernanceState :=
  (a.law now signer).run g

/-- What the records of a room action hold in a state. -/
def RoomAction.load (signer : ActorId) (g : GovernanceState) : RoomAction → RoomRow
  | .openRoom room .. => ⟨g.room? room, none, none, none⟩
  | .setRole room actor _ => ⟨g.room? room, g.role? room actor, none, none⟩
  | .propose room n _ => ⟨g.room? room, g.role? room signer, g.proposal? room n, none⟩
  | .castVote room n _ => ⟨none, g.role? room signer, g.proposal? room n, g.vote? room n signer⟩
  | .cancelProposal room n => ⟨g.room? room, none, g.proposal? room n, none⟩
  | .enact room n (.payout ..) | .enact room n (.deal _) => ⟨none, none, g.proposal? room n, none⟩
  | .enact room n _ => ⟨g.room? room, none, g.proposal? room n, none⟩

/-- A room action applies where its rule does, and writes what it says. -/
theorem RoomAction.apply_eq (now : Turn) (signer : ActorId) (g : GovernanceState) (a : RoomAction) :
    a.apply now signer g = (a.rule now signer (a.load signer g)).map
      (Lex.Law.store (T := roomTables) g · (a.writes signer)) := by
  rcases a with _ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _⟩ <;> rfl

/-- Take a hypothesis that a room action applies to what it checked and wrote. -/
macro "room_action" " at " h:ident : tactic => `(tactic|
  (simp only [RoomAction.apply_eq, RoomAction.rule, Option.bind_eq_bind, Option.map_bind,
    Function.comp_def, Option.pure_def, Option.map_some, Option.bind_eq_some_iff, guard_eq_some,
    Option.some.injEq] at $h:ident
   simp only [RoomAction.load, RoomAction.writes, Lex.Law.store, roomTables, List.foldl_cons,
    List.foldl_nil, Option.elim] at $h:ident))

end Governance
end LegalKernel
