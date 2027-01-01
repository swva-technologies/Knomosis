-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Kernel
import LegalKernel.Agents.Terms
import LegalKernel.Bridge.AddressBook
import LegalKernel.Deals.Terms

/-!
LegalKernel.Governance.State — rooms, member roles, proposals and votes.

`docs/GENESIS_PLAN.md` §8.10; the design is
`docs/planning/governance_laws_design.md` §3.

A room is a record on the ledger.  Four maps hold it: the rooms, who is
a member of each and since when, the proposals, and who voted what.
Every number is a `UInt64`, so nothing here can outgrow its encoding,
and the only bounds a stored record needs are a 32-byte charter hash and
an amount under `2^256` (`Room.fieldsBounded`, `Effect.fieldsBounded`,
in `Encoding/Governance.lean`).

Time is a turn: the position of a step in the log divided by the slots
in a turn.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
/-! ## Guards

The laws of rooms and swaps and the L1 models ask with `guard`. -/

/-- A guard that lets through holds. -/
theorem guard_eq_some {p : Prop} [Decidable p] {u : Unit} :
    (guard p : Option Unit) = some u ↔ p := by
  by_cases h : p <;> simp [guard, h]

/-- What follows a guard is reached where the guard holds. -/
theorem guard_bind_eq_some {p : Prop} [Decidable p] {β : Type} {f : Unit → Option β} {b : β} :
    (guard p >>= f) = some b ↔ p ∧ f () = some b := by
  rw [Option.bind_eq_bind, Option.bind_eq_some_iff]
  exact ⟨fun ⟨_, h, h'⟩ => ⟨guard_eq_some.mp h, h'⟩, fun ⟨h, h'⟩ => ⟨(), guard_eq_some.mpr h, h'⟩⟩

namespace Governance

open Std
open LegalKernel.Bridge (EthAddress)

/-- A room's number, chosen by whoever opens it. -/
abbrev RoomId := UInt64

/-- A proposal's number within its room, chosen by its proposer. -/
abbrev ProposalId := UInt64

/-- A turn of the log. -/
abbrev Turn := UInt64

/-- When a vote passes, and when a passed one may be enacted. -/
structure VoteRule where
  /-- The share of the members counted at opening who must vote, in
      basis points. -/
  quorumBps : UInt64
  /-- The share of approvals among approvals and rejections that has to
      be exceeded, in basis points. -/
  thresholdBps : UInt64
  /-- The least number of approvals: N, in a room where N of its members
      must approve. -/
  minApprovals : UInt64
  /-- Turns the vote stays open. -/
  window : UInt64
  /-- Turns between the end of the vote and the first enactment. -/
  delay : UInt64
  /-- Turns in which it may be enacted. -/
  grace : UInt64
  deriving Repr, DecidableEq

/-- A room. -/
structure Room where
  /-- The account that keeps the member list. -/
  registrar : ActorId
  /-- The account that may cancel a proposal. -/
  steward : ActorId
  /-- The hash of the charter, 32 bytes. -/
  charterHash : ByteArray
  /-- Where the treasury goes if the chain can never settle again. -/
  exitAddress : EthAddress
  /-- How many members the room has now. -/
  members : UInt64
  /-- The rule for charter and officer proposals. -/
  charterRule : VoteRule
  /-- The rule for payouts. -/
  payoutRule : VoteRule
  deriving Repr, DecidableEq

/-- What a proposal does when it is enacted. -/
inductive Effect
  /-- Replace the charter, the exit address and both rules. -/
  | charter (charterHash : ByteArray) (exitAddress : EthAddress)
      (charterRule payoutRule : VoteRule)
  /-- Replace the registrar and the steward. -/
  | officers (registrar steward : ActorId)
  /-- Pay from the room's treasury. -/
  | payout (resource : ResourceId) (recipient : ActorId) (amount : Amount)
  /-- Open a deal that the room's treasury pays (§8.13), numbered as the
      proposal is. -/
  | deal (terms : Deals.DealTerms)
  /-- Name the account that acts for the room, and how it may trade (§8.14). -/
  | agent (account : ActorId) (trades : Agents.TradeLimits)
  /-- Write budget `number`.  One of nothing in a period ends it. -/
  | allowance (number : UInt64) (terms : Agents.AllowanceTerms)
  /-- Set one equal share aside for each of the `count` members, who have
      `window` turns to be paid. -/
  | shares (resource : ResourceId) (each : Amount) (count window : UInt64)
  deriving Repr, DecidableEq

/-- Where a proposal stands. -/
inductive Outcome
  /-- Open, or closed and not acted on. -/
  | pending
  /-- Its effect has been applied. -/
  | enacted
  /-- The steward cancelled it. -/
  | cancelled
  deriving Repr, DecidableEq

/-- A vote. -/
inductive Choice
  /-- For. -/
  | approve
  /-- Against. -/
  | reject
  /-- Counted toward the quorum only. -/
  | abstain
  deriving Repr, DecidableEq

/-- A proposal, with the votes it has. -/
structure Proposal where
  /-- What enacting it does. -/
  effect : Effect
  /-- The rule in force when it opened. -/
  rule : VoteRule
  /-- The turn it opened in. -/
  opened : Turn
  /-- How many members the room had then. -/
  electorate : UInt64
  /-- Votes for. -/
  approve : UInt64
  /-- Votes against. -/
  reject : UInt64
  /-- Abstentions. -/
  abstain : UInt64
  /-- Where it stands. -/
  outcome : Outcome
  deriving Repr, DecidableEq

/-- The votes for one choice. -/
def Proposal.count (p : Proposal) : Choice → Nat
  | .approve => p.approve.toNat
  | .reject  => p.reject.toNat
  | .abstain => p.abstain.toNat

/-! ## The maps -/

/-- Pairs by their first component, then by their second. -/
def pairCmp {α β : Type} (c₁ : α → α → Ordering) (c₂ : β → β → Ordering)
    (a b : α × β) : Ordering :=
  compareLex (fun a b => c₁ a.1 b.1) (fun a b => c₂ a.2 b.2) a b

instance {α β : Type} {c₁ : α → α → Ordering} {c₂ : β → β → Ordering}
    [TransCmp c₁] [TransCmp c₂] : TransCmp (pairCmp c₁ c₂) :=
  have : TransCmp (fun a b : α × β => c₁ a.1 b.1) :=
    { eq_swap := OrientedCmp.eq_swap, isLE_trans := TransCmp.isLE_trans }
  have : TransCmp (fun a b : α × β => c₂ a.2 b.2) :=
    { eq_swap := OrientedCmp.eq_swap, isLE_trans := TransCmp.isLE_trans }
  inferInstanceAs (TransCmp (compareLex _ _))

instance {α β : Type} {c₁ : α → α → Ordering} {c₂ : β → β → Ordering}
    [LawfulEqCmp c₁] [LawfulEqCmp c₂] : LawfulEqCmp (pairCmp c₁ c₂) where
  compare_self {a} := by simp [pairCmp, compareLex, Ordering.then, ReflCmp.compare_self]
  eq_of_compare h := by
    simp only [pairCmp, compareLex, Ordering.then_eq_eq] at h
    exact Prod.ext (LawfulEqCmp.eq_of_compare h.1) (LawfulEqCmp.eq_of_compare h.2)

/-- Everything the ledger knows about rooms. -/
structure GovernanceState where
  /-- The rooms. -/
  rooms : TreeMap RoomId Room compare
  /-- The members, each with the turn its role was written. -/
  roles : TreeMap (RoomId × ActorId) Turn (pairCmp compare compare)
  /-- The proposals. -/
  proposals : TreeMap (RoomId × ProposalId) Proposal (pairCmp compare compare)
  /-- The votes cast. -/
  votes : TreeMap ((RoomId × ProposalId) × ActorId) Choice
    (pairCmp (pairCmp compare compare) compare)
  deriving Repr

/-- No room yet. -/
def GovernanceState.empty : GovernanceState := ⟨∅, ∅, ∅, ∅⟩

/-- A room. -/
def GovernanceState.room? (g : GovernanceState) (room : RoomId) : Option Room :=
  g.rooms[room]?

/-- The turn an account became a member of a room. -/
def GovernanceState.role? (g : GovernanceState) (room : RoomId) (a : ActorId) : Option Turn :=
  g.roles[(room, a)]?

/-- A proposal. -/
def GovernanceState.proposal? (g : GovernanceState) (room : RoomId) (n : ProposalId) :
    Option Proposal :=
  g.proposals[(room, n)]?

/-- How an account voted. -/
def GovernanceState.vote? (g : GovernanceState) (room : RoomId) (n : ProposalId) (a : ActorId) :
    Option Choice :=
  g.votes[((room, n), a)]?

end Governance
end LegalKernel
