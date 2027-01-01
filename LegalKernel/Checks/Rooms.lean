-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Checks.Said
import LegalKernel.Governance.Action

/-!
# LegalKernel.Checks.Rooms — the checks of the six room laws

Remediation plan LI.7.  `RoomAction.checks` lists what `RoomAction.apply` asks
of an action, and `RoomAction.runs_iff` proves that it asks nothing else: the
law applies exactly when every check on the list holds.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Checks

open LegalKernel.Governance

/-- One of a room's two voting rules. -/
inductive RuleOf
  /-- The rule for votes on the charter and on who holds an office. -/
  | charter
  /-- The rule for votes on money: payouts, deals, the agent and its budgets. -/
  | payout
  deriving Repr, DecidableEq

/-- A rule in words. -/
def RuleOf.text : RuleOf → String
  | .charter => "charter votes"
  | .payout  => "payout votes"

/-- A check of a room law, with the values it compares. -/
inductive RoomCheck
  /-- The room's number is in the rooms' range. -/
  | roomNumber (room : RoomId)
  /-- No room has the number yet. -/
  | newRoom (taken : Bool)
  /-- A rule's shares are at most the whole. -/
  | ruleShares (rule : RuleOf) (quorum threshold : UInt64)
  /-- A rule leaves a turn to vote in, and one to enact in. -/
  | ruleTimes (rule : RuleOf) (window grace : UInt64)
  /-- The room exists. -/
  | roomExists (exists_ : Bool)
  /-- The signer is the registrar. -/
  | registrar (you registrar : ActorId)
  /-- The account is no member yet. -/
  | newMember (member : Bool)
  /-- The account is a member. -/
  | theyAreMember (member : Bool)
  /-- The room can count one more member. -/
  | roomForMember (members : UInt64)
  /-- The signer is a member. -/
  | youAreMember (member : Bool)
  /-- No proposal of the room has the number yet. -/
  | newProposal (taken : Bool)
  /-- The proposal exists. -/
  | proposalExists (exists_ : Bool)
  /-- The signer joined in an earlier turn than the proposal's. -/
  | joinedBefore (joined opened : Turn)
  /-- The proposal is neither enacted nor cancelled. -/
  | undecided (outcome : Outcome)
  /-- The vote is still open. -/
  | voteOpen (now : Turn) (closes : Nat)
  /-- The signer has not voted on it. -/
  | notVoted (voted : Bool)
  /-- The tally can count one more vote. -/
  | roomForVote (votes : Nat)
  /-- The signer is the steward. -/
  | steward (you steward : ActorId)
  /-- The proposal is not one to replace the officers. -/
  | cancellable (officers : Bool)
  /-- A budget that pays anything has periods of a turn at least. -/
  | periodLength (perPeriod : Amount) (period : UInt64)
  /-- There is one share for each member, and a member at least. -/
  | oneShareEach (count members : UInt64)
  /-- A share is more than nothing, and all of them can be written down. -/
  | shareSize (each : Amount) (count : UInt64)
  /-- The action names what was voted on. -/
  | sameEffect (same : Bool)
  /-- Enough members voted. -/
  | quorum (voted members : Nat) (quorum : UInt64)
  /-- Enough of the votes for or against were for. -/
  | approval (approve reject : Nat) (threshold : UInt64)
  /-- There are as many approvals as the rule asks for at least. -/
  | minApprovals (approve : Nat) (least : UInt64)
  /-- The wait after the vote is over. -/
  | waited (now : Turn) (first : Nat)
  /-- It is not too late. -/
  | inTime (now : Turn) (late : Nat)
  deriving Repr, DecidableEq

/-- Whether the values pass. -/
def RoomCheck.holds : RoomCheck → Bool
  | .roomNumber room => room < roomLimit
  | .newRoom taken | .newProposal taken => !taken
  | .ruleShares _ least most => least ≤ 10000 && most ≤ 10000
  | .ruleTimes _ window grace => 0 < window && 0 < grace
  | .roomExists there | .proposalExists there => there
  | .registrar you holder => you = holder
  | .newMember member => !member
  | .theyAreMember member | .youAreMember member => member
  | .roomForMember members => members.toNat + 1 < 2 ^ 64
  | .joinedBefore joined opened => joined < opened
  | .undecided outcome => outcome = .pending
  | .voteOpen now closes => now.toNat < closes
  | .notVoted voted => !voted
  | .roomForVote votes => votes + 1 < 2 ^ 64
  | .steward you holder => you = holder
  | .cancellable officers => !officers
  | .periodLength perPeriod period => perPeriod = 0 || 0 < period
  | .oneShareEach count members => count = members && 0 < count
  | .shareSize each count => 0 < each && each * count.toNat < Laws.maxAmount
  | .sameEffect same => same
  | .quorum voted members least => least.toNat * members ≤ 10000 * voted
  | .approval approve reject threshold => threshold.toNat * (approve + reject) < 10000 * approve
  | .minApprovals approve least => least.toNat ≤ approve
  | .waited now first => first ≤ now.toNat
  | .inTime now late => now.toNat < late

/-- **The sentences.**  A turn is about six minutes, and 10000 shares are the
    whole.  A sentence says when `holds` is true of the values. -/
def RoomCheck.said : RoomCheck → Said
  | .roomNumber room =>
    ⟨"roomNumber", "The room's number must be below 4611686018427387904 (2 to the power of 62).",
      [("the room's number", room.toNat)]⟩
  | .newRoom _ => ⟨"newRoom", "No room may have this number yet.", []⟩
  | .ruleShares r q t =>
    ⟨"ruleShares", s!"In the rule for {r.text}, neither the quorum nor the threshold may be above 100% (10000).",
      [("the quorum", q.toNat), ("the threshold", t.toNat)]⟩
  | .ruleTimes r w g =>
    ⟨"ruleTimes", s!"In the rule for {r.text}, there must be at least one turn to vote in and at least one turn to carry out the decision in.",
      [("turns to vote in", w.toNat), ("turns to carry it out in", g.toNat)]⟩
  | .roomExists _ => ⟨"roomExists", "The room must exist.", []⟩
  | .registrar you r =>
    ⟨"registrar", "You must be the room's registrar.", [("your account", you.toNat), ("the registrar", r.toNat)]⟩
  | .newMember _ => ⟨"newMember", "The account must not be a member of the room already.", []⟩
  | .theyAreMember _ => ⟨"theyAreMember", "The account must be a member of the room.", []⟩
  | .roomForMember m =>
    ⟨"roomForMember", "With one more member, the room must have fewer than 18446744073709551616 (2 to the power of 64).",
      [("members now", m.toNat)]⟩
  | .youAreMember _ => ⟨"youAreMember", "You must be a member of the room.", []⟩
  | .newProposal _ => ⟨"newProposal", "No proposal in this room may have this number yet.", []⟩
  | .proposalExists _ => ⟨"proposalExists", "The proposal must exist.", []⟩
  | .joinedBefore j o =>
    ⟨"joinedBefore", "You must have joined the room in an earlier turn than the one the proposal was opened in. The same turn is too late.",
      [("the turn you joined in", j.toNat), ("the turn it was opened in", o.toNat)]⟩
  | .undecided _ => ⟨"undecided", "The proposal must not have been carried out or cancelled.", []⟩
  | .voteOpen now c =>
    ⟨"voteOpen", "The vote must still be open. It is closed from its closing turn on.",
      [("the turn now", now.toNat), ("the closing turn", c)]⟩
  | .notVoted _ => ⟨"notVoted", "You must not have voted on this proposal already.", []⟩
  | .roomForVote v =>
    ⟨"roomForVote", "With one more vote, your side must have fewer than 18446744073709551616 votes (2 to the power of 64).",
      [("votes for your side now", v)]⟩
  | .steward you s =>
    ⟨"steward", "You must be the room's steward.", [("your account", you.toNat), ("the steward", s.toNat)]⟩
  | .cancellable _ =>
    ⟨"cancellable", "The proposal must not be one to replace the registrar and the steward, because nobody can cancel that.", []⟩
  | .periodLength s p =>
    ⟨"periodLength", "A budget that pays anything must have periods of at least one turn.",
      [("the most in one period", s), ("turns in a period", p.toNat)]⟩
  | .oneShareEach c m =>
    ⟨"oneShareEach", "There must be exactly as many shares as the room has members now, and at least one.",
      [("shares", c.toNat), ("members now", m.toNat)]⟩
  | .shareSize e c =>
    ⟨"shareSize", "A share must be more than 0, and all shares together must be below 2 to the power of 256 of the smallest unit.",
      [("one share", e), ("shares", c.toNat)]⟩
  | .sameEffect _ => ⟨"sameEffect", "What you ask to carry out must be exactly what was voted on.", []⟩
  | .quorum v m q =>
    ⟨"quorum", "Of the members the room had when the proposal was opened, the share who voted, abstentions included, must be at least the quorum. The quorum is in hundredths of a percent.",
      [("members who voted", v), ("members when it was opened", m), ("the quorum", q.toNat)]⟩
  | .approval a r t =>
    ⟨"approval", "Among the votes for and against, the share for must be above the threshold. Exactly the threshold is not enough, and without a single vote for the proposal it fails. The threshold is in hundredths of a percent.",
      [("votes for", a), ("votes against", r), ("the threshold", t.toNat)]⟩
  | .minApprovals a l =>
    ⟨"minApprovals", "There must be at least as many votes for it as the rule asks for.",
      [("votes for", a), ("votes the rule asks for", l.toNat)]⟩
  | .waited now f =>
    ⟨"waited", "The wait after the vote must be over. The first turn to carry it out in counts.",
      [("the turn now", now.toNat), ("the first turn to carry it out in", f)]⟩
  | .inTime now l =>
    ⟨"inTime", "The turn now must be earlier than the first turn in which it is too late to carry it out.",
      [("the turn now", now.toNat), ("the first turn that is too late", l)]⟩

/-- The nearest values that would pass, where the signer or time can bring
    them about. -/
def RoomCheck.near : RoomCheck → Option RoomCheck
  | .roomNumber _ => some (.roomNumber (roomLimit - 1))
  | .ruleShares rule least most => some (.ruleShares rule (min least 10000) (min most 10000))
  | .ruleTimes rule window grace => some (.ruleTimes rule (max window 1) (max grace 1))
  | .periodLength most _ => some (.periodLength most 1)
  | .oneShareEach _ members => some (.oneShareEach members members)
  | .shareSize each count => some (.shareSize (max 1 (min each ((Laws.maxAmount - 1) / count.toNat))) count)
  | .quorum _ members least => some (.quorum ((least.toNat * members + 9999) / 10000) members least)
  | .approval _ reject most =>
    some (.approval (most.toNat * reject / (10000 - most.toNat) + 1) reject most)
  | .minApprovals _ least => some (.minApprovals least.toNat least)
  | .waited _ first => some (.waited (.ofNat first) first)
  | _ => none

/-- What a person is told of the check. -/
def RoomCheck.answer (c : RoomCheck) : Answer := .of holds said near c

/-- What a valid rule must satisfy. -/
def ruleChecks (which : RuleOf) (r : VoteRule) : List RoomCheck :=
  [.ruleShares which r.quorumBps r.thresholdBps, .ruleTimes which r.window r.grace]

/-- What a passed proposal must satisfy, and one whose time has come. -/
def enactChecks (now : Turn) (p : Proposal) : List RoomCheck :=
  [.quorum (p.count .approve + p.count .reject + p.count .abstain) p.electorate.toNat p.rule.quorumBps,
   .approval (p.count .approve) (p.count .reject) p.rule.thresholdBps,
   .minApprovals (p.count .approve) p.rule.minApprovals,
   .waited now (p.closes + p.rule.delay.toNat),
   .inTime now (p.closes + p.rule.delay.toNat + p.rule.grace.toNat)]

/-- **What the law asks of the action**, in the order a person would ask.
    What can only be compared once a room or a proposal exists is on the list
    only then. -/
def roomChecks (now : Turn) (signer : ActorId) (g : GovernanceState) : RoomAction → List RoomCheck
  | .openRoom room _ _ _ _ charterRule payoutRule =>
    [.roomNumber room, .newRoom (g.room? room).isSome] ++ ruleChecks .charter charterRule ++
      ruleChecks .payout payoutRule
  | .setRole room actor true =>
    .roomExists (g.room? room).isSome :: match g.room? room with
      | some r => [.registrar signer r.registrar, .newMember (g.role? room actor).isSome,
          .roomForMember r.members]
      | none => []
  | .setRole room actor false =>
    .roomExists (g.room? room).isSome :: match g.room? room with
      | some r => [.registrar signer r.registrar, .theyAreMember (g.role? room actor).isSome]
      | none => []
  | .propose room number effect =>
    [.roomExists (g.room? room).isSome, .youAreMember (g.role? room signer).isSome,
      .newProposal (g.proposal? room number).isSome] ++ match effect with
      | .charter _ _ charterRule payoutRule =>
        ruleChecks .charter charterRule ++ ruleChecks .payout payoutRule
      | .allowance _ terms => [.periodLength terms.perPeriod terms.period]
      | .shares _ each count _ =>
        [.oneShareEach count ((g.room? room).elim 0 (·.members)), .shareSize each count]
      | .officers .. | .payout .. | .deal _ | .agent .. => []
  | .castVote room number choice =>
    [.youAreMember (g.role? room signer).isSome, .proposalExists (g.proposal? room number).isSome] ++
      match g.role? room signer, g.proposal? room number with
      | some joined, some p => [.joinedBefore joined p.opened, .undecided p.outcome,
          .voteOpen now p.closes, .notVoted (g.vote? room number signer).isSome,
          .roomForVote (p.count choice)]
      | _, _ => []
  | .cancelProposal room number =>
    [.roomExists (g.room? room).isSome, .proposalExists (g.proposal? room number).isSome] ++
      match g.room? room, g.proposal? room number with
      | some r, some p => [.steward signer r.steward, .undecided p.outcome,
          .cancellable !p.effect.cancellable]
      | _, _ => []
  | .enact room number effect =>
    .proposalExists (g.proposal? room number).isSome :: ((match g.proposal? room number with
      | some p => [.sameEffect (p.effect = effect), .undecided p.outcome] ++ enactChecks now p
      | none => []) ++ match effect with
      | .charter .. | .officers .. => [.roomExists (g.room? room).isSome]
      | .payout .. | .deal _ | .agent .. | .allowance .. | .shares .. => [])

/-- **The list is the law**: a room action applies exactly when every check on
    its list holds.  Strategy: by the action, and by which of the records it
    reads exist; then both sides are the same conditions. -/
theorem roomChecks_iff (now : Turn) (signer : ActorId) (g : GovernanceState) (a : RoomAction) :
    (a.apply now signer g).isSome ↔ ∀ c ∈ roomChecks now signer g a, c.holds := by
  rcases a with _ | ⟨room, actor, _ | _⟩ | ⟨room, number, effect⟩ | ⟨room, number, choice⟩ |
    ⟨room, number⟩ | ⟨room, number, effect⟩
  case openRoom =>
    simp [RoomAction.apply, roomChecks, ruleChecks, RoomCheck.holds, guard_isSome, VoteRule.valid, and_assoc]
  case castVote =>
    cases hr : g.role? room signer <;> cases hp : g.proposal? room number <;>
      simp [RoomAction.apply, roomChecks, RoomCheck.holds, guard_isSome, hr, hp]
  case enact =>
    cases hp : g.proposal? room number <;> cases hr : g.room? room <;> cases effect <;>
      simp [RoomAction.apply, roomChecks, enactChecks, RoomCheck.holds, guard_isSome, hr, hp,
        Proposal.passes, Proposal.enactable, and_assoc]
  case propose =>
    cases hr : g.room? room <;> cases ho : g.role? room signer <;> cases effect <;>
      simp [RoomAction.apply, roomChecks, ruleChecks, RoomCheck.holds, guard_isSome, hr, ho,
        Effect.valid, VoteRule.valid, and_assoc]
  case cancelProposal =>
    cases hr : g.room? room <;> cases hp : g.proposal? room number <;>
      simp [RoomAction.apply, roomChecks, RoomCheck.holds, guard_isSome, hr, hp]
  all_goals
    cases hr : g.room? room <;> cases ho : g.role? room actor <;>
      simp [RoomAction.apply, roomChecks, RoomCheck.holds, guard_isSome, hr, ho]

end Checks
end LegalKernel
