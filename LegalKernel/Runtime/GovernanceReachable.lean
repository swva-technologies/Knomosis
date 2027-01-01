-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Bridge.GasPoolCover
import LegalKernel.Runtime.CanonicalReachable
import LegalKernel.Runtime.ReplayProtection

/-!
# LegalKernel.Runtime.GovernanceReachable — votes and treasuries, along a trace

Genesis Plan §8.11 (room governance); remediation plan GL.2a, GL.2b and
GL.3, statements in `docs/planning/statements/sp2g.md`.

A room's guarantees are about every submission the runtime folds, from a
state with no room in it:

* `vote_counted_once`: a member's vote on a proposal is logged once.
* `tally_eq_votes_cast`: a proposal's counters are the votes logged.
* `enacted_requires_quorum`: an enacted proposal had its quorum and its
  share of approvals.
* `treasury_outflow_requires_enactment`: a treasury falls by no more than
  its logged payouts, each a different proposal and each enacted, and what
  the room's agent took.
* `treasury_keyless`: no step gives a treasury a key.

Who the voters are is the registrar's decision; nothing here speaks to
it.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Governance
open Std

/-! ## What the log says about votes and payouts -/

/-- The ballot an action casts: the room, the proposal and the voter. -/
def ballotKey (st : LedgerAction) : Option (RoomId × ProposalId × ActorId) :=
  match st.action with
  | .room (.castVote room n _) => some (room, n, st.signer)
  | _ => none

/-- The action votes `c` on proposal `n` of `room`. -/
def isBallot (room : RoomId) (n : ProposalId) (c : Choice) (st : LedgerAction) : Bool :=
  match st.action with
  | .room (.castVote room' n' c') => room' = room ∧ n' = n ∧ c' = c
  | _ => false

/-- The proposal an action enacts to pay `r` from `room`, to somebody, into a
    deal or to all members, and the amount. -/
def payoutFrom (room : RoomId) (r : ResourceId) (st : LedgerAction) :
    Option (ProposalId × Amount) :=
  match st.action with
  | .room (.enact room' n effect) =>
    match (RoomAction.enact room' n effect).payment? with
    | some (r', _, _, amount) => if room' = room ∧ r' = r then some (n, amount) else none
    | none => none
  | _ => none

/-- What an action of a room's agent takes from the treasury of `room`: what
    it pays or trades. -/
def agentTakes (room : RoomId) (r : ResourceId) (st : LedgerAction) : Option Amount :=
  match st.action with
  | .agent a =>
    match a.payment? with
    | some (r', payer, _, amount) => if payer = treasuryOf room ∧ r' = r then some amount else none
    | none => none
  | _ => none

/-! ## One step -/

/-- An agent's action leaves the rooms alone. -/
theorem nextGovernance_agent {now : Turn} {a : Agents.AgentAction} {signer : ActorId}
    {g g' : GovernanceState} (h : nextGovernance now (.agent a) signer g = some g') : g' = g :=
  (Option.some.inj h).symm

/-- An action other than a room's or its agent's leaves the rooms alone and
    reaches into no treasury. -/
theorem nextGovernance_other {now : Turn} {action : Action} {signer : ActorId}
    {g g' : GovernanceState} (h : nextGovernance now action signer g = some g')
    (hne : ∀ a, action ≠ .room a) (hna : ∀ a, action ≠ .agent a) :
    g' = g ∧ ∀ a ∈ action.controls signer, a < firstTreasury := by
  cases action with
  | room a => exact absurd rfl (hne a)
  | agent a => exact absurd rfl (hna a)
  | _ =>
    unfold nextGovernance at h
    split at h
    · next hall =>
      cases h
      exact ⟨rfl, fun a ha => by simpa using List.all_eq_true.mp hall a ha⟩
    · cases h

/-- Reading one proposal after writing another or the same. -/
private theorem proposal?_insert (g : GovernanceState) (rooms : TreeMap RoomId Room compare)
    (roles : TreeMap (RoomId × ActorId) Turn (pairCmp compare compare))
    (votes : TreeMap ((RoomId × ProposalId) × ActorId) Choice
      (pairCmp (pairCmp compare compare) compare))
    (k : RoomId × ProposalId) (p : Proposal) (room : RoomId) (n : ProposalId) :
    GovernanceState.proposal? ⟨rooms, roles, g.proposals.insert k p, votes⟩ room n =
      if k = (room, n) then some p else g.proposal? room n := by
  unfold GovernanceState.proposal?
  rw [TreeMap.getElem?_insert]
  simp only [LawfulEqCmp.compare_eq_iff_eq]

/-- The votes for `c` a proposal has; none before it is opened. -/
def tally (g : GovernanceState) (room : RoomId) (n : ProposalId) (c : Choice) : Nat :=
  ((g.proposal? room n).map (·.count c)).getD 0

/-- A vote adds one to its own counter and nothing to the others. -/
private theorem count_addVote (p : Proposal) (c c' : Choice) (h : p.count c' + 1 < 2 ^ 64) :
    (p.addVote c').count c = p.count c + if c' = c then 1 else 0 := by
  cases c' <;> cases c <;>
    simp_all [Proposal.addVote, Proposal.count, UInt64.toNat_add, Nat.mod_eq_of_lt]

/-- What a room action does to proposal `n` of `room`: its counters move
    by the vote the action casts; an enacted proposal is left as it is;
    and one that becomes enacted passed its vote. -/
private theorem apply_proposal {now : Turn} {signer : ActorId} {g g' : GovernanceState}
    {a : RoomAction} (h : a.apply now signer g = some g') (room : RoomId) (n : ProposalId)
    (origin : Origin) :
    (∀ c, tally g' room n c =
      tally g room n c + if isBallot room n c ⟨.room a, signer, origin⟩ then 1 else 0) ∧
    (∀ p, g.proposal? room n = some p → p.outcome = .enacted → g'.proposal? room n = some p) ∧
    (∀ p, g'.proposal? room n = some p → p.outcome = .enacted →
      g.proposal? room n = some p ∨ p.passes) := by
  rcases a with _ | ⟨_, _, _ | _⟩ | ⟨room', n', _⟩ | ⟨room', n', c'⟩ | ⟨room', n'⟩
    | ⟨room', n', _ | _ | _ | _ | _ | _ | _⟩
  all_goals
    simp only [RoomAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
      Option.pure_def, Option.some.injEq] at h
  case openRoom => obtain ⟨_, _, rfl⟩ := h; exact ⟨fun _ => rfl, fun _ h _ => h, fun _ h _ => .inl h⟩
  case setRole.false | setRole.true =>
    obtain ⟨_, _, _, _, rfl⟩ := h; exact ⟨fun _ => rfl, fun _ h _ => h, fun _ h _ => .inl h⟩
  case propose =>
    obtain ⟨_, _, _, ⟨_, hnone, _⟩, rfl⟩ := h
    simp only [tally, isBallot, proposal?_insert]
    by_cases hk : (room', n') = (room, n)
    · cases hk; refine ⟨fun c => ?_, ?_, ?_⟩ <;> simp [hnone]
      cases c <;> rfl
    · simp [hk]; exact ⟨fun _ h _ => h, fun _ h _ => .inl h⟩
  case castVote =>
    obtain ⟨_, _, p, hp, _, ⟨_, hpend, _, _, hfull⟩, rfl⟩ := h
    simp only [tally, isBallot, proposal?_insert]
    by_cases hk : (room', n') = (room, n)
    · cases hk
      refine ⟨fun c => ?_, ?_, ?_⟩
      · simp [hp, count_addVote p c c' hfull]
      · simp_all
      · cases c' <;> simp_all [Proposal.addVote]
    · have hk' (c) : ¬(room' = room ∧ n' = n ∧ c' = c) := fun h => hk (by rw [h.1, h.2.1])
      simp only [hk, hk', ite_false, decide_false, Bool.false_eq_true]
      exact ⟨fun _ => rfl, fun _ h _ => h, fun _ h _ => .inl h⟩
  case cancelProposal =>
    obtain ⟨_, _, p, hp, _, ⟨_, hpend, _⟩, rfl⟩ := h
    simp only [tally, isBallot, proposal?_insert]
    by_cases hk : (room', n') = (room, n)
    · cases hk; refine ⟨fun c => ?_, ?_, ?_⟩ <;> simp_all
      cases c <;> rfl
    · simp [hk]; exact ⟨fun _ h _ => h, fun _ h _ => .inl h⟩
  case enact.payout | enact.deal | enact.agent | enact.allowance | enact.shares =>
    obtain ⟨p, hp, _, ⟨_, hpend, hpass, _⟩, rfl⟩ := h
    simp only [tally, isBallot, proposal?_insert]
    by_cases hk : (room', n') = (room, n)
    · cases hk; refine ⟨fun c => ?_, ?_, ?_⟩ <;> simp_all
      · cases c <;> rfl
      · exact .inr hpass
    · simp [hk]; exact ⟨fun _ h _ => h, fun _ h _ => .inl h⟩
  case enact.charter | enact.officers =>
    obtain ⟨p, hp, _, ⟨_, hpend, hpass, _⟩, _, _, rfl⟩ := h
    simp only [tally, isBallot, proposal?_insert]
    by_cases hk : (room', n') = (room, n)
    · cases hk; refine ⟨fun c => ?_, ?_, ?_⟩ <;> simp_all
      · cases c <;> rfl
      · exact .inr hpass
    · simp [hk]; exact ⟨fun _ h _ => h, fun _ h _ => .inl h⟩

/-- An accepted step moves every proposal's counters by the vote it
    casts, leaves enacted proposals as they are, and enacts only one that
    passed. -/
theorem runtimeStep_proposal {cfg : RuntimeConfig} {es es' : ExtendedState}
    {idx : Nat} {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es')
    (room : RoomId) (n : ProposalId) :
    (∀ c, tally es'.governance room n c =
      tally es.governance room n c + if isBallot room n c st then 1 else 0) ∧
    (∀ p, es.governance.proposal? room n = some p → p.outcome = .enacted →
      es'.governance.proposal? room n = some p) ∧
    (∀ p, es'.governance.proposal? room n = some p → p.outcome = .enacted →
      es.governance.proposal? room n = some p ∨ p.passes) := by
  obtain ⟨_, _, _, _, _, _, hg, _⟩ := runtimeStep_fields cfg es es' idx st hok
  obtain ⟨action, signer, origin⟩ := st
  cases action with
  | room a => exact apply_proposal hg room n origin
  | agent a =>
    rw [nextGovernance_agent hg]
    exact ⟨fun _ => rfl, fun _ h _ => h, fun _ h _ => .inl h⟩
  | _ =>
    rw [(nextGovernance_other hg (by simp) (by simp)).1]
    exact ⟨fun _ => rfl, fun _ h _ => h, fun _ h _ => .inl h⟩

/-- An accepted ballot was not cast before and is after, and no step
    takes one back. -/
private theorem runtimeStep_vote {cfg : RuntimeConfig} {es es' : ExtendedState}
    {idx : Nat} {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es') :
    (∀ k, ballotKey st = some k → ¬ (es.governance.vote? k.1 k.2.1 k.2.2).isSome ∧
      (es'.governance.vote? k.1 k.2.1 k.2.2).isSome) ∧
    ∀ k : RoomId × ProposalId × ActorId, (es.governance.vote? k.1 k.2.1 k.2.2).isSome →
      (es'.governance.vote? k.1 k.2.1 k.2.2).isSome := by
  obtain ⟨_, _, _, _, _, _, hg, _⟩ := runtimeStep_fields cfg es es' idx st hok
  obtain ⟨action, signer, origin⟩ := st
  cases action with
  | room a =>
    replace hg : a.apply _ signer _ = _ := hg
    rcases a with _ | ⟨_, _, _ | _⟩ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩
    all_goals
      simp only [RoomAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
        Option.pure_def, Option.some.injEq] at hg
    case castVote room n c =>
      obtain ⟨_, _, _, _, _, ⟨_, _, _, hnone, _⟩, hg⟩ := hg
      rw [← hg]
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · cases hk
        exact ⟨by simp [hnone], by simp [GovernanceState.vote?]⟩
      · unfold GovernanceState.vote? at hk ⊢
        rw [TreeMap.getElem?_insert]
        split
        · rfl
        · exact hk
    case openRoom => obtain ⟨_, _, hg⟩ := hg; rw [← hg]; exact ⟨nofun, fun _ h => h⟩
    case enact.payout | enact.deal | enact.agent | enact.allowance | enact.shares => obtain ⟨_, _, _, _, hg⟩ := hg; rw [← hg]; exact ⟨nofun, fun _ h => h⟩
    case enact.charter | enact.officers =>
      obtain ⟨_, _, _, _, _, _, hg⟩ := hg; rw [← hg]; exact ⟨nofun, fun _ h => h⟩
    case cancelProposal =>
      obtain ⟨_, _, _, _, _, _, hg⟩ := hg; rw [← hg]; exact ⟨nofun, fun _ h => h⟩
    all_goals obtain ⟨_, _, _, _, hg⟩ := hg; rw [← hg]; exact ⟨nofun, fun _ h => h⟩
  | agent a =>
    rw [nextGovernance_agent hg]
    exact ⟨nofun, fun _ h => h⟩
  | _ =>
    rw [(nextGovernance_other hg (by simp) (by simp)).1]
    exact ⟨nofun, fun _ h => h⟩

/-! ## The votes -/

/-- **A vote counts once.**  Along any run, no
    member's ballot on a proposal is logged twice.  Strategy:
    `logged_once`, a ballot being used once the vote is recorded. -/
@[headline "GL.2" "A vote counts once"]
theorem vote_counted_once (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction)) :
    ((runtimeFoldLogged cfg p log).filterMap ballotKey).Nodup :=
  (logged_once cfg ballotKey
    (fun es k => (es.governance.vote? k.1 k.2.1 k.2.2).isSome)
    (fun _ _ _ _ hok => runtimeStep_vote hok) p log).1

/-- A run adds to a proposal's counter the ballots it logs. -/
private theorem tally_fold (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction))
    (room : RoomId) (n : ProposalId) (c : Choice) :
    tally (runtimeFold cfg p log).state.governance room n c = tally p.state.governance room n c +
      ((runtimeFoldLogged cfg p log).filter (isBallot room n c)).length := by
  refine runtimeFold_induction (cfg := cfg)
    (motive := fun p q logged => tally q.state.governance room n c =
      tally p.state.governance room n c + (logged.filter (isBallot room n c)).length)
    (fun _ => rfl) ?_ p log
  intro p pos st es' q logged _ hok ih
  rw [ih, (runtimeStep_proposal hok room n).1 c, List.filter_cons]
  split <;> simp <;> omega

/-- **A tally is the votes cast.**  Strategy: each step adds to a counter
    exactly the ballot it logs, and there is no proposal at the start. -/
@[headline "GL.2" "A tally is the votes cast"]
theorem tally_eq_votes_cast (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction))
    (h_empty : p.state.governance = .empty) {room : RoomId} {n : ProposalId} {pr : Proposal}
    (h_pr : (runtimeFold cfg p log).state.governance.proposal? room n = some pr) (c : Choice) :
    pr.count c = ((runtimeFoldLogged cfg p log).filter (isBallot room n c)).length := by
  have h := tally_fold cfg p log room n c
  have h₀ : tally p.state.governance room n c = 0 := by
    simp [tally, h_empty, GovernanceState.proposal?, GovernanceState.empty]
  rwa [tally, h_pr, h₀, Nat.zero_add] at h

/-- A run enacts only proposals that passed. -/
private theorem enacted_fold (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction))
    (room : RoomId) (n : ProposalId)
    (h : ∀ pr, p.state.governance.proposal? room n = some pr → pr.outcome = .enacted → pr.passes) :
    ∀ pr, (runtimeFold cfg p log).state.governance.proposal? room n = some pr →
      pr.outcome = .enacted → pr.passes := by
  refine runtimeFold_induction (cfg := cfg)
    (motive := fun p q _ =>
      (∀ pr, p.state.governance.proposal? room n = some pr → pr.outcome = .enacted → pr.passes) →
      ∀ pr, q.state.governance.proposal? room n = some pr → pr.outcome = .enacted → pr.passes)
    (fun _ h => h) ?_ p log h
  intro p pos st es' q logged _ hok ih h
  refine ih fun pr hpr he => ?_
  rcases (runtimeStep_proposal hok room n).2.2 pr hpr he with hold | hpass
  · exact h pr hold he
  · exact hpass

/-- **Nothing is enacted without its quorum, its majority and the least
    number of approvals its rule names.**
    Strategy: the step that enacts a proposal checks all three on the counters
    it has, and nothing changes an enacted proposal. -/
@[headline "GL.2" "Enacted means quorum and threshold met"]
theorem enacted_requires_quorum (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction))
    (h_empty : p.state.governance = .empty) {room : RoomId} {n : ProposalId} {pr : Proposal}
    (h_pr : (runtimeFold cfg p log).state.governance.proposal? room n = some pr)
    (h_enacted : pr.outcome = .enacted) :
    pr.rule.quorumBps.toNat * pr.electorate.toNat
        ≤ 10000 * (pr.count .approve + pr.count .reject + pr.count .abstain) ∧
      pr.rule.thresholdBps.toNat * (pr.count .approve + pr.count .reject)
        < 10000 * pr.count .approve ∧
      pr.rule.minApprovals.toNat ≤ pr.count .approve := by
  have h := enacted_fold cfg p log room n
    (by simp [h_empty, GovernanceState.proposal?, GovernanceState.empty]) pr h_pr h_enacted
  simpa [Proposal.passes, and_assoc] using h

/-! ## The treasuries -/

/-- Every room, and so every proposal, has a number below the limit. -/
structure RoomsNumbered (g : GovernanceState) : Prop where
  /-- Of the rooms. -/
  rooms : ∀ (k : RoomId) (r : Room), g.rooms[k]? = some r → k < roomLimit
  /-- Of their proposals. -/
  proposals : ∀ (k : RoomId × ProposalId) (p : Proposal),
    g.proposals[k]? = some p → k.1 < roomLimit

/-- So its treasury is its own. -/
theorem lt_firstTreasury {room : RoomId} (h : room < roomLimit) : room < firstTreasury :=
  UInt64.lt_trans h (by decide)

/-- An accepted step keeps the numbers.  Strategy: `openRoom` checks the
    number it writes; every other write is under a number that was
    there. -/
theorem runtimeStep_numbered {cfg : RuntimeConfig} {es es' : ExtendedState}
    {idx : Nat} {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es')
    (h : RoomsNumbered es.governance) : RoomsNumbered es'.governance := by
  obtain ⟨_, _, _, _, _, _, hg, _⟩ := runtimeStep_fields cfg es es' idx st hok
  obtain ⟨action, signer, origin⟩ := st
  cases action with
  | room a =>
    replace hg : a.apply _ signer _ = _ := hg
    have hroom {k₀ : RoomId} {r₀ : Room} (h₀ : k₀ < roomLimit) (k : RoomId) (r : Room)
        (hr : (es.governance.rooms.insert k₀ r₀)[k]? = some r) : k < roomLimit := by
      rcases get_insert_cases _ _ _ _ _ hr with ⟨rfl, _⟩ | hr
      · exact h₀
      · exact h.rooms k r hr
    have hprop {k₀ : RoomId × ProposalId} {p₀ : Proposal} (h₀ : k₀.1 < roomLimit)
        (k : RoomId × ProposalId) (p : Proposal)
        (hp : (es.governance.proposals.insert k₀ p₀)[k]? = some p) : k.1 < roomLimit := by
      rcases get_insert_cases _ _ _ _ _ hp with ⟨rfl, _⟩ | hp
      · exact h₀
      · exact h.proposals k p hp
    rcases a with _ | ⟨_, _, _ | _⟩ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩
    all_goals
      simp only [RoomAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
        Option.pure_def, Option.some.injEq] at hg
    case openRoom =>
      obtain ⟨_, ⟨h₀, _⟩, hg⟩ := hg; rw [← hg]; exact ⟨hroom h₀, h.proposals⟩
    case setRole.false | setRole.true =>
      obtain ⟨_, hr, _, _, hg⟩ := hg; rw [← hg]; exact ⟨hroom (h.rooms _ _ hr), h.proposals⟩
    case propose =>
      obtain ⟨_, hr, _, _, hg⟩ := hg; rw [← hg]; exact ⟨h.rooms, hprop (h.rooms _ _ hr)⟩
    case castVote | cancelProposal =>
      obtain ⟨_, _, _, hp, _, _, hg⟩ := hg; rw [← hg]
      exact ⟨h.rooms, hprop (h.proposals _ _ hp)⟩
    case enact.payout | enact.deal | enact.agent | enact.allowance | enact.shares =>
      obtain ⟨_, hp, _, _, hg⟩ := hg; rw [← hg]; exact ⟨h.rooms, hprop (h.proposals _ _ hp)⟩
    case enact.charter | enact.officers =>
      obtain ⟨_, hp, _, _, _, hr, hg⟩ := hg; rw [← hg]
      exact ⟨hroom (h.rooms _ _ hr), hprop (h.proposals _ _ hp)⟩
  | agent a => rw [nextGovernance_agent hg]; exact h
  | _ => rw [(nextGovernance_other hg (by simp) (by simp)).1]; exact h

/-- An accepted enactment is of a pending proposal with its effect. -/
theorem runtimeStep_enact {cfg : RuntimeConfig} {es es' : ExtendedState}
    {idx : Nat} {room : RoomId} {n : ProposalId} {effect : Effect} {signer : ActorId}
    {origin : Origin}
    (hok : runtimeStep cfg es idx ⟨.room (.enact room n effect), signer, origin⟩ = .ok es') :
    ∃ pr, es.governance.proposal? room n = some pr ∧ pr.effect = effect ∧ pr.outcome = .pending ∧
      es'.governance.proposal? room n = some { pr with outcome := .enacted } := by
  obtain ⟨_, _, _, _, _, _, hg, _⟩ := runtimeStep_fields cfg es es' idx _ hok
  replace hg : (RoomAction.enact room n effect).apply _ signer _ = _ := hg
  cases effect
  all_goals
    simp only [RoomAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
      Option.pure_def, Option.some.injEq] at hg
  case payout | deal | agent | allowance | shares =>
    obtain ⟨pr, hp, _, ⟨h_effect, hpend, _⟩, hg⟩ := hg
    exact ⟨pr, hp, h_effect, hpend, by rw [← hg, proposal?_insert, ite_eq_left rfl]⟩
  all_goals
    obtain ⟨pr, hp, _, ⟨h_effect, hpend, _⟩, _, _, hg⟩ := hg
    exact ⟨pr, hp, h_effect, hpend, by rw [← hg, proposal?_insert, ite_eq_left rfl]⟩

/-- A payment lowers its source by at most its amount. -/
theorem transfer_source_le (s : State) (r : ResourceId) (source to : ActorId)
    (amount : Amount) :
    getBalance s r source ≤
      getBalance (step_impl s (Laws.transfer r source to amount)) r source + amount := by
  unfold step_impl
  split
  · have h := getBalance_credit_nondecreasing
      (setBalance s r source (getBalance s r source - amount)) r r to source amount
    rw [getBalance_setBalance_same] at h
    exact Nat.le_trans (Nat.sub_le_iff_le_add.mp (Nat.le_refl _)) (Nat.add_le_add_right h amount)
  · exact Nat.le_add_right _ _

/-- The rooms' numbers and their treasuries are one to one. -/
theorem treasuryOf_injective {a b : RoomId} (ha : a < firstTreasury)
    (hb : b < firstTreasury) (h : treasuryOf a = treasuryOf b) : a = b := by
  have hval {c : RoomId} (hc : c < firstTreasury) :
      (treasuryOf c).toNat = 2 ^ 63 + c.toNat := by
    rw [treasuryOf, UInt64.toNat_or]
    have hc' : c.toNat < 2 ^ 63 := UInt64.lt_iff_toNat_lt.mp hc
    exact (Nat.two_pow_add_eq_or_of_lt hc' 1).symm
  have := congrArg UInt64.toNat h
  rw [hval ha, hval hb] at this
  exact UInt64.toNat_inj.mp (Nat.add_left_cancel this)

/-- An accepted step lowers a room's treasury by at most the payout it
    logs from that room, or what the room's agent takes. -/
theorem runtimeStep_treasury {cfg : RuntimeConfig} {es es' : ExtendedState}
    {idx : Nat} {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es')
    (hnum : RoomsNumbered es.governance) {room : RoomId} (h_room : room < firstTreasury)
    (r : ResourceId) :
    getBalance es.base r (treasuryOf room) ≤ getBalance es'.base r (treasuryOf room) +
      ((payoutFrom room r st).elim 0 Prod.snd + (agentTakes room r st).getD 0) := by
  obtain ⟨hbase, _, _, _, _, _, hg, _⟩ := runtimeStep_fields cfg es es' idx st hok
  rw [hbase]
  by_cases hdebit : (r, treasuryOf room) ∈ st.action.debits st.signer
  · obtain ⟨action, signer, origin⟩ := st
    cases action with
    | room a =>
      cases h_pay : a.payment? with
      | none => simp [Action.debits, h_pay] at hdebit
      | some x =>
        obtain ⟨r', payer, to, amount⟩ := x
        obtain ⟨room', n, effect, rfl, rfl⟩ : ∃ room' n effect, a = .enact room' n effect ∧
            payer = treasuryOf room' := by
          rcases a with _ | _ | _ | _ | _ | ⟨room', n, _ | _ | _ | _ | _ | _ | _⟩ <;> cases h_pay <;>
            exact ⟨_, _, _, rfl, rfl⟩
        obtain ⟨pr, hp, _⟩ := runtimeStep_enact hok
        simp only [Action.debits, h_pay, Option.map_some, Option.toList_some, List.mem_singleton,
          Prod.mk.injEq] at hdebit
        obtain ⟨rfl, htreasury⟩ := hdebit
        cases treasuryOf_injective h_room (lt_firstTreasury (hnum.proposals _ _ hp)) htreasury
        have h_le := transfer_source_le es.base r (treasuryOf room') to amount
        simpa [payoutFrom, agentTakes, Action.toTransition, h_pay] using h_le
    | agent a =>
      cases h_pay : a.payment? with
      | none => simp [Action.debits, h_pay] at hdebit
      | some x =>
        obtain ⟨r', payer, to, amount⟩ := x
        simp only [Action.debits, h_pay, Option.map_some, Option.toList_some, List.mem_singleton,
          Prod.mk.injEq] at hdebit
        obtain ⟨rfl, rfl⟩ := hdebit
        have h_le := transfer_source_le es.base r (treasuryOf room) to amount
        simpa [payoutFrom, agentTakes, Action.toTransition, h_pay] using h_le
    | replaceKey => cases hdebit
    | _ =>
      have hall := (nextGovernance_other hg (by simp) (by simp)).2 (treasuryOf room)
        (List.mem_map_of_mem (f := Prod.snd) hdebit)
      exact absurd rfl (treasuryOf_ne hall room)
  · exact Nat.le_trans (balance_nondecreasing_of_not_debited es.base st.action st.signer r _ hdebit)
      (Nat.le_add_right _ _)

/-- A run lowers a room's treasury by at most the payouts it logs and what
    its agent takes. -/
private theorem treasury_fold (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction))
    (hnum : RoomsNumbered p.state.governance) {room : RoomId} (h_room : room < firstTreasury)
    (r : ResourceId) :
    getBalance p.state.base r (treasuryOf room) ≤
      getBalance (runtimeFold cfg p log).state.base r (treasuryOf room) +
        ((((runtimeFoldLogged cfg p log).filterMap (payoutFrom room r)).map Prod.snd).sum +
          ((runtimeFoldLogged cfg p log).filterMap (agentTakes room r)).sum) := by
  refine runtimeFold_induction (cfg := cfg)
    (motive := fun p q logged => RoomsNumbered p.state.governance →
      getBalance p.state.base r (treasuryOf room) ≤ getBalance q.state.base r (treasuryOf room) +
        (((logged.filterMap (payoutFrom room r)).map Prod.snd).sum +
          (logged.filterMap (agentTakes room r)).sum))
    (fun _ _ => Nat.le_add_right _ _) ?_ p log hnum
  intro p pos st es' q logged _ hok ih hnum
  have h₁ := runtimeStep_treasury hok hnum h_room r
  have h₂ := ih (runtimeStep_numbered hok hnum)
  rw [List.filterMap_cons, List.filterMap_cons]
  cases hpay : payoutFrom room r st <;> cases htake : agentTakes room r st <;>
    simp only [hpay, htake, Option.elim_none, Option.elim_some, Option.getD_none, Option.getD_some,
      List.map_cons, List.sum_cons] at h₁ ⊢ <;>
    exact Nat.le_trans h₁ (by simp only [Amount] at *; omega)

/-- **Only what the members voted takes money from a treasury.**  Along any
    run from a state with no room, a room's treasury falls by at most the
    payouts logged from it and what the room's agent took; each payout is a
    different proposal, and each stands enacted at the end.  What an agent may
    take is the subject of `Runtime/AgentReachable.lean`.  Strategy: a step
    lowers only what its action debits, no other action may name a treasury,
    and `logged_once` over the enacted proposals. -/
@[headline "GL.2" "Only an enacted payout and the room's agent take money from a treasury"]
theorem treasury_outflow_requires_enactment (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List (Nat × LedgerAction)) (h_empty : p.state.governance = .empty)
    (room : RoomId) (h_room : room < firstTreasury) (r : ResourceId) :
    let paid := (runtimeFoldLogged cfg p log).filterMap (payoutFrom room r)
    let taken := (runtimeFoldLogged cfg p log).filterMap (agentTakes room r)
    getBalance p.state.base r (treasuryOf room)
        ≤ getBalance (runtimeFold cfg p log).state.base r (treasuryOf room)
          + ((paid.map Prod.snd).sum + taken.sum) ∧
      (paid.map Prod.fst).Nodup ∧
      ∀ x ∈ paid, ∃ pr, (runtimeFold cfg p log).state.governance.proposal? room x.1 = some pr ∧
        pr.outcome = .enacted := by
  intro paid taken
  have hnum : RoomsNumbered p.state.governance := by
    rw [h_empty]; constructor <;> simp [GovernanceState.empty]
  have h := logged_once cfg (fun st => (payoutFrom room r st).map Prod.fst)
    (fun es n => ∃ pr, es.governance.proposal? room n = some pr ∧ pr.outcome = .enacted)
    (fun es es' idx st hok => by
      refine ⟨fun n hn => ?_, fun n ⟨pr, hp, he⟩ =>
        ⟨pr, (runtimeStep_proposal hok room n).2.1 pr hp he, he⟩⟩
      obtain ⟨action, signer, origin⟩ := st
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hn
      clear hn
      unfold payoutFrom at hx
      split at hx
      · rename_i haction
        cases haction
        split at hx
        · split at hx
          · next hk =>
            obtain ⟨rfl, rfl⟩ := hk
            cases hx
            obtain ⟨pr, hp, _, hpend, hp'⟩ := runtimeStep_enact hok
            refine ⟨fun ⟨pr', h', he⟩ => ?_, _, hp', rfl⟩
            rw [hp] at h'; cases h'; rw [hpend] at he; cases he
          · cases hx
        · cases hx
      · cases hx) p log
  rw [← List.map_filterMap] at h
  exact ⟨treasury_fold cfg p log hnum h_room r, h.1,
    fun x hx => (h.2.1 x.1 (List.mem_map_of_mem hx)).2⟩

/-- **No treasury ever has a key.**  A run writes a key for no treasury,
    so nobody can sign for one.  Strategy: the two actions that write a
    key name its account in `Action.controls`. -/
@[api] theorem treasury_keyless (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction))
    (room : RoomId) (h : p.state.registry[treasuryOf room]? = none) :
    (runtimeFold cfg p log).state.registry[treasuryOf room]? = none := by
  induction log generalizing p with
  | nil => exact h
  | cons e rest ih =>
    obtain ⟨pos, st⟩ := e
    simp only [runtimeFold]
    split
    · split
      · next es' hok =>
        refine ih _ ?_
        obtain ⟨_, _, _, hreg, _, _, hg, _⟩ := runtimeStep_fields cfg _ _ _ _ hok
        rw [hreg]
        obtain ⟨action, signer, origin⟩ := st
        cases action with
        | replaceKey a _ =>
          have hne := treasuryOf_ne
            ((nextGovernance_other hg (by simp) (by simp)).2 a (List.mem_singleton_self _)) room
          exact (TreeMap.getElem?_insert ..).trans
            (by rw [ite_eq_right (fun he => hne (LawfulEqCmp.eq_of_compare he).symm)]; exact h)
        | _ => exact h
      · exact ih p h
    · exact ih p h

end Runtime
end LegalKernel
