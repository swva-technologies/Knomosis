-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Runtime.GovernanceReachable

/-!
# LegalKernel.Runtime.AgentReachable — what a room's agent can do, along any run

Genesis Plan §8.14; design `docs/planning/agent_laws_design.md` §8.  Each
theorem is about every run of the runtime, and reads what was voted off the
run's own log.

* `agent_limits_only_by_vote`: who the agent is, how it may trade and what its
  budgets allow is what the last vote on each said.
* `agent_spends_within_budget`: what is paid from a budget stays within what
  was voted, payment by payment and period by period.
* `agent_trades_within_limits`: so does every trade.
* `paused_agent_moves_nothing`: a stopped agent pays and trades nothing.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Runtime

open LegalKernel.Agents
open LegalKernel.Authority
open LegalKernel.Governance

/-! ## Reading the log -/

/-- The agent of `room` that an action enacts, and how it may trade. -/
def agentVote (room : RoomId) (st : LedgerAction) : Option (ActorId × TradeLimits) :=
  match st.action with
  | .room (.enact k _ (.agent account trades)) => if k = room then some (account, trades) else none
  | _ => none

/-- What an action enacts for budget `number` of `room`. -/
def budgetVote (room : RoomId) (number : UInt64) (st : LedgerAction) : Option AllowanceTerms :=
  match st.action with
  | .room (.enact k _ (.allowance n terms)) => if k = room ∧ n = number then some terms else none
  | _ => none

/-- Whether an action stops the agent of `room` or lets it go on. -/
def pauseOf (room : RoomId) (st : LedgerAction) : Option Bool :=
  match st.action with
  | .agent (.pauseAgent k paused) => if k = room then some paused else none
  | _ => none

/-- What an action pays from budget `number` of `room`: the kind of money, whom
    and how much. -/
def budgetPayment (room : RoomId) (number : UInt64) (st : LedgerAction) :
    Option (ResourceId × ActorId × Amount) :=
  match st.action with
  | .agent (.spend k n resource recipient amount) =>
    if k = room ∧ n = number then some (resource, recipient, amount) else none
  | _ => none

/-- The action is a trade of the agent of `room`. -/
def isTrade (room : RoomId) (st : LedgerAction) : Bool :=
  match st.action with
  | .agent (.trade k ..) => k = room
  | _ => false

/-! ## One step -/

/-- **What a step does to the newer laws' records**: its rule has a value for
    each record it declares, and the others stay. -/
theorem runtimeStep_laws {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es') :
    ∃ v, lawRule (turnOf idx) st.signer (st.action.heldBefore es.base)
        (es.records.declared st.action) st.action = some v ∧
      ∀ k, es'.laws.get? k = if k ∈ st.action.lawWrites then v k else es.laws.get? k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hl⟩ := runtimeStep_fields cfg es es' idx st hok
  obtain ⟨v, hv, hw⟩ := Option.map_eq_some_iff.mp hl
  exact ⟨v, hv, fun k => by rw [← hw]; exact LawRecords.get?_write ..⟩

/-- **What an accepted trade met**, and the one record it changes. -/
theorem runtimeStep_trade {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {signer : ActorId} {origin : Origin} {room : RoomId} {round : Swaps.RoundId}
    {resource : ResourceId} {amount minOut : Amount}
    (hok : runtimeStep cfg es idx ⟨.agent (.trade room round resource amount minOut), signer, origin⟩
      = .ok es') :
    ∃ g, es.laws.get? (.agent room) = some g ∧ signer = g.account ∧ g.paused = false ∧
      amount ≤ (g.trades.of resource).1 ∧
      (g.trades.of resource).2 + amount ≤ getBalance es.base resource (treasuryOf room) ∧
      g.traded.toNat + g.trades.interval.toNat ≤ (turnOf idx).toNat ∧
      es'.laws.get? (.agent room) = some { g with traded := turnOf idx } ∧
      ∀ k ≠ .agent room, es'.laws.get? k = es.laws.get? k := by
  obtain ⟨v, hv, hw⟩ := runtimeStep_laws hok
  simp only [lawRule, AgentAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
    guard_eq_some, Option.pure_def, Option.some.injEq, Records.declared, Records.reader,
    Action.lawWrites, Action.lawReads, List.map_cons, List.map_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, ite_true] at hv
  obtain ⟨g, hg, _, ⟨h₁, h₂, h₃, h₄, h₅⟩, rfl⟩ := hv
  refine ⟨g, hg, h₁, h₂, h₃, h₄, h₅, ?_, fun k hk => ?_⟩
  · exact (hw _).trans (ite_eq_left List.mem_cons_self)
  · rw [hw, ite_eq_right (by simpa [Action.lawWrites] using hk)]

/-- **What an accepted payment from a budget met**, and the one record it
    changes. -/
theorem runtimeStep_spend {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {signer : ActorId} {origin : Origin} {room : RoomId} {number : UInt64}
    {resource : ResourceId} {recipient : ActorId} {amount : Amount}
    (hok : runtimeStep cfg es idx ⟨.agent (.spend room number resource recipient amount), signer, origin⟩
      = .ok es') :
    ∃ g a, es.laws.get? (.agent room) = some g ∧ signer = g.account ∧ g.paused = false ∧
      es.laws.get? (.allowance room number) = some a ∧ turnOf idx ≤ a.terms.last ∧
      resource = a.terms.resource ∧ (a.terms.recipient = 0 ∨ recipient = a.terms.recipient) ∧
      amount ≤ a.terms.perPayment ∧ a.spentIn (turnOf idx) + amount ≤ a.terms.perPeriod ∧
      es'.laws.get? (.allowance room number) = some { a with
        number := a.periodOf (turnOf idx), spent := a.spentIn (turnOf idx) + amount } ∧
      ∀ k ≠ .allowance room number, es'.laws.get? k = es.laws.get? k := by
  obtain ⟨v, hv, hw⟩ := runtimeStep_laws hok
  simp only [lawRule, AgentAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
    guard_eq_some, Option.pure_def, Option.some.injEq, Records.declared, Records.reader,
    Action.lawWrites, Action.lawReads, List.map_cons, List.map_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, ite_true] at hv
  obtain ⟨g, hg, a, ha, _, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, rfl⟩ := hv
  refine ⟨g, a, hg, h₁, h₂, ha, h₃, h₄, h₅, h₆, h₇, ?_, fun k hk => ?_⟩
  · exact (hw _).trans (ite_eq_left List.mem_cons_self)
  · rw [hw, ite_eq_right (by simpa [Action.lawWrites] using hk)]

/-- What a step does to the agent of a room. -/
theorem runtimeStep_agent {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es') (room : RoomId) :
    let old := es.laws.get? (.agent room)
    let new := es'.laws.get? (.agent room)
    new.map (fun g => (g.account, g.trades)) =
        (agentVote room st).or (old.map fun g => (g.account, g.trades)) ∧
      new.any (·.paused) = (pauseOf room st).getD (old.any (·.paused)) ∧
      new.elim 0 (·.traded) = if isTrade room st then turnOf idx else old.elim 0 (·.traded) := by
  obtain ⟨action, signer, origin⟩ := st
  by_cases h_trade : ∃ k round resource amount minOut,
      action = .agent (.trade k round resource amount minOut)
  · obtain ⟨k, _, _, _, _, rfl⟩ := h_trade
    obtain ⟨g, hg, _, _, _, _, _, hw, ho⟩ := runtimeStep_trade hok
    dsimp only
    by_cases h_k : k = room
    · subst h_k; simp [agentVote, pauseOf, isTrade, hg, hw]
    · rw [ho _ (by simpa using Ne.symm h_k)]; simp [agentVote, pauseOf, isTrade, h_k]
  obtain ⟨v, hv, hw⟩ := runtimeStep_laws hok
  have hn := hw (.agent room)
  dsimp only
  cases action with
  | agent a =>
    cases a with
    | trade => exact absurd ⟨_, _, _, _, _, rfl⟩ h_trade
    | pauseAgent k =>
      simp only [lawRule, AgentAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
        guard_eq_some, Option.pure_def, Option.some.injEq, Records.declared, Records.reader,
        Action.lawWrites, Action.lawReads, List.map_cons, List.map_nil, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, ite_true] at hv
      obtain ⟨_, _, g, hg, _, _, rfl⟩ := hv
      replace hg : es.laws.get? (.agent k) = some g := hg
      by_cases h_k : k = room
      · subst h_k
        rw [hn]
        simp [agentVote, pauseOf, isTrade, Action.lawWrites, hg]
      · simp_all [agentVote, pauseOf, isTrade, Action.lawWrites, Ne.symm h_k]
    | _ => simp_all [agentVote, pauseOf, isTrade, Action.lawWrites]
  | room a =>
    rcases a with _ | _ | _ | _ | _ | ⟨k, _, _ | _ | _ | _ | _ | _ | _⟩
    case enact.agent =>
      simp only [lawRule, enactLaw, Option.some.injEq] at hv
      by_cases h_k : k = room
      · subst h_k
        rw [hn, ← hv]
        cases h : es.laws.get? (.agent k) <;>
          simp [agentVote, pauseOf, isTrade, Action.lawWrites, Records.declared, Records.reader,
            Records.get, ExtendedState.records, h]
      · simp_all [agentVote, pauseOf, isTrade, Action.lawWrites, Ne.symm h_k]
    all_goals simp_all [agentVote, pauseOf, isTrade, Action.lawWrites]
  | _ => simp_all [agentVote, pauseOf, isTrade, Action.lawWrites]

/-- What a step does to a budget that no payment is made from. -/
private theorem runtimeStep_budget {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es') (room : RoomId) (number : UInt64)
    (h_pay : budgetPayment room number st = none) :
    es'.laws.get? (.allowance room number) = match budgetVote room number st with
      | some terms => if terms.perPeriod = 0 then none else some ⟨terms, turnOf idx, 0, 0⟩
      | none => es.laws.get? (.allowance room number) := by
  obtain ⟨v, hv, hw⟩ := runtimeStep_laws hok
  obtain ⟨action, signer, origin⟩ := st
  have hn := hw (.allowance room number)
  cases action with
  | agent a =>
    cases a with
    | spend k n =>
      have h_k : ¬(room = k ∧ number = n) := fun h => by simp [budgetPayment, h.1, h.2] at h_pay
      simp_all [budgetVote, Action.lawWrites]
    | _ => simp_all [budgetVote, Action.lawWrites]
  | room a =>
    rcases a with _ | _ | _ | _ | _ | ⟨k, m, _ | _ | _ | _ | _ | ⟨n, terms⟩ | _⟩
    case enact.allowance =>
      simp only [lawRule, enactLaw, Option.some.injEq] at hv
      by_cases h_k : k = room ∧ n = number
      · obtain ⟨rfl, rfl⟩ := h_k
        rw [hn, ← hv]
        simp [budgetVote, Action.lawWrites]
      · have h_k' : ¬(room = k ∧ number = n) := fun h => h_k ⟨h.1.symm, h.2.symm⟩
        have h_vote : budgetVote room number ⟨.room (.enact k m (.allowance n terms)), signer, origin⟩ = none :=
          ite_eq_right h_k
        rw [hn, ite_eq_right (by simpa [Action.lawWrites] using h_k'), h_vote]
    all_goals simp_all [budgetVote, Action.lawWrites]
  | _ => simp_all [budgetVote, Action.lawWrites]

/-! ## Who sets the limits -/

/-- The last of what the actions of a run say, with one more. -/
private theorem getLast?_snoc {α : Type} (f : LedgerAction → Option α)
    (done : List (Nat × LedgerAction)) (e : Nat × LedgerAction) :
    ((done ++ [e]).filterMap (f ·.2)).getLast? = (f e.2).or (done.filterMap (f ·.2)).getLast? := by
  rw [List.filterMap_append, List.getLast?_append, List.filterMap_cons]
  cases f e.2 <;> rfl

/-- What a run logged, with the positions. -/
private theorem filterMap_logged {α : Type} (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List (Nat × LedgerAction)) (f : LedgerAction → Option α) :
    (runtimeFoldLogged cfg p log).filterMap f = (runtimeFoldPlaced cfg p log).filterMap (f ·.2) :=
  List.filterMap_map ..

/-- **Only the members' votes set the agent and its limits.**  After any run
    from a state without these records, a room's agent and how it may trade are
    what the last enacted vote on the agent said, and a budget allows what the
    last one on that budget said, if it allows anything.  Every vote that was
    enacted stands as an enacted proposal with that effect.  Strategy: a step
    that is no such vote leaves the account, the limits and the terms alone. -/
@[headline "GL.9" "Only a vote sets a room's agent and its limits"]
theorem agent_limits_only_by_vote (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List (Nat × LedgerAction)) (h_empty : p.state.laws = ∅) (room : RoomId) :
    let done := runtimeFoldLogged cfg p log
    let es := (runtimeFold cfg p log).state
    (es.laws.get? (.agent room)).map (fun g => (g.account, g.trades)) =
        (done.filterMap (agentVote room)).getLast? ∧
      (∀ number, (es.laws.get? (.allowance room number)).map (·.terms) =
        (done.filterMap (budgetVote room number)).getLast?.filter (·.perPeriod ≠ 0)) ∧
      ∀ st ∈ done, ∀ n effect, st.action = .room (.enact room n effect) →
        ∃ pr, es.governance.proposal? room n = some pr ∧ pr.effect = effect ∧
          pr.outcome = .enacted := by
  simp only [filterMap_logged]
  refine ⟨?_, fun number => ?_, fun st h_st n effect h_enact => ?_⟩
  · refine runtimeFold_forward (motive := fun q done =>
      (q.state.laws.get? (.agent room)).map (fun g => (g.account, g.trades)) =
        (done.filterMap (agentVote room ·.2)).getLast?) ?_ p log (by simp [h_empty])
    intro q done pos st es' _ hok ih
    rw [getLast?_snoc, ← ih]
    exact (runtimeStep_agent hok room).1
  · refine runtimeFold_forward (motive := fun q done =>
      (q.state.laws.get? (.allowance room number)).map (·.terms) =
        (done.filterMap (budgetVote room number ·.2)).getLast?.filter (·.perPeriod ≠ 0))
      ?_ p log (by simp [h_empty])
    intro q done pos st es' _ hok ih
    rw [getLast?_snoc]
    cases h_pay : budgetPayment room number st with
    | none =>
      have h := runtimeStep_budget hok room number h_pay
      dsimp only
      rw [h]
      cases h_vote : budgetVote room number st with
      | none => exact ih
      | some terms => by_cases h_zero : terms.perPeriod = 0 <;> simp [h_zero, Option.filter]
    | some x =>
      obtain ⟨action, signer, origin⟩ := st
      unfold budgetPayment at h_pay
      split at h_pay
      · rename_i h_action
        cases h_action
        split at h_pay
        · next h_k =>
          obtain ⟨rfl, rfl⟩ := h_k
          obtain ⟨_, a, _, _, _, ha, _, _, _, _, _, hw, _⟩ := runtimeStep_spend hok
          dsimp only
          rw [hw, Option.map_some]
          rw [ha] at ih
          exact ih
        · cases h_pay
      · cases h_pay
  · refine runtimeFold_induction (cfg := cfg)
      (motive := fun p q logged =>
        (∀ pr, p.state.governance.proposal? room n = some pr → pr.effect = effect →
          pr.outcome = .enacted → q.state.governance.proposal? room n = some pr) ∧
        (st ∈ logged → ∃ pr, q.state.governance.proposal? room n = some pr ∧
          pr.effect = effect ∧ pr.outcome = .enacted))
      (fun _ => ⟨fun _ h _ _ => h, nofun⟩) ?_ p log |>.2 h_st
    intro p pos st' es' q logged _ hok ⟨h_keep, h_mem⟩
    refine ⟨fun pr h_pr h_eff h_out =>
      h_keep pr ((runtimeStep_proposal hok room n).2.1 pr h_pr h_out) h_eff h_out, fun h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨action, signer, origin⟩ := st
      cases h_enact
      obtain ⟨pr, _, h_eff, _, h_pr⟩ := runtimeStep_enact hok
      exact ⟨_, h_keep _ h_pr h_eff rfl, h_eff, rfl⟩
    · exact h_mem h

/-! ## Budgets -/

/-- The turns from one position to another. -/
def turnsSince (from_ to : Nat) : Nat := to / slotsPerTurn - from_ / slotsPerTurn

/-- What was paid from a budget in one of its periods, which follow one another
    from the vote at position `voted`. -/
def paidInPeriod (room : RoomId) (number : UInt64) (voted : Nat) (terms : AllowanceTerms)
    (period : Nat) (after : List (Nat × LedgerAction)) : Nat :=
  (after.map fun e =>
    if turnsSince voted e.1 / terms.period.toNat = period then
      (budgetPayment room number e.2).elim 0 (·.2.2)
    else 0).sum

/-- One more action. -/
private theorem paidInPeriod_snoc (room : RoomId) (number : UInt64) (voted : Nat)
    (terms : AllowanceTerms) (period : Nat) (after : List (Nat × LedgerAction))
    (e : Nat × LedgerAction) :
    paidInPeriod room number voted terms period (after ++ [e]) =
      paidInPeriod room number voted terms period after +
        if turnsSince voted e.1 / terms.period.toNat = period then
          (budgetPayment room number e.2).elim 0 (·.2.2) else 0 := by
  simp [paidInPeriod, List.sum_append]

/-- Nothing was paid in a period after all the payments. -/
private theorem paidInPeriod_eq_zero {room : RoomId} {number : UInt64} {voted : Nat}
    {terms : AllowanceTerms} {period : Nat} {after : List (Nat × LedgerAction)}
    (h : ∀ e ∈ after, turnsSince voted e.1 / terms.period.toNat = period →
      budgetPayment room number e.2 = none) :
    paidInPeriod room number voted terms period after = 0 := by
  induction after with
  | nil => rfl
  | cons e after ih =>
    have h_e := h e List.mem_cons_self
    have h_rest := ih fun e he => h e (List.mem_cons_of_mem _ he)
    unfold paidInPeriod at h_rest ⊢
    rw [List.map_cons, List.sum_cons, h_rest, Nat.add_zero]
    split
    · next h_p => rw [h_e h_p]; rfl
    · rfl

/-- What holds since a budget was voted: its record says what its payments of
    the last period came to. -/
private def BudgetKept (room : RoomId) (number : UInt64) (q : ReplayPoint) (voted : Nat)
    (terms : AllowanceTerms) (after : List (Nat × LedgerAction)) : Prop :=
  q.idx ≤ 2 ^ 64 → voted < q.idx ∧
    (∀ a, q.state.laws.get? (.allowance room number) = some a →
      a.terms = terms ∧ a.since = turnOf voted ∧
      a.spent = paidInPeriod room number voted terms a.number.toNat after ∧
      a.number.toNat ≤ turnsSince voted (q.idx - 1) / terms.period.toNat ∧
      ∀ e ∈ after, budgetPayment room number e.2 ≠ none →
        turnsSince voted e.1 / terms.period.toNat ≤ a.number.toNat) ∧
    (∀ e ∈ after, ∀ r to x, budgetPayment room number e.2 = some (r, to, x) →
      r = terms.resource ∧ (terms.recipient = 0 ∨ to = terms.recipient) ∧
        x ≤ terms.perPayment ∧ e.1 / slotsPerTurn ≤ terms.last.toNat) ∧
    ∀ period, paidInPeriod room number voted terms period after ≤ terms.perPeriod

/-- **A budget is never overspent.**  Take any vote on a budget that a run
    enacted, and everything accepted after it until the next vote on that
    budget.  Each payment from the budget is in the kind of money and to the
    account that were voted, is no more than one payment may be, and comes no
    later than the last turn.  And in every period, counted from the vote, the
    payments together are no more than a period allows.  Strategy: the record
    knows what the running period's payments came to, and a period that is over
    never runs again. -/
@[headline "GL.9" "An agent never pays more than its budget allows"]
theorem agent_spends_within_budget (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List (Nat × LedgerAction)) (h_fits : (runtimeFold cfg p log).idx ≤ 2 ^ 64)
    {room : RoomId} {number : UInt64} {before after : List (Nat × LedgerAction)} {voted : Nat}
    {vote : LedgerAction} {terms : AllowanceTerms}
    (h_run : runtimeFoldPlaced cfg p log = before ++ (voted, vote) :: after)
    (h_vote : budgetVote room number vote = some terms)
    (h_last : ∀ e ∈ after, budgetVote room number e.2 = none) :
    (∀ e ∈ after, ∀ r to x, budgetPayment room number e.2 = some (r, to, x) →
      r = terms.resource ∧ (terms.recipient = 0 ∨ to = terms.recipient) ∧
        x ≤ terms.perPayment ∧ e.1 / slotsPerTurn ≤ terms.last.toNat) ∧
    ∀ period, paidInPeriod room number voted terms period after ≤ terms.perPeriod := by
  refine ((runtimeFold_since (cfg := cfg) (vote := budgetVote room number) (I := fun _ => True)
    (P := BudgetKept room number) (fun _ _ _ _ _ _ _ => trivial) ?_ ?_ p log trivial
    h_run h_vote h_last).2 h_fits).2.2
  · intro q pos st es' terms h_pos hok h_vote _ h_fits
    have h_pay : budgetPayment room number st = none := by
      unfold budgetVote at h_vote
      split at h_vote
      · next h => simp [budgetPayment, h]
      · cases h_vote
    have h := runtimeStep_budget hok room number h_pay
    rw [h_vote] at h
    refine ⟨Nat.lt_succ_self _, fun a ha => ?_, nofun, fun _ => Nat.zero_le _⟩
    dsimp only at h ha
    rw [h] at ha
    split at ha
    · cases ha
    · cases ha; exact ⟨rfl, rfl, rfl, Nat.zero_le _, nofun⟩
  · intro q voted terms after pos st es' h_pos hok h_vote _ ih h_fits
    have h_fits : pos < 2 ^ 64 := h_fits
    obtain ⟨h_voted, h_record, h_each, h_sum⟩ := ih (by omega)
    have h_mono {i j : Nat} (h : i ≤ j) :
        turnsSince voted i / terms.period.toNat ≤ turnsSince voted j / terms.period.toNat :=
      Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.div_le_div_right h) _)
    have h_later : turnsSince voted (q.idx - 1) / terms.period.toNat ≤
        turnsSince voted (pos + 1 - 1) / terms.period.toNat := h_mono (by omega)
    refine ⟨show voted < pos + 1 by omega, ?_⟩
    cases h_pay : budgetPayment room number st with
    | none =>
      have h := runtimeStep_budget hok room number h_pay
      rw [h_vote] at h
      have h_same (period : Nat) : paidInPeriod room number voted terms period (after ++ [(pos, st)]) =
          paidInPeriod room number voted terms period after := by
        rw [paidInPeriod_snoc, h_pay]; simp
      have h_mem {e : Nat × LedgerAction} (he : e ∈ after ++ [(pos, st)])
          (h_e : budgetPayment room number e.2 ≠ none) : e ∈ after := by
        rcases List.mem_append.mp he with he | he
        · exact he
        · cases List.mem_singleton.mp he; exact absurd h_pay h_e
      refine ⟨fun a ha => ?_, fun e he r to x h_e => h_each e (h_mem he (by simp [h_e])) r to x h_e,
        fun period => h_same period ▸ h_sum period⟩
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h_record a (h.symm.trans ha)
      exact ⟨h₁, h₂, h_same _ ▸ h₃, Nat.le_trans h₄ h_later, fun e he h_e => h₅ e (h_mem he h_e) h_e⟩
    | some x =>
      obtain ⟨action, signer, origin⟩ := st
      obtain ⟨r, to, x⟩ := x
      obtain rfl : action = .agent (.spend room number r to x) := by
        unfold budgetPayment at h_pay
        split at h_pay
        · rename_i h
          split at h_pay
          · next h_k => obtain ⟨rfl, rfl⟩ := h_k; cases h_pay; exact h
          · cases h_pay
        · cases h_pay
      obtain ⟨_, a, _, _, _, ha, h_in_time, h_r, h_to, h_x, h_total, hw, _⟩ := runtimeStep_spend hok
      obtain ⟨rfl, h_since, h_spent, h_number, h_periods⟩ := h_record a ha
      have h_now := turnOf_toNat h_fits
      have h_from := turnOf_toNat (show voted < 2 ^ 64 by omega)
      have h_le : voted / slotsPerTurn ≤ pos / slotsPerTurn := Nat.div_le_div_right (by omega)
      have h_period : (a.periodOf (turnOf pos)).toNat =
          turnsSince voted pos / a.terms.period.toNat := by
        unfold Allowance.periodOf
        rw [UInt64.toNat_div, h_since, UInt64.toNat_sub_of_le _ _
          (UInt64.le_iff_toNat_le.mpr (by omega)), h_now, h_from]
        rfl
      replace h_later : a.number.toNat ≤ turnsSince voted pos / a.terms.period.toNat :=
        Nat.le_trans h_number h_later
      have h_so_far : a.spentIn (turnOf pos) =
          paidInPeriod room number voted a.terms (turnsSince voted pos / a.terms.period.toNat) after := by
        unfold Allowance.spentIn
        split
        · next h => rw [h_spent, h, h_period]
        · next h =>
          refine (paidInPeriod_eq_zero fun e he h_e => ?_).symm
          refine Classical.byContradiction fun h_paid => h ?_
          exact UInt64.toNat_inj.mp (h_period ▸ Nat.le_antisymm h_later (h_e ▸ h_periods e he h_paid))
      have h_one (period : Nat) := paidInPeriod_snoc room number voted a.terms period after
        (pos, ⟨.agent (.spend room number r to x), signer, origin⟩)
      simp only [h_pay, Option.elim_some] at h_one
      refine ⟨fun a' ha' => ?_, fun e he r' to' x' h_e => ?_, fun period => ?_⟩
      · cases hw.symm.trans ha'
        refine ⟨rfl, h_since, ?_, Nat.le_of_eq h_period, fun e he h_e => ?_⟩
        · dsimp only
          rw [h_period, h_one, ite_eq_left rfl, h_so_far]
        · dsimp only
          rw [h_period]
          rcases List.mem_append.mp he with he | he
          · exact Nat.le_trans (h_periods e he h_e) h_later
          · cases List.mem_singleton.mp he; exact Nat.le_refl _
      · rcases List.mem_append.mp he with he | he
        · exact h_each e he r' to' x' h_e
        · cases List.mem_singleton.mp he
          cases h_pay.symm.trans h_e
          exact ⟨h_r, h_to, h_x, h_now ▸ UInt64.le_iff_toNat_le.mp h_in_time⟩
      · rw [h_one]
        split
        · next h => rw [← h, ← h_so_far]; exact h_total
        · exact h_sum period

/-! ## Trades -/

/-- **Every trade is the agent's, within what was voted.**  After any run, a
    trade for a room is accepted only from the agent that the last vote named,
    sells no more than the vote allows at once, leaves in the treasury what the
    vote keeps, and comes at least the voted interval after every trade the
    room ever made.  Strategy: the agent's record knows the turn of its last
    trade, whatever was voted since. -/
@[headline "GL.9" "Every trade for a room is the agent's, within what was voted"]
theorem agent_trades_within_limits (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List (Nat × LedgerAction)) (h_empty : p.state.laws = ∅) {room : RoomId}
    {pos : Nat} (h_pos : (runtimeFold cfg p log).idx ≤ pos) (h_fits : pos < 2 ^ 64)
    {st : LedgerAction} {es' : ExtendedState}
    (hok : runtimeStep cfg (runtimeFold cfg p log).state pos st = .ok es')
    {round : Swaps.RoundId} {resource : ResourceId} {amount minOut : Amount}
    (h_trade : st.action = .agent (.trade room round resource amount minOut)) :
    ∃ trades, ((runtimeFoldLogged cfg p log).filterMap (agentVote room)).getLast? =
        some (st.signer, trades) ∧
      amount ≤ (trades.of resource).1 ∧
      (trades.of resource).2 ≤ getBalance es'.base resource (treasuryOf room) ∧
      ∀ e ∈ runtimeFoldPlaced cfg p log, isTrade room e.2 →
        e.1 / slotsPerTurn + trades.interval.toNat ≤ pos / slotsPerTurn := by
  obtain ⟨action, signer, origin⟩ := st
  cases h_trade
  obtain ⟨g, hg, rfl, _, h_size, h_keep, h_wait, _⟩ := runtimeStep_trade hok
  refine ⟨g.trades, ?_, h_size, ?_, fun e he h_e => ?_⟩
  · rw [← (agent_limits_only_by_vote cfg p log h_empty room).1, hg]; rfl
  · rw [(runtimeStep_fields cfg _ _ _ _ hok).1]
    have := transfer_source_le (runtimeFold cfg p log).state.base resource (treasuryOf room)
      Bridge.ammReserveActor amount
    exact Nat.le_of_add_le_add_right (Nat.le_trans h_keep this)
  · have h := runtimeFold_forward (cfg := cfg)
      (motive := fun q done => q.idx ≤ 2 ^ 64 → ∀ e ∈ done, e.1 < q.idx ∧ (isTrade room e.2 →
        e.1 / slotsPerTurn ≤ ((q.state.laws.get? (.agent room)).elim 0 (·.traded)).toNat))
      (fun q done pos st es' h_pos hok ih h_fits e he => by
        have h_fits : pos < 2 ^ 64 := h_fits
        have h_now := turnOf_toNat h_fits
        have h_agent := (runtimeStep_agent hok room).2.2
        dsimp only at h_agent ⊢
        rw [h_agent]
        have h_le : e.1 ≤ pos := by
          rcases List.mem_append.mp he with he | he
          · have := (ih (by omega) e he).1; omega
          · cases List.mem_singleton.mp he; exact Nat.le_refl _
        refine ⟨Nat.lt_succ_of_le h_le, fun h_e => ?_⟩
        cases h_t : isTrade room st with
        | true =>
          rw [ite_eq_left rfl, h_now]
          exact Nat.div_le_div_right h_le
        | false =>
          rcases List.mem_append.mp he with he | he
          · exact (ih (by omega) e he).2 h_e
          · cases List.mem_singleton.mp he; rw [h_t] at h_e; cases h_e)
      p log (fun _ _ h => nomatch h) (by omega) e he |>.2 h_e
    rw [hg] at h
    rw [turnOf_toNat h_fits] at h_wait
    exact Nat.le_trans (Nat.add_le_add_right h _) h_wait

/-! ## The pause -/

/-- **A stopped agent moves nothing.**  After any run in which the last word on
    the pause of a room's agent was to stop it, no payment from a budget and no
    trade for that room is accepted, whoever the agent is by now. -/
@[headline "GL.9" "A stopped agent pays and trades nothing"]
theorem paused_agent_moves_nothing (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List (Nat × LedgerAction)) (h_empty : p.state.laws = ∅) {room : RoomId}
    (h_stopped : ((runtimeFoldLogged cfg p log).filterMap (pauseOf room)).getLast? = some true)
    {pos : Nat} {st : LedgerAction} {es' : ExtendedState}
    (hok : runtimeStep cfg (runtimeFold cfg p log).state pos st = .ok es') :
    isTrade room st = false ∧ ∀ number, budgetPayment room number st = none := by
  have h : ((runtimeFold cfg p log).state.laws.get? (.agent room)).any (·.paused) = true := by
    rw [filterMap_logged] at h_stopped
    have h := runtimeFold_forward (cfg := cfg)
      (motive := fun q done => (q.state.laws.get? (.agent room)).any (·.paused) =
        ((done.filterMap (pauseOf room ·.2)).getLast?).getD false)
      (fun q done pos st es' _ hok ih => by
        rw [getLast?_snoc, (runtimeStep_agent hok room).2.1, ih]
        cases pauseOf room st <;> rfl)
      p log (by simp [h_empty])
    rw [h, h_stopped]; rfl
  obtain ⟨action, signer, origin⟩ := st
  constructor
  · unfold isTrade
    split
    · rename_i h_action
      cases h_action
      obtain ⟨g, hg, _, h_paused, _⟩ := runtimeStep_trade hok
      refine decide_eq_false fun h_k => ?_
      subst h_k
      rw [hg, Option.any_some, h_paused] at h; cases h
    · rfl
  · intro number
    unfold budgetPayment
    split
    · rename_i h_action
      cases h_action
      obtain ⟨g, _, hg, _, h_paused, _⟩ := runtimeStep_spend hok
      refine ite_eq_right fun h_k => ?_
      rw [← h_k.1, hg, Option.any_some, h_paused] at h; cases h
    · rfl

end Runtime
end LegalKernel
