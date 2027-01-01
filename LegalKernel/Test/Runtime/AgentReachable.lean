-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Meta.AgentWitnesses
import LegalKernel.Test.Framework

/-!
# LegalKernel.Test.Runtime.AgentReachable — a room's agent over a run

Runs `Meta.agentLog`, the run that witnesses the GL.9 theorems, and reads off
what each theorem says of it.  Pins the statements.
-/

namespace LegalKernel.Test.Runtime.AgentReachable

open LegalKernel.Agents
open LegalKernel.Authority
open LegalKernel.Governance
open LegalKernel.Meta
open LegalKernel.Runtime
open LegalKernel.Test

/-- What the run logs and where it ends. -/
def run : TestCase := {
  name := "a room's agent pays, trades and is stopped as voted"
  body := do
    let placed := runtimeFoldPlaced roomCfg agentStart agentLog
    let logged := placed.map Prod.snd
    let es := (runtimeFold roomCfg agentStart agentLog).state
    assertEq (agentLog.length - 4) placed.length
      "all but a payment, a trade and a share too many, and a payment after the stop"
    assertEq [(9, agentTrades)] (logged.filterMap (agentVote 1)) "the votes for an agent"
    assertEq [agentBudget] (logged.filterMap (budgetVote 1 0)) "the votes for the budget"
    assertEq [(0, 5, 30)] (logged.filterMap (budgetPayment 1 0)) "payments"
    assertEq 30 (paidInPeriod 1 0 6545 agentBudget 0 placed) "paid in the first period"
    assertEq 1 (logged.filter (isTrade 1)).length "trades"
    assertEq [true] (logged.filterMap (pauseOf 1)) "the stop"
    assertEq [7] (logged.filterMap (sharePaid 1)) "shares paid"
    assertEq 570 (getBalance es.base 0 (treasuryOf 1)) "the treasury"
    assertEq 200 (getBalance es.base 0 (setAsideOf 1)) "what two members still wait for"
}

/-- Two members are paid later, one comes too late, and what it did not take
    goes back. -/
def sharesEnd : TestCase := {
  name := "shares are paid until the last turn, and the rest goes back"
  body := do
    let step (slot : Nat) (a : AgentAction) (signer : ActorId) (nonce : Nat) :=
      (slot, (⟨.agent a, signer, .signed nonce default⟩ : LedgerAction))
    let t := slotsPerTurn
    let late := [step (7 * t) (.returnShares 1 0 200) 7 11, step (7 * t + 1) (.payShare 1 8 0 100) 7 11,
      step (8 * t) (.payShare 1 9 0 100) 7 12, step (8 * t + 1) (.returnShares 1 0 100) 7 12,
      step (8 * t + 2) (.returnShares 1 0 100) 7 13]
    let es := (runtimeFold roomCfg agentStart (agentLog ++ late)).state
    assertEq 100 (getBalance es.base 0 8) "member 8 in the last turn"
    assertEq 0 (getBalance es.base 0 9) "member 9 after it"
    assertEq 670 (getBalance es.base 0 (treasuryOf 1)) "the treasury"
    assertEq 0 (getBalance es.base 0 (setAsideOf 1)) "nothing set aside"
}

/-- Term-level API pins. -/
def apiPins : TestCase := {
  name := "GL.9: API stability"
  body := do
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint)
        (log : List (Nat × LedgerAction)) (_ : p.state.laws = ∅) (room : RoomId),
        let done := runtimeFoldLogged cfg p log
        let es := (runtimeFold cfg p log).state
        (es.laws.get? (.agent room)).map (fun g => (g.account, g.trades)) =
            (done.filterMap (agentVote room)).getLast? ∧
          (∀ number, (es.laws.get? (.allowance room number)).map (·.terms) =
            (done.filterMap (budgetVote room number)).getLast?.filter (·.perPeriod ≠ 0)) ∧
          ∀ st ∈ done, ∀ n effect, st.action = .room (.enact room n effect) →
            ∃ pr, es.governance.proposal? room n = some pr ∧ pr.effect = effect ∧
              pr.outcome = .enacted := @agent_limits_only_by_vote
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint)
        (log : List (Nat × LedgerAction)) (_ : (runtimeFold cfg p log).idx ≤ 2 ^ 64)
        {room : RoomId} {number : UInt64} {before after : List (Nat × LedgerAction)} {voted : Nat}
        {vote : LedgerAction} {terms : AllowanceTerms}
        (_ : runtimeFoldPlaced cfg p log = before ++ (voted, vote) :: after)
        (_ : budgetVote room number vote = some terms)
        (_ : ∀ e ∈ after, budgetVote room number e.2 = none),
        (∀ e ∈ after, ∀ r to x, budgetPayment room number e.2 = some (r, to, x) →
          r = terms.resource ∧ (terms.recipient = 0 ∨ to = terms.recipient) ∧
            x ≤ terms.perPayment ∧ e.1 / slotsPerTurn ≤ terms.last.toNat) ∧
        ∀ period, paidInPeriod room number voted terms period after ≤ terms.perPeriod := @agent_spends_within_budget
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint)
        (log : List (Nat × LedgerAction)) (_ : p.state.laws = ∅) {room : RoomId}
        {pos : Nat} (_ : (runtimeFold cfg p log).idx ≤ pos) (_ : pos < 2 ^ 64)
        {st : LedgerAction} {es' : ExtendedState}
        (_ : runtimeStep cfg (runtimeFold cfg p log).state pos st = .ok es')
        {round : Swaps.RoundId} {resource : ResourceId} {amount minOut : Amount}
        (_ : st.action = .agent (.trade room round resource amount minOut)),
        ∃ trades, ((runtimeFoldLogged cfg p log).filterMap (agentVote room)).getLast? =
            some (st.signer, trades) ∧
          amount ≤ (trades.of resource).1 ∧
          (trades.of resource).2 ≤ getBalance es'.base resource (treasuryOf room) ∧
          ∀ e ∈ runtimeFoldPlaced cfg p log, isTrade room e.2 →
            e.1 / slotsPerTurn + trades.interval.toNat ≤ pos / slotsPerTurn := @agent_trades_within_limits
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint)
        (log : List (Nat × LedgerAction)) (_ : p.state.laws = ∅) {room : RoomId}
        (_ : ((runtimeFoldLogged cfg p log).filterMap (pauseOf room)).getLast? = some true)
        {pos : Nat} {st : LedgerAction} {es' : ExtendedState}
        (_ : runtimeStep cfg (runtimeFold cfg p log).state pos st = .ok es'),
        isTrade room st = false ∧ ∀ number, budgetPayment room number st = none := @paused_agent_moves_nothing
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction))
        {room : RoomId} {before after : List (Nat × LedgerAction)} {voted : Nat} {vote : LedgerAction}
        (_ : runtimeFoldPlaced cfg p log = before ++ (voted, vote) :: after)
        (_ : (sharesVote room vote).isSome)
        (_ : ∀ e ∈ after, sharesVote room e.2 = none),
        (after.filterMap (sharePaid room ·.2)).Nodup := @share_paid_once
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction))
        (_ : (runtimeFold cfg p log).idx ≤ 2 ^ 64) (_ : p.state.laws = ∅)
        (_ : p.state.governance = .empty)
        {room : RoomId} {before after : List (Nat × LedgerAction)} {voted : Nat} {vote : LedgerAction}
        {n : ProposalId} {resource : ResourceId} {each : Amount} {count window : UInt64}
        (_ : runtimeFoldPlaced cfg p log = before ++ (voted, vote) :: after)
        (_ : sharesVote room vote = some (n, resource, each, count, window))
        (_ : ∀ e ∈ after, sharesVote room e.2 = none),
        let es := (runtimeFold cfg p log).state
        ∃ pr, es.governance.proposal? room n = some pr ∧
          ∀ member, JoinedBefore es.governance room pr.opened member →
            member ∉ after.filterMap (sharePaid room ·.2) →
            ∀ now : Turn, (runtimeFold cfg p log).idx / slotsPerTurn ≤ now.toNat →
              now.toNat ≤ voted / slotsPerTurn + window.toNat → ∀ signer,
              (nextLaws now (.agent (.payShare room member resource each)) signer es.base
                es.records).isSome ∧
              0 < each ∧ each ≤ getBalance es.base resource (setAsideOf room) := @share_always_paid
    pure ()
}

/-- The tests of a room's agent over a run. -/
def tests : List TestCase := [run, sharesEnd, apiPins]

end LegalKernel.Test.Runtime.AgentReachable
