-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.RecordGate
import LegalKernel.Test.Framework
import LegalKernel.Test.Governance.Laws

/-!
# LegalKernel.Test.Agents.Laws — what a room's agent may do, and what it may not

A room of three members votes an agent, a budget and a payment to everyone,
and each step outside what it voted is refused: too much at once or in one
period, another payee, a stopped agent, a trade too soon or too large, a
second share, a share for a newcomer.  Money and records move together.

This module is not part of the trusted computing base.
-/

namespace LegalKernel.Test.Agents.Laws

open LegalKernel.Agents
open LegalKernel.Authority
open LegalKernel.Governance
open LegalKernel.Test
open LegalKernel.Test.Governance.Laws (charterHash exitAddress)

/-- One action of every kind. -/
def sampleAgentActions : List AgentAction :=
  [ .spend 1 2 1 9 (2 ^ 255 + 1), .trade 1 55 0 (2 ^ 90) 3, .pauseAgent 1 true, .pauseAgent 1 false
  , .payShare 1 9 0 (2 ^ 200), .returnShares 1 1 (2 ^ 255 + 1) ]

/-- The balances and the records. -/
private structure Ledger where
  base : State
  records : Records

/-- One step, if the law of the balances and every law of the records take
    it. -/
private def step (l : Ledger) (s : Turn × ActorId × Action) : Option Ledger := do
  let (now, signer, a) := s
  let law := a.toTransition signer
  guard (law.pre l.base)
  guard (l.records.accepts now a signer l.base)
  return ⟨law.apply_impl l.base, l.records.after now a signer l.base⟩

/-- One approval passes anything in the turn it was proposed in. -/
private def rule : VoteRule :=
  { quorumBps := 0, thresholdBps := 0, minApprovals := 1, window := 1, delay := 0, grace := 9 }

/-- The registrar, the steward and the account of the agent. -/
private def registrar : ActorId := 5
private def steward : ActorId := 6
private def agent : ActorId := 30

/-- Turn 0: room 1 opens with members 7, 8 and 9; its treasury holds 1000 of
    each, and the swap pool is filled. -/
private def start : Option Ledger :=
  let money := [(0, treasuryOf 1, 1000), (1, treasuryOf 1, 1000), (0, Bridge.ammReserveActor, 100000),
    (1, Bridge.ammReserveActor, 100000)]
  [ .openRoom 1 registrar steward charterHash exitAddress rule rule, .setRole 1 7 true, .setRole 1 8 true,
    .setRole 1 9 true ].foldlM (fun l a => step l (0, registrar, .room a))
    ⟨money.foldl (fun s (r, a, n) => setBalance s r a n) ⟨∅⟩,
      { governance := .empty, swaps := .empty, deals := .empty, laws := ∅ }⟩

/-- Member 7 proposes `effect` in turn `t` and approves it, and it is enacted in
    the next. -/
private def voted (t : Turn) (number : ProposalId) (effect : Effect) : List (Turn × ActorId × Action) :=
  [(t, 7, .room (.propose 1 number effect)), (t, 7, .room (.castVote 1 number .approve)),
   (t + 1, 42, .room (.enact 1 number effect))]

private def trades : TradeLimits := { mostEth := 300, mostBold := 0, keepEth := 500, keepBold := 0, interval := 4 }
private def budget : AllowanceTerms :=
  { resource := 1, recipient := 9, perPayment := 60, perPeriod := 100, period := 10, last := 24 }

/-- Turns 1 and 2: an agent and its budget 4. -/
private def withAgent : List (Turn × ActorId × Action) :=
  voted 1 0 (.agent agent trades) ++ voted 1 1 (.allowance 4 budget)

/-- Turns 1 and 2: 50 BOLD for each member, until turn 12. -/
private def withShares : List (Turn × ActorId × Action) := voted 1 0 (.shares 1 50 3 10)

private def accepts (label : String) (steps : List (Turn × ActorId × Action)) : IO Ledger :=
  match start.bind (steps.foldlM step ·) with
  | some l => pure l
  | none => throw <| IO.userError s!"{label}: refused"

private def refuses (label : String) (steps : List (Turn × ActorId × Action))
    (last : Turn × ActorId × Action) : IO Unit := do
  assertThat (step (← accepts label steps) last).isNone s!"{label}: accepted"

private def spend (t : Turn) (amount : Amount) (signer := agent) (resource : ResourceId := 1)
    (recipient : ActorId := 9) (number : UInt64 := 4) : Turn × ActorId × Action :=
  (t, signer, .agent (.spend 1 number resource recipient amount))

private def trade (t : Turn) (amount : Amount) (signer := agent) (resource : ResourceId := 0) :
    Turn × ActorId × Action :=
  (t, signer, .agent (.trade 1 (Swaps.roundOf t) resource amount 1))

private def share (t : Turn) (member : ActorId) (amount : Amount := 50) (resource : ResourceId := 1) :
    Turn × ActorId × Action :=
  (t, 42, .agent (.payShare 1 member resource amount))

private def BOLD (l : Ledger) (a : ActorId) : Amount := getBalance l.base 1 a

/-- Test cases for the laws of a room's agent. -/
def tests : List TestCase :=
  [ { name := "the agent pays from a budget, within each of its limits"
    , body := do
        let l ← accepts "two payments of a period" (withAgent ++ [spend 2 60, spend 11 40])
        assertEq 900 (BOLD l (treasuryOf 1)) "the treasury paid"
        assertEq 100 (BOLD l 9) "the payee got it"
        refuses "before it was voted" [] (spend 2 10)
        refuses "someone else signs" withAgent (spend 2 10 (signer := 7))
        refuses "no such budget" withAgent (spend 2 10 (number := 5))
        refuses "too much at once" withAgent (spend 2 61)
        refuses "too much in one period" (withAgent ++ [spend 2 60]) (spend 11 41)
        refuses "another resource" withAgent (spend 2 10 (resource := 0))
        refuses "another payee" withAgent (spend 2 10 (recipient := 8))
        refuses "nothing" withAgent (spend 2 0)
        refuses "an ordinary transfer from the treasury" withAgent (2, agent, .transfer 1 (treasuryOf 1) 9 10)
    }
  , { name := "a period's budget ends with it, and the budget with its last turn"
    , body := do
        let l ← accepts "three periods" (withAgent ++
          [spend 2 60, spend 11 40, spend 12 60, spend 21 40, spend 22 60, spend 24 40])
        assertEq 300 (BOLD l 9) "three times 100"
        refuses "past the last turn" withAgent (spend 25 1)
    }
  , { name := "a vote replaces or ends a budget"
    , body := do
        let again := withAgent ++ [spend 2 60] ++ voted 3 2 (.allowance 4 { budget with perPeriod := 50, recipient := 0 })
        let l ← accepts "anyone is paid" (again ++ [spend 4 50 (recipient := 8)])
        assertEq 50 (BOLD l 8) "the new payee"
        refuses "the new limit" again (spend 4 51)
        refuses "an ended one" (withAgent ++ voted 3 2 (.allowance 4 { budget with perPeriod := 0 })) (spend 4 1)
    }
  , { name := "the steward stops the agent and lets it go on"
    , body := do
        let pause (t : Turn) (p : Bool) (signer := steward) : Turn × ActorId × Action :=
          (t, signer, .agent (.pauseAgent 1 p))
        let stopped := withAgent ++ [pause 2 true]
        refuses "a stopped agent pays" stopped (spend 2 10)
        refuses "a stopped agent trades" stopped (trade 4 100)
        refuses "stopped twice" stopped (pause 2 true)
        refuses "let go without a stop" withAgent (pause 2 false)
        refuses "the agent lets itself go" stopped (pause 2 false (signer := agent))
        refuses "no agent" [] (pause 2 true)
        refuses "a new agent of a stopped room" (stopped ++ voted 3 2 (.agent 31 trades)) (spend 4 10 (signer := 31))
        refuses "the agent before" (withAgent ++ voted 3 2 (.agent 31 trades)) (spend 4 10)
        discard <| accepts "goes on" (stopped ++ [pause 3 false, spend 3 10])
    }
  , { name := "the agent trades for the treasury, within its limits"
    , body := do
        let l ← accepts "a trade" (withAgent ++ [trade 4 300])
        assertEq 700 (getBalance l.base 0 (treasuryOf 1)) "the treasury sold"
        assertThat ((l.records.swaps.order? (Swaps.roundOf 4) 0 (treasuryOf 1)).isSome) "the order is the treasury's"
        refuses "someone else signs" withAgent (trade 4 100 (signer := 7))
        refuses "too much" withAgent (trade 4 301)
        refuses "a resource it may not sell" withAgent (trade 4 1 (resource := 1))
        refuses "too soon" (withAgent ++ [trade 4 100]) (trade 7 100)
        refuses "less than the treasury keeps" (withAgent ++ [trade 4 300]) (trade 8 201)
        discard <| accepts "again" (withAgent ++ [trade 4 300, trade 8 200])
        refuses "another round than now" withAgent (4, agent, .agent (.trade 1 9 0 100 1))
        refuses "a member orders for the treasury" withAgent
          (4, 7, .transfer 0 (treasuryOf 1) Bridge.ammReserveActor 100)
    }
  , { name := "every member of the time gets one share"
    , body := do
        let l ← accepts "enacted" withShares
        assertEq 850 (BOLD l (treasuryOf 1)) "what lies aside left the treasury"
        assertEq 150 (BOLD l (setAsideOf 1)) "and lies aside"
        let all := withShares ++ [share 2 7, share 3 8, share 12 9]
        let l ← accepts "three shares" all
        assertEq [50, 50, 50, 0] ([7, 8, 9, setAsideOf 1].map (BOLD l)) "each has one"
        assertThat (l.records.laws.get? (.shares 1)).isNone "the payment is over"
        refuses "a second share" (withShares ++ [share 2 7]) (share 3 7)
        refuses "more than a share" withShares (share 2 7 51)
        refuses "another resource" withShares (share 2 7 50 0)
        refuses "past the last turn" withShares (share 13 7)
        refuses "a stranger" withShares (share 2 42)
        refuses "a newcomer" (withShares ++ [(2, registrar, .room (.setRole 1 10 true))]) (share 2 10)
        refuses "one who left and came back" (withShares ++ [(2, registrar, .room (.setRole 1 7 false)),
          (2, registrar, .room (.setRole 1 7 true))]) (share 3 7)
        refuses "nothing was voted" [] (share 2 7)
    }
  , { name := "what nobody took goes back, and then the next payment may begin"
    , body := do
        let back (t : Turn) (amount : Amount) : Turn × ActorId × Action :=
          (t, 42, .agent (.returnShares 1 1 amount))
        let one := withShares ++ [share 2 7]
        refuses "while shares are paid" one (back 12 100)
        refuses "less than is left" one (back 13 99)
        let l ← accepts "returned" (one ++ [back 13 100])
        assertEq [950, 0, 50] ([treasuryOf 1, setAsideOf 1, 7].map (BOLD l)) "the treasury has the rest"
        refuses "twice" (one ++ [back 13 100]) (back 13 100)
        refuses "a share after it" (one ++ [back 13 100]) (share 13 8)
        let next := voted 13 1 (.shares 0 10 3 5)
        assertThat (start.bind ((one ++ next).foldlM step ·)).isNone "a second payment beside the first"
        let l ← accepts "the next payment" (one ++ [back 13 100] ++ next ++ [share 14 7 10 0])
        assertEq 10 (getBalance l.base 0 7) "the member is paid again"
    }
  ]

end LegalKernel.Test.Agents.Laws
