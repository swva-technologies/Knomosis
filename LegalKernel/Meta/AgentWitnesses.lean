-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Meta.GovernanceWitnesses
import LegalKernel.Runtime.SharesReachable

/-!
# LegalKernel.Meta.AgentWitnesses — a room with an agent

Remediation plan GL.9, statements in `docs/planning/statements/sp7.md`: the
witnesses of the six theorems about a room's agent and its payments to all
members.

One run serves all six.  Turn 0: room 1 opens and admits members 7, 8 and 9.
Turn 1: they vote for account 9 as the room's agent, for a budget of 50 units
a turn, and for 100 units to each member.  Turn 2: all three are enacted; the
agent pays 30 units and trades 100, and a second payment, a second trade and a
second share for member 7 are refused.  Then the steward stops the agent.
-/

namespace LegalKernel
namespace Meta

open LegalKernel.Agents
open LegalKernel.Authority
open LegalKernel.Bridge (ammReserveActor)
open LegalKernel.Governance
open LegalKernel.Runtime

/-! ## The run -/

/-- Accounts 7 to 9 have keys, the treasury of room 1 holds 1,000 units of
    ETH, and the swap pool has money. -/
def agentGenesis : ExtendedState :=
  { roomGenesis with
    base := setBalance (setBalance (setBalance ExtendedState.empty.base 0 (treasuryOf 1) 1000)
      0 ammReserveActor 1000000) 1 ammReserveActor 2000000 }

/-- The start of the run. -/
def agentStart : ReplayPoint := ⟨0, agentGenesis⟩

/-- One trade a turn, of 100 units at most, which leaves 500. -/
def agentTrades : TradeLimits := ⟨100, 0, 500, 0, 1⟩

/-- 30 units at once and 50 a turn, to anyone, up to turn 10. -/
def agentBudget : AllowanceTerms := ⟨0, 0, 30, 50, 1, 10⟩

/-- What the members vote for.  The shares are paid until turn 7. -/
private def voted : List Effect := [.agent 9 agentTrades, .allowance 0 agentBudget, .shares 0 100 3 5]

/-- An action, signed. -/
private def signed (a : Action) (signer : ActorId) (nonce : Nat) : LedgerAction :=
  ⟨a, signer, .signed nonce default⟩

/-- Turns 0 and 1, and the enactments at the start of turn 2. -/
def agentVotes : List (Nat × LedgerAction) :=
  let open_ := [RoomAction.openRoom 1 7 8 ⟨Array.replicate 32 0⟩ ⟨1, by decide⟩ roomRule roomRule,
    .setRole 1 7 true, .setRole 1 8 true, .setRole 1 9 true].zipIdx.map fun (a, i) =>
      (3268 + i, signed (.room a) 7 i)
  let ballots := voted.zipIdx.flatMap fun (e, i) =>
    let n := UInt64.ofNat i
    [(3272 + 3 * i, signed (.room (.propose 1 n e)) 7 (4 + 2 * i)),
     (3273 + 3 * i, signed (.room (.castVote 1 n .approve)) 7 (5 + 2 * i)),
     (3274 + 3 * i, signed (.room (.castVote 1 n .approve)) 8 i)]
  open_ ++ ballots ++ voted.zipIdx.map fun (e, i) =>
    (6544 + i, signed (.room (.enact 1 (.ofNat i) e)) 8 (3 + i))

/-- What the agent and the members do with it in turn 2. -/
def agentActs : List (Nat × LedgerAction) :=
  [ (6547, signed (.agent (.spend 1 0 0 5 30)) 9 0),
    (6548, signed (.agent (.spend 1 0 0 5 30)) 9 1),
    (6549, signed (.agent (.trade 1 1 0 100 1)) 9 1),
    (6550, signed (.agent (.trade 1 1 0 100 1)) 9 2),
    (6551, signed (.agent (.payShare 1 7 0 100)) 7 10),
    (6552, signed (.agent (.payShare 1 7 0 100)) 7 11) ]

/-- The steward stops the agent, whose next payment is refused. -/
def agentStopped : List (Nat × LedgerAction) :=
  [ (6553, signed (.agent (.pauseAgent 1 true)) 8 6),
    (6554, signed (.agent (.spend 1 0 0 5 1)) 9 2) ]

/-- The whole run. -/
def agentLog : List (Nat × LedgerAction) := agentVotes ++ agentActs ++ agentStopped

/-- What it accepts, after its first `n` actions. -/
private abbrev ran (n : Nat) : List (Nat × LedgerAction) :=
  runtimeFoldPlaced roomCfg agentStart (agentLog.take n)

/-- **It pays, trades and stops as it says.** -/
theorem agentLog_runs :
    let es := (runtimeFold roomCfg agentStart agentLog).state
    (runtimeFoldPlaced roomCfg agentStart agentLog).length = 20 ∧
      getBalance es.base 0 5 = 30 ∧ getBalance es.base 0 7 = 100 ∧
      getBalance es.base 0 (treasuryOf 1) = 570 ∧ getBalance es.base 0 (setAsideOf 1) = 200 := by
  decide +kernel

/-- Its position fits. -/
private theorem agentLog_fits : (runtimeFold roomCfg agentStart agentLog).idx ≤ 2 ^ 64 := by
  decide +kernel

/-! ## The witnesses -/

/-- The run. -/
@[witness_for agent_limits_only_by_vote]
theorem agent_limits_only_by_vote_witness : witness_type% agent_limits_only_by_vote :=
  ⟨roomCfg, agentStart, agentLog, rfl, 1, trivial⟩

/-- The run's budget. -/
@[witness_for agent_spends_within_budget]
theorem agent_spends_within_budget_witness : witness_type% agent_spends_within_budget :=
  ⟨roomCfg, agentStart, agentLog, agentLog_fits, 1, 0, (ran agentLog.length).take 14,
    (ran agentLog.length).drop 15, _, _, agentBudget, by rfl, rfl, by decide +kernel, trivial⟩

/-- The run up to the agent's trade, and the trade. -/
@[witness_for agent_trades_within_limits]
theorem agent_trades_within_limits_witness : witness_type% agent_trades_within_limits :=
  ⟨roomCfg, agentStart, agentLog.take 18, rfl, 1, 6549, by decide +kernel, by decide,
    signed (.agent (.trade 1 1 0 100 1)) 9 1, _, rfl, 1, 0, 100, 1, rfl, trivial⟩

/-- The run, and a share paid to member 8 after it. -/
@[witness_for paused_agent_moves_nothing]
theorem paused_agent_moves_nothing_witness : witness_type% paused_agent_moves_nothing :=
  ⟨roomCfg, agentStart, agentLog, rfl, 1, by decide +kernel, 6555,
    signed (.agent (.payShare 1 8 0 100)) 7 11, _, rfl, trivial⟩

/-- The run's payment to all members. -/
@[witness_for share_paid_once]
theorem share_paid_once_witness : witness_type% share_paid_once :=
  ⟨roomCfg, agentStart, agentLog, 1, (ran agentLog.length).take 15, (ran agentLog.length).drop 16, _, _,
    by rfl, rfl, by decide +kernel, trivial⟩

/-- The same payment, which members 8 and 9 still wait for. -/
@[witness_for share_always_paid]
theorem share_always_paid_witness : witness_type% share_always_paid :=
  ⟨roomCfg, agentStart, agentLog, agentLog_fits, rfl, rfl, 1, (ran agentLog.length).take 15,
    (ran agentLog.length).drop 16, _, _, 2, 0, 100, 3, 5, by rfl, rfl, by decide +kernel, trivial⟩

end Meta
end LegalKernel
