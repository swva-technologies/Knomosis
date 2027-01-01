-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Governance.Action
import LegalKernel.Agents.State
import LegalKernel.Swaps.Action

/-!
# LegalKernel.Agents.Action — what is done under a room's votes

Genesis Plan §8.14; design `docs/planning/agent_laws_design.md` §4.  What
each action does to the records is `AgentAction.apply`
(`Authority/LawGate.lean`); its payment is an ordinary transfer.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Agents

open LegalKernel.Governance (RoomId treasuryOf setAsideOf)

/-- The actions of a room's agent and its steward, and those that pay the
    members. -/
inductive AgentAction
  /-- The agent pays from budget `number`. -/
  | spend (room : RoomId) (number : UInt64) (resource : ResourceId) (recipient : ActorId)
      (amount : Amount)
  /-- The agent orders in a swap round for the treasury. -/
  | trade (room : RoomId) (round : Swaps.RoundId) (fromResource : ResourceId)
      (amount minOut : Amount)
  /-- The steward stops the agent, or lets it go on. -/
  | pauseAgent (room : RoomId) (paused : Bool)
  /-- Anyone has a member's share paid to it. -/
  | payShare (room : RoomId) (member : ActorId) (resource : ResourceId) (amount : Amount)
  /-- Anyone returns what nobody took in time to the treasury. -/
  | returnShares (room : RoomId) (resource : ResourceId) (amount : Amount)
  deriving Repr, DecidableEq

/-- The frozen kind of an action. -/
def AgentAction.tag : AgentAction → Nat
  | .spend ..        => 43
  | .trade ..        => 44
  | .pauseAgent ..   => 45
  | .payShare ..     => 46
  | .returnShares .. => 47

/-- The payment an action makes: the resource, who pays, who is paid, and the
    amount. -/
def AgentAction.payment? : AgentAction → Option (ResourceId × ActorId × ActorId × Amount)
  | .spend room _ resource recipient amount => some (resource, treasuryOf room, recipient, amount)
  | .trade room _ fromResource amount _ =>
    some (fromResource, treasuryOf room, Bridge.ammReserveActor, amount)
  | .pauseAgent .. => none
  | .payShare room member resource amount => some (resource, setAsideOf room, member, amount)
  | .returnShares room resource amount => some (resource, setAsideOf room, treasuryOf room, amount)

/-- A payment comes out of an account of a room. -/
theorem AgentAction.payment?_ne {a : AgentAction} {r : ResourceId} {payer payee : ActorId}
    {amount : Amount} (h : a.payment? = some (r, payer, payee, amount)) {other : ActorId}
    (hother : other < Governance.firstTreasury) : payer ≠ other := by
  cases a <;> cases h <;> exact Governance.treasuryOf_ne hother _

end Agents
end LegalKernel
