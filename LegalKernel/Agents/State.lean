-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Agents.Terms
import LegalKernel.Governance.State

/-!
# LegalKernel.Agents.State — a room's agent, its budgets and a payment to all members

Genesis Plan §8.14; design `docs/planning/agent_laws_design.md` §3.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Agents

open LegalKernel.Governance (ProposalId Turn)

/-- Who acts for a room. -/
structure Agent where
  /-- The account whose signature is the agent's. -/
  account : ActorId
  /-- The steward has stopped it. -/
  paused : Bool
  /-- How it may trade. -/
  trades : TradeLimits
  /-- The turn it last traded in; `0` before. -/
  traded : Turn
  deriving Repr, DecidableEq

/-- A budget.  Its periods follow one another from the turn it was voted
    in, and nothing is carried over. -/
structure Allowance where
  /-- What it allows. -/
  terms : AllowanceTerms
  /-- The turn its vote was enacted in. -/
  since : Turn
  /-- The period that `spent` is about. -/
  number : UInt64
  /-- What was paid in that period. -/
  spent : Amount
  deriving Repr, DecidableEq

/-- The period of a turn. -/
def Allowance.periodOf (a : Allowance) (now : Turn) : UInt64 := (now - a.since) / a.terms.period

/-- What was paid so far in the period of a turn. -/
def Allowance.spentIn (a : Allowance) (now : Turn) : Amount :=
  if a.number = a.periodOf now then a.spent else 0

/-- A payment to all members, for which the money lies aside.  A room has
    one at a time. -/
structure Shares where
  /-- The proposal it was voted by. -/
  number : ProposalId
  /-- What is paid. -/
  resource : ResourceId
  /-- One member's share. -/
  each : Amount
  /-- The turn the proposal opened in: who was a member then gets one. -/
  opened : Turn
  /-- Shares not paid yet. -/
  left : UInt64
  /-- The last turn a share is paid in. -/
  last : Turn
  deriving Repr, DecidableEq

end Agents
end LegalKernel
