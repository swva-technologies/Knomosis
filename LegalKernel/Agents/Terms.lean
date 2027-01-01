-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Kernel

/-!
# LegalKernel.Agents.Terms — the limits that members vote for an agent

Genesis Plan §8.14; design `docs/planning/agent_laws_design.md` §3.

A module of its own, because a room's proposal carries them
(`Governance.Effect`).

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Agents

/-- How a room's agent may trade.  The limits are amounts, so they need no
    price. -/
structure TradeLimits where
  /-- The most ETH one trade sells; with `0` it sells none. -/
  mostEth : Amount
  /-- The most BOLD one trade sells. -/
  mostBold : Amount
  /-- The ETH a trade must leave in the treasury. -/
  keepEth : Amount
  /-- The BOLD a trade must leave. -/
  keepBold : Amount
  /-- Turns from one trade to the next. -/
  interval : UInt64
  deriving Repr, DecidableEq

/-- What one trade of a resource sells at most, and what it must leave. -/
def TradeLimits.of (l : TradeLimits) (fromResource : ResourceId) : Amount × Amount :=
  if fromResource = 0 then (l.mostEth, l.keepEth) else (l.mostBold, l.keepBold)

/-- What a budget allows. -/
structure AllowanceTerms where
  /-- What it pays in. -/
  resource : ResourceId
  /-- The only account it pays; `0`, whom no user is, for anyone. -/
  recipient : ActorId
  /-- The most one payment moves. -/
  perPayment : Amount
  /-- The most that the payments of a period move together. -/
  perPeriod : Amount
  /-- Turns in a period. -/
  period : UInt64
  /-- The last turn it pays in. -/
  last : UInt64
  deriving Repr, DecidableEq

end Agents
end LegalKernel
