-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Kernel
import LegalKernel.Authority.Crypto

/-!
# LegalKernel.Deals.Terms — what the two sides of a deal agree on

Genesis Plan §8.13; design `docs/planning/jury_design.md` §3.

A module of its own, because a room's proposal carries terms too
(`Governance.Effect.deal`).

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Deals

/-- A jury pool's number, chosen by whoever opens it. -/
abbrev PoolId := UInt64

/-- What both sides of a deal agree on. -/
structure DealTerms where
  /-- The hash of the agreement, 32 bytes. -/
  text : ByteArray
  /-- What is paid. -/
  resource : ResourceId
  /-- Who pays: an account, or a room's treasury. -/
  payer : ActorId
  /-- Who acts for the payer: itself, or a person its room named. -/
  agent : ActorId
  /-- Who is paid. -/
  payee : ActorId
  /-- The pool whose jurors decide. -/
  pool : PoolId
  /-- The whole amount. -/
  amount : Amount
  /-- The payee's part if nobody decides. -/
  fallback : Amount
  /-- The turn from which `fallback` applies to a deal nobody contested. -/
  last : UInt64
  /-- The least that a juror of the first jury is paid. -/
  minPay : Amount
  deriving Repr, DecidableEq

/-- The most that a jury of three can cost a side, which it deposits. -/
def DealTerms.deposit (t : DealTerms) : Amount := 3 * max t.minPay (t.amount / 30)

end Deals
end LegalKernel
