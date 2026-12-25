-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Governance.State
import LegalKernel.Swaps.Round

/-!
# LegalKernel.Swaps.State — the pool, its rounds and their orders

Genesis Plan §8.12; design `docs/planning/swap_rounds_design.md` §2.

The money of the pool and of every order sits in one account that nobody
holds a key for, the reserve (`Bridge.ammReserveActor`).  The pool's
record says how much of it finished rounds still owe; the rest is what
the next round trades against.

* `pool`: the last round that had an order, and what is owed;
* `rounds`: that round and every earlier one with an unpaid order;
* `orders`: what each account paid into a round, one entry for each
  direction.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Swaps

open Std
open LegalKernel.Governance (pairCmp Turn)

/-- A round's number: the turn it starts in, halved. -/
abbrev RoundId := UInt64

/-- The round a turn belongs to.  Two turns are 12 minutes. -/
def roundOf (now : Turn) : RoundId := now / 2

/-- The pool: its last round, and what it owes for finished ones. -/
structure Pool where
  /-- The last round that had an order. -/
  number : RoundId
  /-- What that round has collected; `Round.zero` once it is closed. -/
  round : Round
  /-- The ETH that finished rounds still owe. -/
  owedX : Amount
  /-- The BOLD that finished rounds still owe. -/
  owedY : Amount
  deriving Repr, DecidableEq

/-- A round, kept until its last order is paid. -/
structure RoundRecord where
  /-- What it collected. -/
  round : Round
  /-- How many of its orders are unpaid. -/
  orders : UInt64
  deriving Repr, DecidableEq

/-- What an account paid into a round in one direction. -/
structure Order where
  /-- The amount paid in. -/
  amount : Amount
  deriving Repr, DecidableEq

/-- Everything the ledger knows about swaps. -/
structure SwapState where
  /-- The pool, once it had an order. -/
  pool : Option Pool
  /-- The rounds with unpaid orders. -/
  rounds : TreeMap RoundId RoundRecord compare
  /-- The unpaid orders, by round, resource paid in and account. -/
  orders : TreeMap ((RoundId × ResourceId) × ActorId) Order
    (pairCmp (pairCmp compare compare) compare)
  deriving Repr

/-- No order yet. -/
def SwapState.empty : SwapState := ⟨none, ∅, ∅⟩

/-- A round with unpaid orders. -/
def SwapState.round? (s : SwapState) (number : RoundId) : Option RoundRecord :=
  s.rounds[number]?

/-- An unpaid order. -/
def SwapState.order? (s : SwapState) (number : RoundId) (fromResource : ResourceId)
    (a : ActorId) : Option Order :=
  s.orders[((number, fromResource), a)]?

end Swaps
end LegalKernel
