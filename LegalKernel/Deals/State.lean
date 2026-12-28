-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Deals.Terms
import LegalKernel.Governance.State

/-!
# LegalKernel.Deals.State — jury pools, deals and ballots

Genesis Plan §8.13; design `docs/planning/jury_design.md` §3.

The money of every deal sits in one account that nobody holds a key for,
the court (`Bridge.courtActor`).  How much of it belongs to a deal follows
from the deal's record (`Deal.held`, in `Deals/Action.lean`), so no amount
is stored twice.

* `pools`: who fills each pool's places, and its limits;
* `places`: the juror of each place, who is the only one it ever has;
* `counts`: how many deals each account has opened;
* `deals`: the open deals;
* `ballots`: who voted what in each deal.  They outlive it.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Deals

open Std
open LegalKernel.Governance (pairCmp Turn)

/-- A deal's name: its payer, and the payer's count of deals.  A room's deal
    has the number of the proposal that opened it. -/
abbrev DealId := ActorId × UInt64

/-- The two sides of a deal. -/
inductive Side
  /-- Whoever pays, or its agent. -/
  | payer
  /-- Whoever is paid. -/
  | payee
  deriving Repr, DecidableEq

/-- The side across. -/
def Side.other : Side → Side
  | .payer => .payee
  | .payee => .payer

/-- A pool of jurors. -/
structure JuryPool where
  /-- The account that fills the places. -/
  keeper : ActorId
  /-- How many places it ever had. -/
  places : UInt64
  /-- What its deals are paid in. -/
  resource : ResourceId
  /-- The largest deal it takes. -/
  maxDeal : Amount
  deriving Repr, DecidableEq

/-- A place in a pool.  It is one juror's for good: whoever comes later gets
    another. -/
structure Place where
  /-- The juror. -/
  actor : ActorId
  /-- The turn it joined in. -/
  since : Turn
  /-- The turn it left in.  It has no case from there on. -/
  left : Option Turn
  /-- The turn the keeper removed it in.  It has no deal from there on, and
      keeps those that were open. -/
  removed : Option Turn
  deriving Repr, DecidableEq

/-- A jury at work: the first, or the one of an appeal. -/
structure JuryRound where
  /-- The turn the case or the appeal was complete in. -/
  start : Turn
  /-- Votes for the payer's offer. -/
  forPayer : UInt64
  /-- Votes for the payee's offer. -/
  forPayee : UInt64
  /-- When one side had enough votes, and which. -/
  decided : Option (Turn × Side)
  deriving Repr, DecidableEq

/-- An open deal.  Both offers are the payee's part. -/
structure Deal where
  /-- What the sides agreed on. -/
  terms : DealTerms
  /-- The turn it was opened in. -/
  opened : Turn
  /-- How many places the pool had then. -/
  places : UInt64
  /-- The payee has accepted. -/
  accepted : Bool
  /-- What the payer offers. -/
  byPayer : Option Amount
  /-- What the payee asks. -/
  byPayee : Option Amount
  /-- The turn of the first offer. -/
  offered : Turn
  /-- The first jury. -/
  first : Option JuryRound
  /-- The appeal's jury, and who appealed. -/
  appeal : Option (JuryRound × ActorId)
  deriving Repr, DecidableEq

/-- Everything the ledger knows about deals. -/
structure DealState where
  /-- The jury pools. -/
  pools : TreeMap PoolId JuryPool compare
  /-- The places, by pool and number. -/
  places : TreeMap (PoolId × UInt64) Place (pairCmp compare compare)
  /-- How many deals an account has opened. -/
  counts : TreeMap ActorId UInt64 compare
  /-- The open deals. -/
  deals : TreeMap DealId Deal (pairCmp compare compare)
  /-- One ballot for a person in a deal, the appeal included. -/
  ballots : TreeMap (DealId × ActorId) Side (pairCmp (pairCmp compare compare) compare)
  deriving Repr

/-- No pool and no deal yet. -/
def DealState.empty : DealState := ⟨∅, ∅, ∅, ∅, ∅⟩

/-- A pool. -/
def DealState.pool? (s : DealState) (pool : PoolId) : Option JuryPool := s.pools[pool]?

/-- A place. -/
def DealState.place? (s : DealState) (pool : PoolId) (place : UInt64) : Option Place :=
  s.places[(pool, place)]?

/-- How many deals an account has opened, if any. -/
def DealState.count? (s : DealState) (payer : ActorId) : Option UInt64 := s.counts[payer]?

/-- An open deal. -/
def DealState.deal? (s : DealState) (deal : DealId) : Option Deal := s.deals[deal]?

/-- How a juror voted in a deal. -/
def DealState.ballot? (s : DealState) (deal : DealId) (juror : ActorId) : Option Side :=
  s.ballots[(deal, juror)]?

end Deals
end LegalKernel
