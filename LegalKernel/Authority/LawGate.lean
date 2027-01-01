-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.Action
import LegalKernel.Authority.Records

/-!
# LegalKernel.Authority.LawGate — the newer laws, which see only what they declare

Genesis Plan §8.14; design `docs/planning/agent_laws_design.md` §4 and §9.

An action declares the records it writes (`lawWrites`) and reads
(`lawReads`).  Its rule is a function of those and of nothing else: it is
handed a reader that finds no other record, and only what it declared to
write is stored.  So a step leaves every other record alone, and a verifier
that opened the declared ones decides as the ledger does, for every law at
once (`FaultProof/RecordSteps.lean`).  A new law adds its lines to the two
lists and its rule to `lawRule`.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Authority

open LegalKernel.Agents
open LegalKernel.Governance (Turn RoomId treasuryOf)

/-! ## What an action declares -/

/-- The newer laws' records that an action writes. -/
def Action.lawWrites : Action → List LawKey
  | .agent (.spend k number _ _ _) => [.allowance k number]
  | .agent (.trade k _ _ _ _) | .agent (.pauseAgent k _) => [.agent k]
  | .agent (.payShare k member _ _) => [.shares k, .lastShare k member]
  | .agent (.returnShares k _ _) => [.shares k]
  | .room (.enact k _ (.agent ..)) => [.agent k]
  | .room (.enact k _ (.allowance number _)) => [.allowance k number]
  | .room (.enact k _ (.shares ..)) => [.shares k]
  | _ => []

/-- The records that their rules read besides. -/
def Action.lawReads : Action → List RecordKey
  | .agent (.spend k _ _ _ _) => [.law (.agent k)]
  | .agent (.pauseAgent k _) => [.room k]
  | .agent (.payShare k member _ _) => [.role k member]
  | .room (.enact k number (.shares ..)) => [.proposal k number]
  | _ => []

/-- The balance that a rule looks at: what the treasury holds of what a trade
    sells. -/
def Action.heldBefore (base : State) : Action → Amount
  | .agent (.trade k _ fromResource _ _) => getBalance base fromResource (treasuryOf k)
  | _ => 0

/-! ## The rules -/

/-- A reader of records. -/
abbrev RecordReader := (k : RecordKey) → Option k.Value

/-- The records to store.  Only those at the declared keys are. -/
abbrev LawValues := (k : LawKey) → Option k.Value

/-- **What an action under a room's votes writes** when `signer` does it in
    turn `now`, or `none` where it does not apply.  `held` is
    `Action.heldBefore`. -/
def AgentAction.apply (now : Turn) (signer : ActorId) (held : Amount) (get : RecordReader) :
    AgentAction → Option LawValues
  | .spend room number resource recipient amount => do
    let g ← get (.law (.agent room))
    let a ← get (.law (.allowance room number))
    let spent := a.spentIn now + amount
    guard (signer = g.account ∧ g.paused = false ∧ now ≤ a.terms.last ∧
      resource = a.terms.resource ∧ (a.terms.recipient = 0 ∨ recipient = a.terms.recipient) ∧
      amount ≤ a.terms.perPayment ∧ spent ≤ a.terms.perPeriod)
    return fun
      | .allowance _ _ => some { a with number := a.periodOf now, spent }
      | _ => none
  | .trade room _ fromResource amount _ => do
    let g ← get (.law (.agent room))
    let (most, keep) := g.trades.of fromResource
    guard (signer = g.account ∧ g.paused = false ∧ amount ≤ most ∧ keep + amount ≤ held ∧
      g.traded.toNat + g.trades.interval.toNat ≤ now.toNat)
    return fun
      | .agent _ => some { g with traded := now }
      | _ => none
  | .pauseAgent room paused => do
    let r ← get (.room room)
    let g ← get (.law (.agent room))
    guard (signer = r.steward ∧ g.paused ≠ paused)
    return fun
      | .agent _ => some { g with paused }
      | _ => none
  | .payShare room member resource amount => do
    let p ← get (.law (.shares room))
    let joined ← get (.role room member)
    guard (joined < p.opened ∧ get (.law (.lastShare room member)) ≠ some p.number ∧
      now ≤ p.last ∧ resource = p.resource ∧ amount = p.each)
    return fun
      | .shares _ => if p.left = 1 then none else some { p with left := p.left - 1 }
      | .lastShare _ _ => some p.number
      | _ => none
  | .returnShares room resource amount => do
    let p ← get (.law (.shares room))
    guard (p.last < now ∧ resource = p.resource ∧ amount = p.each * p.left.toNat)
    return fun _ => none

/-- **What an enacted effect writes.**  A new agent stays paused if the one
    before was, and waits as long for its next trade.  A payment to all
    members begins once the one before is over. -/
def enactLaw (now : Turn) (room : RoomId) (number : Governance.ProposalId) (get : RecordReader) :
    Governance.Effect → Option LawValues
  | .agent account trades =>
    let before := get (.law (.agent room))
    some fun
      | .agent _ => some ⟨account, before.any (·.paused), trades, before.elim 0 (·.traded)⟩
      | _ => none
  | .allowance _ terms =>
    some fun
      | .allowance _ _ => if terms.perPeriod = 0 then none else some ⟨terms, now, 0, 0⟩
      | _ => none
  | .shares resource each count window => do
    let p ← get (.proposal room number)
    guard (get (.law (.shares room)) = none ∧ now.toNat + window.toNat < 2 ^ 64)
    return fun
      | .shares _ => some ⟨number, resource, each, p.opened, count, now + window⟩
      | _ => none
  | _ => some fun _ => none

/-- The rule of every action that declares something. -/
def lawRule (now : Turn) (signer : ActorId) (held : Amount) (get : RecordReader) :
    Action → Option LawValues
  | .agent a => AgentAction.apply now signer held get a
  | .room (.enact room number effect) => enactLaw now room number get effect
  | _ => some fun _ => none

/-- The reader that finds only the records at some keys. -/
def Records.reader (s : Records) (ks : List RecordKey) : RecordReader :=
  fun k => if k ∈ ks then s.get k else none

/-- What an action's own rule gets to read. -/
def Records.declared (s : Records) (action : Action) : RecordReader :=
  s.reader (action.lawWrites.map .law ++ action.lawReads)

/-- **The newer laws' records after one action**, taken in turn `now` from
    balances `base`; `none` where its rule refuses. -/
def nextLaws (now : Turn) (action : Action) (signer : ActorId) (base : State) (s : Records) :
    Option LawRecords :=
  (lawRule now signer (action.heldBefore base) (s.declared action) action).map
      (s.laws.write action.lawWrites)

end Authority
end LegalKernel
