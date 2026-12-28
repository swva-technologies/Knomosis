-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Deals.State
import LegalKernel.Laws.PayOut
import LegalKernel.Runtime.Hash

/-!
# LegalKernel.Deals.Action — the eight laws of deals and juries

Genesis Plan §8.13; design `docs/planning/jury_design.md` §4 to §6.

The payer's money waits in the court.  If the sides disagree, each files
one split, and three jurors drawn by L1's randomness pick one of the two.
The side they reject pays them, and may appeal once, to fifteen others.  A
deal ends at most 24 days after its last turn, whatever anybody does.

Who may ever judge a deal is fixed when it is opened: the jurors who were in
the pool 28 days before, and whom its keeper had not removed.  Whatever the
keeper does afterwards is for later deals.

An action names the deal's resource and every amount it moves, so
the cells a step touches follow from the action alone.  A
ballot also names the randomness that drew its juror.  That it is the one
L1 recorded is checked where an entry of L1's list becomes an action, not
here.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Deals

open LegalKernel.Bridge (courtActor)
open LegalKernel.Governance (Turn)

/-! ## Times and sizes -/

/-- Turns in a day. -/
def dayTurns : Nat := 240

/-- Turns in a period, for which L1 draws once (`Bridge.periodTurns`). -/
def drawTurns : Nat := 60

/-- Turns to answer the other side's offer. -/
def answerTurns : Nat := 3 * dayTurns

/-- Turns that the jurors drawn first have to themselves. -/
def firstSetTurns : Nat := 7 * dayTurns

/-- Turns after which more seats open, once those are over. -/
def spareTurns : Nat := dayTurns / 2

/-- Turns that a jury has to decide. -/
def juryTurns : Nat := 10 * dayTurns

/-- Turns between joining a pool and the first case. -/
def standingTurns : Nat := 28 * dayTurns

/-- Three jurors, and fifteen on appeal. -/
def jurySize (appeal : Bool) : Nat := if appeal then 15 else 3

/-- The seats that open at a time for jurors who did not come. -/
def spareSeats (appeal : Bool) : Nat := if appeal then 3 else 1

/-! ## The actions -/

/-- What an account may do about deals. -/
inductive DealAction
  /-- Open a pool of jurors, which the signer keeps. -/
  | openPool (pool : PoolId) (resource : ResourceId) (maxDeal : Amount)
  /-- Give the next place to `juror`.  With `0`, whom no user is, its juror
      leaves the place, or the keeper removes it. -/
  | setPlace (pool : PoolId) (place : UInt64) (juror : ActorId)
  /-- Open the signer's deal `number`, and pay the amount and its deposit
      into the court. -/
  | openDeal (number : UInt64) (terms : DealTerms)
  /-- The payee accepts. -/
  | accept (deal : DealId)
  /-- A side files its split: the payee's part, and the hash of its file. -/
  | offer (deal : DealId) (share : Amount) (file : ByteArray) (resource : ResourceId)
      (deposit : Amount)
  /-- The juror drawn for `seat` votes, and is paid.  `random` is what L1
      drew for `period`. -/
  | ballot (deal : DealId) (pool : PoolId) (onAppeal : Bool)
      (seat place period random : UInt64) (choice : Side) (resource : ResourceId) (pay : Amount)
  /-- The side that lost asks fifteen others. -/
  | appeal (deal : DealId) (resource : ResourceId) (bond : Amount)
  /-- End the deal, and pay both sides, and the appellant what its jury left
      of the bond. -/
  | close (deal : DealId) (resource : ResourceId) (payee appellant : ActorId)
      (toPayer toPayee toAppellant : Amount)
  deriving Repr, DecidableEq

/-- The frozen kind of a deal action. -/
def DealAction.tag : DealAction → Nat
  | .openPool .. => 35
  | .setPlace .. => 36
  | .openDeal .. => 37
  | .accept ..   => 38
  | .offer ..    => 39
  | .ballot ..   => 40
  | .appeal ..   => 41
  | .close ..    => 42

/-- The payment an action makes: the resource, who pays, and who is paid
    what. -/
def DealAction.payment? (signer : ActorId) :
    DealAction → Option (ResourceId × ActorId × Laws.Credits)
  | .openPool .. | .setPlace .. | .accept .. => none
  | .openDeal _ t => some (t.resource, signer, [(courtActor, t.amount + t.deposit)])
  | .offer _ _ _ resource deposit => some (resource, signer, [(courtActor, deposit)])
  | .ballot _ _ _ _ _ _ _ _ resource pay => some (resource, courtActor, [(signer, pay)])
  | .appeal _ resource bond => some (resource, signer, [(courtActor, bond)])
  | .close deal resource payee appellant toPayer toPayee toAppellant =>
    some (resource, courtActor, [(deal.1, toPayer), (payee, toPayee), (appellant, toAppellant)])

/-! ## Rounds -/

/-- The votes cast. -/
def JuryRound.cast (r : JuryRound) : Nat := r.forPayer.toNat + r.forPayee.toNat

/-- The votes for one side. -/
def JuryRound.votes (r : JuryRound) : Side → Nat
  | .payer => r.forPayer.toNat
  | .payee => r.forPayee.toNat

/-- A new round. -/
def JuryRound.begin (now : Turn) : JuryRound := ⟨now, 0, 0, none⟩

/-- The period whose randomness draws a round.  L1 records it after the
    round's own period. -/
def JuryRound.drawPeriod (r : JuryRound) : Nat := r.start.toNat / drawTurns + 2

/-- The seats open in turn `now`: one for each juror, and from the seventh
    day after the draw a few more each half day. -/
def JuryRound.seats (r : JuryRound) (appeal : Bool) (now : Turn) : Nat :=
  jurySize appeal + spareSeats appeal *
    ((now.toNat + spareTurns - (r.drawPeriod * drawTurns + firstSetTurns)) / spareTurns)

/-- The number that is drawn for a seat: a hash, read as a big-endian
    integer. -/
def pick (random : UInt64) (deal : DealId) (appeal : Bool) (seat : UInt64) : Nat :=
  (Runtime.hashStream (Encoding.Encodable.encode random ++ (Encoding.Encodable.encode deal.1 ++
    (Encoding.Encodable.encode deal.2 ++ (Encoding.Encodable.encode appeal ++
      Encoding.Encodable.encode seat))))).data.toList.foldl (fun n b => n * 256 + b.toNat) 0

/-- The round with one more vote.  The vote that makes a majority decides. -/
def JuryRound.vote (r : JuryRound) (appeal : Bool) (now : Turn) (s : Side) : JuryRound :=
  let r := match s with
    | .payer => { r with forPayer := r.forPayer + 1 }
    | .payee => { r with forPayee := r.forPayee + 1 }
  if r.decided = none ∧ jurySize appeal < 2 * r.votes s then { r with decided := some (now, s) }
  else r

/-! ## Terms and places -/

/-- Terms that a deal can be opened with. -/
def DealTerms.valid (t : DealTerms) : Prop :=
  t.agent ≠ t.payee ∧ t.payer ≠ t.payee ∧ t.payer ≠ courtActor ∧ t.agent ≠ courtActor ∧
    t.payee ≠ courtActor ∧ 0 < t.amount ∧ t.fallback ≤ t.amount ∧ 0 < t.minPay ∧
    3 * t.minPay ≤ t.amount

/-- `DealTerms.valid` is decidable. -/
instance (t : DealTerms) : Decidable t.valid := by unfold DealTerms.valid; infer_instance

/-- The juror of the place may sit in a round that began in turn `start`, of a
    deal opened in turn `opened`. -/
def Place.sits (p : Place) (opened start : Turn) : Bool :=
  p.since.toNat + standingTurns ≤ opened.toNat && p.removed.all (opened ≤ ·) && p.left.all (start < ·)

/-! ## A deal and its end -/

namespace Deal

/-- What a side offers. -/
def offer (d : Deal) : Side → Option Amount
  | .payer => d.byPayer
  | .payee => d.byPayee

/-- The first jury's round, or the appeal's. -/
def round (d : Deal) (appeal : Bool) : Option JuryRound :=
  if appeal then d.appeal.map (·.1) else d.first

/-- How far the offers are apart. -/
def gap (d : Deal) : Amount := d.byPayee.getD 0 - d.byPayer.getD 0

/-- What a juror of the first jury gets: a thirtieth of the gap, so three get a
    tenth. -/
def pay (d : Deal) : Amount := max d.terms.minPay (d.gap / 30)

/-- The offers meet, or are no further apart than a jury costs. -/
def meets (d : Deal) : Bool := d.gap ≤ 3 * d.terms.minPay

/-- What an appeal costs at most. -/
def bond (d : Deal) : Amount := 7 * d.pay

/-- What a juror gets.  Those of an appeal share its bond. -/
def jurorPay (d : Deal) (appeal : Bool) : Amount :=
  if appeal then d.bond / jurySize true else d.pay

/-- How a deal ends. -/
structure Result where
  /-- The payee's part. -/
  share : Amount
  /-- The side a jury rejected. -/
  loser : Option Side
  deriving Repr, DecidableEq

/-- The result if a jury picks `winner`'s offer. -/
def rule (d : Deal) (winner : Side) : Result := ⟨(d.offer winner).getD 0, some winner.other⟩

/-- **How the deal ends**, once that is final in turn `now`. -/
def result (d : Deal) (now : Turn) : Option Result :=
  match d.first with
  | none =>
    match d.byPayer, d.byPayee with
    | none, none =>
      if d.terms.last.toNat ≤ now.toNat then
        some ⟨if d.accepted then d.terms.fallback else 0, none⟩
      else none
    | some x, none | none, some x =>
      if d.offered.toNat + answerTurns ≤ now.toNat then some ⟨x, none⟩ else none
    | some b, some a => some ⟨(a + b) / 2, none⟩
  | some r =>
    match r.decided with
    | none =>
      if r.start.toNat + juryTurns ≤ now.toNat then some ⟨d.terms.fallback, none⟩ else none
    | some (t, w) =>
      match d.appeal with
      | none => if t.toNat + dayTurns ≤ now.toNat then some (d.rule w) else none
      | some (r₂, _) =>
        match r₂.decided with
        | some (t₂, w₂) =>
          -- The other jurors may still vote for a day, and are paid.
          if t₂.toNat + dayTurns ≤ now.toNat ∨ jurySize true ≤ r₂.cast ∨
              r₂.start.toNat + juryTurns ≤ now.toNat then some (d.rule w₂) else none
        | none => if r₂.start.toNat + juryTurns ≤ now.toNat then some (d.rule w) else none

/-- What a side gives up when it ends the deal itself: the payer takes the
    payee's offer, or pays everything; the payee takes the payer's, or
    nothing. -/
def giveUp (d : Deal) : Side → Result
  | .payer => ⟨if d.accepted then d.byPayee.getD d.terms.amount else 0, none⟩
  | .payee => ⟨d.byPayer.getD 0, none⟩

/-- What the first jury was paid. -/
def firstFee (d : Deal) : Amount := d.pay * d.first.elim 0 (·.cast)

/-- What a side pays of it: all if it lost, half if nobody did. -/
def owes (d : Deal) (res : Result) (s : Side) : Amount :=
  match res.loser with
  | some l => if l = s then d.firstFee else 0
  | none => match s with
    | .payee => d.firstFee / 2
    | .payer => d.firstFee - d.firstFee / 2

/-- What the payee has on deposit. -/
def payeeDeposit (d : Deal) : Amount := if d.byPayee.isSome then d.terms.deposit else 0

/-- What the appeal's jury has left of the bond. -/
def bondLeft (d : Deal) : Amount := d.appeal.elim 0 fun (r, _) => d.bond - d.jurorPay true * r.cast

/-- The payer's part, the payee's, and what is left of the bond. -/
def split (d : Deal) (res : Result) : Amount × Amount × Amount :=
  (d.terms.amount - res.share + d.terms.deposit - d.owes res .payer,
   res.share + d.payeeDeposit - d.owes res .payee,
   d.bondLeft)

/-- Who gets what is left of the bond. -/
def appellant (d : Deal) : ActorId := d.appeal.elim d.terms.payee (·.2)

/-- How the deal ends when no turn comes after `now`: as it would have, if that
    is final, and else as if nobody decided. -/
def lastResult (d : Deal) (now : Turn) : Result :=
  (d.result now).getD ⟨if d.accepted then d.terms.fallback else 0, none⟩

/-- Who is paid when a deal ends. -/
inductive Party
  /-- Who pays by the terms, and gets back what is left. -/
  | payer
  /-- Who is paid by the terms. -/
  | payee
  /-- Who appealed, and gets the rest of the bond. -/
  | appellant
  deriving Repr, DecidableEq

/-- The account of a party, and what it gets by a result. -/
def due (d : Deal) (res : Result) : Party → ActorId × Amount
  | .payer => (d.terms.payer, (d.split res).1)
  | .payee => (d.terms.payee, (d.split res).2.1)
  | .appellant => (d.appellant, (d.split res).2.2)

/-- What the court holds for the deal. -/
def held (d : Deal) : Amount :=
  d.terms.amount + d.terms.deposit + d.payeeDeposit - d.firstFee + d.bondLeft

/-- The side an account acts for. -/
def sideOf (d : Deal) (a : ActorId) : Option Side :=
  if a = d.terms.agent then some .payer else if a = d.terms.payee then some .payee else none

/-- The deal after a side's offer.  The second offer begins the case, unless
    the two meet. -/
def afterOffer (d : Deal) (side : Side) (now : Turn) (share : Amount) : Deal :=
  let d := match side with
    | .payer => { d with byPayer := some share }
    | .payee => { d with byPayee := some share }
  if d.offer side.other = none then { d with offered := now }
  else if d.meets then d
  else { d with first := some (.begin now) }

/-- The deal after a ballot. -/
def afterBallot (d : Deal) (appeal : Bool) (r : JuryRound) : Deal :=
  if appeal then { d with appeal := d.appeal.map fun (_, a) => (r, a) } else { d with first := some r }

end Deal

/-! ## The laws -/

/-- A deal with these terms, opened as `number`. -/
def DealState.openDeal (s : DealState) (now : Turn) (number : UInt64) (t : DealTerms) :
    Option DealState := do
  let p ← s.pool? t.pool
  guard (t.valid ∧ now < t.last ∧ s.deal? (t.payer, number) = none ∧ t.resource = p.resource ∧
    t.amount ≤ p.maxDeal)
  return { s with
    deals := s.deals.insert (t.payer, number) ⟨t, now, p.places, false, none, none, 0, none, none⟩ }

/-- **The deals after `signer` does this in turn `now`**, or `none` where the
    action does not apply. -/
def DealAction.apply (now : Turn) (signer : ActorId) (s : DealState) :
    DealAction → Option DealState
  | .openPool pool resource maxDeal => do
    guard (s.pool? pool = none)
    return { s with pools := s.pools.insert pool ⟨signer, 0, resource, maxDeal⟩ }
  | .setPlace pool place juror => do
    let p ← s.pool? pool
    if juror = 0 then
      let m ← s.place? pool place
      if signer = m.actor ∧ m.left = none then
        return { s with places := s.places.insert (pool, place) { m with left := some now } }
      else
        guard (signer = p.keeper ∧ m.removed = none)
        return { s with places := s.places.insert (pool, place) { m with removed := some now } }
    else
      guard (signer = p.keeper ∧ place = p.places ∧ place.toNat + 1 < 2 ^ 64)
      return { s with
        pools := s.pools.insert pool { p with places := place + 1 }
        places := s.places.insert (pool, place) ⟨juror, now, none, none⟩ }
  | .openDeal number t => do
    guard (signer = t.payer ∧ number = (s.count? signer).getD 0 ∧ number.toNat + 1 < 2 ^ 64)
    let s ← s.openDeal now number t
    return { s with counts := s.counts.insert signer (number + 1) }
  | .accept deal => do
    let d ← s.deal? deal
    guard (signer = d.terms.payee ∧ d.accepted = false ∧ now < d.terms.last)
    return { s with deals := s.deals.insert deal { d with accepted := true } }
  | .offer deal share _ resource deposit => do
    let d ← s.deal? deal
    let side ← d.sideOf signer
    guard (d.accepted ∧ d.result now = none ∧ d.offer side = none ∧ share ≤ d.terms.amount ∧
      resource = d.terms.resource ∧
      deposit = (if side = .payee then d.terms.deposit else 0))
    return { s with deals := s.deals.insert deal (d.afterOffer side now share) }
  | .ballot deal pool onAppeal seat place period random choice resource pay => do
    let d ← s.deal? deal
    let r ← d.round onAppeal
    let m ← s.place? pool place
    guard (pool = d.terms.pool ∧ d.result now = none ∧ (onAppeal ∨ d.appeal = none) ∧
      resource = d.terms.resource ∧ pay = d.jurorPay onAppeal ∧
      period.toNat = r.drawPeriod ∧ r.drawPeriod * drawTurns ≤ now.toNat ∧
      seat.toNat < r.seats onAppeal now ∧ r.cast < jurySize onAppeal ∧
      d.places ≠ 0 ∧ pick random deal onAppeal seat % d.places.toNat = place.toNat ∧
      m.actor = signer ∧ m.sits d.opened r.start ∧ d.sideOf signer = none ∧
      signer ≠ d.terms.payer ∧ s.ballot? deal signer = none)
    return { s with
      deals := s.deals.insert deal (d.afterBallot onAppeal (r.vote onAppeal now choice))
      ballots := s.ballots.insert (deal, signer) choice }
  | .appeal deal resource bond => do
    let d ← s.deal? deal
    let side ← d.sideOf signer
    let r ← d.first
    let (_, winner) ← r.decided
    guard (side = winner.other ∧ d.appeal = none ∧ d.result now = none ∧
      resource = d.terms.resource ∧ bond = d.bond)
    return { s with deals := s.deals.insert deal { d with appeal := some (.begin now, signer) } }
  | .close deal resource payee appellant toPayer toPayee toAppellant => do
    let d ← s.deal? deal
    let res ← (d.result now).or
      (if d.first = none then (d.sideOf signer).map d.giveUp else none)
    guard (resource = d.terms.resource ∧ payee = d.terms.payee ∧
      appellant = d.appellant ∧ (toPayer, toPayee, toAppellant) = d.split res)
    return { s with deals := s.deals.erase deal }

end Deals
end LegalKernel
