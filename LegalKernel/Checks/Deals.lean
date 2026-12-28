-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Checks.Said
import LegalKernel.Deals.Action

/-!
# LegalKernel.Checks.Deals — the checks of the eight deal laws

Remediation plan LI.7.  `dealChecks` lists what `DealAction.apply` asks of an
action, and `dealChecks_iff` proves that it asks nothing else.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Checks

open LegalKernel.Deals
open LegalKernel.Bridge (courtActor)
open LegalKernel.Governance (Turn)

/-- A check of a deal law, with the values it compares. -/
inductive DealCheck
  /-- No pool of jurors has the number yet. -/
  | newPool (taken : Bool)
  /-- The pool exists. -/
  | poolExists (there : Bool)
  /-- The place exists. -/
  | placeExists (there : Bool)
  /-- The signer keeps the pool, or has the place. -/
  | keeperOrJuror (you keeper juror : ActorId)
  /-- The juror has not left the place yet. -/
  | notLeftYet (left : Bool)
  /-- The signer keeps the pool. -/
  | keeper (you keeper : ActorId)
  /-- The place has a number after it. -/
  | placeNumber (place : UInt64)
  /-- The place is the next new one, or one that nobody can still sit from. -/
  | placeFree (place next now : UInt64) (left : Option Turn)
  /-- The signer pays by the terms. -/
  | youPay (you payer : ActorId)
  /-- The deal has the payer's next number. -/
  | nextNumber (number next : UInt64)
  /-- The number has one after it. -/
  | roomForNumber (number : UInt64)
  /-- Who is paid is neither who pays nor who acts for them. -/
  | twoSides (payer agent payee : ActorId)
  /-- Nobody in the deal is the court. -/
  | notTheCourt (payer agent payee : ActorId)
  /-- There is something to pay. -/
  | someAmount (amount : Amount)
  /-- The payee gets no more than the amount if nobody decides. -/
  | fallbackWithin (fallback amount : Amount)
  /-- A juror is paid, and three are paid no more than the amount. -/
  | juryPay (pay amount : Amount)
  /-- The deal's last turn is still to come. -/
  | beforeLast (now last : UInt64)
  /-- The payer has no deal with the number. -/
  | newDeal (taken : Bool)
  /-- The deal exists. -/
  | dealExists (there : Bool)
  /-- The action names the deal's pool. -/
  | samePool (named pool : PoolId)
  /-- The signer is paid by the terms. -/
  | youArePaid (you payee : ActorId)
  /-- The payee has not accepted yet. -/
  | notAccepted (accepted : Bool)
  /-- The payee has accepted. -/
  | accepted (accepted : Bool)
  /-- The deal is not too large for the pool. -/
  | poolTakes (amount most : Amount)
  /-- The pool's open deals leave room for it. -/
  | poolHasRoom (opened amount most : Amount)
  /-- The signer acts for a side. -/
  | yourDeal (side : Bool)
  /-- The deal has no result yet. -/
  | notEnded (ended : Bool)
  /-- The signer's side has made no offer yet. -/
  | firstOffer (offered : Bool)
  /-- The offer is no more than the amount. -/
  | shareWithin (share amount : Amount)
  /-- The action names the deal's money. -/
  | sameResource (named resource : ResourceId)
  /-- The deposit is the one that the side owes. -/
  | rightDeposit (named due : Amount)
  /-- The jury has been called. -/
  | juryCalled (called : Bool)
  /-- A vote of the first jury comes before an appeal. -/
  | notAppealedPast (onAppeal appealed : Bool)
  /-- The pay is a juror's. -/
  | rightPay (named due : Amount)
  /-- The period is the one that drew the jury. -/
  | rightPeriod (named : UInt64) (due : Nat)
  /-- That period has come. -/
  | drawn (now : Turn) (first : Nat)
  /-- The seat is open. -/
  | seatOpen (seat : UInt64) (seats : Nat)
  /-- The jury has votes left. -/
  | votesLeft (cast size : Nat)
  /-- The pool had places when the jury was called. -/
  | somePlaces (places : UInt64)
  /-- The place is the one drawn for the seat. -/
  | drawnPlace (place : UInt64) (drawn : Nat)
  /-- The signer has the place. -/
  | yourPlace (you juror : ActorId)
  /-- The juror had been in the pool for long enough. -/
  | joinedEarly (since start : Turn)
  /-- The juror had not left when the jury was called. -/
  | notLeftBefore (start : Turn) (left : Option Turn)
  /-- The juror is nobody of the deal. -/
  | notInvolved (involved : Bool)
  /-- The juror has not voted in the deal. -/
  | notVoted (voted : Bool)
  /-- The first jury has decided. -/
  | juryDecided (decided : Bool)
  /-- It decided against the signer. -/
  | youLost (lost : Bool)
  /-- Nobody has appealed. -/
  | notAppealed (appealed : Bool)
  /-- The bond is what an appeal costs at most. -/
  | rightBond (named due : Amount)
  /-- The deal has a result, or the signer gives one. -/
  | canEnd (result : Bool)
  /-- The action names who is paid by the terms. -/
  | rightPayee (named payee : ActorId)
  /-- The action names who gets the rest of the bond. -/
  | rightAppellant (named appellant : ActorId)
  /-- The parts are the ones the result gives. -/
  | rightParts (toPayer duePayer toPayee duePayee toAppellant dueAppellant : Amount)
  deriving Repr, DecidableEq

/-- Whether the values pass. -/
def DealCheck.holds : DealCheck → Bool
  | .newPool taken | .newDeal taken => !taken
  | .poolExists there | .placeExists there | .dealExists there => there
  | .keeperOrJuror you holder juror => you = holder || you = juror
  | .notLeftYet left => !left
  | .keeper you holder => you = holder
  | .placeNumber place => place.toNat + 1 < 2 ^ 64
  | .placeFree place next now left =>
    place = next || left.any fun l => l.toNat + juryTurns + dayTurns ≤ now.toNat
  | .youPay you payer => you = payer
  | .nextNumber number next => number = next
  | .roomForNumber number => number.toNat + 1 < 2 ^ 64
  | .twoSides payer agent payee => agent ≠ payee && payer ≠ payee
  | .notTheCourt payer agent payee => payer ≠ courtActor && agent ≠ courtActor && payee ≠ courtActor
  | .someAmount amount => 0 < amount
  | .fallbackWithin fallback amount => fallback ≤ amount
  | .juryPay pay amount => 0 < pay && 3 * pay ≤ amount
  | .beforeLast now last => now < last
  | .samePool named pool => named = pool
  | .youArePaid you payee => you = payee
  | .notAccepted done => !done
  | .accepted done => done
  | .poolTakes amount most => amount ≤ most
  | .poolHasRoom opened amount most => opened + amount ≤ most
  | .yourDeal side => side
  | .notEnded ended => !ended
  | .firstOffer offered => !offered
  | .shareWithin share amount => share ≤ amount
  | .sameResource named resource => named = resource
  | .rightDeposit named due | .rightPay named due | .rightBond named due => named = due
  | .juryCalled called => called
  | .notAppealedPast onAppeal appealed => onAppeal || !appealed
  | .rightPeriod named due => named.toNat = due
  | .drawn now first => first ≤ now.toNat
  | .seatOpen seat seats => seat.toNat < seats
  | .votesLeft cast size => cast < size
  | .somePlaces places => places ≠ 0
  | .drawnPlace place place' => place' = place.toNat
  | .yourPlace you juror => juror = you
  | .joinedEarly since start => since.toNat + standingTurns ≤ start.toNat
  | .notLeftBefore start left => left.all (start < ·)
  | .notInvolved involved => !involved
  | .notVoted voted => !voted
  | .juryDecided decided => decided
  | .youLost lost => lost
  | .notAppealed appealed => !appealed
  | .canEnd result => result
  | .rightPayee named payee => named = payee
  | .rightAppellant named appellant => named = appellant
  | .rightParts a a' b b' c c' => a = a' && b = b' && c = c'

/-- **The sentences.**  A day is 240 turns.  A sentence says when `holds` is
    true of the values. -/
def DealCheck.said : DealCheck → Said
  | .newPool _ => ⟨"newPool", "No jury pool may have this number yet.", []⟩
  | .poolExists _ => ⟨"poolExists", "The jury pool must exist.", []⟩
  | .placeExists _ => ⟨"placeExists", "The juror's place must exist in the pool.", []⟩
  | .keeperOrJuror y k j =>
    ⟨"keeperOrJuror", "You must be the pool's keeper, or the juror who has this place.",
      [("your account", y.toNat), ("the keeper", k.toNat), ("the juror", j.toNat)]⟩
  | .notLeftYet _ => ⟨"notLeftYet", "The juror must not be marked as gone already.", []⟩
  | .keeper y k =>
    ⟨"keeper", "You must be the pool's keeper.", [("your account", y.toNat), ("the keeper", k.toNat)]⟩
  | .placeNumber p =>
    ⟨"placeNumber", "The place's number must be below 18446744073709551615 (one less than 2 to the power of 64).",
      [("the place", p.toNat)]⟩
  | .placeFree p n now l =>
    ⟨"placeFree", "The place must be the pool's next new one, or one whose juror was marked as gone 1920 turns ago or earlier (8 days).",
      [("the place", p.toNat), ("the next new place", n.toNat), ("the turn now", now.toNat),
       ("the turn its juror was marked as gone in", l.map (·.toNat))]⟩
  | .youPay y p =>
    ⟨"youPay", "You must be the payer in the deal's terms.", [("your account", y.toNat), ("the payer", p.toNat)]⟩
  | .nextNumber n x =>
    ⟨"nextNumber", "The deal's number must be your next one. The first is 0.",
      [("the number you named", n.toNat), ("your next number", x.toNat)]⟩
  | .roomForNumber n =>
    ⟨"roomForNumber", "The deal's number must be below 18446744073709551615 (one less than 2 to the power of 64).",
      [("the deal's number", n.toNat)]⟩
  | .twoSides p a q =>
    ⟨"twoSides", "The payee must be neither the payer nor the one who acts for the payer.",
      [("the payer", p.toNat), ("who acts for the payer", a.toNat), ("the payee", q.toNat)]⟩
  | .notTheCourt p a q =>
    ⟨"notTheCourt", s!"Nobody in the deal may be the court's own account, which is number {courtActor.toNat}.",
      [("the payer", p.toNat), ("who acts for the payer", a.toNat), ("the payee", q.toNat)]⟩
  | .someAmount a => ⟨"someAmount", "The deal's amount must be more than 0.", [("the amount", a)]⟩
  | .fallbackWithin f a =>
    ⟨"fallbackWithin", "What the payee gets if nobody decides must be no more than the deal's amount.",
      [("what the payee gets then", f), ("the amount", a)]⟩
  | .juryPay p a =>
    ⟨"juryPay", "A juror's lowest pay must be more than 0, and three times that pay must be no more than the deal's amount.",
      [("the lowest pay", p), ("the amount", a)]⟩
  | .beforeLast n l =>
    ⟨"beforeLast", "The deal's last turn must still be ahead. In that turn itself it is too late.",
      [("the turn now", n.toNat), ("the deal's last turn", l.toNat)]⟩
  | .newDeal _ => ⟨"newDeal", "The payer must have no open deal with this number.", []⟩
  | .dealExists _ => ⟨"dealExists", "The deal must exist and must not be closed.", []⟩
  | .samePool n p =>
    ⟨"samePool", "You must name the jury pool that the deal's terms name.",
      [("the pool you named", n.toNat), ("the deal's pool", p.toNat)]⟩
  | .youArePaid y p =>
    ⟨"youArePaid", "You must be the payee in the deal's terms.", [("your account", y.toNat), ("the payee", p.toNat)]⟩
  | .notAccepted _ => ⟨"notAccepted", "The payee must not have accepted the deal already.", []⟩
  | .accepted _ => ⟨"accepted", "The payee must have accepted the deal.", []⟩
  | .poolTakes a m =>
    ⟨"poolTakes", "The deal's amount must be no more than the largest deal the pool takes.",
      [("the amount", a), ("the largest deal the pool takes", m)]⟩
  | .poolHasRoom o a m =>
    ⟨"poolHasRoom", "The amounts of the pool's open deals and of this one, added up, must be no more than the pool allows.",
      [("the amounts of the open deals", o), ("this deal's amount", a), ("what the pool allows", m)]⟩
  | .yourDeal _ => ⟨"yourDeal", "You must be the payee, or the one who acts for the payer.", []⟩
  | .notEnded _ => ⟨"notEnded", "The deal must not have a final result yet.", []⟩
  | .firstOffer _ => ⟨"firstOffer", "Your side must not have made an offer already.", []⟩
  | .shareWithin s a =>
    ⟨"shareWithin", "The payee's part in your offer must be no more than the deal's amount.",
      [("the payee's part", s), ("the amount", a)]⟩
  | .sameResource n r =>
    ⟨"sameResource", "You must name the kind of money that the deal is in.",
      [("the kind you named", n.toNat), ("the deal's kind", r.toNat)]⟩
  | .rightDeposit n d =>
    ⟨"rightDeposit", "The deposit must be exactly what your side owes with an offer.",
      [("the deposit you named", n), ("what your side owes", d)]⟩
  | .juryCalled _ => ⟨"juryCalled", "The jury that you vote in must have been called.", []⟩
  | .notAppealedPast _ _ =>
    ⟨"notAppealedPast", "If somebody has appealed, you must vote in the appeal's jury, not in the first one.", []⟩
  | .rightPay n d =>
    ⟨"rightPay", "The pay must be exactly what a juror gets in this deal.",
      [("the pay you named", n), ("a juror's pay", d)]⟩
  | .rightPeriod n d =>
    ⟨"rightPeriod", "You must name the period whose draw picked this jury.",
      [("the period you named", n.toNat), ("the jury's period", d)]⟩
  | .drawn n f =>
    ⟨"drawn", "The period that picks this jury must have begun. Its first turn counts.",
      [("the turn now", n.toNat), ("the period's first turn", f)]⟩
  | .seatOpen s o =>
    ⟨"seatOpen", "The seat must be open. Seats count from 0, so the seat's number must be below the number of open seats.",
      [("the seat", s.toNat), ("open seats", o)]⟩
  | .votesLeft c s =>
    ⟨"votesLeft", "The jury must not have all its votes yet.", [("votes cast", c), ("the jury's size", s)]⟩
  | .somePlaces p =>
    ⟨"somePlaces", "The pool must have had at least one place when the jury was called.", [("places then", p.toNat)]⟩
  | .drawnPlace p d =>
    ⟨"drawnPlace", "The place must be the one that was drawn for this seat.",
      [("the place you named", p.toNat), ("the place that was drawn", d)]⟩
  | .yourPlace y j =>
    ⟨"yourPlace", "You must be the juror who has the place.", [("your account", y.toNat), ("the juror", j.toNat)]⟩
  | .joinedEarly s t =>
    ⟨"joinedEarly", "You must have got your place at least 28 days (6720 turns) before the jury was called.",
      [("the turn you got it in", s.toNat), ("the turn the jury was called in", t.toNat)]⟩
  | .notLeftBefore s l =>
    ⟨"notLeftBefore", "If you were marked as gone, that must have been in a later turn than the one the jury was called in. The same turn is too early.",
      [("the turn the jury was called in", s.toNat),
       ("the turn you were marked as gone in", l.map (·.toNat))]⟩
  | .notInvolved _ =>
    ⟨"notInvolved", "You must not be the payer, the payee, or the one who acts for the payer.", []⟩
  | .notVoted _ => ⟨"notVoted", "You must not have voted in this deal already, in either jury.", []⟩
  | .juryDecided _ => ⟨"juryDecided", "The first jury must have decided.", []⟩
  | .youLost _ => ⟨"youLost", "The first jury must have decided against your side.", []⟩
  | .notAppealed _ => ⟨"notAppealed", "Nobody may have appealed already.", []⟩
  | .rightBond n d =>
    ⟨"rightBond", "The bond must be exactly the pay of seven jurors.",
      [("the bond you named", n), ("the pay of seven jurors", d)]⟩
  | .canEnd _ =>
    ⟨"canEnd", "One of these must be true: the deal has a final result, or no jury has been called and you give in for your side.", []⟩
  | .rightPayee n p =>
    ⟨"rightPayee", "You must name the deal's payee.", [("the account you named", n.toNat), ("the payee", p.toNat)]⟩
  | .rightAppellant n a =>
    ⟨"rightAppellant", "You must name who gets the rest of the bond: who appealed, or the payee if nobody did.",
      [("the account you named", n.toNat), ("who gets the rest", a.toNat)]⟩
  | .rightParts a a' b b' c c' =>
    ⟨"rightParts", "The three amounts must be exactly what the deal's result gives the payer, the payee and the one who gets the rest of the bond.",
      [("to the payer, as you named it", a), ("due to the payer", a'), ("to the payee, as you named it", b),
       ("due to the payee", b'), ("rest of the bond, as you named it", c), ("due of the bond", c')]⟩

/-- The nearest values that would pass, where the signer or time can bring
    them about. -/
def DealCheck.near : DealCheck → Option DealCheck
  | .placeFree _ next now none => some (.placeFree next next now none)
  | .placeFree place next _ (some left) =>
    some (.placeFree place next (left + .ofNat (juryTurns + dayTurns)) (some left))
  | .nextNumber _ next => some (.nextNumber next next)
  | .someAmount _ => some (.someAmount 1)
  | .fallbackWithin _ amount => some (.fallbackWithin amount amount)
  | .juryPay pay amount => some (.juryPay (max 1 (min pay (amount / 3))) amount)
  | .samePool _ pool => some (.samePool pool pool)
  | .shareWithin _ amount => some (.shareWithin amount amount)
  | .sameResource _ resource => some (.sameResource resource resource)
  | .rightDeposit _ due => some (.rightDeposit due due)
  | .rightPay _ due => some (.rightPay due due)
  | .rightPeriod _ due => some (.rightPeriod (.ofNat due) due)
  | .drawn _ first => some (.drawn (.ofNat first) first)
  | .drawnPlace _ due => some (.drawnPlace (.ofNat due) due)
  | .rightBond _ due => some (.rightBond due due)
  | .rightPayee _ payee => some (.rightPayee payee payee)
  | .rightAppellant _ appellant => some (.rightAppellant appellant appellant)
  | .rightParts _ x _ y _ z => some (.rightParts x x y y z z)
  | _ => none

/-- What a person is told of the check. -/
def DealCheck.answer (c : DealCheck) : Answer := .of holds said near c

/-- What the terms of a new deal must satisfy, opened as `number`. -/
def openDealChecks (now : Turn) (s : DealState) (number : UInt64) (t : DealTerms) : List DealCheck :=
  [.twoSides t.payer t.agent t.payee, .notTheCourt t.payer t.agent t.payee, .someAmount t.amount,
   .fallbackWithin t.fallback t.amount, .juryPay t.minPay t.amount, .beforeLast now t.last,
   .newDeal (s.deal? (t.payer, number)).isSome]

/-- What a vote must satisfy once the deal, the round and the place are there. -/
def ballotChecks (now : Turn) (signer : ActorId) (deal : DealId) (d : Deal) (r : JuryRound) (m : Place)
    (voted onAppeal : Bool) (pool : PoolId) (seat place period random : UInt64) (resource : ResourceId)
    (pay : Amount) : List DealCheck :=
  [.samePool pool d.terms.pool, .notEnded (d.result now).isSome, .notAppealedPast onAppeal d.appeal.isSome,
   .sameResource resource d.terms.resource, .rightPay pay d.pay, .rightPeriod period r.drawPeriod,
   .drawn now (r.drawPeriod * drawTurns), .seatOpen seat (r.seats onAppeal now),
   .votesLeft r.cast (jurySize onAppeal), .somePlaces r.places,
   .drawnPlace place (pick random deal onAppeal seat % r.places.toNat), .yourPlace signer m.actor,
   .joinedEarly m.since r.start, .notLeftBefore r.start m.left,
   .notInvolved ((d.sideOf signer).isSome || signer = d.terms.payer), .notVoted voted]

/-- **What the law asks of the action.**  What can only be compared once a
    record exists is on the list only then. -/
def dealChecks (now : Turn) (signer : ActorId) (s : DealState) : DealAction → List DealCheck
  | .openPool pool _ _ => [.newPool (s.pool? pool).isSome]
  | .setPlace pool place juror =>
    if juror = 0 then
      [.poolExists (s.pool? pool).isSome, .placeExists (s.place? pool place).isSome] ++
        match s.pool? pool, s.place? pool place with
        | some p, some m => [.keeperOrJuror signer p.keeper m.actor, .notLeftYet m.left.isSome]
        | _, _ => []
    else
      .poolExists (s.pool? pool).isSome :: match s.pool? pool with
        | some p => [.keeper signer p.keeper, .placeNumber place,
            .placeFree place p.places now ((s.place? pool place).bind (·.left))]
        | none => []
  | .openDeal number t =>
    [.youPay signer t.payer, .nextNumber number ((s.count? signer).getD 0), .roomForNumber number] ++
      openDealChecks now s number t
  | .accept deal pool =>
    [.dealExists (s.deal? deal).isSome, .poolExists (s.pool? pool).isSome] ++
      match s.deal? deal, s.pool? pool with
      | some d, some p => [.samePool pool d.terms.pool, .youArePaid signer d.terms.payee,
          .notAccepted d.accepted, .beforeLast now d.terms.last, .poolTakes d.terms.amount p.maxDeal,
          .poolHasRoom p.opened d.terms.amount p.maxOpen]
      | _, _ => []
  | .offer deal pool share _ resource deposit =>
    [.dealExists (s.deal? deal).isSome, .poolExists (s.pool? pool).isSome] ++
      match s.deal? deal with
      | some d => .yourDeal (d.sideOf signer).isSome :: match d.sideOf signer with
        | some side => [.samePool pool d.terms.pool, .accepted d.accepted, .notEnded (d.result now).isSome,
            .firstOffer (d.offer side).isSome, .shareWithin share d.terms.amount,
            .sameResource resource d.terms.resource,
            .rightDeposit deposit (if side = .payee then d.terms.deposit else 0)]
        | none => []
      | none => []
  | .ballot deal pool onAppeal seat place period random _ resource pay =>
    [.dealExists (s.deal? deal).isSome, .placeExists (s.place? pool place).isSome] ++
      match s.deal? deal with
      | some d => .juryCalled (d.round onAppeal).isSome :: match d.round onAppeal, s.place? pool place with
        | some r, some m => ballotChecks now signer deal d r m (s.ballot? deal signer).isSome onAppeal pool
            seat place period random resource pay
        | _, _ => []
      | none => []
  | .appeal deal pool resource bond =>
    [.dealExists (s.deal? deal).isSome, .poolExists (s.pool? pool).isSome] ++
      match s.deal? deal with
      | some d => [.yourDeal (d.sideOf signer).isSome, .juryDecided (d.first.bind (·.decided)).isSome] ++
        match d.sideOf signer, d.first.bind (·.decided) with
        | some side, some (_, winner) => [.samePool pool d.terms.pool, .youLost (side = winner.other),
            .notAppealed d.appeal.isSome, .notEnded (d.result now).isSome,
            .sameResource resource d.terms.resource, .rightBond bond d.bond]
        | _, _ => []
      | none => []
  | .close deal pool resource payee appellant toPayer toPayee toAppellant =>
    .dealExists (s.deal? deal).isSome :: match s.deal? deal with
      | some d =>
        let res := (d.result now).or (if d.first = none then (d.sideOf signer).map d.giveUp else none)
        .canEnd res.isSome :: match res with
        | some res => [.samePool pool d.terms.pool, .sameResource resource d.terms.resource,
            .rightPayee payee d.terms.payee, .rightAppellant appellant d.appellant,
            .rightParts toPayer (d.split res).1 toPayee (d.split res).2.1 toAppellant (d.split res).2.2] ++
            if d.accepted then [.poolExists (s.pool? pool).isSome] else []
        | none => []
      | none => []

/-- A deal opens with these terms exactly when these hold. -/
theorem openDealChecks_iff (now : Turn) (s : DealState) (number : UInt64) (t : DealTerms) :
    (s.openDeal now number t).isSome ↔ ∀ c ∈ openDealChecks now s number t, c.holds := by
  simp [DealState.openDeal, guard_isSome, DealTerms.valid, openDealChecks, DealCheck.holds, and_assoc, and_left_comm]

/-- **The list is the law**: a deal action applies exactly when every check on
    its list holds.  Strategy: by the action, and by which of the records it
    reads exist. -/
theorem dealChecks_iff (now : Turn) (signer : ActorId) (s : DealState) (a : DealAction) :
    (a.apply now signer s).isSome ↔ ∀ c ∈ dealChecks now signer s a, c.holds := by
  cases a with
  | openPool pool x y => simp [DealAction.apply, dealChecks, DealCheck.holds, guard_isSome]
  | setPlace pool place juror =>
    by_cases hj : juror = 0 <;> cases hp : s.pool? pool <;> cases hm : s.place? pool place <;>
      simp [DealAction.apply, dealChecks, DealCheck.holds, guard_isSome, hj, hp, hm, Place.free]
  | openDeal number t =>
    simp [DealAction.apply, dealChecks, guard_isSome, bind_some_isSome, openDealChecks_iff, or_imp, forall_and, and_assoc]
    simp [DealCheck.holds]
  | accept deal pool =>
    cases hd : s.deal? deal <;> cases hp : s.pool? pool <;>
      simp [DealAction.apply, dealChecks, DealCheck.holds, guard_isSome, hd, hp]
  | offer deal pool share file resource deposit =>
    cases hd : s.deal? deal with
    | none => simp [DealAction.apply, dealChecks, DealCheck.holds, hd]
    | some d =>
      cases hs : d.sideOf signer <;> cases hp : s.pool? pool <;>
        simp [DealAction.apply, dealChecks, DealCheck.holds, guard_isSome, hd, hp, hs]
  | ballot deal pool onAppeal seat place period random choice resource pay =>
    cases hd : s.deal? deal with
    | none => simp [DealAction.apply, dealChecks, DealCheck.holds, hd]
    | some d =>
      cases hr : d.round onAppeal <;> cases hm : s.place? pool place <;>
        simp [DealAction.apply, dealChecks, ballotChecks, DealCheck.holds, guard_isSome, hd, hr, hm, Place.sits, and_assoc]
  | appeal deal pool resource bond =>
    cases hd : s.deal? deal with
    | none => simp [DealAction.apply, dealChecks, DealCheck.holds, hd]
    | some d =>
      cases hs : d.sideOf signer <;> rcases hf : d.first with _ | ⟨_, _, _, _, _ | _⟩ <;>
        cases hp : s.pool? pool <;>
        simp [DealAction.apply, dealChecks, DealCheck.holds, guard_isSome, hd, hp, hs, hf]
  | close deal pool resource payee appellant x y z =>
    cases hd : s.deal? deal with
    | none => simp [DealAction.apply, dealChecks, DealCheck.holds, hd]
    | some d =>
      cases hr : (d.result now).or (if d.first = none then (d.sideOf signer).map d.giveUp else none) <;>
        cases ha : d.accepted <;> cases hp : s.pool? pool <;>
        have hp' : DealState.pool? ⟨s.pools, s.places, s.counts, s.deals.erase deal, s.ballots⟩ pool = _ := hp <;>
        simp [DealAction.apply, dealChecks, DealCheck.holds, guard_isSome, hd, hp, hp', hr, ha, Prod.ext_iff, and_assoc]

end Checks
end LegalKernel
