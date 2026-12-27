-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Test.Framework
import LegalKernel.Authority.DealGate
import LegalKernel.Encoding.Deals
import LegalKernel.FaultProof.StateCells

/-!
# LegalKernel.Test.Deals.Laws — what each deal law does, and refuses

A deal of 3,000 goes through every end it can have, with the payments of
`docs/planning/jury_design.md` §6, and every condition of §§4 and 5 is
broken once.
-/

namespace LegalKernel.Test.Deals.Laws

open LegalKernel.Authority
open LegalKernel.Bridge (courtActor)
open LegalKernel.Encoding
open LegalKernel.FaultProof
open LegalKernel.Governance (Turn treasuryOf)
open LegalKernel.Deals
open LegalKernel.Test

/-- A hash of the one admitted length. -/
def textHash : ByteArray := ⟨Array.replicate 32 3⟩

/-- 3,000 units of BOLD from account 7 to account 8, or 1,000 if nobody
    decides. -/
def terms : DealTerms :=
  { text := textHash, resource := 1, payer := 7, agent := 7, payee := 8, pool := 1
    amount := 3000, fallback := 1000, last := 7000, minPay := 10 }

/-- One action of every kind. -/
def sampleDealActions : List DealAction :=
  [ .openPool 1 5000 (2 ^ 112 - 1), .setPlace 1 0 9, .setPlace 1 0 0, .openDeal 4 terms
  , .openDeal 5 { terms with payer := treasuryOf 2, agent := 6, amount := 2 ^ 112 - 1 }
  , .accept (7, 4) 1, .offer (7, 4) 1 900 textHash 1 0, .offer (7, 4) 1 (2 ^ 255 + 1) textHash 1 300
  , .ballot (7, 4) 1 false 2 0 114 (2 ^ 64 - 1) .payer 1 40
  , .ballot (7, 4) 1 true 6 1 120 5 .payee 1 (2 ^ 255 + 1)
  , .appeal (7, 4) 1 1 280, .close (7, 4) 1 1 8 7 1100 780 0
  , .close (treasuryOf 2, 5) 1 1 8 8 (2 ^ 255 + 1) 7 3 ]

/-- Balances and deals, the parts of the state a deal touches. -/
private structure Ledger where
  base : State
  deals : DealState

/-- A turn, a signer and what it does. -/
abbrev Step := Turn × ActorId × DealAction

/-- One step: the deals move and the payment is made, or neither. -/
private def step (l : Ledger) (s : Step) : Option Ledger := do
  let (now, signer, a) := s
  let deals ← nextDeals now (.deal a) signer l.deals
  match a.payment? signer with
  | none => return { l with deals }
  | some (r, payer, cs) =>
    let law := Laws.payOut r payer cs
    guard (law.pre l.base)
    return { base := step_impl l.base law, deals }

private def accepts (label : String) (l : Ledger) (steps : List Step) : IO Ledger := do
  let mut l := l
  for (s, i) in steps.zipIdx do
    match step l s with
    | some next => l := next
    | none => throw <| IO.userError s!"{label}: step {i} refused: {repr s}"
  return l

private def refuses (label : String) (l : Ledger) (s : Step) : IO Unit :=
  assertThat (step l s).isNone s!"{label}: accepted"

/-- Accounts 7 and 8 have 5,000 units each. -/
private def funded : Ledger where
  base := setBalance (setBalance genesisState 1 7 5000) 1 8 5000
  deals := .empty

/-- Account 5 keeps pool 1, whose thirty places have accounts 100 to 129
    since turn 0. -/
def poolSteps : List Step :=
  (0, 5, .openPool 1 3000 6000) ::
    (List.range 30).map fun n => (0, 5, .setPlace 1 (.ofNat n) (.ofNat (100 + n)))

/-- A ledger with that pool. -/
private def pooled : IO Ledger :=
  accepts "the pool" funded poolSteps

/-- The deal, open and accepted. -/
def running : List Step := [(6700, 7, .openDeal 0 terms), (6701, 8, .accept (7, 0) 1)]

/-- Both offers, 1,200 apart; the case is complete in turn 6,721. -/
def contested : List Step :=
  running ++ [(6720, 7, .offer (7, 0) 1 900 textHash 1 0), (6721, 8, .offer (7, 0) 1 2100 textHash 1 300)]

/-- The place that `random` gives a seat. -/
def drawn (random : UInt64) (onAppeal : Bool) (seat : Nat) : UInt64 :=
  .ofNat (pick random (7, 0) onAppeal (.ofNat seat) % 30)

/-- A draw that gives the ten first seats ten jurors, whatever the hash is. -/
def random : UInt64 :=
  let distinct (n : UInt64) := ((List.range 3).map (drawn n false) ++ (List.range 7).map (drawn n true)).Nodup
  .ofNat (((List.range 5000).find? fun n => distinct (.ofNat n)).getD 0)

/-- The ballot of the juror drawn for a seat. -/
def ballot (now : Turn) (onAppeal : Bool) (seat : Nat) (choice : Side)
    (period : UInt64 := if onAppeal then 116 else 114) : Step :=
  let place := drawn random onAppeal seat
  (now, 100 + place, .ballot (7, 0) 1 onAppeal (.ofNat seat) place period random choice 1 40)

/-- The first jury picks the payee's offer, two to one. -/
def ruled : List Step :=
  contested ++ [ballot 6840 false 0 .payee, ballot 6841 false 1 .payer, ballot 6842 false 2 .payee]

/-- The payer appeals. -/
def appealed : List Step := ruled ++ [(6843, 7, .appeal (7, 0) 1 1 280)]

/-- An anybody's closing of the deal, with these three payments. -/
def closing (toPayer toPayee : Amount) (rest : Amount := 0) (appellant : ActorId := 8) :
    DealAction := .close (7, 0) 1 1 8 appellant toPayer toPayee rest

/-- What the payer, the payee and the court have, the first two less what
    they began with. -/
private def results (l : Ledger) : Int × Int × Nat :=
  let has (a : ActorId) := getBalance l.base 1 a
  (Int.ofNat (has 7) - 5000, Int.ofNat (has 8) - 5000, has courtActor)

/-- The table of the design note's §6. -/
def ends : TestCase := {
  name := "a deal ends with the payments of the design's table"
  body := do
    let l ← pooled
    for (what, steps, result) in
        [ ("the payer pays", running ++ [(6702, 7, closing 300 3000)], ((-3000, 3000, 0) : Int × Int × Nat))
        , ("the payee gives it back", running ++ [(6702, 8, closing 3300 0)], (0, 0, 0))
        , ("the payee never accepts", running.take 1 ++ [(6702, 7, closing 3300 0)], (0, 0, 0))
        , ("nor by the last turn", running.take 1 ++ [(7000, 99, closing 3300 0)], (0, 0, 0))
        , ("nobody decides", running ++ [(7000, 99, closing 2300 1000)], (-1000, 1000, 0))
        , ("one offer, not answered", contested.take 3 ++ [(7440, 99, closing 2400 900)], (-900, 900, 0))
        , ("the payee's alone", running ++ [(6720, 8, .offer (7, 0) 1 2100 textHash 1 300),
              (7440, 99, closing 1200 2400)], (-2100, 2100, 0))
        , ("the payee takes the payer's offer", contested.take 3 ++ [(6722, 8, closing 2400 900)], (-900, 900, 0))
        , ("offers that meet", contested.take 3 ++ [(6721, 8, .offer (7, 0) 1 930 textHash 1 300),
              (6721, 99, closing 2385 1215)], (-915, 915, 0))
        , ("offers past each other", contested.take 3 ++ [(6721, 8, .offer (7, 0) 1 100 textHash 1 300),
              (6721, 99, closing 2800 800)], (-500, 500, 0))
        , ("the payee wins", ruled ++ [(7082, 99, closing 1080 2400)], (-2220, 2100, 0))
        , ("the payer appeals and wins", appealed ++
              [ballot 6960 true 0 .payer, ballot 6960 true 1 .payee, ballot 6960 true 2 .payer,
                ballot 6960 true 3 .payer, ballot 6961 true 4 .payer,
                (6961, 99, closing 2400 1080 80 7)], (-1100, 780, 0))
        , ("the payer appeals and loses", appealed ++
              [ballot 6960 true 0 .payee, ballot 6960 true 1 .payee, ballot 6960 true 2 .payee,
                ballot 6960 true 3 .payee, (6960, 99, closing 1080 2400 120 7)], (-2380, 2100, 0))
        , ("the appeal's jury does not decide", appealed ++
              [ballot 6960 true 0 .payer, (8523, 99, closing 1080 2400 240 7)], (-2260, 2100, 0))
        , ("no juror votes", contested ++ [(8401, 99, closing 2300 1300)], (-1000, 1000, 0))
        , ("one juror votes", contested ++ [ballot 6840 false 0 .payer,
              (8401, 99, closing 2280 1280)], (-1020, 980, 0)) ] do
      let after ← accepts what l steps
      assertEq result (results after) what
      assertEq none (after.deals.deal? (7, 0)) s!"{what}: the deal is gone"
      assertEq (some 0) ((after.deals.pool? 1).map (·.opened)) s!"{what}: the pool's sum"
}

/-- Pools and places. -/
def pools : TestCase := {
  name := "a pool's keeper fills its places, and a juror can leave"
  body := do
    let l ← pooled
    refuses "a pool twice" l (0, 6, .openPool 1 1 1)
    refuses "not the keeper" l (1, 6, .setPlace 1 30 9)
    refuses "a place in between" l (1, 5, .setPlace 1 31 9)
    refuses "a place that is taken" l (1, 5, .setPlace 1 3 9)
    refuses "no such pool" l (1, 5, .setPlace 2 0 9)
    refuses "removing nobody" l (1, 5, .setPlace 1 30 0)
    refuses "removing another juror" l (1, 101, .setPlace 1 3 0)
    for signer in [(5 : ActorId), 103] do
      let gone ← accepts "removed" l [(10, signer, .setPlace 1 3 0)]
      assertEq (some ⟨103, 0, some 10⟩) (gone.deals.place? 1 3) "marked"
      refuses "twice" gone (11, 5, .setPlace 1 3 0)
      refuses "refilled within eight days" gone (10 + 1919, 5, .setPlace 1 3 9)
      let again ← accepts "refilled" gone [(10 + 1920, 5, .setPlace 1 3 9)]
      assertEq (some ⟨9, 1930, none⟩) (again.deals.place? 1 3) "the new juror"
      assertEq (some 30) ((again.deals.pool? 1).map (·.places)) "as many places"
}

/-- Opening and accepting. -/
def opening : TestCase := {
  name := "a deal opens with valid terms, and one that fits the pool is accepted"
  body := do
    let l ← pooled
    let opened (now : Turn) (signer : ActorId) (number : UInt64) (t : DealTerms) : Step :=
      (now, signer, .openDeal number t)
    refuses "another's deal" l (opened 6700 8 0 terms)
    refuses "another number" l (opened 6700 7 1 terms)
    refuses "in its last turn" l (opened 7000 7 0 terms)
    for (what, t) in
        [ ("with itself", { terms with payee := 7 }), ("an agent on both sides", { terms with agent := 8 })
        , ("the court is paid", { terms with payee := courtActor })
        , ("the court acts", { terms with agent := courtActor })
        , ("nothing", { terms with amount := 0, fallback := 0, minPay := 0 })
        , ("a fallback above it", { terms with fallback := 3001 })
        , ("an unpaid jury", { terms with minPay := 0 })
        , ("a jury dearer than the deal", { terms with minPay := 1001 })
        , ("more than it has", { terms with amount := 4900 }) ] do
      refuses what l (opened 6700 7 0 t)
    refuses "the court pays" l (opened 6700 courtActor 0 { terms with payer := courtActor })
    let l ← accepts "opened" l (running.take 1)
    assertEq (-3300, 0, 3300) (results l) "the amount and the deposit"
    refuses "the same number" l (opened 6701 7 0 terms)
    refuses "accepted by its payer" l (6701, 7, .accept (7, 0) 1)
    refuses "in its last turn" l (7000, 8, .accept (7, 0) 1)
    refuses "with another pool" l (6701, 8, .accept (7, 0) 2)
    refuses "an offer before that" l (6701, 7, .offer (7, 0) 1 900 textHash 1 0)
    let l ← accepts "accepted" l (running.drop 1)
    refuses "accepted twice" l (6702, 8, .accept (7, 0) 1)
    let second (t : DealTerms) : List Step := [(6702, 8, .openDeal 0 { t with payer := 8, agent := 8, payee := 9 })]
    let large ← accepts "a larger one" l (second { terms with amount := 3001 })
    refuses "above the pool's limit" large (6703, 9, .accept (8, 0) 1)
    let l ← accepts "a second" l (second terms ++ [(6703, 9, .accept (8, 0) 1)])
    let l := { l with base := setBalance l.base 1 9 5000 }
    let l ← accepts "a third" l
      [(6704, 9, .openDeal 0 { terms with payer := 9, agent := 9, amount := 100, fallback := 0 })]
    refuses "above what the pool holds open" l (6705, 8, .accept (9, 0) 1)
    let l ← accepts "once one is closed" l [(6705, 8, closing 3300 0), (6706, 8, .accept (9, 0) 1)]
    assertEq (some 3100) ((l.deals.pool? 1).map (·.opened)) "the pool's sum"
}

/-- Offers. -/
def offers : TestCase := {
  name := "each side makes one offer, and the payee's comes with its deposit"
  body := do
    let l ← accepts "the deal" (← pooled) running
    let offer (now : Turn) (signer : ActorId) (share deposit : Amount) (pool : PoolId := 1)
        (r : ResourceId := 1) : Step := (now, signer, .offer (7, 0) pool share textHash r deposit)
    refuses "a stranger's" l (offer 6720 9 900 0)
    refuses "more than the deal" l (offer 6720 7 3001 0)
    refuses "with no deposit" l (offer 6720 8 2100 0)
    refuses "with a deposit too many" l (offer 6720 7 900 300)
    refuses "of another resource" l (offer 6720 7 900 0 (r := 0))
    refuses "in another pool" l (offer 6720 7 900 0 (pool := 2))
    refuses "once it is over" l (offer 7000 7 900 0)
    let first ← accepts "the payer's" l [offer 6999 7 900 0]
    refuses "a second" first (offer 6999 7 800 0)
    refuses "three days after it" first (offer 7719 8 2100 300)
    let both ← accepts "an answer within three days" first [offer 7718 8 2100 300]
    assertEq (some (.begin 7718 30)) (((both.deals.deal? (7, 0)).bind (·.first))) "the case"
    refuses "closed by its payer now" both (7718, 7, closing 1200 2400)
    refuses "closed by its payee now" both (7718, 8, closing 2400 1200)
}

/-- Every condition on a ballot, and every wrong claim about one. -/
def ballots : TestCase := {
  name := "only the juror drawn for an open seat votes, once, and is paid"
  body := do
    let l ← accepts "the case" (← pooled) contested
    let place := drawn random false 0
    let juror := 100 + place
    let vote (now : Turn := 6840) (signer := juror) (deal : DealId := (7, 0)) (pool : PoolId := 1)
        (onAppeal := false) (seat : UInt64 := 0) (place := place) (period : UInt64 := 114)
        (r : ResourceId := 1) (pay : Amount := 40) : Step :=
      (now, signer, .ballot deal pool onAppeal seat place period random .payer r pay)
    refuses "before the draw" l (vote (now := 6839))
    refuses "of another period" l (vote (period := 115))
    refuses "another seat's" l (vote (seat := 1))
    refuses "another place" l (vote (place := place + 1))
    refuses "another signer" l (vote (signer := juror + 1))
    refuses "a seat of the next day" l (ballot 7079 false 3 .payer)
    refuses "a deal that is not there" l (vote (deal := (8, 0)))
    refuses "another pool" l (vote (pool := 2))
    refuses "another resource" l (vote (r := 0))
    refuses "more pay" l (vote (pay := 41))
    refuses "on an appeal nobody made" l (vote (onAppeal := true))
    refuses "after seven days" l (vote (now := 8401))
    let one ← accepts "a vote" l [vote]
    assertEq 40 (getBalance one.base 1 juror) "the pay"
    refuses "a second" one (vote (now := 6841))
    let placed (m : Place) : Ledger :=
      { l with deals := { l.deals with places := l.deals.places.insert (1, place) m } }
    refuses "a juror of less than four weeks" (placed ⟨juror, 2, none⟩) vote
    let _ ← accepts "of four weeks" (placed ⟨juror, 1, none⟩) [vote]
    refuses "one who left before the case" (placed ⟨juror, 0, some 6721⟩) vote
    let _ ← accepts "one who left since" (placed ⟨juror, 0, some 6722⟩) [vote]
    refuses "the payee" (placed ⟨8, 0, none⟩) (vote (signer := 8))
    refuses "the payer" (placed ⟨7, 0, none⟩) (vote (signer := 7))
    -- The seats of the second day, of which one has somebody else's place.
    let late := (List.range 6).drop 3 |>.filter fun n => drawn random false n ≠ place
    let some seat := late[0]? | throw <| IO.userError "every seat of the second day is juror 0's"
    let _ ← accepts "a seat of the second day" l [ballot 7080 false seat .payer]
    let decided ← accepts "the ruling" (← pooled) ruled
    refuses "a fourth vote" decided (vote (now := 7080) (signer := 100 + drawn random false seat)
      (seat := .ofNat seat) (place := drawn random false seat))
    -- Who voted before cannot vote on the appeal.
    let again ← accepts "the appeal" (← pooled) appealed
    let place := drawn random true 0
    let again : Ledger := { again with deals := { again.deals with
      places := again.deals.places.insert (1, place) ⟨juror, 0, none⟩ } }
    refuses "a juror of the first round" again
      (vote (now := 6960) (onAppeal := true) (place := place) (period := 116))
}

/-- An appeal, and closing at the wrong time or with the wrong amounts. -/
def appealsAndClosing : TestCase := {
  name := "only the losing side appeals, in a day, and a deal closes as the rules say"
  body := do
    let l ← accepts "the ruling" (← pooled) ruled
    let appeal (now : Turn := 6843) (signer : ActorId := 7) (pool : PoolId := 1) (r : ResourceId := 1)
        (bond : Amount := 280) : Step := (now, signer, .appeal (7, 0) pool r bond)
    refuses "by the winner" l (appeal (signer := 8))
    refuses "by a stranger" l (appeal (signer := 9))
    refuses "a smaller bond" l (appeal (bond := 279))
    refuses "another resource" l (appeal (r := 0))
    refuses "another pool" l (appeal (pool := 2))
    refuses "a day later" l (appeal (now := 7082))
    let _ ← accepts "just before" l [appeal (now := 7081)]
    refuses "without a ruling" (← accepts "the case" (← pooled) contested) (appeal (now := 6722))
    let l' ← accepts "an appeal" l [appeal]
    refuses "a second" l' (appeal (now := 6844))
    refuses "closed while it runs" l' (7082, 99, closing 1080 2400 280 7)
    refuses "closed before it is final" l (7081, 99, closing 1080 2400)
    let late := (7082 : Turn)
    refuses "one unit more to the payer" l (late, 99, closing 1081 2400)
    refuses "one unit more to the payee" l (late, 99, closing 1080 2401)
    refuses "one unit less" l (late, 99, closing 1080 2399)
    refuses "something for nobody's appeal" l (late, 99, closing 1080 2400 1)
    refuses "another appellant" l (late, 99, closing 1080 2400 0 99)
    refuses "another payee" l (late, 99, .close (7, 0) 1 1 99 8 1080 2400 0)
    refuses "another resource" l (late, 99, .close (7, 0) 1 0 8 8 1080 2400 0)
    refuses "another pool" l (late, 99, .close (7, 0) 2 1 8 8 1080 2400 0)
    let l ← accepts "closed" l [(late, 99, closing 1080 2400)]
    refuses "twice" l (late, 99, closing 1080 2400)
    assertThat (l.deals.ballot? (7, 0) (100 + drawn random false 0)).isSome "its ballots stay"
    let l ← accepts "open" (← pooled) running
    refuses "by a stranger while it runs" l (6702, 99, closing 300 3000)
    refuses "by its payer, for its money back" l (6702, 7, closing 3300 0)
    refuses "by its payee, for the money" l (6702, 8, closing 300 3000)
}

/-- A room pays a deal that its members voted for. -/
def roomDeal : TestCase := {
  name := "a room's deal is opened by an enactment that names its treasury"
  body := do
    let t := { terms with payer := treasuryOf 2, agent := 6 }
    let enact (room : Governance.RoomId) (t : DealTerms) := Action.room (.enact room 3 (.deal t))
    let some s := nextDeals 6700 (enact 2 t) 6 .empty | throw <| IO.userError "refused"
    assertEq (some t) ((s.deal? (treasuryOf 2, 3)).map (·.terms)) "by the proposal's number"
    assertEq none (s.count? (treasuryOf 2)) "which nobody counts"
    assertThat (nextDeals 6700 (enact 1 t) 6 .empty).isNone "another room's treasury"
    assertThat (nextDeals 6700 (enact 2 terms) 6 .empty).isNone "an account's money"
    assertThat (nextDeals 7000 (enact 2 t) 6 .empty).isNone "in its last turn"
    assertThat (nextDeals 6700 (.deal (.openDeal 0 t)) 6 .empty).isNone "with no vote"
}

/-- The component's encoding and its cells. -/
def records : TestCase := {
  name := "every record, and the whole component, reads back"
  body := do
    let l ← accepts "an appeal" (← pooled) (appealed ++ [(6844, 5, .setPlace 1 3 0)])
    let s := l.deals
    match Encodable.decode (T := DealState) (Encodable.encode s) with
    | .ok (s', []) =>
      assertEq s.pools.toList s'.pools.toList "the pools"
      assertEq s.places.toList s'.places.toList "the places"
      assertEq s.counts.toList s'.counts.toList "the counts"
      assertEq s.deals.toList s'.deals.toList "the deals"
      assertEq s.ballots.toList s'.ballots.toList "the ballots"
    | _ => throw <| IO.userError "the component does not read back"
    let es := { ExtendedState.empty with deals := s }
    let root := commitExtendedState es
    assertEq 36 (dealCellTags s).length "a pool, thirty places, a count, a deal and three ballots"
    for t in dealCellTags s do
      assertThat (commitExtendedState (setCell es t (canonicalAbsentValue t)) != root)
        s!"{repr t} is not in the root"
    let copy := (dealCellTags s).foldl
      (fun to t => setCell to t (getCellValue es t)) ExtendedState.empty
    assertThat (commitExtendedState copy == root) "cells written one by one rebuild the state"
}

/-- The deal law tests. -/
def tests : List TestCase :=
  [ends, pools, opening, offers, ballots, appealsAndClosing, roomDeal, records]

end LegalKernel.Test.Deals.Laws
