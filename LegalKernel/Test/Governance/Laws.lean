-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Test.Framework
import LegalKernel.Authority.GovernanceGate

/-!
# LegalKernel.Test.Governance.Laws — what each room action does, and refuses

A room of three members takes a charter change, a change of officers and
a payout from proposal to enactment, and each step outside the rules is
refused: a second vote, a late vote, a vote by a newcomer, a stranger's
proposal, an enactment that is early, late, repeated, short of the
quorum or of another effect.  A treasury is touched by nothing else.
-/

namespace LegalKernel.Test.Governance.Laws

open LegalKernel.Authority
open LegalKernel.Governance
open LegalKernel.Test

/-- Two thirds of the members, a simple majority; voting takes 3 turns,
    then 2 turns' wait, then 4 turns to enact in. -/
def rule : VoteRule :=
  { quorumBps := 6000, thresholdBps := 5000, minApprovals := 1, window := 3, delay := 2, grace := 4 }

/-- A 32-byte charter hash. -/
def charterHash : ByteArray := ByteArray.mk (Array.replicate 32 7)

/-- An L1 address. -/
def exitAddress : Bridge.EthAddress := ⟨0x1234, by decide⟩

/-- The registrar, the steward and the three members. -/
private def registrar : ActorId := 5
private def steward : ActorId := 6
private def opening : RoomAction :=
  .openRoom 1 registrar steward charterHash exitAddress rule rule
private def payout : Effect := .payout 1 9 40

/-- A deal of room 1's, for which member 7 acts. -/
def roomTerms : Deals.DealTerms :=
  { text := charterHash, resource := 1, payer := treasuryOf 1, agent := 7, payee := 9, pool := 4
    amount := 2 ^ 112 - 1, fallback := 40, last := 700, minPay := 10 }

/-- What an agent of a room may trade. -/
def trades : Agents.TradeLimits :=
  { mostEth := 2 ^ 90, mostBold := 2 ^ 255 + 1, keepEth := 7, keepBold := 0, interval := 240 }

/-- A budget of a room's. -/
def budget : Agents.AllowanceTerms :=
  { resource := 1, recipient := 9, perPayment := 100, perPeriod := 2 ^ 255 + 1, period := 240, last := 9000 }

/-- One action of every kind and every effect, by kind. -/
def sampleRoomActions : List RoomAction :=
  [ opening, .setRole 1 7 true, .setRole 1 7 false
  , .propose 1 0 (.charter charterHash exitAddress rule rule), .propose 1 0 (.officers 7 8)
  , .propose 1 0 (.payout 1 9 (2 ^ 255 + 1)), .propose 1 0 (.deal roomTerms)
  , .propose 1 0 (.agent 7 trades), .propose 1 0 (.allowance 2 budget)
  , .propose 1 0 (.shares 1 (2 ^ 200) 3 240)
  , .castVote 1 0 .approve, .castVote 1 0 .reject, .castVote 1 0 .abstain
  , .cancelProposal 1 0
  , .enact 1 0 (.charter charterHash exitAddress rule rule), .enact 1 0 (.officers 7 8)
  , .enact 1 0 (.payout 1 9 (2 ^ 255 + 1)), .enact 1 0 (.deal roomTerms)
  , .enact 1 0 (.agent 7 trades), .enact 1 0 (.allowance 2 budget), .enact 1 0 (.shares 1 (2 ^ 200) 3 240) ]

/-- Take the steps in order; `none` as soon as one is refused. -/
private def run (g : GovernanceState) (steps : List (Turn × ActorId × RoomAction)) :
    Option GovernanceState :=
  steps.foldlM (fun g (now, signer, a) => nextGovernance now (.room a) signer g) g

/-- Turn 0: the room opens with members 7, 8 and 9. -/
private def opened : List (Turn × ActorId × RoomAction) :=
  [(0, 42, opening), (0, registrar, .setRole 1 7 true), (0, registrar, .setRole 1 8 true),
   (0, registrar, .setRole 1 9 true)]

/-- Turn 1: member 7 proposes `e`; turns 1 and 3: 7 and 8 approve. -/
private def passed (e : Effect) : List (Turn × ActorId × RoomAction) :=
  opened ++ [(1, 7, .propose 1 0 e), (1, 7, .castVote 1 0 .approve), (3, 8, .castVote 1 0 .approve)]

/-- The steps go through. -/
private def accepts (label : String) (steps : List (Turn × ActorId × RoomAction)) :
    IO GovernanceState :=
  match run .empty steps with
  | some g => pure g
  | none   => throw <| IO.userError s!"{label}: refused"

/-- The steps go through but for the last, which is refused. -/
private def refuses (label : String) (steps : List (Turn × ActorId × RoomAction))
    (last : Turn × ActorId × RoomAction) : IO Unit := do
  let g ← accepts label steps
  assertThat (run g [last]).isNone s!"{label}: accepted"

/-- Test cases for the room actions. -/
def tests : List TestCase :=
  [ { name := "a room opens once, with valid rules and a number below the limit"
    , body := do
        let g ← accepts "open" opened
        assertEq (some 3) ((g.room? 1).map (·.members)) "three members"
        refuses "opened twice" opened (0, 42, opening)
        let with_ (room : RoomId) (r : VoteRule) : RoomAction :=
          .openRoom room registrar steward charterHash exitAddress r rule
        refuses "a number past the last" [] (0, 42, with_ roomLimit rule)
        refuses "a quorum over 100%" [] (0, 42, with_ 1 { rule with quorumBps := 10001 })
        refuses "a threshold over 100%" [] (0, 42, with_ 1 { rule with thresholdBps := 10001 })
        refuses "no turn to vote in" [] (0, 42, with_ 1 { rule with window := 0 })
        refuses "no turn to enact in" [] (0, 42, with_ 1 { rule with grace := 0 })
    }
  , { name := "only the registrar admits and removes, once each"
    , body := do
        refuses "a member admits" opened (0, 7, .setRole 1 10 true)
        refuses "the steward removes" opened (0, steward, .setRole 1 7 false)
        refuses "admitted twice" opened (0, registrar, .setRole 1 7 true)
        refuses "never a member" opened (0, registrar, .setRole 1 10 false)
        refuses "no such room" opened (0, registrar, .setRole 2 7 true)
        let g ← accepts "remove" (opened ++ [(1, registrar, .setRole 1 9 false)])
        assertEq (some 2) ((g.room? 1).map (·.members)) "two left"
        assertEq none (g.role? 1 9) "no longer a member"
    }
  , { name := "only a member proposes, a number once, and only valid rules"
    , body := do
        refuses "a stranger proposes" opened (1, 42, .propose 1 0 payout)
        refuses "the number is taken" (passed payout) (1, 8, .propose 1 0 (.officers 7 8))
        refuses "a charter with no turn to vote in" opened
          (1, 7, .propose 1 0 (.charter charterHash exitAddress { rule with window := 0 } rule))
        refuses "a budget with periods of no turns" opened
          (1, 7, .propose 1 0 (.allowance 2 { budget with period := 0 }))
        discard <| accepts "the end of a budget"
          (opened ++ [(1, 7, .propose 1 0 (.allowance 2 { budget with perPeriod := 0, period := 0 }))])
        refuses "a share less than there are members" opened (1, 7, .propose 1 0 (.shares 1 5 2 240))
        refuses "shares of nothing" opened (1, 7, .propose 1 0 (.shares 1 0 3 240))
        refuses "more than can be written down" opened (1, 7, .propose 1 0 (.shares 1 (2 ^ 255) 3 240))
    }
  , { name := "a vote counts once, in time, from a member the proposal found"
    , body := do
        let voted ← accepts "votes" (passed payout)
        assertEq (some 2) ((voted.proposal? 1 0).map (·.approve)) "two approvals"
        refuses "a second vote" (passed payout) (3, 7, .castVote 1 0 .reject)
        refuses "a vote after the close" (passed payout) (4, 9, .castVote 1 0 .approve)
        refuses "a stranger votes" (passed payout) (3, 42, .castVote 1 0 .approve)
        refuses "no such proposal" (passed payout) (3, 9, .castVote 1 1 .approve)
        refuses "a member admitted after it opened"
          (passed payout ++ [(2, registrar, .setRole 1 10 true)]) (3, 10, .castVote 1 0 .approve)
        refuses "a member admitted in the turn it opened"
          (opened ++ [(1, registrar, .setRole 1 10 true), (1, 7, .propose 1 0 payout)])
          (1, 10, .castVote 1 0 .approve)
        refuses "a member readmitted since"
          (opened ++ [(1, 7, .propose 1 0 payout), (1, 7, .castVote 1 0 .approve),
            (2, registrar, .setRole 1 7 false), (2, registrar, .setRole 1 7 true)])
          (3, 7, .castVote 1 0 .approve)
    }
  , { name := "a passed proposal is enacted in its turns, once, as proposed"
    , body := do
        let act (now : Turn) (e : Effect) : Turn × ActorId × RoomAction := (now, 42, .enact 1 0 e)
        for now in [(6 : Turn), 9] do
          let g ← accepts s!"enacted in turn {now}" (passed payout ++ [act now payout])
          assertEq (some .enacted) ((g.proposal? 1 0).map (·.outcome)) "enacted"
        refuses "before the delay" (passed payout) (act 5 payout)
        refuses "after the last turn" (passed payout) (act 10 payout)
        refuses "another amount" (passed payout) (act 6 (.payout 1 9 41))
        refuses "a second time" (passed payout ++ [act 6 payout]) (act 7 payout)
        let one := opened ++ [(1, 7, .propose 1 0 payout), (1, 7, .castVote 1 0 .approve)]
        refuses "below the quorum" one (act 6 payout)
        refuses "a tie" (one ++ [(1, 8, .castVote 1 0 .reject)]) (act 6 payout)
        discard <| accepts "an abstention makes the quorum"
          (one ++ [(1, 8, .castVote 1 0 .abstain), act 6 payout])
    }
  , { name := "a room where 2 of 3 must approve counts approvals, not votes"
    , body := do
        let two := { rule with minApprovals := 2 }
        let act : Turn × ActorId × RoomAction := (6, 42, .enact 1 0 payout)
        let one := [(0, 42, .openRoom 1 registrar steward charterHash exitAddress rule two),
            (0, registrar, .setRole 1 7 true), (0, registrar, .setRole 1 8 true),
            (0, registrar, .setRole 1 9 true),
            (1, 7, .propose 1 0 payout), (1, 7, .castVote 1 0 .approve)]
        refuses "one approval and two abstentions"
          (one ++ [(1, 8, .castVote 1 0 .abstain), (1, 9, .castVote 1 0 .abstain)]) act
        discard <| accepts "two approvals" (one ++ [(1, 8, .castVote 1 0 .approve), act])
    }
  , { name := "an enacted effect changes the room, and only it"
    , body := do
        let new := { rule with window := 9 }
        let e : Effect := .charter (ByteArray.mk (Array.replicate 32 8)) exitAddress new rule
        let g ← accepts "charter" (passed e ++ [(6, 42, .enact 1 0 e)])
        assertEq (some new) ((g.room? 1).map (·.charterRule)) "the new rule"
        assertEq (some rule) ((g.room? 1).map (·.payoutRule)) "the other rule"
        let g ← accepts "officers"
          (passed (.officers 7 8) ++ [(6, 42, .enact 1 0 (.officers 7 8))])
        assertEq (some (7, 8)) ((g.room? 1).map fun r => (r.registrar, r.steward)) "new officers"
        refuses "the old registrar" (passed (.officers 7 8) ++ [(6, 42, .enact 1 0 (.officers 7 8))])
          (6, registrar, .setRole 1 10 true)
    }
  , { name := "the steward stops a proposal, but not one about the officers"
    , body := do
        refuses "a member cancels" (passed payout) (3, 7, .cancelProposal 1 0)
        refuses "its own replacement" (passed (.officers 7 8)) (3, steward, .cancelProposal 1 0)
        let stopped := passed payout ++ [(3, steward, .cancelProposal 1 0)]
        refuses "enacted after that" stopped (6, 42, .enact 1 0 payout)
        refuses "voted on after that" stopped (3, 9, .castVote 1 0 .approve)
        refuses "cancelled twice" stopped (3, steward, .cancelProposal 1 0)
        refuses "cancelled once enacted" (passed payout ++ [(6, 42, .enact 1 0 payout)])
          (6, steward, .cancelProposal 1 0)
    }
  , { name := "no other action pays from a treasury or writes its key"
    , body := do
        let treasury := treasuryOf 1
        for a in [Action.transfer 1 treasury 9 5, .withdraw 1 treasury 5 exitAddress 2,
            .replaceKey treasury (ByteArray.mk #[1])] do
          assertThat (nextGovernance 0 a 9 .empty).isNone s!"{repr a} was accepted"
        assertThat (nextGovernance 0 (.topUpActionBudget 9 1) treasury .empty).isNone "a top-up"
        assertThat (nextGovernance 0 (.transfer 1 9 treasury 5) 9 .empty).isSome "paying one in"
        assertThat (nextGovernance 0 (.transfer 1 (firstTreasury - 1) 9 5) 9 .empty).isSome
          "the last ordinary account"
    }
  , { name := "a payout names the treasury it is paid from"
    , body := do
        assertEq (some (1, firstTreasury + 1, 9, 40)) (RoomAction.enact 1 0 payout).payment? "paid"
        assertEq none (RoomAction.enact 1 0 (.officers 7 8)).payment? "no payment"
        assertEq none (RoomAction.propose 1 0 payout).payment? "not on proposing"
    }
  ]

end LegalKernel.Test.Governance.Laws
