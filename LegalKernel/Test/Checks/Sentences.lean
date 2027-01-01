-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Test.Framework
import LegalKernel.Checks.Action

/-!
# LegalKernel.Test.Checks.Sentences — every sentence says what its check does

Remediation plan LI.7.  A person signs after reading a sentence, and the
ledger runs the check, so the two must agree.

* `readRoom`, `readSwap`, `readDeal` and `readAction` are the conditions as they were
  written down from the sentences alone, by a reader who saw neither the laws
  nor the checks.  `rooms_read`, `swaps_read`, `deals_read` and
  `actions_read` prove that the
  checks are those, for all values.
* Each row below is a sentence, word for word, with values that pass and
  values that do not.  They lie next to each other, where a careless reading
  would answer the other way ("before" for "not after", "above" for "at
  least"), and readers who saw only the sentence and the values had to answer
  each as the ledger does.

So a check cannot change without its sentence being read again, and a
sentence cannot change without its row.
-/

namespace LegalKernel.Test.Checks.Sentences

open LegalKernel.Checks
open LegalKernel.Test

/-- A sentence, with values that pass and values that do not. -/
structure Row (α : Type) where
  /-- The sentence, word for word. -/
  text    : String
  /-- Values that pass. -/
  allowed : List α
  /-- Values that do not. -/
  refused : List α

/-- The row quotes the checks' own sentence, and they answer as it says. -/
def Row.ok {α : Type} (holds : α → Bool) (said : α → Said) (r : Row α) : Bool :=
  r.allowed.all (fun c => holds c && (said c).text = r.text) &&
    r.refused.all (fun c => !holds c && (said c).text = r.text)

/-- The conditions of the room laws, as read from the sentences. -/
def readRoom : RoomCheck → Bool
  | .roomNumber a => a.toNat < 4611686018427387904
  | .newRoom f | .newMember f | .newProposal f | .notVoted f | .cancellable f => !f
  | .roomExists f | .theyAreMember f | .youAreMember f | .proposalExists f | .sameEffect f => f
  | .ruleShares _ a b => a.toNat ≤ 10000 && b.toNat ≤ 10000
  | .ruleTimes _ a b => a.toNat ≥ 1 && b.toNat ≥ 1
  | .registrar a b | .steward a b => a.toNat = b.toNat
  | .roomForMember a => a.toNat + 1 < 18446744073709551616
  | .joinedBefore a b => a.toNat < b.toNat
  | .undecided o => !(o = .enacted) && !(o = .cancelled)
  | .voteOpen a b => a.toNat < b
  | .roomForVote a => a + 1 < 18446744073709551616
  | .periodLength a b => a = 0 || b.toNat ≥ 1
  | .oneShareEach a b => a.toNat = b.toNat && a.toNat ≥ 1
  | .shareSize a b => a > 0 && a * b.toNat < 2 ^ 256
  | .quorum a b c => a * 10000 ≥ c.toNat * b
  | .approval a b c => a * 10000 > c.toNat * (a + b) && a > 0
  | .minApprovals a b => a ≥ b.toNat
  | .waited a b => a.toNat ≥ b
  | .inTime a b => a.toNat < b

/-- The conditions of the swap laws, as read from the sentences. -/
def readSwap : SwapCheck → Bool
  | .thisRound a b => a.toNat = b.toNat
  | .knownResource a => a.toNat = 0 || a.toNat = 1
  | .notThePool a => a.toNat ≠ 3
  | .noLaterRound a b => b.toNat ≤ a.toNat
  | .debtsFit a b => a < 2 ^ 256 && b < 2 ^ 256
  | .poolFilled a b => a ≥ 1000 && b ≥ 1000
  | .roundSize a b => a < 2 ^ 112 && b < 2 ^ 112
  | .nearPrice a b c d => 98 * b * d ≤ 100 * c * a && 100 * c * a ≤ 102 * b * d
  | .getsMinimum a b => b ≥ a && b ≠ 0
  | .roomForOrder a => a.toNat + 1 < 18446744073709551616
  | .orderSize a => a < 2 ^ 112
  | .roundOver a b => a.toNat < b.toNat
  | .orderUnpaid f => f
  | .rightAmount a b => a = b
  | .poolOwes a b => b ≥ a

/-- The conditions of the deal laws, as read from the sentences. -/
def readDeal : DealCheck → Bool
  | .newPool f | .newDeal f | .notAccepted f | .notEnded f | .firstOffer f
  | .notInvolved f | .notVoted f | .notAppealed f => !f
  | .poolExists f | .placeExists f | .dealExists f | .accepted f | .yourDeal f | .juryCalled f
  | .juryDecided f | .youLost f | .canEnd f => f
  | .leaveOrRemove you juror keeper left removed =>
    (you.toNat = juror.toNat && !left) || (you.toNat = keeper.toNat && !removed)
  | .placeNumber a | .roomForNumber a => a.toNat < 18446744073709551615
  | .twoSides a b c => c.toNat ≠ a.toNat && c.toNat ≠ b.toNat
  | .notTheCourt a b c => a.toNat ≠ 2 && b.toNat ≠ 2 && c.toNat ≠ 2
  | .someAmount a => a > 0
  | .fallbackWithin a b | .poolTakes a b | .shareWithin a b => a ≤ b
  | .juryPay a b => a > 0 && 3 * a ≤ b
  | .beforeLast a b => a.toNat < b.toNat
  | .keeper a b | .nextPlace a b | .poolMoney a b | .youPay a b | .nextNumber a b | .samePool a b | .youArePaid a b
  | .sameResource a b | .yourPlace a b | .rightPayee a b | .rightAppellant a b => a.toNat = b.toNat
  | .rightDeposit a b | .rightPay a b | .rightBond a b => a = b
  | .rightPeriod a b | .drawnPlace a b => a.toNat = b
  | .notAppealedPast a b => !b || a
  | .drawn a b => a.toNat ≥ b
  | .seatOpen a b => a.toNat < b
  | .votesLeft a b => a < b
  | .somePlaces a => a.toNat ≥ 1
  | .joinedEarly a b => a.toNat + 6720 ≤ b.toNat
  | .notRemovedBefore a b => b.all fun l => l.toNat ≥ a.toNat
  | .notLeftBefore a b => b.all fun l => a.toNat < l.toNat
  | .rightParts a b c d e f => a = b && c = d && e = f

/-- The conditions of the laws of a room's agent, as read from the sentences. -/
def readAgent : AgentCheck → Bool
  | .agentExists f | .budgetExists f | .roomExists f | .sharesExist f | .isMember f => f
  | .notPaused f | .shareUnpaid f | .noOpenShares f => !f
  | .theAgent a b | .steward a b | .budgetMoney a b | .sharesMoney a b => a.toNat = b.toNat
  | .budgetInTime a b | .sharesInTime a b => a.toNat ≤ b.toNat
  | .budgetPays a b => a.toNat = b.toNat || b.toNat = 0
  | .paymentSize a b | .tradeSize a b => a ≤ b
  | .periodSize a b c => a + b ≤ c
  | .leavesEnough a b c => a ≥ b + c
  | .tradeWait a b => a.toNat ≥ b
  | .changesPause now asked => if asked then !now else now
  | .joinedBefore a b | .sharesOver b a => a.toNat < b.toNat
  | .sharesAmount a b => a = b
  | .sharesEnd a b => a.toNat + b.toNat < 2 ^ 64

/-- The conditions of every action, as read from the sentences. -/
def readAction : ActionCheck → Bool
  | .takesIt f | .hasKey f | .ownPolicy f | .lawTakesIt f | .notARoomsMoney f | .fieldsFit f
  | .roomForBudget f | .mayTopUp f | .relayedIfAsked f | .trueDraw f => f
  | .nextAction a b => a = b
  | .enoughMoney _ _ a b => a ≥ b
  | .paysSomething a => a > 0
  | .roomForMoney _ a b => a + b < 2 ^ 256
  | .roomPays a b => a.toNat = b.toNat
  | .keyLength a => a = 33 || a = 0
  | .roomForWithdrawal a => a < 18446744073709551615
  | .enoughBudget a b => a ≥ b
  | .costAgreed a b => a ≤ b
  | .inTimeAgreed a b => a.toNat ≤ b.toNat

/-- The room checks are what their sentences say. -/
theorem rooms_read (c : RoomCheck) : c.holds = readRoom c := by
  have : Governance.roomLimit.toNat = 4611686018427387904 := rfl
  cases c
  case undecided o => cases o <;> rfl
  case periodLength a b =>
    rw [Bool.eq_iff_iff]
    simp [RoomCheck.holds, readRoom, UInt64.lt_iff_toNat_lt, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  case shareSize a b => rfl
  all_goals
    rw [Bool.eq_iff_iff]
    simp [RoomCheck.holds, readRoom, *, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  all_goals omega

/-- The swap checks are what their sentences say. -/
theorem swaps_read (c : SwapCheck) : c.holds = readSwap c := by
  have : Bridge.ammReserveActor.toNat = 3 := rfl
  cases c
  all_goals
    rw [Bool.eq_iff_iff]
    simp [SwapCheck.holds, readSwap, *, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  case getsMinimum => rw [Nat.one_le_iff_ne_zero, and_comm]
  all_goals exact Iff.rfl

/-- The agent checks are what their sentences say. -/
theorem agents_read (c : AgentCheck) : c.holds = readAgent c := by
  cases c
  case sharesEnd => rfl
  case leavesEnough a b c =>
    rw [Bool.eq_iff_iff]
    simp [AgentCheck.holds, readAgent, Nat.add_comm]
  case changesPause a b => cases a <;> cases b <;> rfl
  case budgetPays a b =>
    rw [Bool.eq_iff_iff]
    simp [AgentCheck.holds, readAgent, ← UInt64.toNat_inj, or_comm]
  all_goals
    rw [Bool.eq_iff_iff]
    simp [AgentCheck.holds, readAgent, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  all_goals omega

/-- The deal checks are what their sentences say. -/
theorem deals_read (c : DealCheck) : c.holds = readDeal c := by
  have : Bridge.courtActor.toNat = 2 := rfl
  cases c
  case notAppealedPast a b => exact Bool.or_comm ..
  all_goals
    rw [Bool.eq_iff_iff]
    simp [DealCheck.holds, readDeal, *, UInt64.lt_iff_toNat_lt,
      UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  case joinedEarly => exact Iff.rfl
  all_goals omega

/-- The checks of every action are what their sentences say. -/
theorem actions_read (c : ActionCheck) : c.holds = readAction c := by
  cases c
  all_goals
    rw [Bool.eq_iff_iff]
    simp [ActionCheck.holds, readAction, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]
  case keyLength => exact Iff.rfl
  case roomForMoney => exact Iff.rfl
  all_goals omega

/-- What `canEnd` is told is what its sentence says: there is a final result,
    or no jury was called and the signer gives in for a side. -/
theorem canEnd_read (result : Option Deals.Deal.Result) (first : Option Deals.JuryRound)
    (side : Option Deals.Side) (giveUp : Deals.Side → Deals.Deal.Result) :
    (result.or (if first = none then side.map giveUp else none)).isSome =
      (result.isSome || (!first.isSome && side.isSome)) := by
  cases result <;> cases first <;> cases side <;> rfl

/-- The sentences of the room laws. -/
def roomRows : List (Row RoomCheck) := [
  ⟨"The room's number must be below 4611686018427387904 (2 to the power of 62).",
    [.roomNumber 4611686018427387903], [.roomNumber 4611686018427387904]⟩,
  ⟨"No room may have this number yet.",
    [.newRoom false], [.newRoom true]⟩,
  ⟨"In the rule for charter votes, neither the quorum nor the threshold may be above 100% (10000).",
    [.ruleShares .charter 10000 10000], [.ruleShares .charter 10001 5000]⟩,
  ⟨"In the rule for payout votes, neither the quorum nor the threshold may be above 100% (10000).",
    [.ruleShares .payout 0 0], [.ruleShares .payout 5000 10001]⟩,
  ⟨"In the rule for payout votes, there must be at least one turn to vote in and at least one turn to carry out the decision in.",
    [.ruleTimes .payout 1 1], [.ruleTimes .payout 1 0]⟩,
  ⟨"In the rule for charter votes, there must be at least one turn to vote in and at least one turn to carry out the decision in.",
    [], [.ruleTimes .charter 0 1]⟩,
  ⟨"The room must exist.",
    [.roomExists true], [.roomExists false]⟩,
  ⟨"You must be the room's registrar.",
    [.registrar 7 7], [.registrar 7 8]⟩,
  ⟨"The account must not be a member of the room already.",
    [.newMember false], [.newMember true]⟩,
  ⟨"The account must be a member of the room.",
    [.theyAreMember true], [.theyAreMember false]⟩,
  ⟨"With one more member, the room must have fewer than 18446744073709551616 (2 to the power of 64).",
    [.roomForMember 18446744073709551614], [.roomForMember 18446744073709551615]⟩,
  ⟨"You must be a member of the room.",
    [.youAreMember true], [.youAreMember false]⟩,
  ⟨"No proposal in this room may have this number yet.",
    [.newProposal false], [.newProposal true]⟩,
  ⟨"The proposal must exist.",
    [.proposalExists true], [.proposalExists false]⟩,
  ⟨"You must have joined the room in an earlier turn than the one the proposal was opened in. The same turn is too late.",
    [.joinedBefore 40 41], [.joinedBefore 41 41, .joinedBefore 42 41]⟩,
  ⟨"The proposal must not have been carried out or cancelled.",
    [.undecided .pending], [.undecided .enacted, .undecided .cancelled]⟩,
  ⟨"The vote must still be open. It is closed from its closing turn on.",
    [.voteOpen 99 100], [.voteOpen 100 100, .voteOpen 101 100]⟩,
  ⟨"You must not have voted on this proposal already.",
    [.notVoted false], [.notVoted true]⟩,
  ⟨"With one more vote, your side must have fewer than 18446744073709551616 votes (2 to the power of 64).",
    [.roomForVote 18446744073709551614], [.roomForVote 18446744073709551615]⟩,
  ⟨"You must be the room's steward.",
    [.steward 7 7], [.steward 7 8]⟩,
  ⟨"The proposal must not be one to replace the registrar and the steward, because nobody can cancel that.",
    [.cancellable false], [.cancellable true]⟩,
  ⟨"A budget that pays anything must have periods of at least one turn.",
    [.periodLength 5 1, .periodLength 0 0], [.periodLength 5 0]⟩,
  ⟨"There must be exactly as many shares as the room has members now, and at least one.",
    [.oneShareEach 3 3], [.oneShareEach 2 3, .oneShareEach 4 3, .oneShareEach 0 0]⟩,
  ⟨"A share must be more than 0, and all shares together must be below 2 to the power of 256 of the smallest unit.",
    [.shareSize 1 5, .shareSize (2 ^ 255 - 1) 2], [.shareSize 0 5, .shareSize (2 ^ 255) 2]⟩,
  ⟨"What you ask to carry out must be exactly what was voted on.",
    [.sameEffect true], [.sameEffect false]⟩,
  ⟨"Of the members the room had when the proposal was opened, the share who voted, abstentions included, must be at least the quorum. The quorum is in hundredths of a percent.",
    [.quorum 5 10 5000, .quorum 6 10 5000, .quorum 0 10 0], [.quorum 4 10 5000]⟩,
  ⟨"Among the votes for and against, the share for must be above the threshold. Exactly the threshold is not enough, and without a single vote for the proposal it fails. The threshold is in hundredths of a percent.",
    [.approval 6 4 5000, .approval 1 0 9999], [.approval 5 5 5000, .approval 0 0 5000, .approval 0 0 0, .approval 2 1 6667]⟩,
  ⟨"There must be at least as many votes for it as the rule asks for.",
    [.minApprovals 3 3], [.minApprovals 2 3]⟩,
  ⟨"The wait after the vote must be over. The first turn to carry it out in counts.",
    [.waited 50 50], [.waited 49 50]⟩,
  ⟨"The turn now must be earlier than the first turn in which it is too late to carry it out.",
    [.inTime 49 50], [.inTime 50 50]⟩]

/-- The sentences of the laws of a room's agent. -/
def agentRows : List (Row AgentCheck) := [
  ⟨"The room must have an agent.",
    [.agentExists true], [.agentExists false]⟩,
  ⟨"You must be the room's agent.",
    [.theAgent 7 7], [.theAgent 7 8]⟩,
  ⟨"The room's steward must not have stopped the agent.",
    [.notPaused false], [.notPaused true]⟩,
  ⟨"The room must have a budget with this number.",
    [.budgetExists true], [.budgetExists false]⟩,
  ⟨"The turn now must be no later than the budget's last turn. That turn itself is in time.",
    [.budgetInTime 50 50, .budgetInTime 49 50], [.budgetInTime 51 50]⟩,
  ⟨"The payment must be in the kind of money that the budget is for.",
    [.budgetMoney 1 1], [.budgetMoney 0 1]⟩,
  ⟨"The budget must pay the account you named. It pays one account only, or any account if it names account 0.",
    [.budgetPays 9 9, .budgetPays 9 0], [.budgetPays 9 8, .budgetPays 0 8]⟩,
  ⟨"The payment must be no more than the budget allows at once.",
    [.paymentSize 10 10, .paymentSize 9 10], [.paymentSize 11 10]⟩,
  ⟨"The payment and what the budget has already paid in this period must together be no more than the budget allows in one period.",
    [.periodSize 60 40 100], [.periodSize 60 41 100, .periodSize 100 1 100]⟩,
  ⟨"The trade must sell no more than the room allows in one trade.",
    [.tradeSize 10 10, .tradeSize 9 10], [.tradeSize 11 10]⟩,
  ⟨"After the trade, the room must still have at least what it chose to keep of the money it sells.",
    [.leavesEnough 100 40 60], [.leavesEnough 100 41 60, .leavesEnough 50 10 60]⟩,
  ⟨"The wait since the agent's last trade must be over. The first turn to trade in again counts.",
    [.tradeWait 50 50], [.tradeWait 49 50]⟩,
  ⟨"The room must exist.",
    [.roomExists true], [.roomExists false]⟩,
  ⟨"You must be the room's steward.",
    [.steward 7 7], [.steward 7 8]⟩,
  ⟨"The agent must not be stopped already.",
    [.changesPause false true], [.changesPause true true]⟩,
  ⟨"The agent must be stopped now.",
    [.changesPause true false], [.changesPause false false]⟩,
  ⟨"The room must have a payment to all members that is not finished.",
    [.sharesExist true], [.sharesExist false]⟩,
  ⟨"The account that gets the share must be a member of the room.",
    [.isMember true], [.isMember false]⟩,
  ⟨"The member must have joined the room in an earlier turn than the one the payment was proposed in. The same turn is too late.",
    [.joinedBefore 40 41], [.joinedBefore 41 41, .joinedBefore 42 41]⟩,
  ⟨"The member must not have had a share of this payment already.",
    [.shareUnpaid false], [.shareUnpaid true]⟩,
  ⟨"The turn now must be no later than the last turn for shares. That turn itself is in time.",
    [.sharesInTime 50 50, .sharesInTime 49 50], [.sharesInTime 51 50]⟩,
  ⟨"The last turn for shares must be over.",
    [.sharesOver 51 50], [.sharesOver 50 50]⟩,
  ⟨"The kind of money you named must be the one of the payment to all members.",
    [.sharesMoney 1 1], [.sharesMoney 0 1]⟩,
  ⟨"The amount you named must be exactly what is due: one share, or all shares that are left when the money goes back to the room.",
    [.sharesAmount 5 5], [.sharesAmount 4 5, .sharesAmount 6 5]⟩,
  ⟨"The room's last payment to all members must be finished: every share paid, or the rest returned to the room.",
    [.noOpenShares false], [.noOpenShares true]⟩,
  ⟨"The turn now and the turns for shares, added up, must be below 2 to the power of 64.",
    [.sharesEnd 5 18446744073709551610], [.sharesEnd 5 18446744073709551611]⟩]

/-- The sentences of the swap laws. -/
def swapRows : List (Row SwapCheck) := [
  ⟨"The order must be for the swap round that is running now.",
    [.thisRound 12 12], [.thisRound 12 13, .thisRound 13 12]⟩,
  ⟨"You can pay in ETH (0) or BOLD (1), and nothing else.",
    [.knownResource 1, .knownResource 0], [.knownResource 2]⟩,
  ⟨"The account must not be the swap pool's own account, which is number 3.",
    [.notThePool 4], [.notThePool 3]⟩,
  ⟨"The pool must not have started a later round than the one you named.",
    [.noLaterRound 12 12, .noLaterRound 12 11], [.noLaterRound 12 13]⟩,
  ⟨"The ETH that the pool still owes to earlier orders must be below 2 to the power of 256 of the smallest unit, and so must the BOLD.",
    [.debtsFit (2 ^ 256 - 1) (2 ^ 256 - 1)], [.debtsFit 5 (2 ^ 256), .debtsFit (2 ^ 256) 5]⟩,
  ⟨"When the round started, the pool must have held at least 1000 of the smallest units of ETH and at least 1000 of the smallest units of BOLD.",
    [.poolFilled 1000 1000, .poolFilled 5000 1000], [.poolFilled 1000 999, .poolFilled 999 5000]⟩,
  ⟨"The round must stay small enough to compute with: the two sides of its price must both be below 2 to the power of 112.",
    [.roundSize (2 ^ 112 - 1) (2 ^ 112 - 1)], [.roundSize (2 ^ 112) 5, .roundSize 5 (2 ^ 112)]⟩,
  ⟨"With your order, the round's price must stay between 98% and 102% of the price it started at. Exactly 98% and exactly 102% are allowed. The price is BOLD divided by ETH.",
    [.nearPrice 100 100 102 100, .nearPrice 100 100 98 100, .nearPrice 100 300 303 100, .nearPrice 1000 1000 9801 10000], [.nearPrice 100 100 103 100, .nearPrice 100 100 97 100, .nearPrice 100 300 310 100]⟩,
  ⟨"What your order is sure to get in this round must be at least the minimum you asked for, and must not be 0.",
    [.getsMinimum 50 50, .getsMinimum 0 1], [.getsMinimum 51 50, .getsMinimum 0 0]⟩,
  ⟨"With one more order, the round must have fewer than 18446744073709551616 unpaid orders (2 to the power of 64).",
    [.roomForOrder 18446744073709551614], [.roomForOrder 18446744073709551615]⟩,
  ⟨"All you have paid into this round in this direction, this order included, must be below 2 to the power of 112 of the smallest unit.",
    [.orderSize (2 ^ 112 - 1)], [.orderSize (2 ^ 112)]⟩,
  ⟨"The order's round must be over: a later round must be running now.",
    [.roundOver 12 13], [.roundOver 12 12, .roundOver 13 12]⟩,
  ⟨"The order must exist and must not have been paid yet.",
    [.orderUnpaid true], [.orderUnpaid false]⟩,
  ⟨"The amount you named must be exactly what the order gets.",
    [.rightAmount 50 50], [.rightAmount 49 50, .rightAmount 51 50]⟩,
  ⟨"The pool must owe at least the amount you named.",
    [.poolOwes 50 50, .poolOwes 49 50], [.poolOwes 51 50]⟩]

/-- The sentences of the deal laws. -/
def dealRows : List (Row DealCheck) := [
  ⟨"No jury pool may have this number yet.",
    [.newPool false], [.newPool true]⟩,
  ⟨"The jury pool must exist.",
    [.poolExists true], [.poolExists false]⟩,
  ⟨"The juror's place must exist in the pool.",
    [.placeExists true], [.placeExists false]⟩,
  ⟨"One of these must be true: you are the juror who has this place, and you have not left it already; or you are the pool's keeper, and the keeper has not removed this juror already.",
    [.leaveOrRemove 9 9 5 false true, .leaveOrRemove 5 9 5 true false],
    [.leaveOrRemove 9 9 5 true false, .leaveOrRemove 5 9 5 false true, .leaveOrRemove 6 9 5 false false]⟩,
  ⟨"You must be the pool's keeper.",
    [.keeper 5 5], [.keeper 5 6]⟩,
  ⟨"The place's number must be below 18446744073709551615 (one less than 2 to the power of 64).",
    [.placeNumber 18446744073709551614], [.placeNumber 18446744073709551615]⟩,
  ⟨"The place must be the pool's next new one. The first is 0, and no place is ever given again.",
    [.nextPlace 8 8, .nextPlace 0 0], [.nextPlace 7 8, .nextPlace 9 8]⟩,
  ⟨"You must be the payer in the deal's terms.",
    [.youPay 5 5], [.youPay 5 6]⟩,
  ⟨"The deal's number must be your next one. The first is 0.",
    [.nextNumber 0 0], [.nextNumber 1 0, .nextNumber 2 3]⟩,
  ⟨"The deal's number must be below 18446744073709551615 (one less than 2 to the power of 64).",
    [.roomForNumber 18446744073709551614], [.roomForNumber 18446744073709551615]⟩,
  ⟨"The payee must be neither the payer nor the one who acts for the payer.",
    [.twoSides 5 5 6, .twoSides 5 7 6], [.twoSides 5 6 6, .twoSides 6 5 6]⟩,
  ⟨"Nobody in the deal may be the court's own account, which is number 2.",
    [.notTheCourt 5 5 6], [.notTheCourt 2 5 6, .notTheCourt 5 2 6, .notTheCourt 5 5 2]⟩,
  ⟨"The deal's amount must be more than 0.",
    [.someAmount 1], [.someAmount 0]⟩,
  ⟨"What the payee gets if nobody decides must be no more than the deal's amount.",
    [.fallbackWithin 100 100, .fallbackWithin 0 100], [.fallbackWithin 101 100]⟩,
  ⟨"A juror's lowest pay must be more than 0, and three times that pay must be no more than the deal's amount.",
    [.juryPay 33 100], [.juryPay 34 100, .juryPay 0 100]⟩,
  ⟨"The deal's last turn must still be ahead. In that turn itself it is too late.",
    [.beforeLast 99 100], [.beforeLast 100 100]⟩,
  ⟨"The payer must have no open deal with this number.",
    [.newDeal false], [.newDeal true]⟩,
  ⟨"The deal must exist and must not be closed.",
    [.dealExists true], [.dealExists false]⟩,
  ⟨"You must name the jury pool that the deal's terms name.",
    [.samePool 3 3], [.samePool 3 4]⟩,
  ⟨"You must be the payee in the deal's terms.",
    [.youArePaid 5 5], [.youArePaid 5 6]⟩,
  ⟨"The payee must not have accepted the deal already.",
    [.notAccepted false], [.notAccepted true]⟩,
  ⟨"The payee must have accepted the deal.",
    [.accepted true], [.accepted false]⟩,
  ⟨"The deal's amount must be no more than the largest deal the pool takes.",
    [.poolTakes 100 100], [.poolTakes 101 100]⟩,
  ⟨"The deal must be in the kind of money that the pool takes.",
    [.poolMoney 1 1], [.poolMoney 0 1]⟩,
  ⟨"You must be the payee, or the one who acts for the payer.",
    [.yourDeal true], [.yourDeal false]⟩,
  ⟨"The deal must not have a final result yet.",
    [.notEnded false], [.notEnded true]⟩,
  ⟨"Your side must not have made an offer already.",
    [.firstOffer false], [.firstOffer true]⟩,
  ⟨"The payee's part in your offer must be no more than the deal's amount.",
    [.shareWithin 100 100, .shareWithin 0 100], [.shareWithin 101 100]⟩,
  ⟨"You must name the kind of money that the deal is in.",
    [.sameResource 1 1], [.sameResource 0 1]⟩,
  ⟨"The deposit must be exactly what your side owes with an offer.",
    [.rightDeposit 30 30], [.rightDeposit 31 30, .rightDeposit 0 30]⟩,
  ⟨"The jury that you vote in must have been called.",
    [.juryCalled true], [.juryCalled false]⟩,
  ⟨"If somebody has appealed, you must vote in the appeal's jury, not in the first one.",
    [.notAppealedPast true true, .notAppealedPast false false], [.notAppealedPast false true]⟩,
  ⟨"The pay must be exactly what a juror of this jury gets.",
    [.rightPay 10 10], [.rightPay 9 10]⟩,
  ⟨"You must name the period whose draw picked this jury.",
    [.rightPeriod 4 4], [.rightPeriod 5 4]⟩,
  ⟨"The period that picks this jury must have begun. Its first turn counts.",
    [.drawn 480 480], [.drawn 479 480]⟩,
  ⟨"The seat must be open. Seats count from 0, so the seat's number must be below the number of open seats.",
    [.seatOpen 2 3, .seatOpen 0 3], [.seatOpen 3 3]⟩,
  ⟨"The jury must not have all its votes yet.",
    [.votesLeft 2 3], [.votesLeft 3 3]⟩,
  ⟨"The pool must have had at least one place when the deal was opened.",
    [.somePlaces 1], [.somePlaces 0]⟩,
  ⟨"The place must be the one that was drawn for this seat.",
    [.drawnPlace 6 6], [.drawnPlace 5 6]⟩,
  ⟨"You must be the juror who has the place.",
    [.yourPlace 5 5], [.yourPlace 5 6]⟩,
  ⟨"You must have got your place at least 28 days (6720 turns) before the deal was opened.",
    [.joinedEarly 280 7000], [.joinedEarly 281 7000]⟩,
  ⟨"If the pool's keeper removed you, that must have been in the turn the deal was opened in, or later.",
    [.notRemovedBefore 500 none, .notRemovedBefore 500 (some 500)], [.notRemovedBefore 500 (some 499)]⟩,
  ⟨"If you have left your place, that must have been in a later turn than the one the jury was called in. The same turn is too early.",
    [.notLeftBefore 500 none, .notLeftBefore 500 (some 501)], [.notLeftBefore 500 (some 500), .notLeftBefore 500 (some 499)]⟩,
  ⟨"You must not be the payer, the payee, or the one who acts for the payer.",
    [.notInvolved false], [.notInvolved true]⟩,
  ⟨"You must not have voted in this deal already, in either jury.",
    [.notVoted false], [.notVoted true]⟩,
  ⟨"The first jury must have decided.",
    [.juryDecided true], [.juryDecided false]⟩,
  ⟨"The first jury must have decided against your side.",
    [.youLost true], [.youLost false]⟩,
  ⟨"Nobody may have appealed already.",
    [.notAppealed false], [.notAppealed true]⟩,
  ⟨"The bond must be exactly seven times the pay of a juror of the first jury.",
    [.rightBond 70 70], [.rightBond 69 70]⟩,
  ⟨"One of these must be true: the deal has a final result, or no jury has been called and you give in for your side.",
    [.canEnd true], [.canEnd false]⟩,
  ⟨"You must name the deal's payee.",
    [.rightPayee 6 6], [.rightPayee 5 6]⟩,
  ⟨"You must name who gets the rest of the bond: who appealed, or the payee if nobody did.",
    [.rightAppellant 6 6], [.rightAppellant 5 6]⟩,
  ⟨"The three amounts must be exactly what the deal's result gives the payer, the payee and the one who gets the rest of the bond.",
    [.rightParts 1 1 2 2 3 3], [.rightParts 1 1 2 2 3 4, .rightParts 2 1 1 2 3 3, .rightParts 1 1 2 3 3 3]⟩]

/-- The sentences of every action. -/
def actionRows : List (Row ActionCheck) := [
  ⟨"This must be a kind of action that the ledger takes from accounts like yours. You can only spend your own money and change your own key.",
    [.takesIt true], [.takesIt false]⟩,
  ⟨"Your account must have a signing key.",
    [.hasKey true], [.hasKey false]⟩,
  ⟨"The action's number must be your account's next one, so that no action runs twice.",
    [.nextAction 5 5], [.nextAction 4 5, .nextAction 6 5]⟩,
  ⟨"No rule that you set for your own account may forbid the action.",
    [.ownPolicy true], [.ownPolicy false]⟩,
  ⟨"The account that pays must have at least what the action pays out.",
    [.enoughMoney 0 7 50 50], [.enoughMoney 0 7 49 50]⟩,
  ⟨"The amount must be more than 0.",
    [.paysSomething 1], [.paysSomething 0]⟩,
  ⟨"What an account gets and what it has, added up, must be below 2 to the power of 256 of the smallest unit.",
    [.roomForMoney 7 (2 ^ 256 - 2) 1], [.roomForMoney 7 (2 ^ 256 - 1) 1]⟩,
  ⟨"The ledger's rule for this kind of action must allow it.",
    [.lawTakesIt true], [.lawTakesIt false]⟩,
  ⟨"The action must not take a room's money. Only a vote of the room can pay it out.",
    [.notARoomsMoney true], [.notARoomsMoney false]⟩,
  ⟨"The payer in the deal's terms must be the room's own account.",
    [.roomPays 9 9], [.roomPays 7 9]⟩,
  ⟨"Every number and text in the action must be small enough for the ledger to write down.",
    [.fieldsFit true], [.fieldsFit false]⟩,
  ⟨"The new key must have 33 bytes, or none at all to switch signing off.",
    [.keyLength 33, .keyLength 0], [.keyLength 32, .keyLength 64]⟩,
  ⟨"The withdrawal's number must be below 18446744073709551615 (one less than 2 to the power of 64).",
    [.roomForWithdrawal 18446744073709551614], [.roomForWithdrawal 18446744073709551615]⟩,
  ⟨"Every action budget that grows must stay below 2 to the power of 64 units.",
    [.roomForBudget true], [.roomForBudget false]⟩,
  ⟨"If you buy action budget for another account, that account must have allowed you to. The gas pool's own account cannot buy any.",
    [.mayTopUp true], [.mayTopUp false]⟩,
  ⟨"Your action budget must cover the action's cost plus any budget that the action sells.",
    [.enoughBudget 10 10], [.enoughBudget 9 10]⟩,
  ⟨"The action must cost no more than the most you agreed to.",
    [.costAgreed 10 10, .costAgreed 9 10], [.costAgreed 11 10]⟩,
  ⟨"The action must run no later than the last turn you agreed to. That turn itself is in time.",
    [.inTimeAgreed 50 50, .inTimeAgreed 49 50], [.inTimeAgreed 51 50]⟩,
  ⟨"If you asked for a relayer, a relayer must send the action.",
    [.relayedIfAsked true], [.relayedIfAsked false]⟩,
  ⟨"The action must name the number that Ethereum drew for the period.",
    [.trueDraw true], [.trueDraw false]⟩]

/-- Every kind of room check has a row with values that do not pass. -/
theorem rooms_covered (c : RoomCheck) :
    c.ctorIdx ∈ roomRows.flatMap (·.refused.map RoomCheck.ctorIdx) := by
  cases c <;> (simp only [RoomCheck.ctorIdx]; decide)

/-- Every kind of agent check has a row with values that do not pass. -/
theorem agents_covered (c : AgentCheck) :
    c.ctorIdx ∈ agentRows.flatMap (·.refused.map AgentCheck.ctorIdx) := by
  cases c <;> (simp only [AgentCheck.ctorIdx]; decide)

/-- Every kind of swap check has a row with values that do not pass. -/
theorem swaps_covered (c : SwapCheck) :
    c.ctorIdx ∈ swapRows.flatMap (·.refused.map SwapCheck.ctorIdx) := by
  cases c <;> (simp only [SwapCheck.ctorIdx]; decide)

/-- Every kind of deal check has a row with values that do not pass. -/
theorem deals_covered (c : DealCheck) :
    c.ctorIdx ∈ dealRows.flatMap (·.refused.map DealCheck.ctorIdx) := by
  cases c <;> (simp only [DealCheck.ctorIdx]; decide)

/-- Every check of every action has a row with values that do not pass. -/
theorem actions_covered (c : ActionCheck) :
    c.ctorIdx ∈ actionRows.flatMap (·.refused.map ActionCheck.ctorIdx) := by
  cases c <;> (simp only [ActionCheck.ctorIdx]; decide)

/-- Where values are proposed that would pass, they do for one of the row's
    refused ones, and they are told by their labels. -/
def Row.near {α : Type} (near : α → Option α) (answer : α → Answer) (r : Row α) : Bool :=
  r.refused.all (fun c => (near c).isNone) || r.refused.any fun c => (answer c).change ≠ []

#guard roomRows.all (·.ok RoomCheck.holds RoomCheck.said)
#guard agentRows.all (·.ok AgentCheck.holds AgentCheck.said)
#guard swapRows.all (·.ok SwapCheck.holds SwapCheck.said)
#guard dealRows.all (·.ok DealCheck.holds DealCheck.said)
#guard actionRows.all (·.ok ActionCheck.holds ActionCheck.said)
#guard roomRows.all (·.near RoomCheck.near RoomCheck.answer)
#guard agentRows.all (·.near AgentCheck.near AgentCheck.answer)
#guard swapRows.all (·.near SwapCheck.near SwapCheck.answer)
#guard dealRows.all (·.near DealCheck.near DealCheck.answer)
#guard actionRows.all (·.near ActionCheck.near ActionCheck.answer)

end LegalKernel.Test.Checks.Sentences
