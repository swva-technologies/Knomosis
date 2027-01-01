-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.LawGate
import LegalKernel.Checks.Said

/-!
# LegalKernel.Checks.Agents — the checks of the laws of a room's agent

Remediation plan GL.9b.  `agentChecks` lists what `AgentAction.apply` asks of
an action, `setUpChecks` what `enactLaw` asks of a decision, and
`agentChecks_iff` and `setUpChecks_iff` prove that they ask nothing else.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Checks

open LegalKernel.Agents
open LegalKernel.Authority
open LegalKernel.Governance (Turn RoomId)

/-- A check of a law of a room's agent, with the values it compares. -/
inductive AgentCheck
  /-- The room has an agent. -/
  | agentExists (there : Bool)
  /-- The signer is the agent. -/
  | theAgent (you agent : ActorId)
  /-- The steward has not stopped the agent. -/
  | notPaused (paused : Bool)
  /-- The budget exists. -/
  | budgetExists (there : Bool)
  /-- The budget still pays. -/
  | budgetInTime (now last : Turn)
  /-- It is paid in the budget's kind of money. -/
  | budgetMoney (named agreed : ResourceId)
  /-- The budget pays this account. -/
  | budgetPays (named agreed : ActorId)
  /-- One payment is not too much. -/
  | paymentSize (amount most : Amount)
  /-- The payments of the period are not too much. -/
  | periodSize (spent amount most : Amount)
  /-- One trade does not sell too much. -/
  | tradeSize (amount most : Amount)
  /-- The trade leaves enough. -/
  | leavesEnough (has amount keep : Amount)
  /-- The last trade is long enough ago. -/
  | tradeWait (now : Turn) (first : Nat)
  /-- The room exists. -/
  | roomExists (there : Bool)
  /-- The signer is the steward. -/
  | steward (you steward : ActorId)
  /-- The agent is not already as asked. -/
  | changesPause (paused asked : Bool)
  /-- There is a payment to all members. -/
  | sharesExist (there : Bool)
  /-- The account is a member. -/
  | isMember (there : Bool)
  /-- It joined in an earlier turn than the proposal's. -/
  | joinedBefore (joined opened : Turn)
  /-- It has not had its share. -/
  | shareUnpaid (taken : Bool)
  /-- Shares are still paid. -/
  | sharesInTime (now last : Turn)
  /-- No share is paid any more. -/
  | sharesOver (now last : Turn)
  /-- The kind of money named is the one of the shares. -/
  | sharesMoney (named agreed : ResourceId)
  /-- The amount named is the right one. -/
  | sharesAmount (named due : Amount)
  /-- No other payment to all members is open. -/
  | noOpenShares (there : Bool)
  /-- The last turn of a payment can be written down. -/
  | sharesEnd (now : Turn) (window : UInt64)
  deriving Repr, DecidableEq

/-- Whether the values pass. -/
def AgentCheck.holds : AgentCheck → Bool
  | .agentExists there | .budgetExists there | .roomExists there | .sharesExist there
  | .isMember there => there
  | .theAgent you holder | .steward you holder => you = holder
  | .notPaused paused => !paused
  | .budgetInTime now last | .sharesInTime now last => now ≤ last
  | .budgetMoney named agreed | .sharesMoney named agreed => named = agreed
  | .budgetPays named agreed => agreed = 0 || named = agreed
  | .paymentSize amount most | .tradeSize amount most => amount ≤ most
  | .periodSize spent amount most => spent + amount ≤ most
  | .leavesEnough has amount keep => keep + amount ≤ has
  | .tradeWait now first => first ≤ now.toNat
  | .changesPause paused asked => paused ≠ asked
  | .joinedBefore joined opened => joined < opened
  | .shareUnpaid taken | .noOpenShares taken => !taken
  | .sharesOver now last => last < now
  | .sharesAmount named due => named = due
  | .sharesEnd now window => now.toNat + window.toNat < 2 ^ 64

/-- **The sentences.**  A sentence says when `holds` is true of the values. -/
def AgentCheck.said : AgentCheck → Said
  | .agentExists _ => ⟨"agentExists", "The room must have an agent.", []⟩
  | .theAgent you a =>
    ⟨"theAgent", "You must be the room's agent.", [("your account", you.toNat), ("the agent", a.toNat)]⟩
  | .notPaused _ => ⟨"notPaused", "The room's steward must not have stopped the agent.", []⟩
  | .budgetExists _ => ⟨"budgetExists", "The room must have a budget with this number.", []⟩
  | .budgetInTime n l =>
    ⟨"budgetInTime", "The turn now must be no later than the budget's last turn. That turn itself is in time.",
      [("the turn now", n.toNat), ("the budget's last turn", l.toNat)]⟩
  | .budgetMoney n a =>
    ⟨"budgetMoney", "The payment must be in the kind of money that the budget is for.",
      [("the kind you named", n.toNat), ("the budget's kind", a.toNat)]⟩
  | .budgetPays n a =>
    ⟨"budgetPays", "The budget must pay the account you named. It pays one account only, or any account if it names account 0.",
      [("the account you named", n.toNat), ("the account the budget names", a.toNat)]⟩
  | .paymentSize a m =>
    ⟨"paymentSize", "The payment must be no more than the budget allows at once.",
      [("the payment", a), ("the most at once", m)]⟩
  | .periodSize s a m =>
    ⟨"periodSize", "The payment and what the budget has already paid in this period must together be no more than the budget allows in one period.",
      [("paid in this period", s), ("the payment", a), ("the most in one period", m)]⟩
  | .tradeSize a m =>
    ⟨"tradeSize", "The trade must sell no more than the room allows in one trade.",
      [("what the trade sells", a), ("the most in one trade", m)]⟩
  | .leavesEnough h a k =>
    ⟨"leavesEnough", "After the trade, the room must still have at least what it chose to keep of the money it sells.",
      [("what the room has", h), ("what the trade sells", a), ("what the room keeps", k)]⟩
  | .tradeWait n f =>
    ⟨"tradeWait", "The wait since the agent's last trade must be over. The first turn to trade in again counts.",
      [("the turn now", n.toNat), ("the first turn to trade in again", f)]⟩
  | .roomExists _ => ⟨"roomExists", "The room must exist.", []⟩
  | .steward you s =>
    ⟨"steward", "You must be the room's steward.", [("your account", you.toNat), ("the steward", s.toNat)]⟩
  | .changesPause _ asked =>
    ⟨"changesPause", if asked then "The agent must not be stopped already." else "The agent must be stopped now.", []⟩
  | .sharesExist _ => ⟨"sharesExist", "The room must have a payment to all members that is not finished.", []⟩
  | .isMember _ => ⟨"isMember", "The account that gets the share must be a member of the room.", []⟩
  | .joinedBefore j o =>
    ⟨"joinedBefore", "The member must have joined the room in an earlier turn than the one the payment was proposed in. The same turn is too late.",
      [("the turn the member joined in", j.toNat), ("the turn it was proposed in", o.toNat)]⟩
  | .shareUnpaid _ => ⟨"shareUnpaid", "The member must not have had a share of this payment already.", []⟩
  | .sharesInTime n l =>
    ⟨"sharesInTime", "The turn now must be no later than the last turn for shares. That turn itself is in time.",
      [("the turn now", n.toNat), ("the last turn for shares", l.toNat)]⟩
  | .sharesOver n l =>
    ⟨"sharesOver", "The last turn for shares must be over.",
      [("the turn now", n.toNat), ("the last turn for shares", l.toNat)]⟩
  | .sharesMoney n a =>
    ⟨"sharesMoney", "The kind of money you named must be the one of the payment to all members.",
      [("the kind you named", n.toNat), ("the payment's kind", a.toNat)]⟩
  | .sharesAmount n d =>
    ⟨"sharesAmount", "The amount you named must be exactly what is due: one share, or all shares that are left when the money goes back to the room.",
      [("the amount you named", n), ("what is due", d)]⟩
  | .noOpenShares _ =>
    ⟨"noOpenShares", "The room's last payment to all members must be finished: every share paid, or the rest returned to the room.", []⟩
  | .sharesEnd n w =>
    ⟨"sharesEnd", "The turn now and the turns for shares, added up, must be below 2 to the power of 64.",
      [("the turn now", n.toNat), ("turns for shares", w.toNat)]⟩

/-- The nearest values that would pass, where the signer or time can bring
    them about. -/
def AgentCheck.near : AgentCheck → Option AgentCheck
  | .budgetMoney _ agreed => some (.budgetMoney agreed agreed)
  | .budgetPays _ agreed => some (.budgetPays agreed agreed)
  | .paymentSize _ most => some (.paymentSize most most)
  | .periodSize spent _ most => some (.periodSize spent (most - spent) most)
  | .tradeSize _ most => some (.tradeSize most most)
  | .leavesEnough has _ keep => some (.leavesEnough has (has - keep) keep)
  | .tradeWait _ first => some (.tradeWait (.ofNat first) first)
  | .sharesOver _ last => some (.sharesOver (last + 1) last)
  | .sharesMoney _ agreed => some (.sharesMoney agreed agreed)
  | .sharesAmount _ due => some (.sharesAmount due due)
  | _ => none

/-- What a person is told of the check. -/
def AgentCheck.answer (c : AgentCheck) : Answer := .of holds said near c

/-- What is asked of the signer as a room's agent, and of its powers. -/
def actsChecks (signer : ActorId) (agent : Option Agent) (more : Agent → List AgentCheck) :
    List AgentCheck :=
  .agentExists agent.isSome :: match agent with
    | some g => .theAgent signer g.account :: .notPaused g.paused :: more g
    | none => []

/-- **What the law asks of the action**, in the order a person would ask.
    What can only be compared once a record exists is on the list only
    then. -/
def agentChecks (now : Turn) (signer : ActorId) (held : Amount) (get : RecordReader) :
    AgentAction → List AgentCheck
  | .spend room number resource recipient amount =>
    let budget := get (.law (.allowance room number))
    .budgetExists budget.isSome :: actsChecks signer (get (.law (.agent room))) fun _ =>
      match budget with
      | some a => [.budgetInTime now a.terms.last, .budgetMoney resource a.terms.resource,
          .budgetPays recipient a.terms.recipient, .paymentSize amount a.terms.perPayment,
          .periodSize (a.spentIn now) amount a.terms.perPeriod]
      | none => []
  | .trade room _ fromResource amount _ =>
    actsChecks signer (get (.law (.agent room))) fun g =>
      [.tradeSize amount (g.trades.of fromResource).1,
       .leavesEnough held amount (g.trades.of fromResource).2,
       .tradeWait now (g.traded.toNat + g.trades.interval.toNat)]
  | .pauseAgent room paused =>
    [.roomExists (get (.room room)).isSome, .agentExists (get (.law (.agent room))).isSome] ++
      match get (.room room), get (.law (.agent room)) with
      | some r, some g => [.steward signer r.steward, .changesPause g.paused paused]
      | _, _ => []
  | .payShare room member resource amount =>
    [.sharesExist (get (.law (.shares room))).isSome, .isMember (get (.role room member)).isSome] ++
      match get (.law (.shares room)), get (.role room member) with
      | some p, some joined => [.joinedBefore joined p.opened,
          .shareUnpaid (get (.law (.lastShare room member)) = some p.number),
          .sharesInTime now p.last, .sharesMoney resource p.resource, .sharesAmount amount p.each]
      | _, _ => []
  | .returnShares room resource amount =>
    .sharesExist (get (.law (.shares room))).isSome :: match get (.law (.shares room)) with
      | some p => [.sharesOver now p.last, .sharesMoney resource p.resource,
          .sharesAmount amount (p.each * p.left.toNat)]
      | none => []

/-- **The list is the law**: an agent's action applies exactly when every
    check on its list holds.  Strategy: by the action, and by which of the
    records it reads exist. -/
theorem agentChecks_iff (now : Turn) (signer : ActorId) (held : Amount) (get : RecordReader)
    (a : AgentAction) :
    (AgentAction.apply now signer held get a).isSome ↔ ∀ c ∈ agentChecks now signer held get a, c.holds := by
  cases a with
  | spend room number resource recipient amount =>
    cases hg : get (.law (.agent room)) <;> cases ha : get (.law (.allowance room number)) <;>
      simp [Authority.AgentAction.apply, agentChecks, actsChecks, AgentCheck.holds, guard_isSome, hg, ha]
  | trade room round fromResource amount minOut =>
    cases hg : get (.law (.agent room)) <;>
      simp [Authority.AgentAction.apply, agentChecks, actsChecks, AgentCheck.holds, guard_isSome, hg]
  | pauseAgent room paused =>
    cases hr : get (.room room) <;> cases hg : get (.law (.agent room)) <;>
      simp [Authority.AgentAction.apply, agentChecks, AgentCheck.holds, guard_isSome, hr, hg]
  | payShare room member resource amount =>
    cases hp : get (.law (.shares room)) <;> cases hr : get (.role room member) <;>
      simp [Authority.AgentAction.apply, agentChecks, AgentCheck.holds, guard_isSome, hp, hr]
  | returnShares room resource amount =>
    cases hp : get (.law (.shares room)) <;>
      simp [Authority.AgentAction.apply, agentChecks, AgentCheck.holds, guard_isSome, hp]

/-- What the enactment of a decision asks besides the room's own rules. -/
def setUpChecks (now : Turn) (room : RoomId) (get : RecordReader) :
    Governance.Effect → List AgentCheck
  | .shares _ _ _ window =>
    [.noOpenShares (get (.law (.shares room))).isSome, .sharesEnd now window]
  | _ => []

/-- **The list is the rule**, for a proposal that exists. -/
theorem setUpChecks_iff (now : Turn) (room : RoomId) (number : Governance.ProposalId)
    (get : RecordReader) (effect : Governance.Effect) (h : (get (.proposal room number)).isSome) :
    (enactLaw now room number get effect).isSome ↔ ∀ c ∈ setUpChecks now room get effect, c.holds := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
  cases effect with
  | shares => cases hs : get (.law (.shares room)) <;>
      simp [enactLaw, setUpChecks, AgentCheck.holds, guard_isSome, hp, hs]
  | _ => simp [enactLaw, setUpChecks]

end Checks
end LegalKernel
