-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Checks.Said
import LegalKernel.Swaps.Action

/-!
# LegalKernel.Checks.Swaps — the checks of the two swap laws

Remediation plan LI.7.  `swapChecks` lists what `SwapAction.apply` asks of an
order or a payout, and `swapChecks_iff` proves that it asks nothing else.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Checks

open LegalKernel.Swaps
open LegalKernel.Bridge (ammReserveActor)
open LegalKernel.Governance (Turn)

/-- A check of a swap law, with the values it compares. -/
inductive SwapCheck
  /-- The order is for the round that runs now. -/
  | thisRound (number current : RoundId)
  /-- What is paid in is ETH or BOLD. -/
  | knownResource (resource : ResourceId)
  /-- The pool's own account trades with nobody and is paid nothing. -/
  | notThePool (account : ActorId)
  /-- The pool has begun no later round. -/
  | noLaterRound (number last : RoundId)
  /-- What the pool owes can be written down. -/
  | debtsFit (owedETH owedBOLD : Amount)
  /-- The pool holds enough of both. -/
  | poolFilled (eth bold : Amount)
  /-- The round is small enough to compute with. -/
  | roundSize (bold eth : Nat)
  /-- The price stays near the one the round started at. -/
  | nearPrice (eth bold priceBOLD priceETH : Nat)
  /-- The order is sure to get what it asks for at least. -/
  | getsMinimum (asked least : Amount)
  /-- The round can count one more order. -/
  | roomForOrder (orders : UInt64)
  /-- What the account has paid into the round this way is not too much. -/
  | orderSize (total : Amount)
  /-- The round is over. -/
  | roundOver (number current : RoundId)
  /-- The order is there, and has not been paid. -/
  | orderUnpaid (there : Bool)
  /-- The amount named is the one the order gets. -/
  | rightAmount (named due : Amount)
  /-- The pool owes that much. -/
  | poolOwes (named owed : Amount)
  deriving Repr, DecidableEq

/-- Whether the values pass. -/
def SwapCheck.holds : SwapCheck → Bool
  | .thisRound number current => number = current
  | .knownResource resource => resource = 0 || resource = 1
  | .notThePool account => account ≠ ammReserveActor
  | .noLaterRound number last => last ≤ number
  | .debtsFit x y => x < Laws.maxAmount && y < Laws.maxAmount
  | .poolFilled x y => minimumLiquidity ≤ x && minimumLiquidity ≤ y
  | .roundSize num den => num < sizeLimit && den < sizeLimit
  | .nearPrice x y num den =>
    98 * y * den ≤ 100 * num * x && 100 * num * x ≤ 102 * y * den
  | .getsMinimum asked least => 1 ≤ least && asked ≤ least
  | .roomForOrder orders => orders.toNat + 1 < 2 ^ 64
  | .orderSize total => total < sizeLimit
  | .roundOver number current => number < current
  | .orderUnpaid there => there
  | .rightAmount named due => named = due
  | .poolOwes named owed => named ≤ owed

/-- **The sentences.**  A sentence says when `holds` is true of the values. -/
def SwapCheck.said : SwapCheck → Said
  | .thisRound n c =>
    ⟨"thisRound", "The order must be for the swap round that is running now.",
      [("the round you named", n.toNat), ("the round now", c.toNat)]⟩
  | .knownResource r =>
    ⟨"knownResource", "You can pay in ETH (0) or BOLD (1), and nothing else.", [("what you pay in", r.toNat)]⟩
  | .notThePool a =>
    ⟨"notThePool", s!"The account must not be the swap pool's own account, which is number {ammReserveActor.toNat}.",
      [("the account", a.toNat)]⟩
  | .noLaterRound n l =>
    ⟨"noLaterRound", "The pool must not have started a later round than the one you named.",
      [("the round you named", n.toNat), ("the pool's last round", l.toNat)]⟩
  | .debtsFit x y =>
    ⟨"debtsFit", "The ETH that the pool still owes to earlier orders must be below 2 to the power of 256 of the smallest unit, and so must the BOLD.",
      [("ETH owed", x), ("BOLD owed", y)]⟩
  | .poolFilled x y =>
    ⟨"poolFilled", s!"When the round started, the pool must have held at least {minimumLiquidity} of the smallest units of ETH and at least {minimumLiquidity} of the smallest units of BOLD.",
      [("ETH in the pool", x), ("BOLD in the pool", y)]⟩
  | .roundSize n d =>
    ⟨"roundSize", "The round must stay small enough to compute with: the two sides of its price must both be below 2 to the power of 112.",
      [("the BOLD side of the price", n), ("the ETH side of the price", d)]⟩
  | .nearPrice x y n d =>
    ⟨"nearPrice", "With your order, the round's price must stay between 98% and 102% of the price it started at. Exactly 98% and exactly 102% are allowed. The price is BOLD divided by ETH.",
      [("ETH at the start", x), ("BOLD at the start", y), ("the BOLD side of the price with your order", n),
       ("the ETH side of the price with your order", d)]⟩
  | .getsMinimum a l =>
    ⟨"getsMinimum", "What your order is sure to get in this round must be at least the minimum you asked for, and must not be 0.",
      [("the minimum you asked for", a), ("what your order is sure to get", l)]⟩
  | .roomForOrder o =>
    ⟨"roomForOrder", "With one more order, the round must have fewer than 18446744073709551616 unpaid orders (2 to the power of 64).",
      [("unpaid orders now", o.toNat)]⟩
  | .orderSize t =>
    ⟨"orderSize", "All you have paid into this round in this direction, this order included, must be below 2 to the power of 112 of the smallest unit.",
      [("your total", t)]⟩
  | .roundOver n c =>
    ⟨"roundOver", "The order's round must be over: a later round must be running now.",
      [("the order's round", n.toNat), ("the round now", c.toNat)]⟩
  | .orderUnpaid _ => ⟨"orderUnpaid", "The order must exist and must not have been paid yet.", []⟩
  | .rightAmount n d =>
    ⟨"rightAmount", "The amount you named must be exactly what the order gets.",
      [("the amount you named", n), ("what the order gets", d)]⟩
  | .poolOwes n o =>
    ⟨"poolOwes", "The pool must owe at least the amount you named.", [("the amount you named", n), ("what the pool owes", o)]⟩

/-- The nearest values that would pass, where the signer or time can bring
    them about. -/
def SwapCheck.near : SwapCheck → Option SwapCheck
  | .thisRound _ current => some (.thisRound current current)
  | .getsMinimum _ least => some (.getsMinimum least least)
  | .orderSize _ => some (.orderSize (sizeLimit - 1))
  | .roundOver number _ => some (.roundOver number (number + 1))
  | .rightAmount _ due => some (.rightAmount due due)
  | _ => none

/-- What a person is told of the check. -/
def SwapCheck.answer (c : SwapCheck) : Answer := .of holds said near c

/-- What the pool must satisfy to take the order, with the round that
    the order would leave. -/
def roundChecks (p : Pool) (fromResource : ResourceId) (amount minOut : Amount) : List SwapCheck :=
  let r := p.round.payIn fromResource amount
  [.debtsFit p.owedX p.owedY, .poolFilled r.x r.y, .roundSize r.num r.den,
   .nearPrice r.x r.y r.num r.den, .getsMinimum minOut (r.least fromResource amount)]

/-- **What the law asks of the action.**  What can only be compared once a
    record exists is on the list only then. -/
def swapChecks (now : Turn) (signer : ActorId) (reserve : ResourceId → Amount) (s : SwapState) :
    SwapAction → List SwapCheck
  | .order number fromResource amount minOut =>
    [.thisRound number (roundOf now), .knownResource fromResource, .notThePool signer] ++
      (match s.pool with
        | some p => [.noLaterRound number p.number]
        | none => []) ++
      (match s.runRound number reserve with
        | some p => roundChecks p fromResource amount minOut
        | none => []) ++
      [.roomForOrder ((s.round? number).elim 0 (·.orders)),
       .orderSize ((s.order? number fromResource signer).elim 0 (·.amount) + amount)]
  | .settle number fromResource account out =>
    [.roundOver number (roundOf now), .notThePool account, .orderUnpaid ((s.round? number).isSome &&
      (s.order? number fromResource account).isSome && s.pool.isSome)] ++
      match s.round? number, s.order? number fromResource account, s.pool with
      | some r, some o, some p =>
        let p := if p.number = number then p.close else p
        [.debtsFit p.owedX p.owedY, .rightAmount out (r.round.out fromResource o.amount),
         .poolOwes out (if fromResource = 0 then p.owedY else p.owedX)]
      | _, _, _ => []

/-- The pool has no round to run only when it has begun a later one. -/
theorem runRound_isSome (s : SwapState) (number : RoundId) (reserve : ResourceId → Amount) :
    (s.runRound number reserve).isSome ↔ ∀ p ∈ s.pool, p.number ≤ number := by
  unfold SwapState.runRound
  cases s.pool with
  | none => simp
  | some p =>
    simp only [Option.mem_some, forall_eq']
    split
    · next h => simp [h]
    · next h => split <;> simp [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj] at * <;> omega

/-- What the pool pays, it owes. -/
theorem pay_isSome (p : Pool) (fromResource : ResourceId) (out : Amount) :
    (p.pay fromResource out).isSome ↔ out ≤ if fromResource = 0 then p.owedY else p.owedX := by
  unfold Pool.pay; repeat' split
  all_goals simp [*]

/-- **The list is the law**: a swap action applies exactly when every check on
    its list holds.  Strategy: by the action, and by which of the records it
    reads exist. -/
theorem swapChecks_iff (now : Turn) (signer : ActorId) (reserve : ResourceId → Amount)
    (s : SwapState) (a : SwapAction) :
    (a.apply now signer reserve s).isSome ↔ ∀ c ∈ swapChecks now signer reserve s a, c.holds := by
  cases a with
  | order number fromResource amount minOut =>
    have hrun := runRound_isSome s number reserve
    cases h : s.runRound number reserve <;> cases hp : s.pool <;>
      simp only [h, hp, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, Option.mem_some, forall_eq',
        Option.not_mem_none, false_implies, implies_true, not_true, true_iff, false_iff] at hrun <;>
      simp [SwapAction.apply, swapChecks, roundChecks, SwapCheck.holds, guard_isSome, h, hp, hrun, Pool.fits,
        Round.sound, Round.inBand, Nat.max_le, and_assoc]
  | settle number fromResource account out =>
    cases hr : s.round? number <;> cases ho : s.order? number fromResource account <;>
      cases hp : s.pool <;>
      simp [SwapAction.apply, swapChecks, SwapCheck.holds, guard_isSome, hr, ho, hp, Pool.fits, bind_some_isSome, pay_isSome, and_assoc]

end Checks
end LegalKernel
