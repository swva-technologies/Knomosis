-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Bridge.AddressBook
import LegalKernel.Laws.AmountBound
import LegalKernel.Swaps.State

/-!
# LegalKernel.Swaps.Action — ordering a swap, and paying it out

Genesis Plan §8.12; design `docs/planning/swap_rounds_design.md` §3.

An order pays into the running round and names the least it accepts.  Once
the round is over anyone can have it paid.  Either way one amount moves
between an account and the reserve, so the kernel step of both is a
transfer (`SwapAction.payment`).

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Swaps

open LegalKernel.Bridge (ammReserveActor)
open LegalKernel.Governance (Turn)

/-- What an account may do with the pool. -/
inductive SwapAction
  /-- Pay `amount` of `fromResource` into round `number`, for at least
      `minOut` of the other resource. -/
  | order (number : RoundId) (fromResource : ResourceId) (amount minOut : Amount)
  /-- Pay `account` the `out` that its order of a finished round gets.  The
      amount is repeated so that the balances the step writes follow from
      the action. -/
  | settle (number : RoundId) (fromResource : ResourceId) (account : ActorId) (out : Amount)
  deriving Repr, DecidableEq

/-- The frozen kind of a swap action. -/
def SwapAction.tag : SwapAction → Nat
  | .order ..  => 33
  | .settle .. => 34

/-- The payment an action makes: the resource, who pays, who is paid, and
    the amount. -/
def SwapAction.payment (signer : ActorId) :
    SwapAction → ResourceId × ActorId × ActorId × Amount
  | .order _ fromResource amount _ => (fromResource, signer, ammReserveActor, amount)
  | .settle _ fromResource account out => (paidIn fromResource, ammReserveActor, account, out)

/-! ## The pool -/

/-- The pool with its last round closed: what the round owes is owed, and
    nothing is left of it.  Closing twice is closing once. -/
def Pool.close (p : Pool) : Pool :=
  { p with
    round := .zero
    owedX := p.owedX + p.round.outX p.round.ty
    owedY := p.owedY + p.round.outY p.round.tx }

/-- The pool with round `number` begun.  It trades against what the reserve
    holds and does not owe. -/
def Pool.start (p : Pool) (number : RoundId) (reserve : ResourceId → Amount) : Pool :=
  { p with number, round := ⟨reserve 0 - p.owedX, reserve 1 - p.owedY, 0, 0⟩ }

/-- The pool with round `number` running, or `none` for a round before its
    last. -/
def SwapState.runRound (s : SwapState) (number : RoundId) (reserve : ResourceId → Amount) :
    Option Pool :=
  match s.pool with
  | none => some (Pool.start ⟨number, .zero, 0, 0⟩ number reserve)
  | some p =>
    if p.number = number then some p
    else if p.number < number then some (p.close.start number reserve)
    else none

/-- Both debts fit their encoding. -/
def Pool.fits (p : Pool) : Prop := p.owedX < Laws.maxAmount ∧ p.owedY < Laws.maxAmount

/-- `Pool.fits` is decidable. -/
instance (p : Pool) : Decidable p.fits := by unfold Pool.fits; infer_instance

/-- The pool once it has paid `out` for an order that paid in
    `fromResource`; `none` if it does not owe as much. -/
def Pool.pay (p : Pool) (fromResource : ResourceId) (out : Amount) : Option Pool :=
  if fromResource = 0 then
    if out ≤ p.owedY then some { p with owedY := p.owedY - out } else none
  else
    if out ≤ p.owedX then some { p with owedX := p.owedX - out } else none

/-! ## The laws -/

/-- **The swaps after `signer` does this in turn `now`**, or `none` where
    the action does not apply.  `reserve` is what the reserve holds of each
    resource before the step. -/
def SwapAction.apply (now : Turn) (signer : ActorId) (reserve : ResourceId → Amount)
    (s : SwapState) : SwapAction → Option SwapState
  | .order number fromResource amount minOut => do
    guard (number = roundOf now ∧ (fromResource = 0 ∨ fromResource = 1) ∧
      signer ≠ ammReserveActor)
    let p ← s.runRound number reserve
    let round := p.round.payIn fromResource amount
    guard (p.fits ∧ round.sound ∧ max 1 minOut ≤ round.least fromResource amount)
    let unpaid := (s.round? number).elim 0 (·.orders)
    let before := s.order? number fromResource signer
    let total := before.elim 0 (·.amount) + amount
    guard (unpaid.toNat + 1 < 2 ^ 64 ∧ total < sizeLimit)
    return {
      pool := some { p with round }
      rounds := s.rounds.insert number
        ⟨round, if before.isSome then unpaid else unpaid + 1⟩
      orders := s.orders.insert ((number, fromResource), signer) ⟨total⟩ }
  | .settle number fromResource account out => do
    guard (number < roundOf now ∧ account ≠ ammReserveActor)
    let r ← s.round? number
    let o ← s.order? number fromResource account
    let p ← s.pool
    let p := if p.number = number then p.close else p
    guard (p.fits ∧ out = r.round.out fromResource o.amount)
    let p ← p.pay fromResource out
    return {
      pool := some p
      rounds := if r.orders = 1 then s.rounds.erase number
        else s.rounds.insert number { r with orders := r.orders - 1 }
      orders := s.orders.erase ((number, fromResource), account) }

end Swaps
end LegalKernel
