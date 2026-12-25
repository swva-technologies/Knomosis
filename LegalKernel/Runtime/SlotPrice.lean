-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.SignedAction
import LegalKernel.Encoding.BlobSlots
import LegalKernel.Meta.Attributes

/-!
LegalKernel.Runtime.SlotPrice: what a slot of a posting costs, and what
its poster gets (Genesis Plan §15B.5; `docs/planning/slot_price_design.md`).

The slots of a posting share its cost, and those of a relayed batch share
its cost and the fee for its place.  Every input is in L1's record of the
batch, so no cell of the state holds a price and no sequencer sets one.  A
budget unit is one gwei of prepaid ETH.

This module is **not** part of the trusted computing base.
-/

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority LegalKernel.Encoding

/-- What L1's record of a posting says about its cost. -/
structure PostingCost where
  /-- How many slots it has. -/
  slots : Nat
  /-- How many blobs it has. -/
  blobs : Nat
  /-- The base fee of its block, in wei. -/
  baseFee : Nat
  /-- The blob base fee of its block, in wei. -/
  blobBaseFee : Nat
  /-- What the inbox took for its place, in wei, if it is a relayed batch. -/
  relay? : Option Nat := none
  deriving Repr, DecidableEq

namespace PostingCost

/-- The gas of a posting, and one sixtieth of the claims of its period, by the
    prices of the Glamsterdam fork (`docs/planning/slot_price_design.md` §2). -/
def gasOfPosting : Nat := 80000

/-- The gas of relaying a batch, with the return of what it paid too much, by
    the same prices. -/
def gasOfRelay : Nat := 110000

/-- The blob gas of one blob (EIP-4844). -/
def gasOfBlob : Nat := 131072

/-- What the posting costs its poster on L1, in wei. -/
def wei (c : PostingCost) : Nat :=
  (if c.relay?.isSome then gasOfRelay else gasOfPosting) * c.baseFee
    + c.blobs * gasOfBlob * c.blobBaseFee + c.relay?.getD 0

/-- Ten slots' worth of wei in a budget unit, for each slot: what the cost
    is divided by. -/
private def tenths (c : PostingCost) : Nat := 10 * c.slots * 10 ^ 9

/-- **What a slot costs**, in budget units: 1.2 times its share of the cost,
    rounded up, and at least 1. -/
def price (c : PostingCost) : Nat :=
  max 1 ((12 * c.wei + (c.tenths - 1)) / c.tenths)

/-- **What the poster gets for a slot**, in budget units: 1.1 times its share
    of the cost, rounded down. -/
def pay (c : PostingCost) : Nat := 11 * c.wei / c.tenths

/-- A slot pays its poster no more than it was charged. -/
@[api] theorem pay_le_price (c : PostingCost) : c.pay ≤ c.price := by
  refine Nat.le_trans ?_ (Nat.le_max_right 1 _)
  exact Nat.div_le_div_right (by omega)

/-- **All slots together pay at most 1.1 times the cost.** -/
@[api] theorem pay_le_cost_plus_margin (c : PostingCost) :
    10 * (c.slots * c.pay * 10 ^ 9) ≤ 11 * c.wei := by
  have h := Nat.div_mul_le_self (11 * c.wei) c.tenths
  calc 10 * (c.slots * c.pay * 10 ^ 9)
      = c.pay * c.tenths := by unfold tenths; ac_rfl
    _ ≤ 11 * c.wei := h

/-- **What a full posting is charged covers its cost and both tenths.** -/
@[api] theorem cost_le_price (c : PostingCost) (h : 0 < c.slots) :
    12 * c.wei ≤ 10 * (c.slots * c.price * 10 ^ 9) := by
  have h_pos : 0 < c.tenths := by unfold tenths; omega
  have h_up : 12 * c.wei ≤ (12 * c.wei + (c.tenths - 1)) / c.tenths * c.tenths := by
    have := Nat.lt_div_mul_add h_pos (a := 12 * c.wei + (c.tenths - 1))
    omega
  calc 12 * c.wei
      ≤ (12 * c.wei + (c.tenths - 1)) / c.tenths * c.tenths := h_up
    _ ≤ c.price * c.tenths := Nat.mul_le_mul_right _ (Nat.le_max_right 1 _)
    _ = 10 * (c.slots * c.price * 10 ^ 9) := by unfold tenths; ac_rfl

/-- A slot always costs something. -/
@[api] theorem price_pos (c : PostingCost) : 0 < c.price := Nat.le_max_left 1 _

end PostingCost

/-- What L1 says of a batch's price but for the number of slots: who posts,
    and the fees. -/
structure PostingFees where
  /-- The account of whoever posts. -/
  poster : ActorId
  /-- The base fee, in wei. -/
  baseFee : Nat
  /-- The blob base fee, in wei. -/
  blobBaseFee : Nat
  /-- What the inbox took for its place, in wei, if it is a relayed batch. -/
  relay? : Option Nat := none
  deriving Repr, DecidableEq

/-- The cost of a batch of `slots` slots, which fill their blobs one after
    the other. -/
def PostingFees.cost (fees : PostingFees) (slots : Nat) : PostingCost :=
  ⟨slots, (slots + (slotsPerBlob - 1)) / slotsPerBlob, fees.baseFee, fees.blobBaseFee,
    fees.relay?⟩

/-- What a slot costs and pays in a batch of `slots` slots. -/
def PostingFees.rates (fees : PostingFees) (slots : Nat) : SlotRates :=
  ⟨(fees.cost slots).price, (fees.cost slots).pay, fees.poster, fees.relay?.isSome⟩

end Runtime
end LegalKernel
