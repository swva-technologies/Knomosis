-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Meta.Vacuity
import LegalKernel.Runtime.SwapReachable

/-!
# LegalKernel.Meta.SwapWitnesses — a round with orders both ways

Remediation plan SR.1, statements in `docs/planning/statements/sp4.md`: the
witnesses of the four swap round theorems.

One run serves all four, under the binary's own policy table.  The pool
holds 1,000,000 ETH units and 2,000,000 BOLD units.  Round 1: account 7
sells 4,000 and then 6,000 ETH units, account 8 sells 20,000 BOLD units,
and an order past the band is refused.  Round 2: account 8's order is paid,
a second payment of it is refused, and account 7's is left to be paid.
-/

namespace LegalKernel
namespace Meta

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.FaultProof (BalancesBounded balancesBounded_setBalance)
open LegalKernel.Runtime
open LegalKernel.Swaps

/-! ## The run -/

/-- Every signature verifies, under the binary's table. -/
def swapCfg : RuntimeConfig :=
  { verify := fun _ _ _ => true, policy := binaryTable.toPolicy, deploymentId := .empty }

/-- Accounts 7 and 8 have keys and something to sell, and the reserve holds
    a pool. -/
def swapGenesis : ExtendedState :=
  { ExtendedState.empty with
    registry := (KeyRegistry.empty.register 7 ⟨#[1]⟩).register 8 ⟨#[1]⟩
    base := setBalance (setBalance (setBalance (setBalance genesisState 0 ammReserveActor 1000000)
      1 ammReserveActor 2000000) 0 7 30000) 1 8 20000 }

/-- A swap action, signed. -/
private def signed (a : SwapAction) (signer : ActorId) (nonce : Nat) : LedgerAction :=
  ⟨.swap a, signer, .signed nonce default⟩

/-- The run.  Round 1 is turns 2 and 3, and round 2 starts with turn 4. -/
def swapRunLog : List (Nat × LedgerAction) :=
  [ (6544, signed (.order 1 0 4000 7800) 7 0),
    (6545, signed (.order 1 1 20000 9700) 8 0),
    (9816, signed (.order 1 0 6000 1) 7 1),
    (9817, signed (.order 1 0 12000 1) 7 2),
    (13088, signed (.settle 1 1 8 9970) 7 2),
    (13089, signed (.settle 1 1 8 9970) 7 3) ]

/-- The start of the run. -/
def swapStart : ReplayPoint := ⟨0, swapGenesis⟩

/-- **The run takes three orders and pays one**: account 8 gets ETH for
    2 BOLD each, less 0.30%. -/
example :
    (swapLog (runtimeFoldLogged swapCfg swapStart swapRunLog)).settled = [(((1, 1), 8), 9970)] ∧
      SwapLog.paidInto (swapLog (runtimeFoldLogged swapCfg swapStart swapRunLog)) ((1, 0), 7)
        = 10000 := by decide +kernel

/-- Every balance at the start is under the ceiling. -/
theorem swapGenesis_bounded : BalancesBounded swapGenesis := by
  have h0 : ∀ r a, getBalance genesisState r a < Laws.maxAmount := by
    intro r a; simp [getBalance, genesisState, Laws.maxAmount]
  exact balancesBounded_setBalance (balancesBounded_setBalance (balancesBounded_setBalance
    (balancesBounded_setBalance h0 (by decide)) (by decide)) (by decide)) (by decide)

/-! ## The witnesses -/

/-- The run's rounds. -/
@[witness_for round_price_uniform]
theorem round_price_uniform_witness : witness_type% round_price_uniform :=
  ⟨swapCfg, binaryTable_reserveGuarded, swapStart, swapRunLog, rfl, 1, trivial⟩

/-- The run, whose settled order asked for 9,700. -/
@[witness_for order_gets_its_minimum]
theorem order_gets_its_minimum_witness : witness_type% order_gets_its_minimum :=
  ⟨swapCfg, binaryTable_reserveGuarded, swapStart, swapRunLog, rfl, trivial⟩

/-- The run, which leaves account 7's order to be paid. -/
@[witness_for accepted_order_settles]
theorem accepted_order_settles_witness : witness_type% accepted_order_settles :=
  ⟨swapCfg, binaryTable_reserveGuarded, swapStart, swapRunLog, rfl, swapGenesis_bounded, trivial⟩

/-- The run, which leaves the pool owing BOLD. -/
@[witness_for round_conserves]
theorem round_conserves_witness : witness_type% round_conserves :=
  ⟨swapCfg, binaryTable_reserveGuarded, swapStart, swapRunLog, rfl, trivial⟩

end Meta
end LegalKernel
