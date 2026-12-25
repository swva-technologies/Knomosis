-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Meta.SwapWitnesses
import LegalKernel.Test.Framework

/-!
# LegalKernel.Test.Runtime.SwapReachable — swap rounds over a run

The run of `Meta/SwapWitnesses.lean` through the runtime, what it refuses,
and the API pins of the run-level theorems.
-/

namespace LegalKernel.Test.Runtime.SwapReachable

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.FaultProof (BalancesBounded)
open LegalKernel.Meta
open LegalKernel.Runtime
open LegalKernel.Swaps
open LegalKernel.Test

/-- The run takes three orders and one settlement, and its last state holds
    what the theorems say. -/
def run : TestCase := {
  name := "SR.1: a round takes orders both ways and pays them at one price"
  body := do
    let logged := runtimeFoldLogged swapCfg swapStart swapRunLog
    assertEq 4 logged.length "the order past the band and the second payment are refused"
    let q := (runtimeFold swapCfg swapStart swapRunLog).state
    assertEq [20000, 9970, 1000030, 2020000]
      [getBalance q.base 0 7, getBalance q.base 0 8, reserveOf q.base 0, reserveOf q.base 1]
      "balances"
    assertEq [0, 19940] [q.swaps.owes 0, q.swaps.owes 1] "account 7 is still owed"
    let payment : LedgerAction := ⟨.swap (.settle 1 0 7 19940), 8, .signed 1 default⟩
    let q := (runtimeFold swapCfg ⟨13089, q⟩ [(20000, payment)]).state
    assertEq 19940 (getBalance q.base 1 7) "and is paid later"
}

/-- Nothing but a swap takes from the reserve. -/
def reserveClosed : TestCase := {
  name := "SR.1: no other action takes from the reserve"
  body := do
    let r := ammReserveActor
    for signer in [7, r] do
      for action in [Action.transfer 0 r 7 1, .withdraw 0 r 1 EthAddress.zero 0, .burn 0 r 1] do
        let st : LedgerAction := ⟨action, signer, .signed 0 default⟩
        assertEq 0 (runtimeFoldLogged swapCfg swapStart [(0, st)]).length
          s!"kind {action.tag} signed by {signer}"
}

/-- Term-level API pins. -/
def apiPins : TestCase := {
  name := "SR.1: API stability"
  body := do
    let _ : ReserveGuardedPolicy binaryTable.toPolicy := binaryTable_reserveGuarded
    let _ : ∀ (cfg : RuntimeConfig), ReserveGuardedPolicy cfg.policy →
        ∀ (p : ReplayPoint) (log : List (Nat × LedgerAction)), p.state.swaps = .empty →
        ∀ n : RoundId,
        let L := swapLog (runtimeFoldLogged cfg p log)
        ∃ R : Round, R.tx = L.taken n 0 ∧ R.ty = L.taken n 1 ∧
          (∀ r a, L.Ordered ((n, r), a) → R.sound) ∧
          ∀ r a out, (((n, r), a), out) ∈ L.settled → out = R.out r (L.paidInto ((n, r), a)) :=
      @round_price_uniform
    let _ : ∀ (cfg : RuntimeConfig), ReserveGuardedPolicy cfg.policy →
        ∀ (p : ReplayPoint) (log : List (Nat × LedgerAction)), p.state.swaps = .empty →
        let L := swapLog (runtimeFoldLogged cfg p log)
        ∀ k out, (k, out) ∈ L.settled → L.asked k ≤ out := @order_gets_its_minimum
    let _ : ∀ (cfg : RuntimeConfig), ReserveGuardedPolicy cfg.policy →
        ∀ (p : ReplayPoint) (log : List (Nat × LedgerAction)), p.state.swaps = .empty →
        BalancesBounded p.state →
        let L := swapLog (runtimeFoldLogged cfg p log)
        let q := (runtimeFold cfg p log).state
        (L.settled.map Prod.fst).Nodup ∧
          ∀ k, L.Ordered k → (∀ out, (k, out) ∉ L.settled) →
            ∀ now signer, k.1.1 < roundOf now → ∃ out,
              (nextSwaps now (.swap (.settle k.1.1 k.1.2 k.2 out)) signer q.base q.swaps).isSome ∧
                0 < out ∧ out ≤ reserveOf q.base (paidIn k.1.2) := @accepted_order_settles
    let _ : ∀ (cfg : RuntimeConfig), ReserveGuardedPolicy cfg.policy →
        ∀ (p : ReplayPoint) (log : List (Nat × LedgerAction)), p.state.swaps = .empty →
        let q := (runtimeFold cfg p log).state
        q.swaps.owes 0 ≤ reserveOf q.base 0 ∧ q.swaps.owes 1 ≤ reserveOf q.base 1 ∧
          reserveOf p.state.base 0 * reserveOf p.state.base 1 ≤
            (reserveOf q.base 0 - q.swaps.owes 0) * (reserveOf q.base 1 - q.swaps.owes 1) :=
      @round_conserves
    pure ()
}

/-- The swap-run tests. -/
def tests : List TestCase := [run, reserveClosed, apiPins]

end LegalKernel.Test.Runtime.SwapReachable
