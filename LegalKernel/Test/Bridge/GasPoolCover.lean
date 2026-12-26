-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Bridge.PolicyTables
import LegalKernel.Meta.Witnesses
import LegalKernel.Test.Framework

/-!
# LegalKernel.Test.Bridge.GasPoolCover: the pool covers the unspent budgets

A run under the binary's table sells budget back, pays a poster and keeps
the pool covering what is left; the same run under a policy that does not
guard the pool, or with a posting that pays more than it charges, does not.
-/

namespace LegalKernel.Test.Bridge
namespace GasPoolCoverTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Meta.Witnesses (binaryCfg witnessGenesis witnessSend poolWitnessLog
  replayWitnessLog depositReplayWitnessLog)

/-- Does the pool hold the ETH of every budget unit? -/
def covered (es : ExtendedState) : Bool :=
  decide (weiPerBudgetUnit * es.budgets.total ≤ getBalance es.base 0 gasPoolActor)

/-- The state after a log, under a policy. -/
def after (policy : AuthorityPolicy) (log : List (Nat × LedgerAction)) : ExtendedState :=
  (runtimeFold { binaryCfg with policy } ⟨0, witnessGenesis⟩ log).state

/-- A sale pays the seller at the price of the units, the poster earns
    units, and nobody takes the pool's ETH otherwise. -/
def saleTrace : TestCase := {
  name := "a run with a sale: exact balances, and the pool covers the rest"
  body := do
    let es := after binaryTable.toPolicy poolWitnessLog
    assertEq (7 * weiPerBudgetUnit) (getBalance es.base 0 gasPoolActor) "the pool paid for 3 units"
    assertEq (875 + 3 * weiPerBudgetUnit) (getBalance es.base 0 7) "the seller was paid"
    assertEq (1 : Nat) (es.budgets.balance 7) "10 units, less 3 sold and 3 charges of 2"
    assertEq (3 : Nat) (es.budgets.balance 8) "the poster got 1 unit for each action"
    assertThat (covered es) "covered"
}

/-- Selling needs the units: the charge comes first, and the action's own
    refusal costs nothing. -/
def saleRefused : TestCase := {
  name := "a sale of more than is left after its charge is refused"
  body := do
    let sell (units : Nat) := [(0, { witnessSend 0 0 with action := .sellBudget units })]
    assertEq (0 : Nat) ((after binaryTable.toPolicy (sell 8)).budgets.balance 7)
      "8 sold and 2 charged of 10"
    let es := after binaryTable.toPolicy (sell 9)
    assertEq (10 : Nat) (es.budgets.balance 7) "9 and 2 are more than 10"
    assertEq (10 * weiPerBudgetUnit) (getBalance es.base 0 gasPoolActor) "nothing paid"
}

/-- Negative controls: each hypothesis of the theorem is needed. -/
def controls : TestCase := {
  name := "without a guarded pool, or with a posting paid more than it charges, no cover"
  body := do
    let theft : List (Nat × LedgerAction) :=
      [(0, ⟨.transfer 0 gasPoolActor 7 weiPerBudgetUnit, 7, .queued⟩)]
    assertThat (covered (after binaryTable.toPolicy theft)) "the table refuses the theft"
    assertThat (! covered (after AuthorityPolicy.unrestricted theft)) "units without ETH"
    let greedy := [(0, { witnessSend 1 0 with
      origin := .signed 0 default { charge := 1, poster := 8, pay := 2 } })]
    assertThat (! covered (after binaryTable.toPolicy greedy)) "units made of nothing"
}

/-- The witnesses' traces are not vacuous: three steps of each log are
    accepted. -/
def witnessTraces : TestCase := {
  name := "the headline witnesses run three-step runtime traces"
  body := do
    let fold := fun log => (runtimeFoldLogged binaryCfg ⟨0, witnessGenesis⟩ log).length
    assertEq (3 : Nat) (fold poolWitnessLog) "two transfers and a sale, theft refused"
    assertEq (3 : Nat) (fold replayWitnessLog) "the repeated transfer is not logged"
    assertEq (3 : Nat) (fold depositReplayWitnessLog) "the re-signed id is refused"
}

/-- Term-level API pins. -/
def apiPins : TestCase := {
  name := "API stability (gas pool cover)"
  body := do
    let _ : ∀ {cfg : RuntimeConfig} {p q : ReplayPoint}, RuntimeReachable cfg p q →
        p.idx ≤ q.idx := @runtimeReachable_idx_le
    let _ : ∀ (cfg : RuntimeConfig), PoolGuardedPolicy cfg.policy →
        ∀ (p : ReplayPoint) (log : List (Nat × LedgerAction)),
        (∀ st ∈ runtimeFoldLogged cfg p log, st.terms.pay ≤ st.terms.charge) →
        weiPerBudgetUnit * p.state.budgets.total ≤ getBalance p.state.base 0 gasPoolActor →
        weiPerBudgetUnit * (runtimeFold cfg p log).state.budgets.total ≤
          getBalance (runtimeFold cfg p log).state.base 0 gasPoolActor :=
      @pool_covers_unspent_budget
    let _ : PoolGuardedPolicy binaryTable.toPolicy := binaryTable_poolGuarded
    pure ()
}

/-- All tests. -/
def tests : List TestCase := [saleTrace, saleRefused, controls, witnessTraces, apiPins]

end GasPoolCoverTests
end LegalKernel.Test.Bridge
