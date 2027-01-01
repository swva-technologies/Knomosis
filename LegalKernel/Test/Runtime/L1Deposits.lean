-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel
import LegalKernel.Meta.Witnesses
import LegalKernel.Test.Framework

/-!
# Tests for deposits from L1 (plan unit AD.3)

* The deposits a list names are credited in full, whatever stands around
  them.
* An action that claims to be a deposit, posted or queued, credits nothing,
  not even signed with a key of account 0; nor does an id that is not the
  next deposit's.
* What the bridge refuses at deposit time is what the ledger would refuse.
-/

namespace LegalKernel.Test.Runtime
namespace L1DepositsTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Meta.Witnesses (binaryCfg l1WitnessRecord l1WitnessList l1WitnessGenesis)

/-- The witness record's ledger after `list`. -/
def after (list : List (Nat × ListEntry)) (genesis : ExtendedState := l1WitnessGenesis) :
    ExtendedState :=
  runList binaryCfg l1WitnessRecord genesis list

/-- Slots that hold `action`, signed by `signer`. -/
def post (signer : ActorId) (action : Action) : ListEntry :=
  .posted {} (toSlots (PostedAction.encode
    { action, signer, sig := ⟨Array.replicate wireSignatureSize 0⟩, limits := {} }))

/-- Every deposit, to the wei. -/
def credited : TestCase := {
  name := "each recorded deposit is credited in full"
  body := do
    let es := after l1WitnessList
    assertEq 600 (getBalance es.base 0 7) "ETH"
    assertEq 300 (getBalance es.base 1 7) "BOLD"
    assertEq 4000000000 (getBalance es.base 0 gasPoolActor) "gas pool"
    assertEq 1000000000 (getBalance es.base 0 ammReserveActor) "swap pool"
    assertEq 4 (es.budgets.balance 7) "the four units bought"
    assertEq 3 es.bridge.nextDeposit "three counted"
}

/-- What is not in L1's record. -/
def forged : TestCase := {
  name := "a deposit nobody made on L1 credits nothing"
  body := do
    let forgeries := [Action.deposit 0 7 1000000 0, .deposit 0 7 500 0,
      .depositWithFee 7 100 5000000000 1 1000000000]
    for action in forgeries do
      let keyed := { l1WitnessGenesis with
        registry := l1WitnessGenesis.registry.register bridgeActor (⟨Array.replicate 33 2⟩) }
      for signer in [bridgeActor, 7] do
        assertEq 0 (after [(0, post signer action)] keyed).bridge.nextDeposit
          s!"posted by {signer}"
        assertEq 0 (after [(0, .queued signer action)]).bridge.nextDeposit s!"queued by {signer}"
    -- Nor can another account give that one a key.
    let key : PublicKey := ⟨Array.replicate 33 2⟩
    for entry in [post 7 (.replaceKey bridgeActor key), post bridgeActor (.replaceKey bridgeActor key),
        .queued 7 (.replaceKey bridgeActor key)] do
      assertThat (after [(0, entry)]).registry[bridgeActor]?.isNone "the bridge has no key"
}

/-- Ids that do not name the next deposit. -/
def ids : TestCase := {
  name := "an unknown id and one ahead of its turn do nothing, and one named twice is credited once"
  body := do
    assertEq 0 (after [(0, .deposit 3)]).bridge.nextDeposit "unknown"
    assertEq 0 (after [(0, .deposit 1)]).bridge.nextDeposit "ahead of its turn"
    let es := after [(0, .deposit 0), (1, .deposit 0)]
    assertEq 500 (getBalance es.base 0 7) "once"
}

/-- The checks at deposit time are needed. -/
def limits : TestCase := {
  name := "without the bridge's checks a deposit could be refused"
  body := do
    let refuses (record : List L1Deposit) : Bool :=
      let genesis := runList binaryCfg record l1WitnessGenesis
        ((List.range (record.length - 1)).map fun i => (i, .deposit i))
      match record.getLast? with
      | some d => match runtimeStep binaryCfg genesis 9 (d.ledgerAction (record.length - 1)) with
        | .ok _ => false
        | .error _ => true
      | none => false
    let top := Laws.maxAmount - 1
    assertThat (! refuses [⟨7, 1, top, 0, 0⟩]) "the largest amount"
    assertThat (refuses [⟨7, 1, top, 0, 0⟩, ⟨7, 1, 1, 0, 0⟩]) "one more"
    assertThat (refuses [⟨7, 0, 1, 5, 6⟩]) "a part larger than the whole"
    assertThat (! refuses [⟨7, 0, 1, 5, 5⟩]) "all of it to the swap pool"
    assertThat (refuses [⟨7, 0, 1, 2 ^ 64 * weiPerBudgetUnit, 0⟩]) "more budget than fits"
}

/-- The statements downstream units rely on. -/
def apiPins : TestCase := {
  name := "API pins"
  body := do
    let _ : ∀ {cfg : RuntimeConfig} {bridged : List ResourceId}
        {genesis : ExtendedState} {record : List L1Deposit} {list : List (Nat × ListEntry)},
        DepositsFromL1 bridged genesis → BridgeAccepts bridged record →
        let es := runList cfg record genesis list
        let counted := es.bridge.nextDeposit
        counted ≤ record.length ∧ (∀ id < counted, id ∈ depositIds list) ∧
          ∀ r ∈ bridged, totalWithdrawn es r + TotalSupply es.base r =
            depositedOnL1 (record.take counted) r :=
      @only_recorded_deposits_credited
    let _ : ∀ {cfg : RuntimeConfig} {bridged : List ResourceId}
        {genesis : ExtendedState} {record : List L1Deposit} {list : List (Nat × ListEntry)} {n : Nat},
        DepositsFromL1 bridged genesis → BridgeAccepts bridged record →
        PoolGuardedPolicy cfg.policy →
        weiPerBudgetUnit * genesis.budgets.total ≤ getBalance genesis.base 0 gasPoolActor →
        (∀ e ∈ list, e.2.terms.pay ≤ e.2.terms.charge) → depositIds list = List.range n →
        ∀ (before after : List (Nat × ListEntry)) (idx : Nat) (id : DepositId) (d : L1Deposit),
          list = before ++ (idx, .deposit id) :: after → record[id]? = some d →
          ∃ es', runtimeStep cfg (runList cfg record genesis before) idx (d.ledgerAction id) =
            .ok es' :=
      @deposit_always_applies
    pure ()
}

/-- The suite. -/
def tests : List TestCase := [credited, forged, ids, limits, apiPins]

end L1DepositsTests
end LegalKernel.Test.Runtime
