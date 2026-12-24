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
  not even with a signature every verifier accepts; nor does an id the
  bridge has no record of, or an id named twice.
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
open LegalKernel.Meta.Witnesses (binaryCfg l1WitnessRecord l1WitnessList nonceWitnessGenesis)

/-- The witness record's ledger after `list`. -/
def after (list : List (Nat × ListEntry)) (genesis : ExtendedState := nonceWitnessGenesis) :
    ExtendedState :=
  runList binaryCfg l1WitnessRecord genesis list

/-- Slots that hold `action`, signed by `signer`. -/
def post (signer : ActorId) (action : Action) : ListEntry :=
  .posted {} (toSlots (PostedAction.encode
    { action, signer, sig := ⟨Array.replicate wireSignatureSize 0⟩, limits := {} }))

/-- Every deposit, to the wei. -/
def credited : TestCase := {
  name := "each recorded deposit is credited in full, in any order"
  body := do
    for list in [l1WitnessList, l1WitnessList.reverse] do
      let es := after list
      assertEq 600 (getBalance es.base 0 7) "ETH"
      assertEq 300 (getBalance es.base 1 7) "BOLD"
      assertEq 4000000000 (getBalance es.base 0 gasPoolActor) "gas pool"
      assertEq 1000000000 (getBalance es.base 0 ammReserveActor) "swap pool"
      assertEq 14 (es.budgets.balance 7) "ten units and the four bought"
      assertEq 3 es.bridge.consumed.size "three in the books"
}

/-- What is not in L1's record. -/
def forged : TestCase := {
  name := "a deposit nobody made on L1 credits nothing"
  body := do
    let forgeries := [Action.deposit 0 7 1000000 0, .deposit 0 7 500 0,
      .depositWithFee 7 100 5000000000 1 1000000000]
    for action in forgeries do
      for signer in [bridgeActor, 7] do
        assertEq 0 (after [(0, post signer action)]).bridge.consumed.size s!"posted by {signer}"
      assertEq 0 (after [(0, .queued 7 action)]).bridge.consumed.size "queued"
      -- With a key for the bridge the posting would have run.
      let keyed := { nonceWitnessGenesis with
        registry := nonceWitnessGenesis.registry.register bridgeActor (⟨Array.replicate 33 2⟩) }
      assertEq 1 (after [(0, post bridgeActor action)] keyed).bridge.consumed.size "with a key"
    -- Nor can anybody give the bridge a key.
    let key : PublicKey := ⟨Array.replicate 33 2⟩
    for entry in [post 7 (.replaceKey bridgeActor key), post bridgeActor (.replaceKey bridgeActor key),
        .queued 7 (.replaceKey bridgeActor key), .queued 7 (.registerIdentity bridgeActor key)] do
      assert (after [(0, entry)]).registry[bridgeActor]?.isNone "the bridge has no key"
}

/-- Ids that name nothing new. -/
def ids : TestCase := {
  name := "an unknown id does nothing, and an id named twice is credited once"
  body := do
    assertEq 0 (after [(0, .deposit 3)]).bridge.consumed.size "unknown"
    let es := after [(0, .deposit 0), (1, .deposit 0)]
    assertEq 500 (getBalance es.base 0 7) "once"
}

/-- The checks at deposit time are needed. -/
def limits : TestCase := {
  name := "without the bridge's checks a deposit could be refused"
  body := do
    let refuses (record : List L1Deposit) : Bool :=
      let genesis := runList binaryCfg record nonceWitnessGenesis
        ((List.range (record.length - 1)).map fun i => (i, .deposit i))
      match record.getLast? with
      | some d => match runtimeStep binaryCfg genesis 9 (d.ledgerAction (record.length - 1)) with
        | .ok _ => false
        | .error _ => true
      | none => false
    let top := Laws.maxAmount - 1
    assert (! refuses [⟨7, 1, top, 0, 0⟩]) "the largest amount"
    assert (refuses [⟨7, 1, top, 0, 0⟩, ⟨7, 1, 1, 0, 0⟩]) "one more"
    assert (refuses [⟨7, 0, 1, 5, 6⟩]) "a part larger than the whole"
    assert (! refuses [⟨7, 0, 1, 5, 5⟩]) "all of it to the swap pool"
    -- The one limit the bridge does not see.
    assert (refuses [⟨7, 0, 1, 2 ^ 64 * weiPerBudgetUnit, 0⟩]) "more budget than fits"
}

/-- The statements downstream units rely on. -/
def apiPins : TestCase := {
  name := "API pins"
  body := do
    let _ : ∀ {cfg : RuntimeConfig} {T : PolicyTable} {bridged : List ResourceId}
        {genesis : ExtendedState} {record : List L1Deposit} {list : List (Nat × ListEntry)},
        DepositsFromL1 cfg T bridged genesis → BridgeAccepts bridged record →
        QueuedByCallers list →
        ∀ id entry, (runList cfg record genesis list).bridge.consumed[id]? = some entry →
          id ∈ depositIds list ∧ record[id]?.map L1Deposit.entry = some entry :=
      @only_recorded_deposits_credited
    let _ : ∀ {cfg : RuntimeConfig} {T : PolicyTable} {bridged : List ResourceId}
        {genesis : ExtendedState} {record : List L1Deposit} {list : List (Nat × ListEntry)},
        DepositsFromL1 cfg T bridged genesis → BridgeAccepts bridged record →
        QueuedByCallers list → (depositIds list).Nodup →
        ∀ (before after : List (Nat × ListEntry)) (idx : Nat) (id : DepositId) (d : L1Deposit),
          list = before ++ (idx, .deposit id) :: after → record[id]? = some d →
          (runList cfg record genesis before).budgets.balance d.recipient + d.units < 2 ^ 64 →
          ∃ es', runtimeStep cfg (runList cfg record genesis before) idx (d.ledgerAction id) =
            .ok es' :=
      @deposit_always_applies
    pure ()
}

/-- The suite. -/
def tests : List TestCase := [credited, forged, ids, limits, apiPins]

end L1DepositsTests
end LegalKernel.Test.Runtime
