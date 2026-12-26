-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Runtime.KeyOwner: whose key an action can change
(remediation plan AD.8).

* An account gets its first key, and any later one, from the L1 queue.
* Nobody else gives it one, signed, queued or as a deposit.
* With the key, a signed change works too.
-/

import LegalKernel
import LegalKernel.Test.Framework

namespace LegalKernel.Test.Runtime
namespace KeyOwnerTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.FaultProof
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Meta.Witnesses (binaryCfg nonceWitnessGenesis)

/-- A public key. -/
def keyOf (byte : UInt8) : PublicKey := ⟨Array.replicate 33 byte⟩

/-- The key of account `9` after `st`, which starts without one; account `7`
    has one. -/
def keyAfter (st : LedgerAction) (genesis : ExtendedState := nonceWitnessGenesis) :
    Option PublicKey :=
  (runOrSkip binaryCfg genesis 0 st).registry[(9 : ActorId)]?

/-- The first key comes from the queue, and so does its replacement. -/
def fromTheQueue : TestCase := {
  name := "an account sets its first key, and the next, from L1"
  body := do
    let first := runOrSkip binaryCfg nonceWitnessGenesis 0 ⟨.replaceKey 9 (keyOf 2), 9, .queued⟩
    assertThat (first.registry[(9 : ActorId)]? = some (keyOf 2)) "the first"
    assertThat (keyAfter ⟨.replaceKey 9 (keyOf 3), 9, .queued⟩ first = some (keyOf 3)) "the next"
    assertThat (keyAfter ⟨.replaceKey 9 (keyOf 3), 9, .signed 0 default {}⟩ first = some (keyOf 3))
      "a signed one"
}

/-- No other account sets it. -/
def notByOthers : TestCase := {
  name := "no other account gives an account a key"
  body := do
    let action := Action.replaceKey 9 (keyOf 2)
    for signer in [bridgeActor, gasPoolActor, 7] do
      for origin in [Origin.queued, .deposited, .signed 0 default {}] do
        assertThat (keyAfter ⟨action, signer, origin⟩).isNone s!"{signer}, {reprStr origin}"
    assertThat (keyAfter ⟨action, 9, .signed 0 default {}⟩).isNone "a signature without a key"
}

/-- The statements downstream units rely on. -/
def apiPins : TestCase := {
  name := "API pins"
  body := do
    let _ : KeysOwnerBound binaryTable.toPolicy := keysOwnerBound_binaryTable
    let _ : ∀ {cfg : RuntimeConfig}, KeysOwnerBound cfg.policy →
        ∀ {es es' : ExtendedState} {idx : Nat} {st : LedgerAction},
        runtimeStep cfg es idx st = .ok es' → ∀ {a : ActorId},
        es'.registry[a]? ≠ es.registry[a]? →
        st.signer = a ∧ (st.origin = .queued ∨
          ∃ nonce sig terms limits key, st.origin = .signed nonce sig terms limits ∧
            es.registry[a]? = some key ∧ key.size ≠ 0 ∧
            cfg.verify key (signingInput st.action a nonce limits cfg.deploymentId) sig = true) :=
      @key_changes_only_by_owner
}

/-- The suite. -/
def tests : List TestCase := [fromTheQueue, notByOthers, apiPins]

end KeyOwnerTests
end LegalKernel.Test.Runtime
