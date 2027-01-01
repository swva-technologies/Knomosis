-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel
import LegalKernel.Test.Framework
import LegalKernel.Test.MockCrypto
import LegalKernel.Test.Runtime.LoopHappyPath

/-!
# Tests for `LegalKernel.Runtime.ReplayProtection` (remediation plan CB.5)

* A transfer submitted twice is logged once, and the logged
  `(signer, nonce)` pairs are distinct.
* A second deposit with the same id is rejected; the next id is credited
  (the control).
* `LedgerAction.depositId?` reads both deposit kinds and nothing else.
* API pins with full type ascriptions.
-/

namespace LegalKernel.Test.Runtime
namespace ReplayProtectionTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.MockCrypto
open LegalKernel.Test.Runtime.LoopHappyPath

/-- The step configuration of the `LoopHappyPath` fixtures. -/
def cfg : RuntimeConfig :=
  { verify := mockVerify, policy := policy, deploymentId := testDeploymentId }

/-- A signed action at an explicit nonce. -/
def signedAt (action : Action) (signer : ActorId) (nonce : Nonce) : SignedAction :=
  ⟨action, signer, nonce,
    mockSign (mockPubKey signer.toNat) (signingInput action signer nonce {} testDeploymentId), {}⟩

/-- A transfer submitted twice is logged once. -/
def transferReplay : TestCase := {
  name := "CB.5: a transfer submitted twice is logged once"
  body := do
    let st := mkSignedAction (.transfer 1 10 20 5) 10 es0
    let log := runtimeFoldLogged cfg ⟨0, es0⟩ [(0, st), (1, st)]
    assertEq (1 : Nat) log.length "one copy logged"
    assertThat (decide ((log.filterMap LedgerAction.usedNonce?).Nodup)) "logged pairs distinct"
    let st' := signedAt (.transfer 1 10 20 5) 10 1
    let log' := runtimeFoldLogged cfg ⟨0, es0⟩ [(0, st), (1, st')]
    assertEq (2 : Nat) log'.length "control: the next nonce is logged"
}

/-- A deposit with an id already used is rejected; the next id is
    credited. -/
def depositReplay : TestCase := {
  name := "CB.5: a deposit id is credited at most once"
  body := do
    let d1 : LedgerAction := ⟨.deposit 1 10 5 0, bridgeActor, .deposited⟩
    let d2 : LedgerAction := ⟨.deposit 1 20 5 0, bridgeActor, .deposited⟩
    let d3 : LedgerAction := ⟨.deposit 1 20 5 1, bridgeActor, .deposited⟩
    let submitted : List (Nat × LedgerAction) := [(0, d1), (1, d2), (2, d3)]
    let log := runtimeFoldLogged cfg ⟨0, es0⟩ submitted
    assertEq (2 : Nat) log.length "the second is rejected, the next one logged"
    assertEq [0, 1] (log.filterMap LedgerAction.depositId?) "logged deposit ids"
    let q := runtimeFold cfg ⟨0, es0⟩ submitted
    assertEq (55 : Amount) (getBalance q.state.base 1 20) "only the next deposit credited actor 20 (50 + 5)"
}

/-- `depositId?` reads both deposit kinds and nothing else. -/
def depositIdReader : TestCase := {
  name := "CB.5: LedgerAction.depositId?"
  body := do
    let read (action : Action) := LedgerAction.depositId? ⟨action, bridgeActor, .deposited⟩
    assertEq (some 7) (read (.deposit 1 10 5 7)) "deposit"
    assertEq (some 9) (read (.depositWithFee 1 5 1 9 0)) "depositWithFee"
    assertEq none (read (.transfer 1 10 20 5)) "transfer"
}

/-- Term-level API pins. -/
def apiPins : TestCase := {
  name := "CB.5: API stability"
  body := do
    let _ : LedgerAction → Option DepositId := @LedgerAction.depositId?
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction)),
        ((runtimeFoldLogged cfg p log).filterMap LedgerAction.usedNonce?).Nodup :=
      @nonce_never_reused
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction)),
        let ids := (runtimeFoldLogged cfg p log).filterMap LedgerAction.depositId?
        ids = List.range' p.state.bridge.nextDeposit ids.length ∧
          (runtimeFold cfg p log).state.bridge.nextDeposit = p.state.bridge.nextDeposit + ids.length :=
      @deposit_never_reapplied
    let _ : ∀ {verify : PublicKey → ByteArray → Signature → Bool} {P : AuthorityPolicy}
        {d : ByteArray} {es : ExtendedState} {st : LedgerAction} {idx : Nat}
        (h : Bridge.BridgeAdmissibleWith verify P d es st) (a : ActorId),
        expectsNonce (Bridge.apply_bridge_admissible_with verify P d es st idx h) a =
          match st.origin with
          | .signed .. => if st.signer = a then expectsNonce es a + 1 else expectsNonce es a
          | .queued | .deposited => expectsNonce es a :=
      @expectsNonce_apply_bridge
    pure ()
}

/-- All replay-protection tests. -/
def tests : List TestCase :=
  [transferReplay, depositReplay, depositIdReader, apiPins]

end ReplayProtectionTests
end LegalKernel.Test.Runtime
