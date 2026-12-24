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
import LegalKernel.Meta.Witnesses

/-!
# Tests for the width gate and `LegalKernel.Runtime.WidthGate` (plan unit BD.2a)

* Each bound is exercised on both sides: the largest value the head
  carries is admitted, one more is refused.
* The refusal reaches the runtime step, the replay and the fault-proof
  core's gate, and an otherwise identical in-range action is accepted,
  so the refusal is the gate's doing.
* API pins with full type ascriptions.
-/

namespace LegalKernel.Test.Runtime
namespace WidthGateTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Meta.Witnesses (acceptAllCfg nonceWitnessGenesis)

/-- A public key of `n` bytes. -/
def keyOf (n : Nat) : PublicKey := ⟨Array.replicate n 0x02⟩

/-- The width gate's verdict on `action`, signed by actor `7` and paying
    actor `8` one unit. -/
def gateAdmits (action : Action) (es : ExtendedState) : Bool :=
  widthGate ⟨action, 7, .signed 0 default { charge := 1, poster := 8, pay := 1 }⟩ es

/-- Actor `9`'s budget is `balance`. -/
def withBudget (balance : Nat) : ExtendedState :=
  { nonceWitnessGenesis with
      budgets := nonceWitnessGenesis.budgets.credit 9 balance }

/-- The next withdrawal takes id `n`. -/
def withNextId (n : Nat) : ExtendedState :=
  { nonceWitnessGenesis with
      bridge := { nonceWitnessGenesis.bridge with nextWdId := n } }

/-- A registered key has exactly the verifier's length.  Only a key change
    may name the empty key, which switches signing off. -/
def keyLength : TestCase := {
  name := "BD.2a, DA.6a: a key has 33 bytes, or none in a key change"
  body := do
    for mk in [Action.registerIdentity 9, Action.replaceKey 9] do
      assert (gateAdmits (mk (keyOf 33)) nonceWitnessGenesis) "33 bytes admitted"
      for n in [20, 32, 34, 64, 65] do
        assert (! gateAdmits (mk (keyOf n)) nonceWitnessGenesis) s!"{n} bytes refused"
    assert (gateAdmits (.replaceKey 9 .empty) nonceWitnessGenesis) "a key can be switched off"
    assert (! gateAdmits (.registerIdentity 9 .empty) nonceWitnessGenesis)
      "nobody starts with the empty key"
}

/-- The declared policy fits its encoding, and a wei cap above `2^64`
    is an ordinary cap. -/
def policyWidth : TestCase := {
  name := "BD.2a: an oversized local policy is refused, a wide wei cap is not"
  body := do
    let declare (c : List LocalPolicyClause) : Bool :=
      gateAdmits (.declareLocalPolicy { clauses := c }) nonceWitnessGenesis
    assert (declare [.capAmount 0 (2 ^ 64)]) "a cap of 2^64 wei is admitted"
    assert (declare [.capAmount 0 (2 ^ 256 - 1)]) "the widest cap is admitted"
    assert (! declare [.capAmount 0 (2 ^ 256)]) "a cap of 2^256 is refused"
    let deny (n : Nat) : LocalPolicyClause := .denyTags (List.replicate n 1)
    let size (c : List LocalPolicyClause) : Nat :=
      (Encoding.LocalPolicy.encode { clauses := c }).length
    -- No policy encodes to 1,024 or 1,025 bytes: these are the nearest.
    let largest : List LocalPolicyClause := [.capAmount 0 1, deny 105]
    assertEq (expected := 1023) (actual := size largest)
    assertEq (expected := 1026) (actual := size [deny 111])
    assert (declare largest) "1,023 bytes admitted"
    assert (! declare [deny 111]) "1,026 bytes refused"
    match Encoding.LocalPolicy.decode (Encoding.LocalPolicy.encode { clauses := [deny 111] }) with
    | .ok _ => assert false "the decoder refuses an oversized policy"
    | .error _ => pure ()
}

/-- Two caps `2^64` apart used to share an encoding. -/
def capEncoding : TestCase := {
  name := "BD.2a: caps 2^64 apart encode differently and round-trip"
  body := do
    let lo : LocalPolicyClause := .capAmount 0 5
    let hi : LocalPolicyClause := .capAmount 0 (2 ^ 64 + 5)
    assert (Encoding.LocalPolicyClause.encode lo ≠ Encoding.LocalPolicyClause.encode hi)
      "distinct caps have distinct encodings"
    match Encoding.LocalPolicyClause.decode (Encoding.LocalPolicyClause.encode hi) with
    | .ok (c, rest) => assert (c == hi && rest.isEmpty) "the wide cap round-trips"
    | .error _ => assert false "the wide cap decodes"
}

/-- Deposit ids and the sum of a fee deposit's amounts fit their heads. -/
def depositWidths : TestCase := {
  name := "BD.2a: deposit id and deposited amounts are bounded"
  body := do
    let fee (user pool id : Nat) : Bool :=
      gateAdmits (.depositWithFee 9 user pool id pool) nonceWitnessGenesis
    assert (gateAdmits (.deposit 0 9 1 (2 ^ 64 - 1)) nonceWitnessGenesis)
      "the last deposit id is admitted"
    assert (! gateAdmits (.deposit 0 9 1 (2 ^ 64)) nonceWitnessGenesis)
      "deposit id 2^64 refused"
    assert (fee 1 (2 ^ 256 - 2) 1) "the widest sum is admitted"
    assert (! fee 1 (2 ^ 256 - 1) 1) "a sum of 2^256 refused"
    assert (! fee 1 1 (2 ^ 64)) "fee deposit id 2^64 refused"
}

/-- The credited balance, not only the grant, stays under the head. -/
def budgetCeiling : TestCase := {
  name := "BD.2a: a grant that would lift a budget to 2^64 is refused"
  body := do
    let grants : List (Nat → Action) :=
      [ fun n => .depositWithFee 9 1 (n * weiPerBudgetUnit) 1 0
      , fun n => .topUpActionBudget 9 n ]
    for mk in grants do
      assert (gateAdmits (mk 5) (withBudget (2 ^ 64 - 6))) "2^64 - 1 is admitted"
      assert (! gateAdmits (mk 6) (withBudget (2 ^ 64 - 6))) "2^64 is refused"
}

/-- The withdrawal counter stays under its head after the bump. -/
def withdrawalCounter : TestCase := {
  name := "BD.2a: a withdrawal that would lift the counter to 2^64 is refused"
  body := do
    let w : Action := .withdraw 0 9 1 ⟨1, by decide⟩
    assert (gateAdmits w (withNextId (2 ^ 64 - 2))) "counter 2^64 - 1 is admitted"
    assert (! gateAdmits w (withNextId (2 ^ 64 - 1))) "counter 2^64 is refused"
}

/-- Actor `7` declares a policy capping resource `0` at `cap`. -/
def declareCap (cap : Nat) : SignedAction :=
  { action := .declareLocalPolicy { clauses := [.capAmount 0 cap] }
    signer := 7, nonce := 0, sig := ⟨#[]⟩, limits := {} }

/-- The refusal is a no-op for the runtime, and the fault-proof core
    refuses with it. -/
def crossingIsNoOp : TestCase := {
  name := "BD.2a: a crossing write is a no-op end to end"
  body := do
    let bad := declareCap (2 ^ 256)
    let good := declareCap (2 ^ 256 - 1)
    match runtimeStep acceptAllCfg nonceWitnessGenesis 0 bad with
    | .error e => assert (e == .budgetRejected) "the gate chain refuses it"
    | .ok _ => assert false "a crossing write must not be applied"
    let p := runtimeFold acceptAllCfg ⟨0, nonceWitnessGenesis⟩ [(0, bad)]
    assertEq (0 : Nat) p.idx "nothing is logged"
    assertEq (0 : Nat) (expectsNonce p.state 7) "the nonce is not consumed"
    assert (p.state.localPolicies[(7 : ActorId)]?.isNone) "no policy is stored"
    let q := runtimeFold acceptAllCfg ⟨0, nonceWitnessGenesis⟩ [(0, bad), (1, good)]
    assertEq (2 : Nat) q.idx "the in-range action still goes through"
    let es := nonceWitnessGenesis
    assert (! FaultProof.stepGatesAdmit es bad 0) "the fault-proof core refuses it"
    assert (FaultProof.stepGatesAdmit es good 0) "and admits the in-range action"
}

/-- A request past the signed-action limit is a no-op.  Only a key or a
    policy can carry one that far, and the gate refuses both. -/
def oversizedIsNoOp : TestCase := {
  name := "BD.4a: an action past MAX_SIGNED_ACTION_BYTES is a no-op"
  body := do
    let bad : SignedAction := { declareCap 5 with action := .replaceKey 7 (keyOf 2048) }
    assert (decide (Encoding.MAX_SIGNED_ACTION_BYTES
      < (Encoding.Encodable.encode (T := SignedAction) bad).length)) "it is past the limit"
    let p := runtimeFold acceptAllCfg ⟨0, nonceWitnessGenesis⟩ [(0, bad)]
    assertEq (0 : Nat) p.idx "nothing is logged"
    assertEq (0 : Nat) (expectsNonce p.state 7) "the nonce is not consumed"
}

/-- Term-level API pins. -/
def apiPins : TestCase := {
  name := "BD.2a: API stability"
  body := do
    let _ : ∀ (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat) (st : LedgerAction),
        runtimeStep cfg es idx st = .ok es' →
        widthGate st es = true :=
      @widthGate_of_runtimeStep_ok
    let _ : ∀ (cfg : RuntimeConfig) (es : ExtendedState) (idx : Nat) (st : LedgerAction),
        widthGate st es = false →
        ∃ e, runtimeStep cfg es idx st = .error e := @runtimeStep_refused_of_width
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (pos : Nat) (st : LedgerAction)
        (rest : List (Nat × LedgerAction)),
        widthGate st p.state = false →
        runtimeFold cfg p ((pos, st) :: rest) = runtimeFold cfg p rest ∧
          runtimeFoldLogged cfg p ((pos, st) :: rest) = runtimeFoldLogged cfg p rest :=
      @runtimeFold_skips_crossing
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (pos : Nat) (st : SignedAction)
        (rest : List (Nat × LedgerAction)),
        st.sig.size = wireSignatureSize →
        Encoding.MAX_SIGNED_ACTION_BYTES
          < (Encoding.Encodable.encode (T := SignedAction) st).length →
        runtimeFold cfg p ((pos, st) :: rest) = runtimeFold cfg p rest ∧
          runtimeFoldLogged cfg p ((pos, st) :: rest) = runtimeFoldLogged cfg p rest :=
      @runtimeFold_skips_oversized
    let _ : ∀ {es : ExtendedState} {st : LedgerAction} {idx : Nat},
        widthGate st es = false →
        FaultProof.stepFunction es st idx = es := @FaultProof.stepFunction_of_crossing
    let _ : ∀ (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat) (st : LedgerAction),
        BudgetsFit es.budgets →
        runtimeStep cfg es idx st = .ok es' → BudgetsFit es'.budgets :=
      @runtimeStep_budgetsFit
    let _ : ∀ (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat) (st : LedgerAction),
        es.bridge.nextWdId < 256 ^ 8 → runtimeStep cfg es idx st = .ok es' →
        es'.bridge.nextWdId < 256 ^ 8 := @runtimeStep_nextWdId_fits
    pure ()
}

/-- All width-gate tests. -/
def tests : List TestCase :=
  [ keyLength, policyWidth, capEncoding, depositWidths, budgetCeiling,
    withdrawalCounter, crossingIsNoOp, oversizedIsNoOp, apiPins ]

end WidthGateTests
end LegalKernel.Test.Runtime
