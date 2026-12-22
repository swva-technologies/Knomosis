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

/-- Actor `9`'s stored budget is `balance`; the free tier is `10`. -/
def withBudget (balance : Nat) : ExtendedState :=
  { nonceWitnessGenesis with
      epochBudgets := nonceWitnessGenesis.epochBudgets.insert 9
        { lastSeenEpoch := 1, budgetBalance := balance } }

/-- The next withdrawal takes id `n`. -/
def withNextId (n : Nat) : ExtendedState :=
  { nonceWitnessGenesis with
      bridge := { nonceWitnessGenesis.bridge with nextWdId := n } }

/-- A registered key has exactly the verifier's length. -/
def keyLength : TestCase := {
  name := "BD.2a: only a 33-byte key is registered"
  body := do
    for mk in [Action.registerIdentity 9, Action.replaceKey 9] do
      assert (widthGate (mk (keyOf 33)) 7 nonceWitnessGenesis) "33 bytes admitted"
      for n in [0, 20, 32, 34, 64, 65] do
        assert (! widthGate (mk (keyOf n)) 7 nonceWitnessGenesis) s!"{n} bytes refused"
}

/-- The declared policy fits its encoding, and a wei cap above `2^64`
    is an ordinary cap. -/
def policyWidth : TestCase := {
  name := "BD.2a: an oversized local policy is refused, a wide wei cap is not"
  body := do
    let declare (c : List LocalPolicyClause) : Bool :=
      widthGate (.declareLocalPolicy { clauses := c }) 7 nonceWitnessGenesis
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

/-- Deposit ids, the pool amount and the grant fit their heads. -/
def depositWidths : TestCase := {
  name := "BD.2a: deposit id, pool amount and budget grant are bounded"
  body := do
    let fee (pool grant id : Nat) : Bool :=
      widthGate (.depositWithFee 0 9 gasPoolActor 1 pool grant id 0) bridgeActor
        nonceWitnessGenesis
    assert (widthGate (.deposit 0 9 1 (2 ^ 64 - 1)) bridgeActor nonceWitnessGenesis)
      "the last deposit id is admitted"
    assert (! widthGate (.deposit 0 9 1 (2 ^ 64)) bridgeActor nonceWitnessGenesis)
      "deposit id 2^64 refused"
    assert (fee (2 ^ 256 - 1) 1 1) "the widest pool amount is admitted"
    assert (! fee (2 ^ 256) 1 1) "pool amount 2^256 refused"
    assert (! fee 1 1 (2 ^ 64)) "fee deposit id 2^64 refused"
    assert (! fee 1 (2 ^ 64) 1) "grant 2^64 refused"
}

/-- The credited balance, not only the grant, stays under the head, on
    all three granting arms. -/
def budgetCeiling : TestCase := {
  name := "BD.2a: a grant that would lift a budget to 2^64 is refused"
  body := do
    let grants : List (ActorId × (Nat → Action)) :=
      [ (bridgeActor, fun n => .depositWithFee 0 9 gasPoolActor 1 1 n 1 0)
      , (9, fun n => .topUpActionBudget 0 1 n gasPoolActor)
      , (7, fun n => .topUpActionBudgetFor 9 0 1 n gasPoolActor) ]
    for (signer, mk) in grants do
      assert (widthGate (mk 5) signer (withBudget (2 ^ 64 - 6))) "2^64 - 1 is admitted"
      assert (! widthGate (mk 6) signer (withBudget (2 ^ 64 - 6))) "2^64 is refused"
}

/-- The withdrawal counter stays under its head after the bump. -/
def withdrawalCounter : TestCase := {
  name := "BD.2a: a withdrawal that would lift the counter to 2^64 is refused"
  body := do
    let w : Action := .withdraw 0 9 1 ⟨1, by decide⟩
    assert (widthGate w 9 (withNextId (2 ^ 64 - 2))) "counter 2^64 - 1 is admitted"
    assert (! widthGate w 9 (withNextId (2 ^ 64 - 1))) "counter 2^64 is refused"
}

/-- Actor `7` declares a policy capping resource `0` at `cap`. -/
def declareCap (cap : Nat) : SignedAction :=
  { action := .declareLocalPolicy { clauses := [.capAmount 0 cap] }
    signer := 7, nonce := 0, sig := ⟨#[]⟩ }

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
    let p := runtimeFold acceptAllCfg ⟨0, nonceWitnessGenesis⟩ [bad]
    assertEq (0 : Nat) p.idx "nothing is logged"
    assertEq (0 : Nat) (expectsNonce p.state 7) "the nonce is not consumed"
    assert (p.state.localPolicies[(7 : ActorId)]?.isNone) "no policy is stored"
    let q := runtimeFold acceptAllCfg ⟨0, nonceWitnessGenesis⟩ [bad, good]
    assertEq (1 : Nat) q.idx "the in-range action still goes through"
    let es := nonceWitnessGenesis.withAdvancedEpoch 0
    assert (! FaultProof.budgetGateAdmits es bad {}) "the fault-proof core refuses it"
    assert (FaultProof.budgetGateAdmits es good {}) "and admits the in-range action"
}

/-- A request past the signed-action limit is a no-op.  Only a key or a
    policy can carry one that far, and the gate refuses both. -/
def oversizedIsNoOp : TestCase := {
  name := "BD.4a: an action past MAX_SIGNED_ACTION_BYTES is a no-op"
  body := do
    let bad : SignedAction := { declareCap 5 with action := .replaceKey 7 (keyOf 2048) }
    assert (decide (Encoding.MAX_SIGNED_ACTION_BYTES
      < (Encoding.Encodable.encode (T := SignedAction) bad).length)) "it is past the limit"
    let p := runtimeFold acceptAllCfg ⟨0, nonceWitnessGenesis⟩ [bad]
    assertEq (0 : Nat) p.idx "nothing is logged"
    assertEq (0 : Nat) (expectsNonce p.state 7) "the nonce is not consumed"
}

/-- Term-level API pins. -/
def apiPins : TestCase := {
  name := "BD.2a: API stability"
  body := do
    let _ : ∀ (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat) (st : SignedAction),
        runtimeStep cfg es idx st = .ok es' →
        widthGate st.action st.signer (es.withAdvancedEpoch idx) = true :=
      @widthGate_of_runtimeStep_ok
    let _ : ∀ (cfg : RuntimeConfig) (es : ExtendedState) (idx : Nat) (st : SignedAction),
        widthGate st.action st.signer (es.withAdvancedEpoch idx) = false →
        ∃ e, runtimeStep cfg es idx st = .error e := @runtimeStep_refused_of_width
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (st : SignedAction)
        (rest : List SignedAction),
        widthGate st.action st.signer (p.state.withAdvancedEpoch p.idx) = false →
        runtimeFold cfg p (st :: rest) = runtimeFold cfg p rest ∧
          runtimeFoldLogged cfg p (st :: rest) = runtimeFoldLogged cfg p rest :=
      @runtimeFold_skips_crossing
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (st : SignedAction)
        (rest : List SignedAction),
        st.sig.size = wireSignatureSize →
        Encoding.MAX_SIGNED_ACTION_BYTES
          < (Encoding.Encodable.encode (T := SignedAction) st).length →
        runtimeFold cfg p (st :: rest) = runtimeFold cfg p rest ∧
          runtimeFoldLogged cfg p (st :: rest) = runtimeFoldLogged cfg p rest :=
      @runtimeFold_skips_oversized
    let _ : ∀ {es : ExtendedState} {st : SignedAction} {idx : Nat},
        widthGate st.action st.signer (es.withAdvancedEpoch idx) = false →
        FaultProof.stepFunction es st idx = es := @FaultProof.stepFunction_of_crossing
    let _ : ∀ (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat) (st : SignedAction)
        (freeTier actionCost currentEpoch epochLength : Nat),
        (es.withAdvancedEpoch idx).budgetPolicy = .bounded freeTier actionCost currentEpoch epochLength →
        freeTier < 256 ^ 8 → BudgetsFit es.epochBudgets →
        runtimeStep cfg es idx st = .ok es' → BudgetsFit es'.epochBudgets :=
      @runtimeStep_budgetsFit
    let _ : ∀ (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat) (st : SignedAction),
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
