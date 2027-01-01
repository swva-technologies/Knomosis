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
# Tests for `LegalKernel.Runtime.Reachable` (remediation plan KR.1, KR.3 to KR.5)

* KR.1/KR.3: on an accepted transfer, the certificate's transition is
  the one the step runs, and the runtime's kernel state is
  `apply_certified` of it.
* KR.4: a budgeted step (which consumes budget) differs from the unbudgeted bridge step, and agrees with
  it once both budget fields are reset.
* API pins with full type ascriptions.
-/

namespace LegalKernel.Test.Runtime
namespace ReachableTests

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

/-- KR.1/KR.3 on the fixture transfer. -/
def certifiedTransfer : TestCase := {
  name := "KR.1/KR.3: a runtime step's kernel state is apply_certified of its certificate"
  body := do
    let st := mkSignedAction (.transfer 1 10 20 5) 10 es0
    let c := cfg
    match runtimeStep c es0 0 st with
    | .error e => throw <| IO.userError s!"transfer rejected: {repr e}"
    | .ok es' =>
      if h : BridgeAdmissibleWith c.verify c.policy c.deploymentId es0 st then
        let ct := LedgerAction.certify h
        assertEq (hashEncodable (apply_certified es0.base ct)).toList
          (hashEncodable es'.base).toList "base = apply_certified (certify h)"
        assertEq (hashEncodable (ct.t.apply_impl es0.base)).toList
          (hashEncodable ((Action.toTransition st.action st.signer).apply_impl es0.base)).toList
          "the certificate carries the action's own transition"
        assertThat ((hashEncodable es'.base).toList != (hashEncodable es0.base).toList)
          "control: the transfer moved a balance"
      else
        throw <| IO.userError "BUG: an accepted step was not admissible at its state"
}

/-- KR.4: the budget leg is the only difference from the unbudgeted
    step. -/
def budgetLegOnly : TestCase := {
  name := "KR.4: a budgeted step agrees with the unbudgeted step off the budgets"
  body := do
    let st := mkSignedAction (.transfer 1 10 20 1) 10 es0
    let c := cfg
    match runtimeStep c es0 1 st with
    | .error e => throw <| IO.userError s!"transfer rejected: {repr e}"
    | .ok es' =>
      if h : BridgeAdmissibleWith c.verify c.policy c.deploymentId es0 st then
        let unbudgeted := apply_bridge_admissible_with c.verify c.policy c.deploymentId es0 st 1 h
        assertThat ((hashEncodable es').toList != (hashEncodable unbudgeted).toList)
          "control: the budget leg changed budgets"
        assertEq (hashEncodable (offBudget es')).toList (hashEncodable (offBudget unbudgeted)).toList
          "AgreeOffBudget es' (apply_bridge_admissible_with es0 st)"
      else
        throw <| IO.userError "BUG: an accepted step was not admissible at its state"
}

/-- Term-level API pins. -/
def apiPins : TestCase := {
  name := "RX.3a/KR.1/KR.3/KR.4/KR.5: API stability"
  body := do
    let _ : ∀ (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat) (st : LedgerAction),
        runtimeStep cfg es idx st = .ok es' → es' = FaultProof.stepFunction es st idx :=
      @runtimeStep_ok_eq
    let _ : ∀ {verify : PublicKey → ByteArray → Signature → Bool} {P : AuthorityPolicy}
        {d : ByteArray} {es : ExtendedState} {st : LedgerAction},
        BridgeAdmissibleWith verify P d es st → CertifiedTransition es.base :=
      @LedgerAction.certify
    let _ : ∀ {verify : PublicKey → ByteArray → Signature → Bool} {P : AuthorityPolicy}
        {d : ByteArray} {es : ExtendedState} {st : LedgerAction}
        (h : BridgeAdmissibleWith verify P d es st),
        (LedgerAction.certify h).t = Action.toTransition st.action st.signer :=
      @LedgerAction.certify_t
    let _ : ∀ {verify : PublicKey → ByteArray → Signature → Bool} {P : AuthorityPolicy}
        {d : ByteArray} {es es' : ExtendedState} {st : LedgerAction} {idx : Nat}
        {h : BridgeAdmissibleWith verify P d es st},
        apply_bridge_admissible_with_budget verify P d es st idx h = some es' →
        es' = { apply_bridge_admissible_with verify P d es st idx h with
                  budgets := es'.budgets
                  governance := es'.governance, swaps := es'.swaps, deals := es'.deals
                  laws := es'.laws } :=
      @apply_bridge_admissible_with_budget_eq_with_budgets
    let _ : ∀ (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat) (st : LedgerAction),
        runtimeStep cfg es idx st = .ok es' →
        ∃ h : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId
                es st,
          es'.base = apply_certified es.base
                       (LedgerAction.certify h) :=
      @runtimeStep_base_eq_apply_certified
    let _ : ExtendedState → ExtendedState := @offBudget
    let _ : ExtendedState → ExtendedState → Prop := @AgreeOffBudget
    let _ : ∀ (es : ExtendedState), AgreeOffBudget es es := @AgreeOffBudget.refl
    let _ : ∀ {es es' : ExtendedState}, AgreeOffBudget es es' → AgreeOffBudget es' es :=
      @AgreeOffBudget.symm
    let _ : ∀ {es₁ es₂ es₃ : ExtendedState}, AgreeOffBudget es₁ es₂ →
        AgreeOffBudget es₂ es₃ → AgreeOffBudget es₁ es₃ := @AgreeOffBudget.trans
    let _ : ∀ (verify : PublicKey → ByteArray → Signature → Bool) (P : AuthorityPolicy)
        (d : ByteArray) (es : ExtendedState) (st : LedgerAction),
        BridgeAdmissibleWith verify P d es st ↔
          BridgeAdmissibleWith verify P d (offBudget es) st :=
      @bridgeAdmissibleWith_iff_offBudget
    let _ : ∀ {verify : PublicKey → ByteArray → Signature → Bool} {P : AuthorityPolicy}
        {d : ByteArray} {es es' : ExtendedState} {st : LedgerAction},
        AgreeOffBudget es es' →
        (BridgeAdmissibleWith verify P d es st ↔ BridgeAdmissibleWith verify P d es' st) :=
      @bridgeAdmissibleWith_congr_agreeOffBudget
    let _ : ∀ (verify : PublicKey → ByteArray → Signature → Bool) (P : AuthorityPolicy)
        (d : ByteArray) (es : ExtendedState) (st : LedgerAction) (idx : Nat)
        (h : BridgeAdmissibleWith verify P d es st),
        offBudget (apply_bridge_admissible_with verify P d es st idx h) =
          apply_bridge_admissible_with verify P d (offBudget es) st idx
            ((bridgeAdmissibleWith_iff_offBudget verify P d es st).1 h) :=
      @offBudget_apply_bridge_admissible_with
    let _ : ∀ {verify : PublicKey → ByteArray → Signature → Bool} {P : AuthorityPolicy}
        {d : ByteArray} {es es' : ExtendedState} {st : LedgerAction} {idx : Nat},
        es = es' → ∀ (h : BridgeAdmissibleWith verify P d es st)
          (h' : BridgeAdmissibleWith verify P d es' st),
        apply_bridge_admissible_with verify P d es st idx h =
          apply_bridge_admissible_with verify P d es' st idx h' :=
      @apply_bridge_admissible_with_congr_state
    let _ : ∀ {verify : PublicKey → ByteArray → Signature → Bool} {P : AuthorityPolicy}
        {d : ByteArray} {es es' : ExtendedState} {st : LedgerAction} (idx : Nat)
        (h : BridgeAdmissibleWith verify P d es st) (h' : BridgeAdmissibleWith verify P d es' st),
        AgreeOffBudget es es' →
        AgreeOffBudget (apply_bridge_admissible_with verify P d es st idx h)
          (apply_bridge_admissible_with verify P d es' st idx h') :=
      @apply_bridge_admissible_with_agreeOffBudget
    let _ : RuntimeConfig → ReplayPoint → ReplayPoint → Prop := @RuntimeReachable
    let _ : ∀ (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction)),
        RuntimeReachable cfg p (runtimeFold cfg p log) := @runtime_trace_reachable
    let _ : ∀ (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat) (st : LedgerAction),
        runtimeStep cfg es idx st = .ok es' →
        ∃ h : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId
                es st,
          AgreeOffBudget es'
            (apply_bridge_admissible_with cfg.verify cfg.policy cfg.deploymentId
              es st idx h) :=
      @runtimeStep_agreeOffBudget
    let _ : ∀ (cfg : RuntimeConfig) {p q : ReplayPoint}, RuntimeReachable cfg p q →
        ∀ a : ExtendedState, AgreeOffBudget a p.state →
          ∃ es, FaultProof.AdmissibleReachable cfg.verify cfg.policy cfg.deploymentId a es ∧
            AgreeOffBudget es q.state :=
      @admissibleReachable_of_runtimeReachable_from
    let _ : ∀ (cfg : RuntimeConfig) (p q : ReplayPoint), RuntimeReachable cfg p q →
        ∃ es, FaultProof.AdmissibleReachable cfg.verify cfg.policy cfg.deploymentId p.state es ∧
          AgreeOffBudget es q.state :=
      @admissibleReachable_of_runtimeReachable
    let _ : ∀ (cfg : RuntimeConfig) {p q : ReplayPoint}, RuntimeReachable cfg p q →
        Reachable p.state.base q.state.base := @reachable_base_of_runtimeReachable
    let _ : ∀ (cfg : RuntimeConfig) (p q : ReplayPoint), FaultProof.BalancesBounded p.state →
        RuntimeReachable cfg p q → FaultProof.BalancesBounded q.state :=
      @balancesBounded_of_runtimeReachable
    pure ()
}

/-- All tests in this suite. -/
def tests : List TestCase :=
  [ certifiedTransfer, budgetLegOnly, apiPins ]

end ReachableTests
end LegalKernel.Test.Runtime
