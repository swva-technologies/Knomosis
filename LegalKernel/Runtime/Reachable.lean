-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Runtime.Step
import LegalKernel.FaultProof.BoundsReachable
import LegalKernel.FaultProof.ProductionApply
import LegalKernel.Meta.Attributes

/-!
# LegalKernel.Runtime.Reachable — the runtime is the kernel's relation

Genesis Plan §4.7 to §4.9 (certified execution, reachability) and §8.7
(replay); remediation plan KR.3 and KR.4, statements approved in
`docs/planning/statements/sp2.md`.

* **KR.3.**  `runtimeStep_base_eq_apply_certified`: the kernel state a
  successful `runtimeStep` produces is `apply_certified` of the
  certificate its admissibility proof carries
  (`Authority.SignedAction.certify`, KR.1).  So the TCB's
  `apply_certified_eq_step_impl` and `impl_refines_spec` speak about
  the binary's own state function.
* **KR.4.**  `RuntimeReachable cfg p q`: zero or more successful
  `runtimeStep`s from replay point `p` to `q`.  It relates replay
  points, not bare states, because the step reads the log index.
  `runtime_trace_reachable` puts every fold of the runtime in it, and
  `admissibleReachable_of_runtimeReachable` carries every result
  stated over `FaultProof.AdmissibleReachable` that reads no budget
  field across to the runtime trace.

The budget leg is the only difference between the two relations:
`runtimeStep` advances the epoch (`budgetPolicy`) and consumes or
grants budget (`epochBudgets`), and `apply_bridge_admissible_with`
does neither.  `AgreeOffBudget` says two states agree on every other
field.  It is stated as an equation between the states with those two
fields reset, so a field added to `ExtendedState` is covered without
touching this module.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.FaultProof

/-! ## RX.3a: an accepted step is the adjudicated step -/

/-- **An accepted step is `stepFunction`**, the function the terminal
    step of a dispute adjudicates, epoch advance included.  Strategy:
    the gates choose between the production advance and a refusal
    (`apply_bridge_admissible_with_budget_eq`), and an accepted step
    was not refused. -/
@[api] theorem runtimeStep_ok_eq (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : SignedAction) (hok : runtimeStep cfg es idx st = .ok es') :
    es' = stepFunction es st idx := by
  obtain ⟨_, happ⟩ := (runtimeStep_ok_iff cfg es es' idx st).1 hok
  rw [apply_bridge_admissible_with_budget_eq] at happ
  split at happ
  · next hadm =>
    rw [stepFunction_of_width (widthGate_of_budgetGateAdmits hadm)]
    exact (Option.some.inj happ).symm
  · cases happ

/-- **The unchecked replay of a runtime log is the runtime's state**
    (RX.6).  Folding `stepFunction` over the entries the runtime
    accepted, with no admission check, reaches the state the runtime
    reached, so a dispute judges an entry against the state it was
    admitted in.  Strategy: induction on the submissions; an accepted
    one is a `stepFunction` step and a rejected one is not logged. -/
@[api] theorem stepReplay_runtimeFoldLogged (cfg : RuntimeConfig) (p : ReplayPoint)
    (l : List SignedAction) :
    stepReplay p.state p.idx (runtimeFoldLogged cfg p l) = (runtimeFold cfg p l).state := by
  induction l generalizing p with
  | nil => rfl
  | cons st rest ih =>
    simp only [runtimeFold, runtimeFoldLogged]
    split
    · next es' hok =>
      rw [stepReplay, ← runtimeStep_ok_eq cfg p.state es' p.idx st hok]
      exact ih ⟨p.idx + 1, es'⟩
    · exact ih p

/-! ## KR.3: a runtime step is a certified kernel step -/

/-- KR.3: the kernel state after a successful runtime step is the
    certified application of the step's transition at the
    epoch-advanced state.  Strategy: `runtimeStep_ok_iff` gives the
    admissibility proof and the budgeted apply; the budget leg leaves
    `.base` alone (`apply_bridge_admissible_with_budget_base_bridge_eq`),
    the bridge step's `.base` is `step_impl` of the transition
    (`apply_bridge_admissible_with_base`), and that is
    `apply_certified` by the TCB's `apply_certified_eq_step_impl`. -/
@[api] theorem runtimeStep_base_eq_apply_certified (cfg : RuntimeConfig)
    (es es' : ExtendedState) (idx : Nat) (st : SignedAction)
    (hok : runtimeStep cfg es idx st = .ok es') :
    ∃ h : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId
            (es.withAdvancedEpoch idx) st,
      es'.base = apply_certified (es.withAdvancedEpoch idx).base
                   (SignedAction.certify h) := by
  obtain ⟨h, happ⟩ := (runtimeStep_ok_iff cfg es es' idx st).1 hok
  refine ⟨h, ?_⟩
  have hbase := (apply_bridge_admissible_with_budget_base_bridge_eq _ _ _ _ _ _ h happ).1
  rw [hbase, apply_bridge_admissible_with_base, apply_certified_eq_step_impl]
  rfl

/-! ## Agreement off the budget fields -/

/-- `es` with its two budget fields reset to their defaults. -/
def offBudget (es : ExtendedState) : ExtendedState :=
  { es with epochBudgets := EpochBudgetState.empty, budgetPolicy := .bounded 0 1 0 0 }

/-- Two states agree on every field but `epochBudgets` and
    `budgetPolicy`. -/
def AgreeOffBudget (es es' : ExtendedState) : Prop :=
  offBudget es = offBudget es'

/-- `AgreeOffBudget` is reflexive. -/
@[api] theorem AgreeOffBudget.refl (es : ExtendedState) : AgreeOffBudget es es := rfl

/-- `AgreeOffBudget` is symmetric. -/
@[api] theorem AgreeOffBudget.symm {es es' : ExtendedState}
    (h : AgreeOffBudget es es') : AgreeOffBudget es' es := Eq.symm h

/-- `AgreeOffBudget` is transitive. -/
@[api] theorem AgreeOffBudget.trans {es₁ es₂ es₃ : ExtendedState}
    (h₁₂ : AgreeOffBudget es₁ es₂) (h₂₃ : AgreeOffBudget es₂ es₃) :
    AgreeOffBudget es₁ es₃ := Eq.trans h₁₂ h₂₃

/-- The epoch advance writes only `budgetPolicy`. -/
@[api] theorem agreeOffBudget_withAdvancedEpoch (es : ExtendedState)
    (idx : Nat) : AgreeOffBudget es (es.withAdvancedEpoch idx) := rfl

/-- Bridge admissibility reads no budget field.  Strategy: every
    conjunct reads a field `offBudget` keeps, so the predicate at `es`
    and at `offBudget es` unfold to the same proposition. -/
@[api] theorem bridgeAdmissibleWith_iff_offBudget
    (verify : PublicKey → ByteArray → Signature → Bool) (P : AuthorityPolicy)
    (d : ByteArray) (es : ExtendedState) (st : SignedAction) :
    BridgeAdmissibleWith verify P d es st ↔ BridgeAdmissibleWith verify P d (offBudget es) st :=
  Iff.rfl

/-- Bridge admissibility is the same at two states that agree off the
    budget fields. -/
@[api] theorem bridgeAdmissibleWith_congr_agreeOffBudget
    {verify : PublicKey → ByteArray → Signature → Bool} {P : AuthorityPolicy}
    {d : ByteArray} {es es' : ExtendedState} {st : SignedAction}
    (hagree : AgreeOffBudget es es') :
    BridgeAdmissibleWith verify P d es st ↔ BridgeAdmissibleWith verify P d es' st := by
  rw [bridgeAdmissibleWith_iff_offBudget, bridgeAdmissibleWith_iff_offBudget verify P d es',
    show offBudget es = offBudget es' from hagree]

/-- The unbudgeted bridge step commutes with resetting the budget
    fields: it reads no budget field and writes none.  Holds
    definitionally. -/
@[api] theorem offBudget_apply_bridge_admissible_with
    (verify : PublicKey → ByteArray → Signature → Bool) (P : AuthorityPolicy)
    (d : ByteArray) (es : ExtendedState) (st : SignedAction) (idx : Nat)
    (h : BridgeAdmissibleWith verify P d es st) :
    offBudget (apply_bridge_admissible_with verify P d es st idx h) =
      apply_bridge_admissible_with verify P d (offBudget es) st idx
        ((bridgeAdmissibleWith_iff_offBudget verify P d es st).1 h) := rfl

/-- The unbudgeted bridge step at equal states is equal, whatever the
    admissibility proofs. -/
@[api] theorem apply_bridge_admissible_with_congr_state
    {verify : PublicKey → ByteArray → Signature → Bool} {P : AuthorityPolicy}
    {d : ByteArray} {es es' : ExtendedState} {st : SignedAction} {idx : Nat}
    (heq : es = es')
    (h : BridgeAdmissibleWith verify P d es st) (h' : BridgeAdmissibleWith verify P d es' st) :
    apply_bridge_admissible_with verify P d es st idx h =
      apply_bridge_admissible_with verify P d es' st idx h' := by
  subst heq
  rfl

/-- The unbudgeted bridge step maps states that agree off the budget
    fields to states that agree off them.  Strategy: push `offBudget`
    through both steps, then the two inputs are equal and the
    admissibility proofs are irrelevant. -/
@[api] theorem apply_bridge_admissible_with_agreeOffBudget
    {verify : PublicKey → ByteArray → Signature → Bool} {P : AuthorityPolicy}
    {d : ByteArray} {es es' : ExtendedState} {st : SignedAction} (idx : Nat)
    (h : BridgeAdmissibleWith verify P d es st) (h' : BridgeAdmissibleWith verify P d es' st)
    (hagree : AgreeOffBudget es es') :
    AgreeOffBudget (apply_bridge_admissible_with verify P d es st idx h)
      (apply_bridge_admissible_with verify P d es' st idx h') := by
  unfold AgreeOffBudget
  rw [offBudget_apply_bridge_admissible_with, offBudget_apply_bridge_admissible_with]
  exact apply_bridge_admissible_with_congr_state hagree _ _

/-! ## KR.4: runtime reachability -/

/-- Zero or more successful runtime steps from replay point `p` to
    `q`.  A rejected submission is no step, as the runtime never logs
    it. -/
inductive RuntimeReachable (cfg : RuntimeConfig) : ReplayPoint → ReplayPoint → Prop
  /-- Zero steps. -/
  | refl (p : ReplayPoint) : RuntimeReachable cfg p p
  /-- One accepted step, then more. -/
  | step {p q : ReplayPoint} (st : SignedAction) (es' : ExtendedState)
      (hok : runtimeStep cfg p.state p.idx st = .ok es')
      (hnext : RuntimeReachable cfg ⟨p.idx + 1, es'⟩ q) :
      RuntimeReachable cfg p q

/-- Every fold of the runtime over a submission list is reachable from
    its starting point.  Strategy: induction on the submissions,
    generalising the starting point; an accepted submission is a
    `step`, a rejected one leaves the point where it was. -/
@[api] theorem runtime_trace_reachable (cfg : RuntimeConfig) (p : ReplayPoint)
    (log : List SignedAction) :
    RuntimeReachable cfg p (runtimeFold cfg p log) := by
  induction log generalizing p with
  | nil => exact .refl p
  | cons st rest ih =>
    simp only [runtimeFold]
    split
    · next es' hok => exact .step st es' hok (ih _)
    · exact ih p

/-- A successful runtime step agrees off the budget fields with the
    unbudgeted bridge step at the epoch-advanced state.  Strategy: the
    budget leg replaces only `epochBudgets`
    (`apply_bridge_admissible_with_budget_eq_with_epochBudgets`). -/
@[api] theorem runtimeStep_agreeOffBudget (cfg : RuntimeConfig)
    (es es' : ExtendedState) (idx : Nat) (st : SignedAction)
    (hok : runtimeStep cfg es idx st = .ok es') :
    ∃ h : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId
            (es.withAdvancedEpoch idx) st,
      AgreeOffBudget es'
        (apply_bridge_admissible_with cfg.verify cfg.policy cfg.deploymentId
          (es.withAdvancedEpoch idx) st idx h) := by
  obtain ⟨h, happ⟩ := (runtimeStep_ok_iff cfg es es' idx st).1 hok
  refine ⟨h, ?_⟩
  have heq := apply_bridge_admissible_with_budget_eq_with_epochBudgets _ _ _ _ _ _ h happ
  unfold AgreeOffBudget
  rw [heq]
  rfl

/-- Every runtime trace is shadowed by an admissible trace that agrees
    with it off the budget fields, from any start that agrees with the
    trace's.  Strategy: induction on the runtime trace; each runtime
    step is admissible at the shadow state (admissibility reads no
    budget field), and the shadow's unbudgeted step agrees with the
    runtime's budgeted one. -/
@[api] theorem admissibleReachable_of_runtimeReachable_from (cfg : RuntimeConfig)
    {p q : ReplayPoint} (h : RuntimeReachable cfg p q) :
    ∀ a : ExtendedState, AgreeOffBudget a p.state →
      ∃ es, AdmissibleReachable cfg.verify cfg.policy cfg.deploymentId a es ∧
        AgreeOffBudget es q.state := by
  induction h with
  | refl p => exact fun a ha => ⟨a, .refl a, ha⟩
  | @step p q st es' hok _ ih =>
    intro a ha
    obtain ⟨hEff, hagree⟩ := runtimeStep_agreeOffBudget cfg p.state es' p.idx st hok
    have haEff : AgreeOffBudget a (p.state.withAdvancedEpoch p.idx) :=
      ha.trans (agreeOffBudget_withAdvancedEpoch p.state p.idx)
    have hA : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId a st :=
      (bridgeAdmissibleWith_congr_agreeOffBudget haEff).2 hEff
    have hnextAgree :
        AgreeOffBudget
          (apply_bridge_admissible_with cfg.verify cfg.policy cfg.deploymentId a st p.idx hA)
          es' :=
      (apply_bridge_admissible_with_agreeOffBudget p.idx hA hEff haEff).trans hagree.symm
    obtain ⟨es, hreach, hfin⟩ := ih _ hnextAgree
    exact ⟨es, .step st p.idx hA hreach, hfin⟩

/-- KR.4: the runtime's reachability lands, off the budget fields, on
    the admissible reachability every bridge invariant is stated over. -/
@[api] theorem admissibleReachable_of_runtimeReachable (cfg : RuntimeConfig)
    (p q : ReplayPoint) (h : RuntimeReachable cfg p q) :
    ∃ es, AdmissibleReachable cfg.verify cfg.policy cfg.deploymentId p.state es ∧
      AgreeOffBudget es q.state :=
  admissibleReachable_of_runtimeReachable_from cfg h p.state (.refl _)

/-! ## KR.3, along a trace: the runtime's kernel states are `Reachable` -/

/-- Every kernel state along a runtime trace is reachable, in the TCB's
    sense, from the trace's first kernel state.  Strategy: induction on
    the trace; each runtime step's `.base` is `step_impl` of a
    transition whose precondition the admissibility proof carries
    (KR.3), so it extends the TCB's `Reachable` by one `step`, and the
    epoch advance leaves `.base` alone. -/
@[api] theorem reachable_base_of_runtimeReachable (cfg : RuntimeConfig)
    {p q : ReplayPoint} (h : RuntimeReachable cfg p q) :
    Reachable p.state.base q.state.base := by
  induction h with
  | refl p => exact Reachable.base
  | @step p q st es' hok _ ih =>
    obtain ⟨hA, hbase⟩ := runtimeStep_base_eq_apply_certified cfg p.state es' p.idx st hok
    have hstep : Reachable p.state.base es'.base := by
      rw [hbase, apply_certified_eq_step_impl]
      exact Reachable.step _ _ Reachable.base (SignedAction.certify hA).cert.proof
    exact Reachable.trans hstep ih

/-! ## KR.5: an invariant lifted to the runtime trace -/

/-- KR.5: every balance stays under the amount ceiling along any
    runtime trace from a bounded start.  Strategy: the runtime trace is
    shadowed by an admissible trace that agrees with it off the budget
    fields (KR.4), the bound holds along that one
    (`balancesBounded_of_admissibleReachable`, by
    `balancesBounded_apply_impl` per step), and it reads only `.base`,
    which the agreement fixes. -/
@[api] theorem balancesBounded_of_runtimeReachable (cfg : RuntimeConfig)
    (p q : ReplayPoint) (hb : BalancesBounded p.state)
    (h : RuntimeReachable cfg p q) :
    BalancesBounded q.state := by
  obtain ⟨es, hreach, hagree⟩ := admissibleReachable_of_runtimeReachable cfg p q h
  have hbase : (offBudget es).base = (offBudget q.state).base :=
    congrArg ExtendedState.base hagree
  change es.base = q.state.base at hbase
  intro r a
  rw [← hbase]
  exact balancesBounded_of_admissibleReachable hb hreach r a

end Runtime
end LegalKernel
