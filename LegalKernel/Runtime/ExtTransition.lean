-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Runtime.Reachable
import LegalKernel.Meta.Attributes

/-!
# LegalKernel.Runtime.ExtTransition — the kernel's shape over `ExtendedState`

Genesis Plan §4.6 to §4.10 (refinement, no silent illegality,
invariant preservation), lifted from `State` to `ExtendedState`;
remediation plan KR.6, statements in `docs/planning/statements/sp2.md`.

The TCB's theorems (`impl_refines_spec`, `impl_noop_if_not_pre`,
`invariant_preservation`) are small by design: they speak about
`Transition`, which reads and writes the kernel `State` only.  The
binary's step moves the whole `ExtendedState` (nonces, registry,
bridge ledger, budgets).  `ExtTransition` is a transition of the same
shape over `ExtendedState`, and this module proves the same three
theorems for it, generically.  `runtimeStep_ext` then shows every
successful runtime step is one guarded `ExtTransition` step at the
epoch-advanced state, whose precondition is the step's admissibility
(`runtimeTransition`): no `ExtendedState` change happens without an
admissibility proof term.

`ExtReachable T es0` ranges over a set `T` of transitions, as
`ReachableViaLaws` does for `State`.  Over every transition no
invariant other than a trivial one is preserved (an `ExtTransition`
may write anything), so the set is what lets a real invariant through:
the runtime's own transitions preserve `BalancesBounded`
(`balancesBounded_runtimeTransition`).

This module is not part of the trusted computing base; `Kernel.lean`
is untouched.
-/

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.FaultProof

/-- A transition over `ExtendedState`, with the kernel `Transition`'s
    shape: a decidable precondition and an executable effect. -/
structure ExtTransition where
  /-- The precondition. -/
  pre        : ExtendedState → Prop
  /-- Its decision procedure. -/
  decPre     : DecidablePred pre
  /-- The effect, applied only when `pre` holds. -/
  apply_impl : ExtendedState → ExtendedState

/-- The executable step: the effect when the precondition holds, the
    identity otherwise. -/
def ext_step_impl (es : ExtendedState) (t : ExtTransition) : ExtendedState :=
  haveI := t.decPre
  if t.pre es then t.apply_impl es else es

/-- No silent illegality: a step whose precondition fails changes
    nothing. -/
@[headline "KR.6" "No silent illegality over the extended state"]
theorem ext_impl_noop_if_not_pre (es : ExtendedState) (t : ExtTransition)
    (h : ¬ t.pre es) : ext_step_impl es t = es := by
  unfold ext_step_impl
  exact if_neg h

/-- Refinement: a step whose precondition holds is the effect. -/
@[headline "KR.6" "Refinement over the extended state"]
theorem ext_impl_refines_spec (es : ExtendedState) (t : ExtTransition)
    (h : t.pre es) : ext_step_impl es t = t.apply_impl es := by
  unfold ext_step_impl
  exact if_pos h

/-- The states reachable from `es0` by guarded steps of transitions in
    `T`. -/
inductive ExtReachable (T : ExtTransition → Prop) (es0 : ExtendedState) :
    ExtendedState → Prop
  /-- The start is reachable. -/
  | refl : ExtReachable T es0 es0
  /-- A guarded step of a transition in `T` from a reachable state. -/
  | step (es : ExtendedState) (t : ExtTransition) (htT : T t)
      (hreach : ExtReachable T es0 es) (hpre : t.pre es) :
      ExtReachable T es0 (ext_step_impl es t)

/-- Invariant preservation: an invariant that holds at the start and
    survives every guarded step of a transition in `T` holds on every
    state reachable through `T`.  Strategy: induction on the trace. -/
@[headline "KR.6" "Invariant preservation over the extended state"]
theorem ext_invariant_preservation (T : ExtTransition → Prop)
    (I : ExtendedState → Prop) (es0 : ExtendedState) (h_init : I es0)
    (h_step : ∀ es t, T t → I es → t.pre es → I (ext_step_impl es t)) :
    ∀ es, ExtReachable T es0 es → I es := by
  intro es h
  induction h with
  | refl => exact h_init
  | step es t htT _ hpre ih => exact h_step es t htT ih hpre

/-- The runtime's transition for one signed action at one log index:
    admissible, and the budget leg accepts it; the effect is the
    budgeted apply. -/
def runtimeTransition (cfg : RuntimeConfig) (idx : Nat) (st : SignedAction) :
    ExtTransition where
  pre e := ∃ h : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId e st,
    (apply_bridge_admissible_with_budget cfg.verify cfg.policy cfg.deploymentId
      e st idx h cfg.pricing).isSome = true
  decPre e :=
    if h : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId e st then
      decidable_of_iff ((apply_bridge_admissible_with_budget cfg.verify cfg.policy
          cfg.deploymentId e st idx h cfg.pricing).isSome = true)
        ⟨fun hs => ⟨h, hs⟩, fun ⟨_, hs⟩ => hs⟩
    else isFalse fun ⟨h', _⟩ => h h'
  apply_impl e :=
    if h : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId e st then
      (apply_bridge_admissible_with_budget cfg.verify cfg.policy cfg.deploymentId
        e st idx h cfg.pricing).getD e
    else e

/-- Every successful runtime step is one guarded `ExtTransition` step at
    the epoch-advanced state, and its precondition holds there.
    Strategy: the runtime's own transition; `runtimeStep_ok_iff` gives
    the admissibility proof and the budgeted result. -/
@[headline "KR.6" "Every runtime step is a guarded extended transition"]
theorem runtimeStep_ext (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat)
    (st : SignedAction) (hok : runtimeStep cfg es idx st = .ok es') :
    ∃ t : ExtTransition, t.pre (cfg.effectiveState es idx) ∧
      es' = ext_step_impl (cfg.effectiveState es idx) t := by
  obtain ⟨h, happ⟩ := (runtimeStep_ok_iff cfg es es' idx st).1 hok
  have hpre : (runtimeTransition cfg idx st).pre (cfg.effectiveState es idx) :=
    ⟨h, by rw [happ]; rfl⟩
  refine ⟨runtimeTransition cfg idx st, hpre, ?_⟩
  rw [ext_impl_refines_spec _ _ hpre]
  show es' = if h : _ then _ else _
  rw [dif_pos h, happ]
  rfl

/-- The runtime's transitions preserve the amount bound.  Strategy: the
    budgeted apply differs from the unbudgeted one in `epochBudgets`
    only, and the unbudgeted one keeps the bound
    (`balancesBounded_admissible_step`). -/
@[api] theorem balancesBounded_runtimeTransition (cfg : RuntimeConfig) (idx : Nat)
    (st : SignedAction) (es : ExtendedState) (hb : BalancesBounded es)
    (hpre : (runtimeTransition cfg idx st).pre es) :
    BalancesBounded (ext_step_impl es (runtimeTransition cfg idx st)) := by
  rw [ext_impl_refines_spec _ _ hpre]
  obtain ⟨h, hs⟩ := hpre
  show BalancesBounded (if h : _ then _ else _)
  rw [dif_pos h]
  cases hres : apply_bridge_admissible_with_budget cfg.verify cfg.policy
      cfg.deploymentId es st idx h cfg.pricing with
  | none => rw [hres] at hs; exact absurd hs (by decide)
  | some es' =>
    have heq := apply_bridge_admissible_with_budget_eq_with_epochBudgets _ _ _ _ _ _ h hres
    show BalancesBounded es'
    intro r a
    rw [heq]
    exact balancesBounded_admissible_step (idx := idx) h hb r a

end Runtime
end LegalKernel
