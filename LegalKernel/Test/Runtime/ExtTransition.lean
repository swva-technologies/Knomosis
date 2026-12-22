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
# Tests for `LegalKernel.Runtime.ExtTransition` (remediation plan KR.6)

* The runtime's transition admits actor `7`'s first freeze and refuses
  a replay of it; a refused step leaves the state alone, and an admitted
  one equals `runtimeStep`'s result on the fields it writes.
* API pins with full type ascriptions.
-/

namespace LegalKernel.Test.Runtime
namespace ExtTransitionTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Meta.Witnesses (acceptAllCfg nonceWitnessGenesis freezeAt)

/-- Whether `t`'s precondition holds at `es`, by its own decision
    procedure. -/
def admits (t : ExtTransition) (es : ExtendedState) : Bool :=
  @decide (t.pre es) (t.decPre es)

/-- The runtime's transition is guarded by admissibility. -/
def guarded : TestCase := {
  name := "KR.6: the runtime transition admits a fresh action and refuses its replay"
  body := do
    let t := runtimeTransition acceptAllCfg 0 (freezeAt 0)
    assert (admits t nonceWitnessGenesis) "the first freeze is admitted"
    let es1 := ext_step_impl nonceWitnessGenesis t
    assertEq (1 : Nat) (expectsNonce es1 7) "the step advanced actor 7's nonce"
    assert (!admits (runtimeTransition acceptAllCfg 1 (freezeAt 0)) es1)
      "the replay is refused"
    let es2 := ext_step_impl es1 (runtimeTransition acceptAllCfg 1 (freezeAt 0))
    assertEq (1 : Nat) (expectsNonce es2 7) "a refused step changes nothing"
    match runtimeStep acceptAllCfg nonceWitnessGenesis 0 (freezeAt 0) with
    | .ok es' =>
      assertEq (expectsNonce es' 7) (expectsNonce es1 7) "the nonce agrees with runtimeStep"
    | .error _ => assert false "runtimeStep accepts the first freeze"
}

/-- Term-level API pins. -/
def apiPins : TestCase := {
  name := "KR.6: API stability"
  body := do
    let _ : ∀ (es : ExtendedState) (t : ExtTransition), ¬ t.pre es →
        ext_step_impl es t = es := @ext_impl_noop_if_not_pre
    let _ : ∀ (es : ExtendedState) (t : ExtTransition), t.pre es →
        ext_step_impl es t = t.apply_impl es := @ext_impl_refines_spec
    let _ : ∀ (T : ExtTransition → Prop) (I : ExtendedState → Prop) (es0 : ExtendedState),
        I es0 → (∀ es t, T t → I es → t.pre es → I (ext_step_impl es t)) →
        ∀ es, ExtReachable T es0 es → I es := @ext_invariant_preservation
    let _ : ∀ (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat) (st : SignedAction),
        runtimeStep cfg es idx st = .ok es' →
        ∃ t : ExtTransition, t.pre (cfg.effectiveState es idx) ∧
          es' = ext_step_impl (cfg.effectiveState es idx) t := @runtimeStep_ext
    let _ : ∀ (cfg : RuntimeConfig) (idx : Nat) (st : SignedAction) (es : ExtendedState),
        FaultProof.BalancesBounded es → (runtimeTransition cfg idx st).pre es →
        FaultProof.BalancesBounded (ext_step_impl es (runtimeTransition cfg idx st)) :=
      @balancesBounded_runtimeTransition
    pure ()
}

/-- All `ExtTransition` tests. -/
def tests : List TestCase := [guarded, apiPins]

end ExtTransitionTests
end LegalKernel.Test.Runtime
