-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.SignedAction
import LegalKernel.Bridge.Admissible

/-!
# LegalKernel.Runtime.Decide — admission is decidable

Genesis Plan §8.2.  The `Decidable` instances for `AdmissibleWith`,
`Admissible` and `BridgeAdmissibleWith` that the runtime step
(`Runtime.Step.runtimeStep`) and the replay tool decide admission with.
Every clause is decidable: the policy's `decAuth`, the nonce match,
signer registration, signature verification (`verify` is
`Bool`-valued) and the kernel precondition.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Encoding

/-! ## The admissibility-checking helper

To replay each log entry, we need to verify that its `SignedAction`
is admissible at the current replay state under the deployment's
`AuthorityPolicy`.  We use Lean's `Decidable` machinery: every
clause of `Admissible` is decidable (the policy's `decAuth`, the
nonce match, signer registration, signature verification, kernel
precondition), so the whole predicate is decidable. -/

/-- Decidability of the registration-and-verify clause: there
    exists a public key `pk` such that the registry maps `signer`
    to `pk` and `verify pk msg sig = true`.  This is the
    "registration ∧ signature" part of `AdmissibleWith`.

    Audit-3.3: parameterised over the verifier function so
    `mockVerify` (test) and the production `Verify` resolve via the
    same instance shape. -/
instance AdmissibleWith.decRegisteredAndSigned
    (verify : PublicKey → ByteArray → Signature → Bool)
    (d : ByteArray) (es : ExtendedState) (st : SignedAction) :
    Decidable (∃ pk, es.registry[st.signer]? = some pk ∧
                      verify pk (signingInput st.action st.signer st.nonce d) st.sig = true) := by
  -- Generalise the lookup result so we can refine on it.
  generalize hLookup : es.registry[st.signer]? = lookupResult
  cases lookupResult with
  | none =>
    apply isFalse
    intro ⟨_, hReg, _⟩
    -- hReg : none = some _ which is impossible.
    exact (Option.some_ne_none _ hReg.symm).elim
  | some pk =>
    by_cases hver :
        verify pk (signingInput st.action st.signer st.nonce d) st.sig = true
    · exact isTrue ⟨pk, rfl, hver⟩
    · apply isFalse
      intro ⟨pk', hReg, hver'⟩
      have heq := Option.some.inj hReg
      rw [← heq] at hver'
      exact hver hver'

/-- Audit-3.3: decidability of the parameterised admissibility
    predicate.  Built from the decidability of each conjunct:
    `P.authorized` (via `P.decAuth`), nonce equality (Nat),
    signer registration + signature (the `verify` is `Bool`-valued,
    so the existential decides via `decide` on the registry lookup),
    and the kernel precondition. -/
instance AdmissibleWith.decidable
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray)
    (es : ExtendedState) (st : SignedAction) :
    Decidable (AdmissibleWith verify P d es st) := by
  unfold AdmissibleWith
  haveI := P.decAuth st.signer st.action
  haveI := (Action.toTransition st.action st.signer).decPre es.base
  haveI := AdmissibleWith.decRegisteredAndSigned verify d es st
  exact inferInstance

/-- Decidability of the §8.2 `Admissible` predicate.  Audit-3.3:
    derived from the parameterised `AdmissibleWith.decidable`
    instance specialised to `Verify` and the empty deploymentId. -/
instance Admissible.decidable
    (P : AuthorityPolicy) (es : ExtendedState) (st : SignedAction) :
    Decidable (Admissible P es st) :=
  AdmissibleWith.decidable Verify P ByteArray.empty es st

/-! ## Decidability of `BridgeAdmissibleWith` (RB.1 — bridge-aware
    runtime admission gate)

The runtime's `processSignedActionWith` / `processPure` /
`replayStepWith` entry points dispatch on `BridgeAdmissibleWith`
via Lean's `if h : ... then ... else ...` syntax, which requires a
`Decidable` instance.  Lives here (alongside `AdmissibleWith.decidable`
rather than in `Bridge/Admissible.lean` where the predicate is
defined) because the decidability proof depends on
`AdmissibleWith.decidable` — moving the dependency back into the
Bridge layer would invert the project's "decidability ships with
the consumer" convention.

Each of the three bridge-specific conjuncts (deposit-id freshness,
registration freshness, bridge-only signer) decomposes on `Action`-
constructor case analysis.  The `generalize` step is essential:
without it, `cases` on `st.action` substitutes the constructor into
the goal but leaves the universally-quantified equality hypothesis
in the `intro`-introduced subterm referring to the original
`st.action`, breaking unification on the deposit / registerIdentity
branches. -/

open LegalKernel.Bridge

/-- RB.1.a — Decidable instance for the deposit-id-freshness
    obligation (`BridgeAdmissibleWith` conjunct 6).  Reduces to
    `Decidable (bridge.consumed.contains depositId = false)` when
    the action is a `deposit`, and to `Decidable True` for every
    other constructor (the universally-quantified premise is
    structurally impossible). -/
instance BridgeAdmissibleWith.dec_depositIdFresh
    (es : ExtendedState) (st : SignedAction) :
    Decidable
      (∀ r recipient amount depositId,
         st.action = .deposit r recipient amount depositId →
         es.bridge.consumed.contains depositId = false) := by
  generalize _h_eq : st.action = a
  cases a with
  | deposit r recipient amount depositId =>
    by_cases hcon : es.bridge.consumed.contains depositId = false
    · apply isTrue
      intro _ _ _ _ heq
      injection heq with _ _ _ hd
      subst hd
      exact hcon
    · apply isFalse
      intro h
      exact hcon (h r recipient amount depositId rfl)
  | _ => apply isTrue; intro _ _ _ _ heq; cases heq

/-- RB.1.a' — Decidable instance for the depositWithFee-id-freshness
    obligation (`BridgeAdmissibleWith` conjunct 6b).  Mirror of
    `dec_depositIdFresh` for the Workstream-GP `.depositWithFee`
    constructor: reduces to `Decidable (bridge.consumed.contains
    depositId = false)` when the action is `.depositWithFee`, and
    to `Decidable True` for every other constructor. -/
instance BridgeAdmissibleWith.dec_depositWithFeeIdFresh
    (es : ExtendedState) (st : SignedAction) :
    Decidable
      (∀ r recipient poolActor userAmount poolAmount budgetGrant depositId
          seedAmount,
         st.action = .depositWithFee r recipient poolActor userAmount poolAmount
                       budgetGrant depositId seedAmount →
         es.bridge.consumed.contains depositId = false) := by
  generalize _h_eq : st.action = a
  cases a with
  | depositWithFee r recipient poolActor userAmount poolAmount budgetGrant
      depositId seedAmount =>
    by_cases hcon : es.bridge.consumed.contains depositId = false
    · apply isTrue
      intro _ _ _ _ _ _ _ _ heq
      injection heq with _ _ _ _ _ _ hd _
      subst hd
      exact hcon
    · apply isFalse
      intro h
      exact hcon (h r recipient poolActor userAmount poolAmount budgetGrant
        depositId seedAmount rfl)
  | _ => apply isTrue; intro _ _ _ _ _ _ _ _ heq; cases heq

/-- RB.1.b — Decidable instance for the registration-freshness
    obligation (`BridgeAdmissibleWith` conjunct 7).  Reduces to
    `Decidable (registry[actor]? = none)` when the action is a
    `registerIdentity`, and to `Decidable True` for every other
    constructor.  Same `generalize` rationale as conjunct 6. -/
instance BridgeAdmissibleWith.dec_registrationFresh
    (es : ExtendedState) (st : SignedAction) :
    Decidable
      (∀ actor pk,
         st.action = .registerIdentity actor pk →
         es.registry[actor]? = none) := by
  generalize _h_eq : st.action = a
  cases a with
  | registerIdentity actor pk =>
    by_cases hcon : es.registry[actor]? = none
    · apply isTrue
      intro _ _ heq
      injection heq with hactor _
      subst hactor
      exact hcon
    · apply isFalse
      intro h
      exact hcon (h actor pk rfl)
  | _ => apply isTrue; intro _ _ heq; cases heq

/-- RB.1.d — Decidable instance for the GP.11.10 reclamation
    obligation (`BridgeAdmissibleWith` conjunct 9).  Reduces to the
    decidable conjunction "threaded actors are the canonical reserved
    slots ∧ the L2 `ammDisabled` mirror is set" when the action is a
    `.reclaimAmmReserves`, and to `Decidable True` for every other
    constructor.  Same `generalize` rationale as conjunct 6. -/
instance BridgeAdmissibleWith.dec_reclaimGate
    (es : ExtendedState) (st : SignedAction) :
    Decidable
      (∀ r amount reserveActor poolActor,
         st.action = .reclaimAmmReserves r amount reserveActor poolActor →
         reserveActor = ammReserveActor ∧ poolActor = gasPoolActor ∧
         es.bridge.ammDisabled = true) := by
  generalize _h_eq : st.action = a
  cases a with
  | reclaimAmmReserves r amount reserveActor poolActor =>
    by_cases hcon : reserveActor = ammReserveActor ∧ poolActor = gasPoolActor ∧
        es.bridge.ammDisabled = true
    · apply isTrue
      intro _ _ _ _ heq
      injection heq with _ _ hra hpa
      subst hra
      subst hpa
      exact hcon
    · apply isFalse
      intro h
      exact hcon (h r amount reserveActor poolActor rfl)
  | _ => apply isTrue; intro _ _ _ _ heq; cases heq

/-- Decidable instance for the Workstream-AX kill-switch halt
    (`BridgeAdmissibleWith` conjunct 10).  Reduces to the decidable
    Bool equality "the L2 `ammDisabled` mirror is unset" when the
    action is a `.reserveSwap`, and to `Decidable True` for every
    other constructor.  Same `generalize` rationale as conjunct 6. -/
instance BridgeAdmissibleWith.dec_reserveSwapGate
    (es : ExtendedState) (st : SignedAction) :
    Decidable
      (∀ fromResource toResource user amountIn minAmountOut reserveActor,
         st.action = .reserveSwap fromResource toResource user amountIn
                       minAmountOut reserveActor →
         es.bridge.ammDisabled = false) := by
  generalize _h_eq : st.action = a
  cases a with
  | reserveSwap fr tr user amountIn minAmountOut reserveActor =>
    by_cases hcon : es.bridge.ammDisabled = false
    · apply isTrue
      intro _ _ _ _ _ _ _
      exact hcon
    · apply isFalse
      intro h
      exact hcon (h fr tr user amountIn minAmountOut reserveActor rfl)
  | _ => apply isTrue; intro _ _ _ _ _ _ heq; cases heq

/-- RB.1.c — Umbrella `Decidable` instance for `BridgeAdmissibleWith`.
    Composes the kernel-level `AdmissibleWith.decidable` with the
    two bridge-specific helpers above plus the bridge-only-signer
    conjunct, which is already decidable: `Action.isBridgeOnly` is
    `Bool`-valued (so the implication's antecedent `= true` is
    `Bool` equality) and `ActorId`'s structural `Eq` is decidable
    through its `UInt64` backing. -/
instance BridgeAdmissibleWith.decidable
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray)
    (es : ExtendedState) (st : SignedAction) :
    Decidable (BridgeAdmissibleWith verify P d es st) := by
  unfold BridgeAdmissibleWith
  haveI := AdmissibleWith.decidable verify P d es st
  exact inferInstance


end Runtime
end LegalKernel
