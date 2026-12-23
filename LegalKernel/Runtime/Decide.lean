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

Genesis Plan §8.2.  The `Decidable` instance for `BridgeAdmissibleWith`
that the runtime step (`Runtime.Step.runtimeStep`) and the replay tool
decide admission with.  `AdmissibleWith` has its own beside its
definition.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Encoding

/-! ## Decidability of `BridgeAdmissibleWith` (RB.1 — bridge-aware
    runtime admission gate)

The runtime's `processSignedActionWith` / `processPure` /
`replayStepWith` entry points dispatch on `BridgeAdmissibleWith`
via Lean's `if h : ... then ... else ...` syntax, which requires a
`Decidable` instance.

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
    (es : ExtendedState) (st : LedgerAction) :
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
    (es : ExtendedState) (st : LedgerAction) :
    Decidable
      (∀ recipient userAmount poolAmount depositId seedAmount,
         st.action = .depositWithFee recipient userAmount poolAmount depositId seedAmount →
         es.bridge.consumed.contains depositId = false) := by
  generalize _h_eq : st.action = a
  cases a with
  | depositWithFee recipient userAmount poolAmount depositId seedAmount =>
    by_cases hcon : es.bridge.consumed.contains depositId = false
    · apply isTrue
      intro _ _ _ _ _ heq
      injection heq with _ _ _ hd _
      subst hd
      exact hcon
    · apply isFalse
      intro h
      exact hcon (h recipient userAmount poolAmount depositId seedAmount rfl)
  | _ => apply isTrue; intro _ _ _ _ _ heq; cases heq

/-- RB.1.b — Decidable instance for the registration-freshness
    obligation (`BridgeAdmissibleWith` conjunct 7).  Reduces to
    `Decidable (registry[actor]? = none)` when the action is a
    `registerIdentity`, and to `Decidable True` for every other
    constructor.  Same `generalize` rationale as conjunct 6. -/
instance BridgeAdmissibleWith.dec_registrationFresh
    (es : ExtendedState) (st : LedgerAction) :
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
    (es : ExtendedState) (st : LedgerAction) :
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
    (es : ExtendedState) (st : LedgerAction) :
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
    Composes the instance of `AdmissibleWith` with the
    two bridge-specific helpers above plus the bridge-only-signer
    conjunct, which is already decidable: `Action.isBridgeOnly` is
    `Bool`-valued (so the implication's antecedent `= true` is
    `Bool` equality) and `ActorId`'s structural `Eq` is decidable
    through its `UInt64` backing. -/
instance BridgeAdmissibleWith.decidable
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray)
    (es : ExtendedState) (st : LedgerAction) :
    Decidable (BridgeAdmissibleWith verify P d es st) := by
  unfold BridgeAdmissibleWith
  exact inferInstance


end Runtime
end LegalKernel
