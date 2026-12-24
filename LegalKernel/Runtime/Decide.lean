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
`Decidable` instance. -/

open LegalKernel.Bridge

/-- `BridgeAdmissibleWith` is decided by its parts.  An action names one
    deposit at most, so that is the one to look up. -/
instance BridgeAdmissibleWith.decidable
    (verify : PublicKey → ByteArray → Signature → Bool)
    (P : AuthorityPolicy) (d : ByteArray)
    (es : ExtendedState) (st : LedgerAction) :
    Decidable (BridgeAdmissibleWith verify P d es st) := by
  unfold BridgeAdmissibleWith
  have : Decidable (∀ id, st.depositId? = some id → es.bridge.consumed.contains id = false) :=
    match st.depositId? with
    | none => isTrue nofun
    | some id => decidable_of_iff (es.bridge.consumed.contains id = false)
        ⟨fun h _ h_id => Option.some.inj h_id ▸ h, fun h => h id rfl⟩
  exact inferInstance


end Runtime
end LegalKernel
