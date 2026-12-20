-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.PolicyTable
import LegalKernel.FaultProof.VerifierWrites

/-!
# A fault-proof-only policy table admits only adjudicable actions (PT.1)

`Authority.AdjudicableOnly` is stated over `Action.tag` and the tag list
`bulkTags`, because the authority layer sits below the fault-proof
modules and cannot name `FaultProofAdjudicable`.  This module closes the
gap: `faultProofAdjudicable_eq_true_iff_tag` says the tag list is
exactly the complement of `FaultProofAdjudicable`, so a deployment whose
table passes the decidable `AdjudicableOnly` check never authorises a
step a fault proof cannot settle
(`adjudicableOnly_authorized_adjudicable`).  Genesis Plan §8.2 (policy)
and §7.5 (fault proofs); remediation plan PT.1.
-/

namespace LegalKernel.FaultProof

open LegalKernel.Authority

/-- `bulkTags` is exactly the set of tags `FaultProofAdjudicable`
    rejects, so the authority layer's tag-level check and the
    fault-proof predicate cannot drift apart. -/
@[api] theorem faultProofAdjudicable_eq_true_iff_tag (a : Action) :
    FaultProofAdjudicable a = true ↔ a.tag ∉ bulkTags := by
  cases a <;> simp [FaultProofAdjudicable, Action.tag, bulkTags]

/-- **A fault-proof-only table authorises only adjudicable actions.**

    Strategy: an inadjudicable action has a bulk tag (the iff above),
    and `adjudicableOnly_forbids_bulk` refuses every bulk tag. -/
@[api] theorem adjudicableOnly_authorized_adjudicable (t : PolicyTable)
    (ht : AdjudicableOnly t) (hfp : t.faultProofOnly = true)
    (a : ActorId) (act : Action) (h : t.toPolicy.authorized a act) :
    FaultProofAdjudicable act = true := by
  rw [faultProofAdjudicable_eq_true_iff_tag]
  intro htag
  exact adjudicableOnly_forbids_bulk t ht hfp a act htag h

end LegalKernel.FaultProof
