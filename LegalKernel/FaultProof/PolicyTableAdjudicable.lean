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
import LegalKernel.Runtime.Step
import LegalKernel.Meta.Attributes

/-!
# A fault-proof-only deployment logs only adjudicable actions (PT.1, AD.5)

`Authority.bulkTags` is stated over `Action.tag` because the authority
layer sits below the fault-proof modules and cannot name
`FaultProofAdjudicable`.  This module closes the gap:
`faultProofAdjudicable_eq_true_iff_tag` says the tag list is exactly the
complement of `FaultProofAdjudicable`.  From it:

* `faultProofOnly_authorized_adjudicable`: a table that sets
  `faultProofOnly` authorises only adjudicable actions;
* `bridgeAdmissible_adjudicable`: bridge-aware admission under any
  policy that carries the flag (conjunct 11 of
  `Bridge.BridgeAdmissibleWith`) admits only adjudicable actions;
* `runtimeStep_ok_adjudicable` and `runtimeFoldLogged_adjudicable`:
  so every action the runtime accepts, and therefore every entry of its
  log, is one the one-step fault proof can settle.  This is the
  honest-sequencer precondition of a dispute (plan RF.2b),
  discharged rather than assumed.

Genesis Plan §8.2 (policy) and §7.5 (fault proofs); remediation plan
PT.1 and AD.5.
-/

namespace LegalKernel.FaultProof

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Runtime

/-- `bulkTags` is exactly the set of tags `FaultProofAdjudicable`
    rejects, so the authority layer's tag-level check and the
    fault-proof predicate cannot drift apart. -/
@[api] theorem faultProofAdjudicable_eq_true_iff_tag (a : Action) :
    FaultProofAdjudicable a = true ↔ a.tag ∉ bulkTags := by
  cases a with
  | room ra => cases ra <;> simp [FaultProofAdjudicable, Action.tag, bulkTags, Governance.RoomAction.tag]
  | swap a => cases a <;> simp [FaultProofAdjudicable, Action.tag, bulkTags, Swaps.SwapAction.tag]
  | deal a => cases a <;> simp [FaultProofAdjudicable, Action.tag, bulkTags, Deals.DealAction.tag]
  | _ => simp [FaultProofAdjudicable, Action.tag, bulkTags]

/-- **A fault-proof-only table authorises only adjudicable actions.**

    Strategy: an inadjudicable action has a bulk tag (the iff above),
    and `faultProofOnly_forbids_bulk` refuses every bulk tag. -/
@[api] theorem faultProofOnly_authorized_adjudicable (t : PolicyTable)
    (hfp : t.faultProofOnly = true)
    (a : ActorId) (act : Action) (h : t.toPolicy.authorized a act) :
    FaultProofAdjudicable act = true := by
  rw [faultProofAdjudicable_eq_true_iff_tag]
  intro htag
  exact faultProofOnly_forbids_bulk t hfp a act htag h

/-- **Admission under a fault-proof-only policy admits only adjudicable
    actions** (plan AD.5).  Strategy: conjunct 11 of
    `BridgeAdmissibleWith`, read through the tag iff. -/
@[api] theorem bridgeAdmissible_adjudicable
    {verify : PublicKey → ByteArray → Signature → Bool}
    {P : AuthorityPolicy} {d : ByteArray} {es : ExtendedState} {st : LedgerAction}
    (h : BridgeAdmissibleWith verify P d es st) (hfp : P.faultProofOnly = true) :
    FaultProofAdjudicable st.action = true :=
  (faultProofAdjudicable_eq_true_iff_tag st.action).mpr (h.not_bulk_of_faultProofOnly hfp)

/-- **Every step the runtime accepts is adjudicable** when its policy is
    fault-proof-only.  Strategy: an accepted step was admissible
    (`runtimeStep_ok_iff`). -/
@[api] theorem runtimeStep_ok_adjudicable (cfg : RuntimeConfig)
    (hfp : cfg.policy.faultProofOnly = true) (es es' : ExtendedState) (idx : Nat)
    (st : LedgerAction) (hok : runtimeStep cfg es idx st = .ok es') :
    FaultProofAdjudicable st.action = true := by
  obtain ⟨h, _⟩ := (runtimeStep_ok_iff cfg es es' idx st).mp hok
  exact bridgeAdmissible_adjudicable h hfp

/-- **Every logged action of a fault-proof-only deployment is
    adjudicable** (plan AD.5): whatever was submitted, each entry the
    runtime logs is one the one-step fault proof can settle.  Strategy:
    each logged entry was accepted by `runtimeStep`
    (`runtimeFoldLogged_accepted`). -/
@[api] theorem runtimeFoldLogged_adjudicable (cfg : RuntimeConfig)
    (hfp : cfg.policy.faultProofOnly = true) (p : ReplayPoint)
    (log : List (Nat × LedgerAction))
    (st : LedgerAction) (hmem : st ∈ runtimeFoldLogged cfg p log) :
    FaultProofAdjudicable st.action = true := by
  obtain ⟨es, idx, es', hok⟩ := runtimeFoldLogged_accepted cfg p log st hmem
  exact runtimeStep_ok_adjudicable cfg hfp es es' idx st hok

end LegalKernel.FaultProof
