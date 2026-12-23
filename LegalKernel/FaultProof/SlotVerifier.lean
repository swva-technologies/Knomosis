-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


/-
LegalKernel.FaultProof.SlotVerifier: what a slot does, and the verifier
that decides it (Genesis Plan §12.4; remediation plan AD.2c, AD.4).

`slotStep` is the ledger's side: it reads a slot with `headResult`, puts
the signer's nonce back and runs the runtime's own step.  Bytes that are
not an action, and an action the runtime refuses, change nothing: no
nonce moves and no budget is spent.

`slotPostRoot` is the L1's side: the same slots, the root before them and
a bundle of opened cells.  It returns `none` for one reason, a bundle that
does not open the cells of the action the slot holds.  So:

  * `osp_adjudicates_runtimeStep`: a root it returns is the root of what
    the ledger does, whoever built the bundle;
  * `slot_step_total`: the honest bundle always gets that root, whatever
    bytes the slot holds.

This module is **not** part of the trusted computing base.
-/

import LegalKernel.Encoding.PostedAction
import LegalKernel.FaultProof.PolicyTableAdjudicable
import LegalKernel.FaultProof.VerifierAdmission
import LegalKernel.Runtime.Step

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.Runtime

variable {H : ByteArray → ByteArray}

/-! ## What a slot does -/

/-- **What the first of `slots` does to the ledger** at position `idx`. -/
def slotStep (cfg : RuntimeConfig) (es : ExtendedState) (idx : Nat) (slots : List Stream) :
    ExtendedState :=
  match headResult postedCodec slots with
  | none   => es
  | some p => match runtimeStep cfg es idx (expandProjection es p) with
    | .ok es'  => es'
    | .error _ => es

/-- A slot that holds no action does nothing. -/
theorem slotStep_of_none {cfg : RuntimeConfig} {es : ExtendedState} {idx : Nat}
    {slots : List Stream} (h : headResult postedCodec slots = none) :
    slotStep cfg es idx slots = es := by
  simp [slotStep, h]

/-- A slot that holds an action the runtime refuses does nothing. -/
theorem slotStep_of_refused {cfg : RuntimeConfig} {es : ExtendedState} {idx : Nat}
    {slots : List Stream} {p : PostedAction} (h : headResult postedCodec slots = some p)
    (hno : ¬ (BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId es
        (expandProjection es p) ∧ stepGatesAdmit es (expandProjection es p) idx = true)) :
    slotStep cfg es idx slots = es := by
  have : ∀ es', runtimeStep cfg es idx (expandProjection es p) ≠ .ok es' := by
    intro es' hok
    obtain ⟨hadm, happ⟩ := (runtimeStep_ok_iff ..).mp hok
    rw [apply_bridge_admissible_with_budget_eq] at happ
    split at happ
    · next hg => exact hno ⟨hadm, hg⟩
    · cases happ
  simp only [slotStep, h]
  split
  · next es' hok => exact absurd hok (this es')
  · rfl

/-- A slot that holds an action the runtime admits runs it. -/
theorem slotStep_of_admitted {cfg : RuntimeConfig} {es : ExtendedState} {idx : Nat}
    {slots : List Stream} {p : PostedAction} (h : headResult postedCodec slots = some p)
    (hadm : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId es
        (expandProjection es p))
    (hgate : stepGatesAdmit es (expandProjection es p) idx = true) :
    slotStep cfg es idx slots = stepFunction es (expandProjection es p) idx := by
  have hok := (runtimeStep_ok_iff cfg es _ idx (expandProjection es p)).mpr
    ⟨hadm, by rw [apply_bridge_admissible_with_budget_eq, if_pos hgate]⟩
  simp only [slotStep, h, hok]
  exact (stepFunction_of_width (widthGate_of_stepGatesAdmit hgate)).symm

/-! ## The verifier -/

/-- The nonce a bundle opens for `signer`. -/
def bundleNonce (b : MultiBundle) (signer : ActorId) : Nat :=
  ((bundleValueAt b (.nonce signer)).bind decodeNatCellValue).getD 0

/-- **The root after a slot**, from the root before it, the slot's bytes
    and the opened cells.  `none` means the bundle does not open the cells
    of the action the slot holds. -/
def slotPostRoot (H : ByteArray → ByteArray) (verify : PublicKey → ByteArray → Signature → Bool)
    (T : PolicyTable) (d : ByteArray) (preRoot : StateCommit) (idx : Nat) (slots : List Stream)
    (b : MultiBundle) : Option StateCommit :=
  match headResult postedCodec slots with
  | none   => some preRoot
  | some p =>
    if FaultProofAdjudicable p.action = false then some preRoot
    else if bundleShapeOk H preRoot p.action p.signer b = false then none
    else
      let st : SignedAction := ⟨p.action, p.signer, bundleNonce b p.signer, p.sig⟩
      if verifierAdmissible verify T d (bundleValueAt b) st idx then
        verifierPostRootMultiWith H preRoot st idx b
      else some preRoot

/-- The bundle an honest party submits for a slot: the opened cells of its
    action, or nothing where there is no action. -/
def slotBundle (H : ByteArray → ByteArray) (es : ExtendedState) (slots : List Stream) :
    MultiBundle :=
  match headResult postedCodec slots with
  | none   => ⟨[], ⟨[], .empty, #[]⟩⟩
  | some p => stepMultiBundleWith H es (expandProjection es p)

/-- The strings whose collision could move the verdict on a slot. -/
def slotPreimages (H : ByteArray → ByteArray) (es : ExtendedState) (slots : List Stream)
    (b : MultiBundle) : List ByteArray :=
  match headResult postedCodec slots with
  | none   => []
  | some p => verifierPreimages H es (expandProjection es p) b

/-- The strings that tell apart the cells a slot's step touches. -/
def slotKeyPreimages (es : ExtendedState) (slots : List Stream) : List ByteArray :=
  match headResult postedCodec slots with
  | none   => []
  | some p => (stepCells es (expandProjection es p) es.bridge.nextWdId).map cellKeyPreimage

/-- On a bundle that opens the action's cells to what the state holds, the
    verifier returns the root of what the ledger does.

    Strategy: the bundle opens the nonce the ledger expects, so the action
    it judges is the one `slotStep` runs, and `verifierAdmissible_of_reads`
    makes the two admission checks one. -/
private theorem slotPostRoot_of_reads {cfg : RuntimeConfig} {T : PolicyTable}
    (h_policy : cfg.policy = T.toPolicy) {es : ExtendedState} {idx : Nat} {slots : List Stream}
    {b : MultiBundle} {p : PostedAction} (h_slot : headResult postedCodec slots = some p)
    (h_adj : FaultProofAdjudicable p.action = true)
    (h_bounds : ExtendedState.CanonicalBounds es)
    (h_inj : KeyInjectiveOn H (verifierCells p.action p.signer es.bridge.nextWdId))
    (h_read : BundleReads H es (expandProjection es p) b)
    (h_ok : bundleShapeOk H (commitExtendedStateWith H es) p.action p.signer b = true)
    (h_post : verifierPostRootMultiWith H (commitExtendedStateWith H es)
        (SignedAction.toLedger ⟨p.action, p.signer, expectsNonce es p.signer, p.sig⟩) idx b
      = some (commitExtendedStateWith H (stepFunction es (expandProjection es p) idx))) :
    slotPostRoot H cfg.verify T cfg.deploymentId (commitExtendedStateWith H es) idx slots b
      = some (commitExtendedStateWith H (slotStep cfg es idx slots)) := by
  have h_cells : ∀ t ∈ admissionCells p.action p.signer,
      bundleValueAt b t = some (getCellValue es t) := fun t ht =>
    h_read t (mem_multiFrontierOf_of_admissionCells es (expandProjection es p) h_inj t ht)
  have h_nonce : bundleNonce b p.signer = expectsNonce es p.signer := by
    unfold bundleNonce
    rw [h_cells _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (signer_mem_writeCells p.action p.signer).1)), Option.bind_some]
    exact congrArg (·.getD 0) (decodeNatCellValue_natCellValue _
      (expectsNonce_lt_of_canonicalBounds es p.signer h_bounds))
  have h_adm := verifierAdmissible_of_reads cfg.verify T cfg.deploymentId es
    (expandProjection es p) idx (bundleValueAt b) h_adj h_bounds h_cells
  rw [← h_policy] at h_adm
  unfold slotPostRoot
  simp only [h_slot, h_adj, h_ok, h_nonce, Bool.true_eq_false, if_false]
  change (if verifierAdmissible cfg.verify T cfg.deploymentId (bundleValueAt b)
    (expandProjection es p) idx = true then _ else _) = _
  by_cases h_run : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId es
      (expandProjection es p) ∧ stepGatesAdmit es (expandProjection es p) idx = true
  · rw [if_pos (by rw [h_adm]; exact decide_eq_true h_run), h_post,
      slotStep_of_admitted h_slot h_run.1 h_run.2]
  · rw [if_neg (by rw [h_adm]; simpa using h_run), slotStep_of_refused h_slot h_run]

/-- Where the verifier answers without the cells, the ledger does nothing:
    the slot holds no action, or one a deployment whose log is provable
    refuses. -/
private theorem slotStep_of_not_adjudicable {cfg : RuntimeConfig} {T : PolicyTable}
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    {es : ExtendedState} {idx : Nat} {slots : List Stream} {p : PostedAction}
    (h_slot : headResult postedCodec slots = some p)
    (h_adj : FaultProofAdjudicable p.action = false) : slotStep cfg es idx slots = es :=
  slotStep_of_refused h_slot fun h => by
    have : FaultProofAdjudicable p.action = true :=
      bridgeAdmissible_adjudicable h.1 (by rw [h_policy]; exact h_only)
    rw [h_adj] at this; cases this

/-- **The verifier decides what the runtime does.**  Whatever bytes the
    slot holds and whoever built the bundle, a root the verifier returns is
    the root of the ledger after the slot: of `runtimeStep`'s result where
    the runtime takes the action, and of the state before it where the slot
    holds no action or the runtime refuses it. -/
@[headline "AD" "The verifier decides what the runtime does with a slot"]
theorem osp_adjudicates_runtimeStep (hH : Hash32 H) (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (es : ExtendedState) (idx : Nat) (slots : List Stream) (b : MultiBundle) (r : StateCommit)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_cf : CollisionFreeOn (slotPreimages H es slots b) (cutHash H))
    (h : slotPostRoot H cfg.verify T cfg.deploymentId (commitExtendedStateWith H es) idx slots b
      = some r) :
    r = commitExtendedStateWith H (slotStep cfg es idx slots) := by
  cases h_slot : headResult postedCodec slots with
  | none =>
    simp only [slotPostRoot, h_slot, Option.some.injEq] at h
    rw [slotStep_of_none h_slot, h]
  | some p =>
    simp only [slotPreimages, h_slot] at h_cf
    cases h_adj : FaultProofAdjudicable p.action with
    | false =>
      simp only [slotPostRoot, h_slot, h_adj, if_true, Option.some.injEq] at h
      rw [slotStep_of_not_adjudicable h_policy h_only h_slot h_adj, h]
    | true =>
      cases h_ok : bundleShapeOk H (commitExtendedStateWith H es) p.action p.signer b with
      | false => simp [slotPostRoot, h_slot, h_adj, h_ok] at h
      | true =>
        have h_action := (headResult_fits h_slot).1
        obtain ⟨h_src, h_read⟩ := bundleReads_of_shapeOk hH es (expandProjection es p) b h_wf
          h_bounds h_action h_cf h_ok
        have h_inj := (stepCells_keyInjective es (expandProjection es p) _ h_wf h_action
          (bundleNextWdId_lt b) (collisionFreeOn_stepCells h_cf)).mono
          fun _ => List.mem_append_left _
        rw [h_src] at h_inj
        have h_post := verifierPostRootMulti_eq_none_iff hH es (expandProjection es p) idx b h_wf
          h_bounds h_action h_cf
        cases h_v : verifierPostRootMultiWith H (commitExtendedStateWith H es)
            (expandProjection es p) idx b with
        | none =>
          rw [h_v] at h_post
          exact absurd (h_post.mp rfl) (by simpa [expandProjection] using ⟨h_adj, h_ok⟩)
        | some r' =>
          obtain rfl := verifierPostRootMulti_sound hH es (expandProjection es p) idx b r' h_wf
            h_bounds h_cf h_v
          rw [slotPostRoot_of_reads h_policy h_slot h_adj h_bounds h_inj h_read h_ok h_v] at h
          exact (Option.some.inj h).symm

/-- **Every slot has a verdict.**  Whatever bytes the slot holds, the
    honest bundle gets the root of what the ledger does with it.  So no
    slot can hide a false root behind an input the verifier has no answer
    for. -/
@[headline "AD" "Every slot has a verdict"]
theorem slot_step_total (hH : Hash32 H) (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (es : ExtendedState) (idx : Nat) (slots : List Stream)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_cf : CollisionFreeOn (slotKeyPreimages es slots) H) :
    slotPostRoot H cfg.verify T cfg.deploymentId (commitExtendedStateWith H es) idx slots
        (slotBundle H es slots)
      = some (commitExtendedStateWith H (slotStep cfg es idx slots)) := by
  cases h_slot : headResult postedCodec slots with
  | none => simp only [slotPostRoot, h_slot, slotStep_of_none h_slot]
  | some p =>
    simp only [slotKeyPreimages, h_slot] at h_cf
    cases h_adj : FaultProofAdjudicable p.action with
    | false =>
      simp only [slotPostRoot, h_slot, h_adj, if_true,
        slotStep_of_not_adjudicable h_policy h_only h_slot h_adj]
    | true =>
      have h_action := (headResult_fits h_slot).1
      have h_post := verifierPostRootMulti_complete hH es (expandProjection es p) idx h_adj h_wf
        h_bounds h_action h_cf
      have h_inj := (stepCells_keyInjective es (expandProjection es p) _ h_wf h_action
        h_bounds.bs_nxt h_cf).mono fun _ => List.mem_append_left _
      have h_ok : bundleShapeOk H (commitExtendedStateWith H es) p.action p.signer
          (stepMultiBundleWith H es (expandProjection es p)) = true := by
        unfold verifierPostRootMultiWith at h_post
        split at h_post
        · next h => exact (Bool.and_eq_true_iff.mp h).2
        · cases h_post
      simp only [slotBundle, h_slot]
      exact slotPostRoot_of_reads h_policy h_slot h_adj h_bounds h_inj
        (bundleReads_stepMultiBundle es _) h_ok h_post

end FaultProof
end LegalKernel
