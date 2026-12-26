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

/-! ## What an action does -/

/-- Run an action; one the runtime refuses changes nothing. -/
def runOrSkip (cfg : RuntimeConfig) (es : ExtendedState) (idx : Nat) (st : LedgerAction) :
    ExtendedState :=
  match runtimeStep cfg es idx st with
  | .ok es'  => es'
  | .error _ => es

/-- An action the runtime refuses does nothing. -/
theorem runOrSkip_of_refused {cfg : RuntimeConfig} {es : ExtendedState} {idx : Nat}
    {st : LedgerAction}
    (hno : ¬ (BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId es st ∧
        stepGatesAdmit es st idx = true)) :
    runOrSkip cfg es idx st = es := by
  unfold runOrSkip
  split
  · next es' hok =>
    obtain ⟨hadm, happ⟩ := (runtimeStep_ok_iff ..).mp hok
    rw [apply_bridge_admissible_with_budget_eq] at happ
    split at happ
    · next hg => exact absurd ⟨hadm, hg⟩ hno
    · cases happ
  · rfl

/-- An action the runtime admits runs. -/
theorem runOrSkip_of_admitted {cfg : RuntimeConfig} {es : ExtendedState} {idx : Nat}
    {st : LedgerAction}
    (hadm : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId es st)
    (hgate : stepGatesAdmit es st idx = true) :
    runOrSkip cfg es idx st = stepFunction es st idx := by
  have hok := (runtimeStep_ok_iff cfg es _ idx st).mpr
    ⟨hadm, by rw [apply_bridge_admissible_with_budget_eq, ite_eq_left hgate]⟩
  simp only [runOrSkip, hok]
  exact (stepFunction_of_width (widthGate_of_stepGatesAdmit hgate)).symm

/-- **What the first of `slots` does to the ledger** at position `idx`. -/
def slotStep (cfg : RuntimeConfig) (es : ExtendedState) (idx : Nat) (rates : SlotRates)
    (slots : List Stream) : ExtendedState :=
  match headResult postedCodec slots with
  | none   => es
  | some p => runOrSkip cfg es idx (p.toLedger es rates)

/-- A slot that holds no action does nothing. -/
theorem slotStep_of_none {cfg : RuntimeConfig} {es : ExtendedState} {idx : Nat}
    {rates : SlotRates} {slots : List Stream} (h : headResult postedCodec slots = none) :
    slotStep cfg es idx rates slots = es := by
  simp [slotStep, h]

/-! ## The verifier -/

/-- **The root after an action**, from the root before it and the opened
    cells.  `none` means the bundle does not open the action's cells. -/
def actionPostRoot (H : ByteArray → ByteArray) (verify : PublicKey → ByteArray → Signature → Bool)
    (T : PolicyTable) (d : ByteArray) (preRoot : StateCommit) (idx : Nat) (st : LedgerAction)
    (b : MultiBundle) : Option StateCommit :=
  if FaultProofAdjudicable st.action = false then some preRoot
  else if bundleShapeOk H preRoot st b = false then none
  else if verifierAdmissible verify T d (bundleValueAt b) st idx then
    verifierPostRootMultiWith H preRoot st idx b
  else some preRoot

/-- The nonce a bundle opens for `signer`. -/
def bundleNonce (b : MultiBundle) (signer : ActorId) : Nat :=
  ((bundleValueAt b (.nonce signer)).bind decodeNatCellValue).getD 0

/-- **The root after a slot**, from the root before it, its posting's
    rates, the slot's bytes and the opened cells.  `none` means the bundle does not open the cells
    of the action the slot holds. -/
def slotPostRoot (H : ByteArray → ByteArray) (verify : PublicKey → ByteArray → Signature → Bool)
    (T : PolicyTable) (d : ByteArray) (preRoot : StateCommit) (idx : Nat) (rates : SlotRates)
    (slots : List Stream) (b : MultiBundle) : Option StateCommit :=
  match headResult postedCodec slots with
  | none   => some preRoot
  | some p =>
    let st : SignedAction := ⟨p.action, p.signer, bundleNonce b p.signer, p.sig, p.limits⟩
    actionPostRoot H verify T d preRoot idx (st.toLedger (rates.terms p.slots)) b

/-- The bundle for a slot that opens no cell. -/
def emptyBundle : MultiBundle := ⟨[], ⟨[], .empty, #[]⟩⟩

/-- The bundle an honest party submits for a slot: the opened cells of its
    action, or nothing where there is no action. -/
def slotBundle (H : ByteArray → ByteArray) (es : ExtendedState) (rates : SlotRates) (slots : List Stream) :
    MultiBundle :=
  match headResult postedCodec slots with
  | none   => emptyBundle
  | some p => stepMultiBundleWith H es (p.toLedger es rates)

/-- The strings whose collision could move the verdict on a slot. -/
def slotPreimages (H : ByteArray → ByteArray) (es : ExtendedState) (rates : SlotRates) (slots : List Stream)
    (b : MultiBundle) : List ByteArray :=
  match headResult postedCodec slots with
  | none   => []
  | some p => verifierPreimages H es (p.toLedger es rates) b

/-- The strings that tell apart the cells an action's step touches. -/
def actionKeyPreimages (es : ExtendedState) (st : LedgerAction) : List ByteArray :=
  (stepCells es st es.bridge.nextWdId).map cellKeyPreimage

/-- The strings that tell apart the cells a slot's step touches. -/
def slotKeyPreimages (es : ExtendedState) (rates : SlotRates) (slots : List Stream) : List ByteArray :=
  match headResult postedCodec slots with
  | none   => []
  | some p => actionKeyPreimages es (p.toLedger es rates)

/-- Where the verifier answers without the cells, the ledger does nothing:
    a deployment whose log is provable refuses the action. -/
private theorem runOrSkip_of_not_adjudicable {cfg : RuntimeConfig} {T : PolicyTable}
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    {es : ExtendedState} {idx : Nat} {st : LedgerAction}
    (h_adj : FaultProofAdjudicable st.action = false) : runOrSkip cfg es idx st = es :=
  runOrSkip_of_refused fun h => by
    have : FaultProofAdjudicable st.action = true :=
      bridgeAdmissible_adjudicable h.1 (by rw [h_policy]; exact h_only)
    rw [h_adj] at this; cases this

/-- **A root returned for an action is the root of what the ledger does
    with it**, whoever built the bundle. -/
@[api] theorem actionPostRoot_sound (hH : Hash32 H) (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (es : ExtendedState) (idx : Nat) (st : LedgerAction) (b : MultiBundle) (r : StateCommit)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_cf : CollisionFreeOn (verifierPreimages H es st b) (cutHash H))
    (h : actionPostRoot H cfg.verify T cfg.deploymentId (commitExtendedStateWith H es) idx st b
      = some r) :
    r = commitExtendedStateWith H (runOrSkip cfg es idx st) := by
  unfold actionPostRoot at h
  cases h_adj : FaultProofAdjudicable st.action with
  | false =>
    rw [ite_eq_left h_adj] at h
    rw [runOrSkip_of_not_adjudicable h_policy h_only h_adj, Option.some.inj h]
  | true =>
    rw [ite_eq_right (by simp [h_adj])] at h
    cases h_ok : bundleShapeOk H (commitExtendedStateWith H es) st b with
    | false => rw [ite_eq_left h_ok] at h; cases h
    | true =>
      have h_iff := verifierAdmissible_iff hH cfg.verify T cfg.deploymentId es st idx b h_wf
        h_bounds h_cf h_adj h_ok
      rw [← h_policy] at h_iff
      rw [ite_eq_right (by simp [h_ok])] at h
      split at h
      · next h_v =>
        have h_run := h_iff.mp h_v
        rw [runOrSkip_of_admitted h_run.1 h_run.2]
        exact verifierPostRootMulti_sound hH es st idx b r h_wf h_bounds h_cf h
      · next h_v =>
        rw [runOrSkip_of_refused (mt h_iff.mpr h_v), Option.some.inj h]

/-- An honest bundle has the right cells. -/
private theorem bundleShapeOk_stepMultiBundle (hH : Hash32 H) {es : ExtendedState}
    {st : LedgerAction} (h_adj : FaultProofAdjudicable st.action = true)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_action : Action.fieldsBounded st.action)
    (h_cf : CollisionFreeOn (actionKeyPreimages es st) H) :
    bundleShapeOk H (commitExtendedStateWith H es) st
      (stepMultiBundleWith H es st) = true := by
  have h_post := verifierPostRootMulti_complete hH es st 0 h_adj h_wf h_bounds h_action h_cf
  unfold verifierPostRootMultiWith at h_post
  split at h_post
  · next h => exact (Bool.and_eq_true_iff.mp h).2
  · cases h_post

/-- The admission cells of an action, on a bundle that reads the state. -/
private theorem admissionCells_of_reads {es : ExtendedState} {st : LedgerAction}
    {b : MultiBundle} (h_inj : KeyInjectiveOn H (verifierCells st
      es.bridge.nextWdId)) (h_read : BundleReads H es st b) :
    ∀ t ∈ admissionCells st, bundleValueAt b t = some (getCellValue es t) :=
  fun t ht => h_read t (mem_multiFrontierOf_of_admissionCells es st h_inj t ht)

/-- **The honest bundle always gets the root of what the ledger does.** -/
@[api] theorem actionPostRoot_complete (hH : Hash32 H) (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (es : ExtendedState) (idx : Nat) (st : LedgerAction)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_action : Action.fieldsBounded st.action)
    (h_cf : CollisionFreeOn (actionKeyPreimages es st) H) :
    actionPostRoot H cfg.verify T cfg.deploymentId (commitExtendedStateWith H es) idx st
        (stepMultiBundleWith H es st)
      = some (commitExtendedStateWith H (runOrSkip cfg es idx st)) := by
  unfold actionPostRoot
  cases h_adj : FaultProofAdjudicable st.action with
  | false => rw [ite_eq_left rfl, runOrSkip_of_not_adjudicable h_policy h_only h_adj]
  | true =>
    have h_inj := (stepCells_keyInjective es st _ h_wf h_action h_bounds.bs_nxt h_cf).mono
      fun _ => List.mem_append_left _
    have h_adm := verifierAdmissible_of_reads cfg.verify T cfg.deploymentId es st idx _ h_adj
      h_bounds (admissionCells_of_reads h_inj (bundleReads_stepMultiBundle es st))
    rw [← h_policy] at h_adm
    rw [ite_eq_right (by simp), ite_eq_right (by
      simp [bundleShapeOk_stepMultiBundle hH h_adj h_wf h_bounds h_action h_cf]), h_adm]
    by_cases h_run : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId es st ∧
        stepGatesAdmit es st idx = true
    · rw [ite_eq_left (decide_eq_true h_run), runOrSkip_of_admitted h_run.1 h_run.2]
      exact verifierPostRootMulti_complete hH es st idx h_adj h_wf h_bounds h_action h_cf
    · rw [ite_eq_right (by simpa using h_run), runOrSkip_of_refused h_run]

/-- On a bundle that reads the state, the verifier judges the very action
    the ledger runs: the bundle opens the nonce the ledger expects. -/
private theorem slotPostRoot_of_reads {verify : PublicKey → ByteArray → Signature → Bool}
    {T : PolicyTable} {d : ByteArray} {es : ExtendedState} {idx : Nat}
    {rates : SlotRates} {slots : List Stream} {b : MultiBundle} {p : PostedAction}
    (h_slot : headResult postedCodec slots = some p)
    (h_bounds : ExtendedState.CanonicalBounds es)
    (h_inj : KeyInjectiveOn H (verifierCells (p.toLedger es rates) es.bridge.nextWdId))
    (h_read : BundleReads H es (p.toLedger es rates) b) (root : StateCommit) :
    slotPostRoot H verify T d root idx rates slots b
      = actionPostRoot H verify T d root idx (p.toLedger es rates) b := by
  have h_nonce : bundleNonce b p.signer = expectsNonce es p.signer := by
    unfold bundleNonce
    rw [admissionCells_of_reads (st := p.toLedger es rates) h_inj h_read _
      (List.mem_cons_of_mem _ (List.mem_append_left _
        (signer_mem_writeCells p.action p.signer).1)), Option.bind_some]
    exact congrArg (·.getD 0) (decodeNatCellValue_natCellValue _
      (expectsNonce_lt_of_canonicalBounds es p.signer h_bounds))
  simp only [slotPostRoot, h_slot, h_nonce]
  rfl

/-- **The verifier decides what the runtime does.**  Whatever bytes the
    slot holds and whoever built the bundle, a root the verifier returns is
    the root of the ledger after the slot: of `runtimeStep`'s result where
    the runtime takes the action, and of the state before it where the slot
    holds no action or the runtime refuses it. -/
@[headline "AD" "The verifier decides what the runtime does with a slot"]
theorem osp_adjudicates_runtimeStep (hH : Hash32 H) (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (es : ExtendedState) (idx : Nat) (rates : SlotRates) (slots : List Stream) (b : MultiBundle) (r : StateCommit)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_cf : CollisionFreeOn (slotPreimages H es rates slots b) (cutHash H))
    (h : slotPostRoot H cfg.verify T cfg.deploymentId (commitExtendedStateWith H es) idx rates slots b
      = some r) :
    r = commitExtendedStateWith H (slotStep cfg es idx rates slots) := by
  cases h_slot : headResult postedCodec slots with
  | none =>
    simp only [slotPostRoot, h_slot, Option.some.injEq] at h
    rw [slotStep_of_none h_slot, h]
  | some p =>
    simp only [slotPreimages, h_slot] at h_cf
    simp only [slotStep, h_slot]
    refine actionPostRoot_sound hH cfg T h_policy h_only es idx (p.toLedger es rates) b r h_wf
      h_bounds h_cf ?_
    cases h_ok : bundleShapeOk H (commitExtendedStateWith H es) (p.toLedger es rates) b with
    | true =>
      have h_action := (headResult_fits h_slot).1
      obtain ⟨h_src, h_read⟩ := bundleReads_of_shapeOk hH es (p.toLedger es rates) b h_wf
        h_bounds h_action h_cf h_ok
      have h_inj := (stepCells_keyInjective es (p.toLedger es rates) _ h_wf h_action
        (bundleNextWdId_lt b) (collisionFreeOn_stepCells h_cf)).mono
        fun _ => List.mem_append_left _
      rw [h_src] at h_inj
      rw [← slotPostRoot_of_reads h_slot h_bounds h_inj h_read, h]
    | false =>
      -- No cell was opened, and neither side looks at the nonce.
      have h_same (n : Nat) : actionPostRoot H cfg.verify T cfg.deploymentId
          (commitExtendedStateWith H es) idx 
            (SignedAction.toLedger ⟨p.action, p.signer, n, p.sig, p.limits⟩ (rates.terms p.slots)) b =
          if FaultProofAdjudicable p.action = false then some (commitExtendedStateWith H es)
          else none := by
        unfold actionPostRoot
        by_cases h_a : FaultProofAdjudicable p.action = false
        · exact (ite_eq_left h_a).trans (ite_eq_left h_a).symm
        · exact (ite_eq_right h_a).trans ((ite_eq_left h_ok).trans (ite_eq_right h_a).symm)
      simp only [slotPostRoot, h_slot] at h
      exact (h_same _).trans ((h_same _).symm.trans h)

/-- **Every slot has a verdict.**  Whatever bytes the slot holds, the
    honest bundle gets the root of what the ledger does with it.  So no
    slot can hide a false root behind an input the verifier has no answer
    for. -/
@[headline "AD" "Every slot has a verdict"]
theorem slot_step_total (hH : Hash32 H) (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (es : ExtendedState) (idx : Nat) (rates : SlotRates) (slots : List Stream)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_cf : CollisionFreeOn (slotKeyPreimages es rates slots) H) :
    slotPostRoot H cfg.verify T cfg.deploymentId (commitExtendedStateWith H es) idx rates slots
        (slotBundle H es rates slots)
      = some (commitExtendedStateWith H (slotStep cfg es idx rates slots)) := by
  cases h_slot : headResult postedCodec slots with
  | none => simp only [slotPostRoot, h_slot, slotStep_of_none h_slot]
  | some p =>
    simp only [slotKeyPreimages, h_slot] at h_cf
    have h_action := (headResult_fits h_slot).1
    have h_inj := (stepCells_keyInjective es (p.toLedger es rates) _ h_wf h_action
      h_bounds.bs_nxt h_cf).mono fun _ => List.mem_append_left _
    simp only [slotBundle, slotStep, h_slot]
    rw [slotPostRoot_of_reads h_slot h_bounds h_inj (bundleReads_stepMultiBundle es _)]
    exact actionPostRoot_complete hH cfg T h_policy h_only es idx (p.toLedger es rates) h_wf
      h_bounds h_action h_cf

end FaultProof
end LegalKernel
