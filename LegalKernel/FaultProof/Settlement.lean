-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.Settlement: what a dispute's terminal step decides
(Genesis Plan §12.4; remediation plan GM.3).

A dispute narrows to one log entry and the sequencer runs it on L1.  This
module proves the outcome is the true one, with no assumption about the
verifier:

  * `kernelStepApply_eq_truthRoot`: whatever bundle is supplied, a step
    the L1 accepts lands on the root the runtime reaches;
  * `anchored_challenger_wins`: a sequencer defending a false root loses,
    whatever action, bundle and registry opening it submits;
  * `honest_sequencer_wins`: a sequencer defending a true root wins.

Two assumptions about the L2 remain: the disputed entry is one the
runtime admits (`h_admitted`, until the verifier checks admission itself,
AD.4), and the pre-state is reachable enough to be well formed and bounded
(`Runtime.stateCellsWellFormed_of_runtimeReachable`,
`Runtime.canonicalBounds_of_runtimeReachable`).  The rounds before the
terminal step are `Honesty.lean`'s, per round; whole games are EP's.

This module is non-TCB.
-/

import LegalKernel.FaultProof.ActionFieldsInjective
import LegalKernel.FaultProof.Honesty
import LegalKernel.Meta.Attributes
import LegalKernel.Runtime.Reachable
import LegalKernel.Runtime.WidthGate

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Encoding
open LegalKernel.Runtime

variable {H : ByteArray → ByteArray}

/-! ## The true state roots -/

/-- **The state after the first `k` entries of `log`**: each entry runs
    at its own index, and one the runtime refuses changes nothing.  On a
    log the runtime wrote this is its replay
    (`truthState_eq_runtimeReplay`); on one it did not, it is what a
    dispute settles to. -/
def truthState (cfg : RuntimeConfig) (genesis : ExtendedState) (log : List SignedAction) :
    LogIndex → ExtendedState
  | 0     => genesis
  | k + 1 =>
    match log[k]? with
    | none    => truthState cfg genesis log k
    | some st =>
      match runtimeStep cfg (truthState cfg genesis log k) k st with
      | .ok es'  => es'
      | .error _ => truthState cfg genesis log k

/-- **The root an honest sequencer publishes after `k` entries.** -/
def truthRoot (H : ByteArray → ByteArray) (cfg : RuntimeConfig) (genesis : ExtendedState)
    (log : List SignedAction)
    (k : LogIndex) : StateCommit :=
  commitExtendedStateWith H (truthState cfg genesis log k)

/-- An accepted entry's step is the one the verifier adjudicates. -/
theorem truthState_succ {cfg : RuntimeConfig} {genesis es' : ExtendedState}
    {log : List SignedAction} {i : LogIndex} {st : SignedAction} (h_entry : log[i]? = some st)
    (h_admitted : runtimeStep cfg (truthState cfg genesis log i) i st = .ok es') :
    truthState cfg genesis log (i + 1) = stepFunction (truthState cfg genesis log i) st i := by
  rw [truthState, h_entry]
  dsimp only
  rw [h_admitted]
  exact runtimeStep_ok_eq _ _ _ _ _ h_admitted

/-- **On a log the runtime accepts, the true states are its replay.**
    `h_accepted` says no entry was refused: the replay's index moves once
    per accepted entry.  Strategy: induction on `k`; the replay of one
    more entry can only have kept pace if the shorter one did. -/
@[api] theorem truthState_eq_runtimeReplay (cfg : RuntimeConfig) (genesis : ExtendedState)
    (log : List SignedAction) (k : Nat)
    (h_accepted : (runtimeFold cfg ⟨0, genesis⟩ ((log.take k).map SignedAction.toLedger)).idx = k) :
    truthState cfg genesis log k = runtimeReplay cfg genesis ((log.take k).map SignedAction.toLedger) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases h_e : log[k]? with
    | none =>
      have h_len : log.length ≤ k := List.getElem?_eq_none_iff.mp h_e
      have := runtimeFold_idx_le cfg ⟨0, genesis⟩ ((log.take (k + 1)).map SignedAction.toLedger)
      rw [h_accepted, List.length_map, List.length_take] at this
      dsimp only at this
      omega
    | some st =>
      have h_take : log.take (k + 1) = log.take k ++ [st] := by
        rw [List.take_add_one, h_e]; rfl
      have h_le := runtimeFold_idx_le cfg ⟨0, genesis⟩ ((log.take k).map SignedAction.toLedger)
      rw [List.length_map, List.length_take] at h_le
      dsimp only at h_le
      rw [h_take, List.map_append, runtimeFold_append] at h_accepted
      simp only [List.map_cons, List.map_nil] at h_accepted
      rw [truthState, h_e, h_take, List.map_append, List.map_cons, List.map_nil]
      dsimp only
      cases h_s : runtimeStep cfg (runtimeFold cfg ⟨0, genesis⟩ ((log.take k).map SignedAction.toLedger)).state
          (runtimeFold cfg ⟨0, genesis⟩ ((log.take k).map SignedAction.toLedger)).idx st with
      | error e =>
        rw [runtimeFold, h_s] at h_accepted
        dsimp only [runtimeFold] at h_accepted
        omega
      | ok es' =>
        rw [runtimeFold, h_s] at h_accepted
        dsimp only [runtimeFold] at h_accepted
        have h_k : (runtimeFold cfg ⟨0, genesis⟩ ((log.take k).map SignedAction.toLedger)).idx = k := by omega
        rw [runtimeReplay_snoc_ok cfg genesis _ st es' h_s, ih h_k]
        unfold runtimeReplay
        rw [h_k] at h_s
        rw [h_s]

/-! ## The step VM computes them -/

/-- **An accepted step lands on the true root**, whoever built the
    bundle.  The step may carry any nonce: neither the leaf nor the
    verifier reads it. -/
@[api] theorem kernelStepApply_eq_truthRoot (hH : Bridge.Hash32 H) (cfg : RuntimeConfig)
    (genesis es' : ExtendedState)
    (log : List SignedAction) (i : LogIndex) (st : SignedAction) (step : KernelStep)
    (r : StateCommit) (h_entry : log[i]? = some st)
    (h_action : step.signedAction.action = st.action)
    (h_signer : step.signedAction.signer = st.signer)
    (h_pre : step.preStateCommit = truthRoot H cfg genesis log i) (h_idx : step.l2LogIndex = i)
    (h_admitted : runtimeStep cfg (truthState cfg genesis log i) i st = .ok es')
    (h_wf : StateCellsWellFormed (truthState cfg genesis log i))
    (h_bounds : ExtendedState.CanonicalBounds (truthState cfg genesis log i))
    (h_cf : Bridge.CollisionFreeOn
      (verifierPreimages H (truthState cfg genesis log i) st step.bundle)
      (cutHash H))
    (h : kernelStepApply H step = some r) :
    r = truthRoot H cfg genesis log (i + 1) := by
  unfold kernelStepApply at h
  rw [h_pre, h_idx, verifierPostRootMultiWith_signed H _ h_action h_signer] at h
  rw [truthRoot, truthState_succ h_entry h_admitted]
  exact verifierPostRootMulti_sound hH _ st i step.bundle r h_wf h_bounds h_cf h

/-! ## The signature gate agrees with admission -/

/-- What a terminal step hashes beyond the action's leaf: the step's own
    pre-images and the registry opening's. -/
def terminatePreimages (H : ByteArray → ByteArray) (es : ExtendedState) (st : LedgerAction)
    (b : MultiBundle)
    (registryValue : ByteArray) (registryProof : SmtMultiProof) : List ByteArray :=
  verifierPreimages H es st b ++
    (registryValue :: getCellValue es (.registry st.signer) ::
      registryProof.preimages H
        [openedAt H (.registry st.signer) registryValue])

/-- A registered key's cell is never empty, the empty key's included. -/
private theorem encode_key_ne_nil (pk : ByteArray) : Encodable.encode (T := ByteArray) pk ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [Encodable.encode, encodeBytesList, cborHeadEncode_length] at this

/-- An admitted signer's registry cell holds the key its signature
    verified under. -/
private theorem registered_of_runtimeStep_ok {cfg : RuntimeConfig} {es es' : ExtendedState}
    {i : Nat} {st : SignedAction} (h : runtimeStep cfg es i st = .ok es') :
    ∃ pk, es.registry[st.signer]? = some pk ∧
      cfg.verify pk (signingInput st.action st.signer (expectsNonce es st.signer)
        cfg.deploymentId) st.sig = true := by
  obtain ⟨h_adm, _⟩ := (runtimeStep_ok_iff cfg es es' i st).mp h
  obtain ⟨_, ⟨h_nonce, pk, h_pk, _, h_v⟩, _⟩ := h_adm.1
  refine ⟨pk, h_pk, ?_⟩
  exact h_nonce ▸ h_v

/-- **An admitted entry passes the game's signature gate** once the
    registry cell and the bundle carry the state's own values. -/
private theorem signatureAdmissible_of_admitted {cfg : RuntimeConfig} {es es' : ExtendedState}
    {i : Nat} {st : SignedAction} {step : KernelStep}
    (h_action : step.signedAction.action = st.action)
    (h_signer : step.signedAction.signer = st.signer)
    (h_sig : step.signedAction.sig = st.sig)
    (h_admitted : runtimeStep cfg es i st = .ok es') (h_bounds : ExtendedState.CanonicalBounds es)
    (h_read : bundleValueAt step.bundle (.nonce st.signer)
      = some (getCellValue es (.nonce st.signer))) :
    signatureAdmissible cfg.verify cfg.deploymentId step
      (getCellValue es (.registry st.signer)) = true := by
  obtain ⟨pk, h_pk, h_v⟩ := registered_of_runtimeStep_ok h_admitted
  have h_key : registryCellKey (getCellValue es (.registry st.signer)) = some pk := by
    have h_dec := byteArray_roundtrip_empty pk
      (registry_size_lt_of_canonicalBounds es _ _ h_pk h_bounds)
    unfold registryCellKey getCellValue
    simp only [h_pk]
    rw [if_neg]
    · simp only [h_dec]
    · intro h_size
      exact encode_key_ne_nil pk (by simpa [ByteArray.size] using h_size)
  have h_nonce : frontierNonce step.bundle st.signer = some (expectsNonce es st.signer) := by
    unfold frontierNonce
    rw [h_read]
    simp only [getCellValue]
    rw [nat_roundtrip_empty _ (expectsNonce_lt_of_canonicalBounds es _ h_bounds)]
  unfold signatureAdmissible
  rw [h_key, h_signer, h_action, h_sig, h_nonce]
  exact h_v

/-- The signer's nonce cell is one the verifier opens. -/
private theorem nonce_mem_frontier (es : ExtendedState) (st : SignedAction)
    (h_inj : KeyInjectiveOn H
      (verifierCells st.action st.signer es.bridge.nextWdId)) :
    CellTag.nonce st.signer ∈ multiFrontierOf H st.action st.signer es.bridge.nextWdId :=
  mem_frontierOf_of_mem _ h_inj _ (List.mem_cons_of_mem _ (List.mem_append_left _ (by
    unfold Action.writeCells
    cases st.action <;> simp)))

/-! ## Settlement -/

/-- The status a terminal step gives when its responder, the side whose
    turn it is, wins or loses. -/
def outcome (turn : TurnSide) (responderWins : Prop) [Decidable responderWins] :
    GameStatus :=
  if responderWins then
    match turn with | .sequencer => .sequencerWon | .challenger => .challengerWon
  else
    match turn with | .sequencer => .challengerWon | .challenger => .sequencerWon

/-- **Every settled terminal step, read back.**  The action was
    authenticated; and either the responder lost outright, or the step VM
    ran from the committed pre-state at the disputed index and its answer
    decided. -/
private theorem terminate_ok_inversion {verify : PublicKey → ByteArray → Signature → Bool}
    {gs gs' : GameState} {step : KernelStep} {actionProof registryProof : SmtMultiProof}
    {registryValue : ByteArray}
    (h : applyTransitionWith H verify gs
      (.terminateOnSingleStep step actionProof registryValue registryProof) = .ok gs') :
    gs.range.high.idx = gs.range.low.idx + 1 ∧
    step.signedAction.sig.size = 65 ∧
    verifyActionProof H gs.actionsRoot gs.range.low.idx (actionLeafValue H step.signedAction)
      actionProof = true ∧
    Action.fieldsBounded step.signedAction.action ∧
    (gs'.status = outcome gs.turn False ∨
      step.preStateCommit = gs.range.low.commit ∧ step.l2LogIndex = gs.range.low.idx ∧
      verifyStateCell H gs.range.low.commit (.registry step.signedAction.signer)
        registryValue registryProof = true ∧
      ∃ c, kernelStepApply H step = some c ∧
        gs'.status = outcome gs.turn ((if signatureAdmissible verify gs.deploymentId step
          registryValue then c else gs.range.low.commit) = gs.range.high.commit)) := by
  simp only [applyTransitionWith] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h_single
  split at h
  · cases h
  split at h
  · cases h
  rename_i h_auth
  simp only [not_or, Decidable.not_not] at h_auth
  have h_one : gs.range.high.idx = gs.range.low.idx + 1 := by
    simpa [DisputedRange.isSingleStep] using h_single
  refine ⟨h_one, h_auth.1, h_auth.2.1, h_auth.2.2, ?_⟩
  split at h
  · cases h; exact .inl rfl
  rename_i h_pre
  simp only [not_or, Decidable.not_not] at h_pre
  split at h
  · cases h
  rename_i h_reg
  split at h
  · cases h; exact .inl rfl
  · rename_i c h_c
    refine .inr ⟨h_pre.1, h_pre.2, Decidable.not_not.mp h_reg, c, h_c, ?_⟩
    generalize (if signatureAdmissible verify gs.deploymentId step registryValue then c
      else gs.range.low.commit) = r at h ⊢
    split at h <;> rename_i h_eq <;> cases h
    · exact (if_pos h_eq).symm
    · exact (if_neg h_eq).symm

/-- **Inversion: a terminate only settles on an authenticated
    action.**  Any `.ok` outcome of `terminateOnSingleStep` implies
    the executed action's signature has the fixed 65-byte width and
    its signature-bound leaf opens at the disputed index against the
    game's anchored actions root. -/
@[headline "SB" "Terminate settles only authenticated actions"]
theorem terminate_ok_requires_authentication
    {verify : PublicKey → ByteArray → Signature → Bool}
    {gs gs' : GameState} {step : KernelStep} {actionProof : SmtMultiProof}
    {registryValue : ByteArray} {registryProof : SmtMultiProof}
    (h_apply : applyTransitionWith H verify gs
      (.terminateOnSingleStep step actionProof registryValue registryProof)
      = .ok gs') :
    step.signedAction.sig.size = 65 ∧
      verifyActionProof H gs.actionsRoot gs.range.low.idx
        (actionLeafValue H step.signedAction) actionProof = true :=
  have h := terminate_ok_inversion h_apply
  ⟨h.2.1, h.2.2.1⟩

/-- The registry cell is a live one, so its key is apart from every other
    live cell's. -/
theorem registry_key_apart {es : ExtendedState} {st : LedgerAction} {n : Nat}
    {pk : PublicKey} (h_pk : es.registry[st.signer]? = some pk)
    (h_inj : KeyInjectiveOn H (stepCells es st n)) :
    ∀ u, getCellValue es u ≠ canonicalAbsentValue u →
      smtCellKey H u = smtCellKey H (.registry st.signer) →
      u = .registry st.signer := by
  intro u h_u h_key
  refine h_inj u (List.mem_append_right _ (mem_stateCellTags_of_live es u h_u)) _
    (List.mem_append_right _ (mem_stateCellTags_of_live es (.registry st.signer) ?_)) h_key
  intro h_abs
  have h_size := congrArg ByteArray.size h_abs
  simp only [getCellValue, h_pk, canonicalAbsentValue] at h_size
  exact encode_key_ne_nil pk (by simpa [ByteArray.size] using h_size)

/-- **The settlement argument**, for a step that spells the log's entry
    up to its nonce field. -/
private theorem terminate_challengerWon (hH : Bridge.Hash32 H) (cfg : RuntimeConfig)
    (genesis es' : ExtendedState)
    (log : List SignedAction) (gs gs' : GameState) (step : KernelStep)
    (actionProof registryProof : SmtMultiProof) (registryValue : ByteArray) (st : SignedAction)
    (h_action : step.signedAction.action = st.action)
    (h_signer : step.signedAction.signer = st.signer) (h_sig : step.signedAction.sig = st.sig)
    (h_turn : gs.turn = .sequencer)
    (h_disagree : inDisagreementWithTruth (truthRoot H cfg genesis log) gs)
    (h_entry : log[gs.range.low.idx]? = some st)
    (h_admitted : runtimeStep cfg (truthState cfg genesis log gs.range.low.idx)
      gs.range.low.idx st = .ok es')
    (h_wf : StateCellsWellFormed (truthState cfg genesis log gs.range.low.idx))
    (h_bounds : ExtendedState.CanonicalBounds (truthState cfg genesis log gs.range.low.idx))
    (h_deployment : gs.deploymentId = cfg.deploymentId)
    (h_cf : Bridge.CollisionFreeOn
      (terminatePreimages H (truthState cfg genesis log gs.range.low.idx) st step.bundle
        registryValue registryProof) (cutHash H))
    (h_apply : applyTransitionWith H cfg.verify gs
      (.terminateOnSingleStep step actionProof registryValue registryProof) = .ok gs') :
    gs'.status = .challengerWon := by
  obtain ⟨h_low, h_high⟩ := h_disagree
  obtain ⟨h_one, _, _, _, h_lost | ⟨h_pre, h_idx, h_reg, c, h_c, h_status⟩⟩ :=
    terminate_ok_inversion h_apply
  · rw [h_lost, h_turn]; rfl
  have h_cfv := h_cf.mono (fun _ hx => List.mem_append_left _ hx)
  have h_fields := fieldsBounded_of_runtimeStep_ok h_admitted
  -- The step VM computed the true root.
  have h_true := kernelStepApply_eq_truthRoot hH cfg genesis es' log _ st step c h_entry h_action
    h_signer (h_pre.trans h_low) h_idx h_admitted h_wf h_bounds h_cfv h_c
  -- Its bundle, and the registry opening, carry the state's own values.
  have h_ok := bundleShapeOk_of_kernelStepApply h_c
  rw [h_pre, h_low, h_action, h_signer] at h_ok
  obtain ⟨h_src, h_read⟩ := bundleReads_of_shapeOk hH _ st step.bundle h_wf h_bounds
    h_fields h_cfv h_ok
  have h_inj := stepCells_keyInjective _ st _ h_wf h_fields (bundleNextWdId_lt step.bundle)
    (collisionFreeOn_stepCells h_cfv)
  obtain ⟨pk, h_pk, _⟩ := registered_of_runtimeStep_ok h_admitted
  rw [h_low, h_signer] at h_reg
  have h_value := verifyStateCell_sound hH _ _ _ _
    (stateCellEntries_distinct hH h_inj) (registry_key_apart h_pk h_inj)
    (h_cf.mono fun x hx => by
      simp only [terminatePreimages, verifierPreimages, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with h | h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
      · exact .inl (.inl (.inl (.inr h)))) h_reg
  change registryValue = getCellValue _ (.registry st.signer) at h_value
  -- So the signature gate agrees with the runtime's.
  have h_gate := signatureAdmissible_of_admitted h_action h_signer h_sig h_admitted h_bounds
    (h_read _ (nonce_mem_frontier _ st
      (h_src ▸ h_inj.mono fun _ => List.mem_append_left _)))
  rw [h_status, h_value, h_deployment, h_gate, if_pos rfl, h_true, ← h_one, h_turn]
  exact if_neg fun h => h_high h.symm

/-- **The honest challenger wins.**  The game has narrowed to one entry
    of the log, the challenger has kept the bisection invariant, and the
    sequencer owes the terminal step.  Whatever bundle and registry
    opening the sequencer supplies, a step that settles, settles against
    it. -/
@[headline "H" "Honest challenger wins"]
theorem honest_challenger_wins_against_invalid_state_root (hH : Bridge.Hash32 H)
    (cfg : RuntimeConfig)
    (genesis es' : ExtendedState) (log : List SignedAction) (gs gs' : GameState)
    (step : KernelStep) (actionProof registryProof : SmtMultiProof) (registryValue : ByteArray)
    (h_turn : gs.turn = .sequencer)
    (h_disagree : inDisagreementWithTruth (truthRoot H cfg genesis log) gs)
    (h_entry : log[gs.range.low.idx]? = some step.signedAction)
    (h_admitted : runtimeStep cfg (truthState cfg genesis log gs.range.low.idx)
      gs.range.low.idx step.signedAction = .ok es')
    (h_wf : StateCellsWellFormed (truthState cfg genesis log gs.range.low.idx))
    (h_bounds : ExtendedState.CanonicalBounds (truthState cfg genesis log gs.range.low.idx))
    (h_deployment : gs.deploymentId = cfg.deploymentId)
    (h_cf : Bridge.CollisionFreeOn
      (terminatePreimages H (truthState cfg genesis log gs.range.low.idx) step.signedAction
        step.bundle registryValue registryProof) (cutHash H))
    (h_apply : applyTransitionWith H cfg.verify gs
      (.terminateOnSingleStep step actionProof registryValue registryProof) = .ok gs') :
    gs'.status = .challengerWon :=
  terminate_challengerWon hH cfg genesis es' log gs gs' step actionProof registryProof registryValue
    step.signedAction rfl rfl rfl h_turn h_disagree h_entry h_admitted h_wf h_bounds h_deployment
    h_cf h_apply

/-- **…against any action the sequencer names.**  The batch commits the
    log's entry at the disputed index, so the action the sequencer runs
    is that entry's or its terminate does not settle.
    Strategy: two leaves open at one index, so their kind, signer, fields
    and signature agree (`actionProof_binds_action`); the fields name the
    action (`actionFieldsForL1_injective`). -/
@[headline "SB" "Anchored challenger wins"]
theorem anchored_challenger_wins (hH : Bridge.Hash32 H) (cfg : RuntimeConfig)
    (genesis es' : ExtendedState)
    (log : List SignedAction) (gs gs' : GameState) (step : KernelStep)
    (actionProof trueProof registryProof : SmtMultiProof) (registryValue : ByteArray)
    (trueSt : SignedAction) (h_turn : gs.turn = .sequencer)
    (h_disagree : inDisagreementWithTruth (truthRoot H cfg genesis log) gs)
    (h_entry : log[gs.range.low.idx]? = some trueSt) (h_true_sig : trueSt.sig.size = 65)
    (h_committed : verifyActionProof H gs.actionsRoot gs.range.low.idx (actionLeafValue H trueSt)
      trueProof = true)
    (h_admitted : runtimeStep cfg (truthState cfg genesis log gs.range.low.idx)
      gs.range.low.idx trueSt = .ok es')
    (h_wf : StateCellsWellFormed (truthState cfg genesis log gs.range.low.idx))
    (h_bounds : ExtendedState.CanonicalBounds (truthState cfg genesis log gs.range.low.idx))
    (h_deployment : gs.deploymentId = cfg.deploymentId)
    (h_cf_action : Bridge.CollisionFreeOn
      (actionBindingPreimages H gs.range.low.idx step.signedAction trueSt actionProof trueProof)
      (cutHash H))
    (h_cf : Bridge.CollisionFreeOn
      (terminatePreimages H (truthState cfg genesis log gs.range.low.idx) trueSt step.bundle
        registryValue registryProof) (cutHash H))
    (h_apply : applyTransitionWith H cfg.verify gs
      (.terminateOnSingleStep step actionProof registryValue registryProof) = .ok gs') :
    gs'.status = .challengerWon := by
  obtain ⟨_, h_size, h_auth, h_fields, _⟩ := terminate_ok_inversion h_apply
  obtain ⟨h_action, h_signer, h_sig⟩ := actionProof_binds_action hH gs.actionsRoot gs.range.low.idx
    h_fields (fieldsBounded_of_runtimeStep_ok h_admitted) h_size h_true_sig actionProof trueProof
    h_cf_action h_auth h_committed
  exact terminate_challengerWon hH cfg genesis es' log gs gs' step actionProof registryProof
    registryValue trueSt h_action h_signer h_sig h_turn h_disagree h_entry h_admitted h_wf
    h_bounds h_deployment h_cf h_apply

/-- **The step built from the true pre-state always settles**, and its
    responder wins exactly when the range's upper claim is the true
    root. -/
@[api] theorem honest_terminate_settles (hH : Bridge.Hash32 H) (cfg : RuntimeConfig)
    (genesis es' : ExtendedState)
    (log : List SignedAction) (gs : GameState) (st : SignedAction) (actionProof : SmtMultiProof)
    (h_status : gs.status = .inProgress) (h_single_step : gs.range.isSingleStep)
    (h_no_pending : gs.pendingMidpoint = none)
    (h_low : gs.range.low.commit = truthRoot H cfg genesis log gs.range.low.idx)
    (h_entry : log[gs.range.low.idx]? = some st) (h_sig : st.sig.size = 65)
    (h_committed : verifyActionProof H gs.actionsRoot gs.range.low.idx (actionLeafValue H st)
      actionProof = true)
    (h_adjudicable : FaultProofAdjudicable st.action = true)
    (h_admitted : runtimeStep cfg (truthState cfg genesis log gs.range.low.idx)
      gs.range.low.idx st = .ok es')
    (h_wf : StateCellsWellFormed (truthState cfg genesis log gs.range.low.idx))
    (h_bounds : ExtendedState.CanonicalBounds (truthState cfg genesis log gs.range.low.idx))
    (h_deployment : gs.deploymentId = cfg.deploymentId)
    (h_cf : Bridge.CollisionFreeOn
      ((stepCells (truthState cfg genesis log gs.range.low.idx) st
        (truthState cfg genesis log gs.range.low.idx).bridge.nextWdId).map cellKeyPreimage)
      H) :
    applyTransitionWith H cfg.verify gs
        (.terminateOnSingleStep
          (buildKernelStep H (truthState cfg genesis log gs.range.low.idx) st gs.range.low.idx)
          actionProof
          (getCellValue (truthState cfg genesis log gs.range.low.idx) (.registry st.signer))
          (proveStateCells H (truthState cfg genesis log gs.range.low.idx)
            [.registry st.signer]))
      = .ok { gs with
          status := outcome gs.turn
            (truthRoot H cfg genesis log gs.range.high.idx = gs.range.high.commit) } := by
  have h_fields := fieldsBounded_of_runtimeStep_ok h_admitted
  have h_inj := stepCells_keyInjective _ st _ h_wf h_fields h_bounds.bs_nxt h_cf
  obtain ⟨pk, h_pk, _⟩ := registered_of_runtimeStep_ok h_admitted
  have h_vm : kernelStepApply H (buildKernelStep H (truthState cfg genesis log gs.range.low.idx) st
      gs.range.low.idx) = some (truthRoot H cfg genesis log gs.range.high.idx) := by
    rw [show gs.range.high.idx = gs.range.low.idx + 1 from h_single_step, truthRoot,
      truthState_succ h_entry h_admitted]
    exact verifierPostRootMulti_complete hH _ st _ h_adjudicable h_wf h_bounds
      h_fields h_cf
  have h_reg := verifyStateCell_proveStateCells hH _ _
    (stateCellEntries_distinct hH h_inj) (registry_key_apart h_pk h_inj)
  have h_gate := signatureAdmissible_of_admitted (st := st)
    (step := buildKernelStep H (truthState cfg genesis log gs.range.low.idx) st gs.range.low.idx)
    rfl rfl rfl h_admitted h_bounds
    (bundleReads_stepMultiBundle _ st _
      (nonce_mem_frontier _ st (h_inj.mono fun _ => List.mem_append_left _)))
  have h_low' : commitExtendedStateWith H (truthState cfg genesis log gs.range.low.idx)
    = gs.range.low.commit := h_low.symm
  simp only [applyTransitionWith]
  rw [h_vm, if_neg (by simp [h_status]), if_neg (by simp [h_single_step]),
    if_neg (by simp [h_no_pending]),
    if_neg (by simpa [buildKernelStep, h_sig, h_committed] using h_fields),
    if_neg (by simp [buildKernelStep, h_low']), if_neg (by
      rw [h_low]; exact fun h => h h_reg)]
  dsimp only
  rw [h_deployment, h_gate, if_pos rfl]
  unfold outcome
  split <;> rfl

/-- **The honest sequencer wins.**  When both ends of a one-entry range
    are true roots, the step built from the state itself is accepted and
    settles for the sequencer. -/
@[headline "H" "Honest sequencer wins"]
theorem honest_sequencer_wins (hH : Bridge.Hash32 H) (cfg : RuntimeConfig)
    (genesis es' : ExtendedState)
    (log : List SignedAction) (gs : GameState) (st : SignedAction) (actionProof : SmtMultiProof)
    (h_status : gs.status = .inProgress) (h_single_step : gs.range.isSingleStep)
    (h_no_pending : gs.pendingMidpoint = none) (h_turn : gs.turn = .sequencer)
    (h_low : gs.range.low.commit = truthRoot H cfg genesis log gs.range.low.idx)
    (h_high : gs.range.high.commit = truthRoot H cfg genesis log gs.range.high.idx)
    (h_entry : log[gs.range.low.idx]? = some st) (h_sig : st.sig.size = 65)
    (h_committed : verifyActionProof H gs.actionsRoot gs.range.low.idx (actionLeafValue H st)
      actionProof = true)
    (h_adjudicable : FaultProofAdjudicable st.action = true)
    (h_admitted : runtimeStep cfg (truthState cfg genesis log gs.range.low.idx)
      gs.range.low.idx st = .ok es')
    (h_wf : StateCellsWellFormed (truthState cfg genesis log gs.range.low.idx))
    (h_bounds : ExtendedState.CanonicalBounds (truthState cfg genesis log gs.range.low.idx))
    (h_deployment : gs.deploymentId = cfg.deploymentId)
    (h_cf : Bridge.CollisionFreeOn
      ((stepCells (truthState cfg genesis log gs.range.low.idx) st
        (truthState cfg genesis log gs.range.low.idx).bridge.nextWdId).map cellKeyPreimage)
      H) :
    applyTransitionWith H cfg.verify gs
        (.terminateOnSingleStep
          (buildKernelStep H (truthState cfg genesis log gs.range.low.idx) st gs.range.low.idx)
          actionProof
          (getCellValue (truthState cfg genesis log gs.range.low.idx) (.registry st.signer))
          (proveStateCells H (truthState cfg genesis log gs.range.low.idx)
            [.registry st.signer]))
      = .ok { gs with status := .sequencerWon } := by
  rw [honest_terminate_settles hH cfg genesis es' log gs st actionProof h_status h_single_step
    h_no_pending h_low h_entry h_sig h_committed h_adjudicable h_admitted h_wf h_bounds
    h_deployment h_cf, h_turn, outcome, if_pos h_high.symm]

end FaultProof
end LegalKernel
