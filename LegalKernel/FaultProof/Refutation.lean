-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Runtime.CanonicalReachable
import LegalKernel.Runtime.L1Deposits

/-!
LegalKernel.FaultProof.Refutation: what L1 says of one segment of a claim
(remediation plan RF.2a, RF.2b; Genesis Plan §12.4;
`docs/planning/refutation_protocol_design.md` §3 and §8).

A claim lists the root after every segment of the action list.
`refuteSegment` takes two neighbours of that list, `pre` and `post`, runs
the segment's entries from `pre` on cells that somebody opened, and
answers whether `post` is what comes out.  An entry is a slot of a
posting, an action from the queue or a deposit.

* `refute_sound`: from a true `pre`, whatever was opened, an answer is
  the right one.
* `refute_complete`: from a true `pre`, whoever knows the ledger gets an
  answer.  So a false `post` can always be refuted, and a true one never.

`advance` runs a part of a segment and gives the root it reached, from
which a later transaction may go on (`refuteFrom_append`).

L1 holds a root with its last byte, the kind of node at the top of the
tree, moved to the front (`l1Root`).  That makes it a field element, so a
blob can hold it, and loses nothing (`wholeRoot_l1Root`).

This module is **not** part of the trusted computing base.
-/

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.Runtime

variable {H : ByteArray → ByteArray}

/-! ## A root on L1 -/

/-- A state root as L1 holds it: its last byte first.  That byte is 0, 1 or
    2, so the whole is a field element. -/
def l1Root (root : StateCommit) : ByteArray := root.extract 31 32 ++ root.extract 0 31

/-- Is there a claimed root?  A place no blob of the claim has holds the
    empty string. -/
def isL1Root (e : ByteArray) : Bool := e.size == 32

/-- The root that L1 holds as `e`. -/
def wholeRoot (e : ByteArray) : StateCommit := e.extract 1 32 ++ e.extract 0 1

/-- A root on L1 is there. -/
theorem isL1Root_l1Root {root : StateCommit} (h : root.size = 32) :
    isL1Root (l1Root root) = true := by
  simp [isL1Root, l1Root, ByteArray.size_append, ByteArray.size_extract, h]

/-- L1 loses nothing of a root. -/
theorem wholeRoot_l1Root {root : StateCommit} (h : root.size = 32) :
    wholeRoot (l1Root root) = root := by
  have h_first : (root.extract 31 32).size = 1 := by simp [ByteArray.size_extract, h]
  have h_rest : (root.extract 0 31).size = 31 := by simp [ByteArray.size_extract, h]
  unfold wholeRoot l1Root
  rw [ByteArray.extract_append_eq_right h_first.symm (by rw [h_first, h_rest]),
    ByteArray.extract_append_eq_left h_first.symm,
    ByteArray.extract_append_extract]
  simp [← h]

/-! ## The verdict -/

/-- The root after one entry of the action list, from the root before it
    and the opened cells.  `none` means the cells are not the entry's. -/
def entryPostRoot (H : ByteArray → ByteArray) (verify : PublicKey → ByteArray → Signature → Bool)
    (T : PolicyTable) (d : ByteArray) (record : List L1Deposit) (preRoot : StateCommit) (idx : Nat)
    (b : MultiBundle) : ListEntry → Option StateCommit
  | .posted rates slots => slotPostRoot H verify T d preRoot idx rates slots b
  | .queued account action => actionPostRoot H verify T d preRoot idx ⟨action, account, .queued⟩ b
  | .deposit id => match record[id]? with
    | some deposit => actionPostRoot H verify T d preRoot idx (deposit.ledgerAction id) b
    | none => some preRoot

/-- **Run entries of the action list from a root.**  Each entry has its
    place in the list and its bundle; an entry with no bundle opens no
    cell.  The result is the root after the last one. -/
def advance (H : ByteArray → ByteArray) (verify : PublicKey → ByteArray → Signature → Bool)
    (T : PolicyTable) (d : ByteArray) (record : List L1Deposit) :
    StateCommit → List (Nat × ListEntry) → List MultiBundle → Option StateCommit
  | root, [], _ => some root
  | root, (idx, e) :: seg, bundles =>
    (entryPostRoot H verify T d record root idx (bundles.headD emptyBundle) e).bind fun next =>
      advance H verify T d record next seg bundles.tail

/-- What L1 says of a claimed root. -/
inductive Verdict where
  /-- It is false. -/
  | refuted
  /-- It is true if the root before it is. -/
  | upheld
  /-- Something shown does not open; nothing follows. -/
  | badWitness
  deriving Repr, DecidableEq

/-- What L1 says of the claim that `post` follows once the entries of `seg`
    have run from `root`.  A `post` that is not there is false whatever the
    entries do. -/
def refuteFrom (H : ByteArray → ByteArray) (verify : PublicKey → ByteArray → Signature → Bool)
    (T : PolicyTable) (d : ByteArray) (record : List L1Deposit) (root : StateCommit)
    (seg : List (Nat × ListEntry)) (post : ByteArray) (bundles : List MultiBundle) : Verdict :=
  if isL1Root post = false then .refuted
  else match advance H verify T d record root seg bundles with
    | none => .badWitness
    | some r => if l1Root r = post then .upheld else .refuted

/-- **What L1 says of the claim that `post` follows `pre`** over the
    segment `seg`. -/
def refuteSegment (H : ByteArray → ByteArray) (verify : PublicKey → ByteArray → Signature → Bool)
    (T : PolicyTable) (d : ByteArray) (record : List L1Deposit) (seg : List (Nat × ListEntry))
    (pre post : ByteArray) (bundles : List MultiBundle) : Verdict :=
  refuteFrom H verify T d record (wholeRoot pre) seg post bundles

/-- Two runs, one from where the other stopped, are one run. -/
theorem advance_append (verify : PublicKey → ByteArray → Signature → Bool) (T : PolicyTable)
    (d : ByteArray) (record : List L1Deposit) (seg rest : List (Nat × ListEntry)) :
    ∀ (root : StateCommit) (bundles more : List MultiBundle), bundles.length = seg.length →
      advance H verify T d record root (seg ++ rest) (bundles ++ more) =
        (advance H verify T d record root seg bundles).bind fun r =>
          advance H verify T d record r rest more := by
  induction seg with
  | nil =>
    intro root bundles more h
    rw [List.length_eq_zero_iff.mp h]; rfl
  | cons e seg ih =>
    intro root bundles more h
    match bundles, h with
    | b :: bundles, h =>
      simp only [List.cons_append, advance, List.headD_cons, List.tail_cons, Option.bind_assoc]
      exact congrArg _ (funext fun next => ih next bundles more (Nat.succ.inj h))

/-- **A refutation may stop between two entries.**  Going on from the root
    `advance` reached gives the verdict of the whole segment. -/
@[api] theorem refuteFrom_append (verify : PublicKey → ByteArray → Signature → Bool)
    (T : PolicyTable) (d : ByteArray) (record : List L1Deposit)
    (seg rest : List (Nat × ListEntry)) (root r : StateCommit) (post : ByteArray)
    (bundles more : List MultiBundle) (h_len : bundles.length = seg.length)
    (h : advance H verify T d record root seg bundles = some r) :
    refuteFrom H verify T d record root (seg ++ rest) post (bundles ++ more) =
      refuteFrom H verify T d record r rest post more := by
  unfold refuteFrom
  rw [advance_append verify T d record seg rest root bundles more h_len, h, Option.bind_some]

/-! ## The ledger's side -/

/-- What has to hold before some entries of the list for L1 to judge them.
    It holds at every entry if it holds at genesis (`SegmentReady.run`). -/
structure SegmentReady (es : ExtendedState) (seg : List (Nat × ListEntry)) : Prop where
  /-- The cell keys fit their widths. -/
  cells : StateCellsWellFormed es
  /-- So does every field. -/
  bounds : ExtendedState.CanonicalBounds es
  /-- The places in the list fit eight bytes. -/
  index : ∀ e ∈ seg, e.1 < 256 ^ 8
  /-- So does every nonce, to the end. -/
  nonces : ∀ a, expectsNonce es a + seg.length < 256 ^ 8

/-- Room to the end of a segment is room for its first entry. -/
private theorem headRoom_one {es : ExtendedState} {idx n : Nat} (h_index : idx < 256 ^ 8)
    (h : ∀ a, expectsNonce es a + (n + 1) < 256 ^ 8) : HeadRoom ⟨idx, es⟩ 1 := by
  refine ⟨h_index, fun a => Nat.lt_of_le_of_lt (Nat.add_le_add_left ?_ _) (h a)⟩
  exact Nat.succ_le_succ (Nat.zero_le _)

/-- What holds before an entry holds after it, for the rest. -/
theorem SegmentReady.step (cfg : RuntimeConfig) (record : List L1Deposit) {es : ExtendedState}
    {idx : Nat} {e : ListEntry} {seg : List (Nat × ListEntry)}
    (h : SegmentReady es ((idx, e) :: seg)) :
    SegmentReady (e.run cfg record es idx) seg := by
  have h_tail : ∀ x ∈ seg, x.1 < 256 ^ 8 := fun x hx => h.index x (List.mem_cons_of_mem _ hx)
  have h_len : ∀ a, expectsNonce es a + (seg.length + 1) < 256 ^ 8 := h.nonces
  have h_still : SegmentReady es seg :=
    ⟨h.cells, h.bounds, h_tail, fun a => Nat.lt_of_succ_lt (h_len a)⟩
  rw [ListEntry.run_eq_action]
  cases e.action? record es with
  | none => exact h_still
  | some st =>
    simp only [Option.map_some, Option.getD_some, runOrSkip]
    split
    · next es' hok =>
      have h_reach : RuntimeReachable cfg ⟨idx, es⟩ ⟨idx + 1, es'⟩ := .step idx st es' (Nat.le_refl _) hok (.refl _)
      have h_index : idx < 256 ^ 8 := h.index (idx, e) List.mem_cons_self
      have h_room : HeadRoom ⟨idx, es⟩ (idx + 1 - idx) := by
        rw [Nat.add_sub_cancel_left]
        exact headRoom_one h_index h_len
      have h_bounds : ExtendedState.CanonicalBounds es' :=
        canonicalBounds_of_runtimeReachable cfg ⟨idx, es⟩ ⟨idx + 1, es'⟩ h.bounds h_room h_reach
      have h_cells : StateCellsWellFormed es' :=
        stateCellsWellFormed_of_runtimeReachable cfg ⟨idx, es⟩ ⟨idx + 1, es'⟩ h.cells h_reach
      refine ⟨h_cells, h_bounds, h_tail, fun a => ?_⟩
      have h_nonce := (runtimeStep_fields cfg es es' idx st hok).2.1 a
      refine Nat.lt_of_le_of_lt
        (Nat.add_le_add_right h_nonce seg.length) ?_
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact h_len a
    · exact h_still

/-- **It holds along the whole list.** -/
@[api] theorem SegmentReady.run (cfg : RuntimeConfig) (record : List L1Deposit)
    (seg rest : List (Nat × ListEntry)) :
    ∀ es, SegmentReady es (seg ++ rest) → SegmentReady (runList cfg record es seg) rest := by
  induction seg with
  | nil => exact fun _ h => h
  | cons e seg ih => exact fun es h => ih _ (h.step cfg record)

/-- A state root is 32 bytes. -/
private theorem commit_size (hH : Hash32 H) (es : ExtendedState) :
    (commitExtendedStateWith H es).size = 32 := smtRoot_size hH _ _

/-! ## The honest side -/

/-- The bundle an honest party shows for an entry. -/
def entryBundle (H : ByteArray → ByteArray) (record : List L1Deposit) (es : ExtendedState)
    (e : ListEntry) : MultiBundle :=
  ((e.action? record es).map (stepMultiBundleWith H es)).getD emptyBundle

/-- The bundles an honest party shows for a segment. -/
def segmentBundles (H : ByteArray → ByteArray) (cfg : RuntimeConfig) (record : List L1Deposit) :
    ExtendedState → List (Nat × ListEntry) → List MultiBundle
  | _, [] => []
  | es, (idx, e) :: seg =>
    entryBundle H record es e :: segmentBundles H cfg record (e.run cfg record es idx) seg

/-! ## The strings that must not collide -/

/-- The strings whose collision could move the verdict on the entries: for
    each entry, those of its action at the state it finds. -/
def segmentPreimages (H : ByteArray → ByteArray) (cfg : RuntimeConfig) (record : List L1Deposit) :
    ExtendedState → List (Nat × ListEntry) → List MultiBundle → List ByteArray
  | _, [], _ => []
  | es, (idx, e) :: seg, bundles =>
    ((e.action? record es).map (verifierPreimages H es · (bundles.headD emptyBundle))).getD [] ++
      segmentPreimages H cfg record (e.run cfg record es idx) seg bundles.tail

/-- The strings that tell apart the cells the actions of a segment touch. -/
def segmentKeyPreimages (cfg : RuntimeConfig) (record : List L1Deposit) :
    ExtendedState → List (Nat × ListEntry) → List ByteArray
  | _, [] => []
  | es, (idx, e) :: seg =>
    ((e.action? record es).map (actionKeyPreimages es)).getD [] ++
      segmentKeyPreimages cfg record (e.run cfg record es idx) seg

/-- The fields of an action from the queue and of a deposit fit their
    widths: L1 read them from bytes of those widths, and
    `Encoding.headResult_fits` says it of a slot. -/
def _root_.LegalKernel.Runtime.ListEntry.Fits (record : List L1Deposit) : ListEntry → Prop
  | .posted .. => True
  | .queued _ action => Action.fieldsBounded action
  | .deposit id => ∀ d, record[id]? = some d → Action.fieldsBounded (d.action id)

/-- A deposit the bridge took fits. -/
@[api] theorem fits_of_bridgeAccepts {bridged : List ResourceId} {record : List L1Deposit}
    (h : BridgeAccepts bridged record) (id : DepositId) : (ListEntry.deposit id).Fits record := by
  intro d h_d
  have h_id : id < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h_d).1 h.ids
  have h_mem := List.mem_of_getElem? h_d
  have h_amount : d.entry.amountAt d.resource < 256 ^ 32 :=
    Nat.lt_of_le_of_lt (nat_le_sum_of_mem _ _
      (List.mem_map_of_mem (f := fun d' : L1Deposit => d'.entry.amountAt d.resource) h_mem))
      (h.bounded d.resource)
  have h_sum : d.userAmount + d.poolAmount < 256 ^ 32 := by
    simpa [L1Deposit.entry, DepositRecord.amountAt] using h_amount
  unfold L1Deposit.action
  split
  · exact ⟨d.resource.toNat_lt, d.recipient.toNat_lt,
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h_sum, h_id⟩
  · next h_pool =>
    exact ⟨d.recipient.toNat_lt, h_sum, h_id, Nat.lt_of_le_of_lt
      (Nat.le_trans (h.fee d h_mem h_pool).2 (Nat.le_add_left _ _)) h_sum⟩

/-! ## The answer is right -/

/-- A root returned for an entry is the root of what the ledger does. -/
private theorem entryPostRoot_sound (hH : Hash32 H) (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (record : List L1Deposit) (es : ExtendedState) (idx : Nat) (e : ListEntry) (b : MultiBundle)
    (r : StateCommit) (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_cf : CollisionFreeOn (((e.action? record es).map (verifierPreimages H es · b)).getD [])
      (cutHash H))
    (h : entryPostRoot H cfg.verify T cfg.deploymentId record (commitExtendedStateWith H es) idx b e
      = some r) :
    r = commitExtendedStateWith H (e.run cfg record es idx) := by
  cases e with
  | posted rates slots =>
    refine osp_adjudicates_runtimeStep hH cfg T h_policy h_only es idx rates slots b r h_wf h_bounds ?_ h
    simp only [ListEntry.action?, slotPreimages] at h_cf ⊢
    cases h_slot : headResult postedCodec slots <;> simpa [h_slot] using h_cf
  | queued account action =>
    exact actionPostRoot_sound hH cfg T h_policy h_only es idx _ b r h_wf h_bounds h_cf h
  | deposit id =>
    simp only [ListEntry.action?, entryPostRoot, ListEntry.run] at h_cf h ⊢
    cases h_rec : record[id]? with
    | none => rw [h_rec] at h; exact (Option.some.inj h).symm
    | some deposit =>
      rw [h_rec] at h h_cf
      exact actionPostRoot_sound hH cfg T h_policy h_only es idx _ b r h_wf h_bounds h_cf h

/-- A root `advance` returns is the root of what the ledger does. -/
@[api] theorem advance_sound (hH : Hash32 H) (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (record : List L1Deposit) (seg : List (Nat × ListEntry)) :
    ∀ (es : ExtendedState) (bundles : List MultiBundle) (r : StateCommit),
      SegmentReady es seg →
      CollisionFreeOn (segmentPreimages H cfg record es seg bundles) (cutHash H) →
      advance H cfg.verify T cfg.deploymentId record (commitExtendedStateWith H es) seg bundles
        = some r →
      r = commitExtendedStateWith H (runList cfg record es seg) := by
  induction seg with
  | nil => exact fun _ _ _ _ _ h => (Option.some.inj h).symm
  | cons e seg ih =>
    intro es bundles r h_ready h_cf h
    obtain ⟨next, h_next, h_rest⟩ := Option.bind_eq_some_iff.mp h
    have := entryPostRoot_sound hH cfg T h_policy h_only record es e.1 e.2 _ next h_ready.cells
      h_ready.bounds (h_cf.mono fun _ hx => List.mem_append_left _ hx) h_next
    rw [this] at h_rest
    exact ih _ _ r (h_ready.step cfg record)
      (h_cf.mono fun _ hx => List.mem_append_right _ hx) h_rest

/-- **An answer about a claimed root is the right one.**  Take a segment
    whose starting root is true, whatever cells somebody opened.  If L1
    answers, it refutes the claimed root exactly when that is not the root of
    the ledger after the segment.  So a true claim is never refuted. -/
@[headline "RF" "An answer about a claimed root is right"]
theorem refute_sound (hH : Hash32 H) (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (record : List L1Deposit) (es : ExtendedState) (seg : List (Nat × ListEntry))
    (post : ByteArray) (bundles : List MultiBundle) (h_ready : SegmentReady es seg)
    (h_cf : CollisionFreeOn (segmentPreimages H cfg record es seg bundles) (cutHash H))
    (h : refuteSegment H cfg.verify T cfg.deploymentId record seg
      (l1Root (commitExtendedStateWith H es)) post bundles ≠ .badWitness) :
    refuteSegment H cfg.verify T cfg.deploymentId record seg
        (l1Root (commitExtendedStateWith H es)) post bundles = .refuted ↔
      post ≠ l1Root (commitExtendedStateWith H (runList cfg record es seg)) := by
  have h_whole := wholeRoot_l1Root (commit_size hH es)
  unfold refuteSegment refuteFrom at h ⊢
  rw [h_whole] at h ⊢
  split at h
  · next h_form =>
    rw [ite_eq_left h_form]
    refine iff_of_true rfl fun h_eq => ?_
    rw [h_eq, isL1Root_l1Root (commit_size hH _)] at h_form
    cases h_form
  · next h_form =>
    rw [ite_eq_right h_form]
    split at h
    · exact absurd rfl h
    · next r h_run =>
      obtain rfl := advance_sound hH cfg T h_policy h_only record seg es bundles r h_ready
        h_cf h_run
      split
      · next h_eq => exact iff_of_false (by decide) (not_not_intro h_eq.symm)
      · next h_ne => exact iff_of_true rfl (Ne.symm h_ne)

/-! ## There is always an answer -/

/-- The honest bundle for an entry gets the root of what the ledger does. -/
private theorem entryPostRoot_complete (hH : Hash32 H) (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (record : List L1Deposit) (es : ExtendedState) (idx : Nat) (e : ListEntry)
    (h_fits : e.Fits record) (h_wf : StateCellsWellFormed es)
    (h_bounds : ExtendedState.CanonicalBounds es)
    (h_cf : CollisionFreeOn (((e.action? record es).map (actionKeyPreimages es)).getD []) H) :
    entryPostRoot H cfg.verify T cfg.deploymentId record (commitExtendedStateWith H es) idx
        (entryBundle H record es e) e
      = some (commitExtendedStateWith H (e.run cfg record es idx)) := by
  cases e with
  | posted rates slots =>
    have h_bundle : entryBundle H record es (.posted rates slots) = slotBundle H es rates slots := by
      simp only [entryBundle, ListEntry.action?, slotBundle]
      cases headResult postedCodec slots <;> rfl
    rw [h_bundle]
    refine slot_step_total hH cfg T h_policy h_only es idx rates slots h_wf h_bounds ?_
    simp only [ListEntry.action?, slotKeyPreimages] at h_cf ⊢
    cases h_slot : headResult postedCodec slots <;> simpa [h_slot] using h_cf
  | queued account action =>
    exact actionPostRoot_complete hH cfg T h_policy h_only es idx _ h_wf h_bounds h_fits h_cf
  | deposit id =>
    simp only [ListEntry.action?, entryPostRoot, ListEntry.run, entryBundle] at h_cf ⊢
    cases h_rec : record[id]? with
    | none => rfl
    | some deposit =>
      rw [h_rec] at h_cf
      exact actionPostRoot_complete hH cfg T h_policy h_only es idx (deposit.ledgerAction id) h_wf
        h_bounds (h_fits deposit h_rec) h_cf

/-- The honest bundles take `advance` to the end of the segment. -/
@[api] theorem advance_complete (hH : Hash32 H) (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (record : List L1Deposit) (seg : List (Nat × ListEntry)) :
    ∀ es : ExtendedState, SegmentReady es seg → (∀ e ∈ seg, e.2.Fits record) →
      CollisionFreeOn (segmentKeyPreimages cfg record es seg) H →
      advance H cfg.verify T cfg.deploymentId record (commitExtendedStateWith H es) seg
          (segmentBundles H cfg record es seg)
        = some (commitExtendedStateWith H (runList cfg record es seg)) := by
  induction seg with
  | nil => exact fun _ _ _ _ => rfl
  | cons e seg ih =>
    intro es h_ready h_fits h_cf
    refine Option.bind_eq_some_iff.mpr ⟨_, entryPostRoot_complete hH cfg T h_policy h_only record
      es e.1 e.2 (h_fits e List.mem_cons_self) h_ready.cells h_ready.bounds
      (h_cf.mono fun _ hx => List.mem_append_left _ hx), ?_⟩
    exact ih _ (h_ready.step cfg record) (fun x hx => h_fits x (List.mem_cons_of_mem _ hx))
      (h_cf.mono fun _ hx => List.mem_append_right _ hx)

/-- **Every segment has an answer.**  Whoever knows the ledger at a true
    starting root gets one: `upheld` for the true root after the segment, and
    `refuted` for anything else.  So no false root is safe behind an input L1
    has no answer for. -/
@[headline "RF" "Every false root can be refuted"]
theorem refute_complete (hH : Hash32 H) (cfg : RuntimeConfig) (T : PolicyTable)
    (h_policy : cfg.policy = T.toPolicy) (h_only : T.faultProofOnly = true)
    (record : List L1Deposit) (es : ExtendedState) (seg : List (Nat × ListEntry))
    (post : ByteArray) (h_ready : SegmentReady es seg) (h_fits : ∀ e ∈ seg, e.2.Fits record)
    (h_cf : CollisionFreeOn (segmentKeyPreimages cfg record es seg) H) :
    refuteSegment H cfg.verify T cfg.deploymentId record seg
        (l1Root (commitExtendedStateWith H es)) post (segmentBundles H cfg record es seg) =
      if post = l1Root (commitExtendedStateWith H (runList cfg record es seg)) then .upheld
      else .refuted := by
  have h_whole := wholeRoot_l1Root (commit_size hH es)
  unfold refuteSegment refuteFrom
  rw [h_whole, advance_complete hH cfg T h_policy h_only record seg es h_ready h_fits h_cf]
  by_cases h_eq : post = l1Root (commitExtendedStateWith H (runList cfg record es seg))
  · rw [ite_eq_left h_eq, h_eq, ite_eq_right (by rw [isL1Root_l1Root (commit_size hH _)]; decide)]
    exact ite_eq_left rfl
  · rw [ite_eq_right h_eq]
    split
    · rfl
    · exact ite_eq_right (Ne.symm h_eq)

end FaultProof
end LegalKernel
