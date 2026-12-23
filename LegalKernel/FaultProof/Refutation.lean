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

L1 holds 31 bytes of a root.  The byte it leaves out says whether the tree
has a single cell, no cell, or a node at its top.  A ledger that is
`Anchored` always has a node there, so nothing is lost (`wholeRoot`).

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

/-- A state root as L1 holds it: a zero byte, then the root's first 31.
    That makes it a field element, so a blob can hold it. -/
def l1Root (root : StateCommit) : ByteArray := ByteArray.mk #[0] ++ root.extract 0 31

/-- Has a claimed element the form of a root?  A place no blob of the claim
    has holds the empty string, which has not. -/
def isL1Root (e : ByteArray) : Bool := e.size == 32 && e.data[0]? == some 0

/-- The root that L1 holds `e` of, if its tree has a node at its top. -/
def wholeRoot (e : ByteArray) : StateCommit := e.extract 1 32 ++ ByteArray.mk #[2]

/-- A root on L1 has the form of one. -/
theorem isL1Root_l1Root {root : StateCommit} (h : root.size = 32) :
    isL1Root (l1Root root) = true := by
  have h_size : (l1Root root).size = 32 := by
    rw [l1Root, ByteArray.size_append, ByteArray.size_extract, h]; rfl
  have h_top : (l1Root root).data[0]? = some 0 := by
    rw [l1Root, ByteArray.data_append, Array.getElem?_append_left (by decide)]; rfl
  rw [isL1Root, h_size, h_top]; rfl

/-- L1 loses nothing of a root whose tree has a node at its top. -/
theorem wholeRoot_l1Root {root : StateCommit} (h : root.size = 32)
    (h_node : floats root = false) : wholeRoot (l1Root root) = root := by
  have h_len : root.data.toList.length = 32 := by simpa using h
  have h_last : root.data.toList[31]? = some 2 := by simpa [floats] using h_node
  apply ByteArray.ext; apply Array.toList_inj.mp
  have h_cut : (wholeRoot (l1Root root)).data.toList = root.data.toList.take 31 ++ [2] := by
    simp [wholeRoot, l1Root]
  rw [h_cut]
  obtain ⟨h_lt, h_get⟩ := List.getElem?_eq_some_iff.mp h_last
  rw [← h_get, List.take_append_getElem, List.take_of_length_le (by omega)]

/-! ## The verdict -/

/-- The root after one entry of the action list, from the root before it
    and the opened cells.  `none` means the cells are not the entry's. -/
def entryPostRoot (H : ByteArray → ByteArray) (verify : PublicKey → ByteArray → Signature → Bool)
    (T : PolicyTable) (d : ByteArray) (record : List L1Deposit) (preRoot : StateCommit) (idx : Nat)
    (b : MultiBundle) : ListEntry → Option StateCommit
  | .posted slots => slotPostRoot H verify T d preRoot idx slots b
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
    have run from `root`.  A `post` that is not a root is false whatever the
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

/-- The action an entry holds, if any. -/
def _root_.LegalKernel.Runtime.ListEntry.action? (record : List L1Deposit) (es : ExtendedState) :
    ListEntry → Option LedgerAction
  | .posted slots => (headResult postedCodec slots).map fun p => expandProjection es p
  | .queued account action => some ⟨action, account, .queued⟩
  | .deposit id => record[id]?.map (·.ledgerAction id)

/-- What an entry does is what its action does. -/
theorem run_eq_action (cfg : RuntimeConfig) (record : List L1Deposit) (es : ExtendedState)
    (idx : Nat) (e : ListEntry) :
    e.run cfg record es idx = ((e.action? record es).map (runOrSkip cfg es idx)).getD es := by
  cases e with
  | posted slots =>
    simp only [ListEntry.run, slotStep, ListEntry.action?]
    cases headResult postedCodec slots <;> rfl
  | queued => rfl
  | deposit id =>
    simp only [ListEntry.run, ListEntry.action?]
    cases record[id]? <;> rfl

/-- **An anchored ledger's tree always has a node at its top**: it has a
    price for an action and an account with a key, and neither ever goes
    away. -/
structure Anchored (es : ExtendedState) : Prop where
  /-- An action has a price. -/
  cost : es.actionCost ≠ 0
  /-- An account has a key. -/
  key : ∃ (a : ActorId) (pk : PublicKey), es.registry[a]? = some pk

/-- What has to hold before some entries of the list for L1 to judge them.
    It holds at every entry if it holds at genesis (`SegmentReady.run`). -/
structure SegmentReady (es : ExtendedState) (seg : List (Nat × ListEntry)) : Prop where
  /-- The cell keys fit their widths. -/
  cells : StateCellsWellFormed es
  /-- So does every field. -/
  bounds : ExtendedState.CanonicalBounds es
  /-- The tree has a node at its top. -/
  anchored : Anchored es
  /-- The places in the list fit eight bytes. -/
  index : ∀ e ∈ seg, e.1 < 256 ^ 8
  /-- So does every nonce, to the end. -/
  nonces : ∀ a, expectsNonce es a + seg.length < 256 ^ 8

/-- An action keeps an anchor. -/
private theorem anchored_step {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es') (h : Anchored es) :
    Anchored es' := by
  obtain ⟨_, _, _, h_reg, _, _, h_cost, _⟩ := runtimeStep_fields cfg es es' idx st hok
  refine ⟨h_cost ▸ h.cost, ?_⟩
  obtain ⟨a, pk, h_a⟩ := h.key
  rw [h_reg]
  have insert (b : ActorId) (new : PublicKey) : ∃ a pk, (es.registry.insert b new)[a]? = some pk :=
    ⟨b, new, by simp⟩
  cases st.action <;> first | exact ⟨a, pk, h_a⟩ | exact insert _ _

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
    ⟨h.cells, h.bounds, h.anchored, h_tail, fun a => Nat.lt_of_succ_lt (h_len a)⟩
  rw [run_eq_action]
  cases e.action? record es with
  | none => exact h_still
  | some st =>
    simp only [Option.map_some, Option.getD_some, runOrSkip]
    split
    · next es' hok =>
      have h_reach : RuntimeReachable cfg ⟨idx, es⟩ ⟨idx + 1, es'⟩ := .step st es' hok (.refl _)
      have h_index : idx < 256 ^ 8 := h.index (idx, e) List.mem_cons_self
      have h_room : HeadRoom ⟨idx, es⟩ (idx + 1 - idx) := by
        rw [Nat.add_sub_cancel_left]
        exact headRoom_one h_index h_len
      have h_bounds : ExtendedState.CanonicalBounds es' :=
        canonicalBounds_of_runtimeReachable cfg ⟨idx, es⟩ ⟨idx + 1, es'⟩ h.bounds h_room h_reach
      have h_cells : StateCellsWellFormed es' :=
        stateCellsWellFormed_of_runtimeReachable cfg ⟨idx, es⟩ ⟨idx + 1, es'⟩ h.cells h_reach
      refine ⟨h_cells, h_bounds, anchored_step hok h.anchored, h_tail, fun a => ?_⟩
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

/-- L1 loses nothing of an anchored ledger's root: it is a node's. -/
theorem wholeRoot_commit (hH : Hash32 H) {es : ExtendedState}
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h : Anchored es)
    (h_cf : CollisionFreeOn ((stateCellTags es).map cellKeyPreimage) H) :
    wholeRoot (l1Root (commitExtendedStateWith H es)) = commitExtendedStateWith H es := by
  refine wholeRoot_l1Root (commit_size hH es) ?_
  obtain ⟨a, pk, h_a⟩ := h.key
  have h_inj := keyInjectiveOn_of_collisionFree _ h_cf h_wf
  have h_distinct : BitsDistinctBelow smtDepth (stateCellEntries H es) :=
    stateCellEntries_bitsDistinct_of_live hH es fun t u ht hu =>
      h_inj t (mem_stateCellTags_of_live es t ht) u (mem_stateCellTags_of_live es u hu)
  -- The key's cell and the price's both hold a value.
  have h_key : getCellValue es (.registry a) ≠ canonicalAbsentValue (.registry a) := by
    simp only [getCellValue, h_a, canonicalAbsentValue]
    exact fun h_eq => encode_key_ne_nil pk (by simpa using congrArg (·.data.toList) h_eq)
  have h_cost : getCellValue es .actionCost ≠ canonicalAbsentValue .actionCost := fun h_eq => by
    have := (decodeNatCellValue_natCellValue _ h_bounds.cost_val).symm.trans
      ((congrArg decodeNatCellValue h_eq).trans (decodeNatCellValue_natCellValue 0 (by decide)))
    exact h.cost (Option.some.inj this)
  have h_reg := mem_stateCellEntries_of_ne_absent (H := H) es _
    (registry_tag_enumerated es a pk h_a) h_key
  have h_price := mem_stateCellEntries_of_ne_absent (H := H) es _
    (singleton_tags_enumerated es .actionCost (by decide)) h_cost
  cases h_f : floats (commitExtendedStateWith H es) with
  | false => rfl
  | true =>
    have h_one := smtRoot_floats hH _ _ h_distinct h_f
    match h_l : stateCellEntries H es, h_one with
    | [x], _ =>
      rw [h_l, List.mem_singleton] at h_reg h_price
      have := h_inj _ (registry_tag_enumerated es a pk h_a) _
        (singleton_tags_enumerated es .actionCost (by decide))
        (congrArg Prod.fst (h_reg.trans h_price.symm))
      cases this
    | [], _ => rw [h_l] at h_reg; cases h_reg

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
  | .posted _ => True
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
  | posted slots =>
    refine osp_adjudicates_runtimeStep hH cfg T h_policy h_only es idx slots b r h_wf h_bounds ?_ h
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
    (h_cf : CollisionFreeOn ((stateCellTags es).map cellKeyPreimage ++
      segmentPreimages H cfg record es seg bundles) (cutHash H))
    (h : refuteSegment H cfg.verify T cfg.deploymentId record seg
      (l1Root (commitExtendedStateWith H es)) post bundles ≠ .badWitness) :
    refuteSegment H cfg.verify T cfg.deploymentId record seg
        (l1Root (commitExtendedStateWith H es)) post bundles = .refuted ↔
      post ≠ l1Root (commitExtendedStateWith H (runList cfg record es seg)) := by
  have h_whole := wholeRoot_commit hH h_ready.cells h_ready.bounds h_ready.anchored
    (collisionFreeOn_of_cutHash (h_cf.mono fun _ hx => List.mem_append_left _ hx))
  unfold refuteSegment refuteFrom at h ⊢
  rw [h_whole] at h ⊢
  split at h
  · next h_form =>
    rw [if_pos h_form]
    refine iff_of_true rfl fun h_eq => ?_
    rw [h_eq, isL1Root_l1Root (commit_size hH _)] at h_form
    cases h_form
  · next h_form =>
    rw [if_neg h_form]
    split at h
    · exact absurd rfl h
    · next r h_run =>
      obtain rfl := advance_sound hH cfg T h_policy h_only record seg es bundles r h_ready
        (h_cf.mono fun _ hx => List.mem_append_right _ hx) h_run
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
  | posted slots =>
    have h_bundle : entryBundle H record es (.posted slots) = slotBundle H es slots := by
      simp only [entryBundle, ListEntry.action?, slotBundle]
      cases headResult postedCodec slots <;> rfl
    rw [h_bundle]
    refine slot_step_total hH cfg T h_policy h_only es idx slots h_wf h_bounds ?_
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
    (h_cf : CollisionFreeOn ((stateCellTags es).map cellKeyPreimage ++
      segmentKeyPreimages cfg record es seg) H) :
    refuteSegment H cfg.verify T cfg.deploymentId record seg
        (l1Root (commitExtendedStateWith H es)) post (segmentBundles H cfg record es seg) =
      if post = l1Root (commitExtendedStateWith H (runList cfg record es seg)) then .upheld
      else .refuted := by
  have h_whole := wholeRoot_commit hH h_ready.cells h_ready.bounds h_ready.anchored
    (h_cf.mono fun _ hx => List.mem_append_left _ hx)
  unfold refuteSegment refuteFrom
  rw [h_whole, advance_complete hH cfg T h_policy h_only record seg es h_ready h_fits
    (h_cf.mono fun _ hx => List.mem_append_right _ hx)]
  by_cases h_eq : post = l1Root (commitExtendedStateWith H (runList cfg record es seg))
  · rw [if_pos h_eq, h_eq, if_neg (by rw [isL1Root_l1Root (commit_size hH _)]; decide)]
    exact if_pos rfl
  · rw [if_neg h_eq]
    split
    · rfl
    · exact if_neg (Ne.symm h_eq)

end FaultProof
end LegalKernel
