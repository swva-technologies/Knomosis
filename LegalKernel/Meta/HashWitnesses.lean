-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Meta.Vacuity
import LegalKernel.Meta.WitnessHash
import LegalKernel.Bridge.PolicyTables
import LegalKernel.Bridge.WithdrawalRoot
import LegalKernel.FaultProof.HonestPreimages
import LegalKernel.FaultProof.Settlement
import LegalKernel.FaultProof.Refutation
import LegalKernel.FaultProof.StateTree
import LegalKernel.FaultProof.VerifierAdmission

/-!
# Non-vacuity witnesses for the hash headlines

Remediation plan HP.4b, VS.10 and GM.3.  Every headline here assumes a hash that does
not collide on the strings the theorem hashes.  Each witness runs the
theorem's own objects (a wrap, a withdrawal proof, a tree, a state root,
a dispute) under `checksumHash` and has the kernel check that hypothesis along with
the rest.
-/

namespace LegalKernel.Meta.Witnesses

open LegalKernel LegalKernel.Authority LegalKernel.Encoding
open LegalKernel.FaultProof LegalKernel.Bridge LegalKernel.Runtime

set_option maxRecDepth 100000

/-- `collisionFreeOn_checksumHash`, checked by the kernel. -/
macro "separate" : term => `(collisionFreeOn_checksumHash (by decide +kernel))

/-- One message names one action. -/
@[witness_for signingInputWith_injective]
theorem signingInputWith_injective_witness : witness_type% signingInputWith_injective :=
  ⟨checksumHash, checksumHash_size, .transfer 0 1 2 3, .transfer 0 1 2 3, 1, 1, 0, 0,
   emptyHash, emptyHash, by decide, by decide, by decide, by decide,
   collisionFreeOn_of_cutHash separate, rfl, trivial⟩

/-- Two pending withdrawals. -/
def twoWithdrawals : BridgeState :=
  let w : PendingWithdrawal := ⟨0, EthAddress.zero, 5, 0, 0⟩
  { BridgeState.empty with
    pending := ((∅ : Std.TreeMap _ _ _).insert 0 w).insert 1 { w with wdId := 1 } }

/-- The honest proof of the first of two withdrawals. -/
@[witness_for verifyProof_sound]
theorem verifyProof_sound_witness : witness_type% verifyProof_sound :=
  ⟨checksumHash, checksumHash_size, twoWithdrawals, constructProof checksumHash twoWithdrawals 0,
   collisionFreeOn_of_cutHash separate, rfl, by unfold siblingsHaveMatchingSizes; decide +kernel,
   by decide +kernel, trivial⟩

/-! ## Trees -/

/-- A 32-byte key whose last byte, the first the tree branches on, is
    `n`. -/
def key (n : UInt8) : ByteArray := ⟨(List.replicate 31 0 ++ [n]).toArray⟩

/-- A tree entry holding the one byte `v` at `key n`. -/
def entry (n v : UInt8) : ByteArray × ByteArray := (key n, ⟨#[v]⟩)

/-- What `key n` opens to when the tree holds `v` there. -/
def opening (n v : UInt8) : OpenedCell := (key n, some (checksumHash ⟨#[v]⟩))

/-- Three entries, in different quarters of the tree. -/
def threeEntries : SmtEntries := [entry 0x00 10, entry 0x81 20, entry 0x42 30]

/-- Keys the kernel finds different are separated. -/
theorem bitsDistinct_of_decide {α : Type} {l : List (ByteArray × α)}
    (h_size : ∀ p ∈ l, p.1.size = 32) (h : l.Pairwise (fun a b => a.1 ≠ b.1)) :
    BitsDistinctBelow smtDepth l := bitsDistinctBelow_of_keys_pairwise_ne h_size h

/-- The keys of the three entries are separated. -/
theorem threeEntries_distinct : BitsDistinctBelow smtDepth threeEntries :=
  bitsDistinct_of_decide (by decide) (by decide)

/-- One entry list and its reverse have one root. -/
@[witness_for smtRoot_perm_of_eq_under_collision_free]
theorem smtRoot_perm_of_eq_under_collision_free_witness :
    witness_type% smtRoot_perm_of_eq_under_collision_free :=
  ⟨checksumHash, checksumHash_size, smtDepth, threeEntries, threeEntries.reverse,
   threeEntries_distinct, bitsDistinct_of_decide (by decide) (by decide),
   by decide, by decide, separate, by decide +kernel, trivial⟩

/-- `key 0x00` holds a value and `key 0xC3` holds none. -/
def presentAndAbsent : List OpenedCell := [opening 0x00 10, (key 0xC3, none)]

/-- Both opened cells are the tree's. -/
theorem presentAndAbsent_opens : ∀ o ∈ presentAndAbsent, Opens checksumHash threeEntries o := by
  intro o ho
  rcases List.mem_cons.mp ho with rfl | ho
  · exact ⟨⟨#[10]⟩, by decide, rfl⟩
  · rw [List.mem_singleton.mp ho]
    intro v hv
    have : key 0xC3 ∈ threeEntries.map Prod.fst := List.mem_map_of_mem hv
    exact absurd this (by decide)

/-- An honest proof against a tree is collision-free with it, given one
    check of the tree's own strings. -/
theorem honest_collisionFree {entries : SmtEntries} {opened : List OpenedCell}
    (h_ne : opened ≠ []) (h_open : ∀ o ∈ opened, Opens checksumHash entries o)
    (h_do : BitsDistinctBelow smtDepth opened) (h_de : BitsDistinctBelow smtDepth entries)
    (h_ko : ∀ o ∈ opened, o.1.size = 32) (h_ke : ∀ e ∈ entries, e.1.size = 32)
    (h : checksumsSeparate
      (smtPreimages checksumHash smtDepth entries ++ floatPairs checksumHash entries) = true) :
    CollisionFreeOn ((proveCells checksumHash entries opened).preimages checksumHash opened ++
      smtPreimages checksumHash smtDepth entries) (cutHash checksumHash) :=
  (collisionFreeOn_checksumHash h).mono fun x hx => (List.mem_append.mp hx).elim
    (preimages_proveCells_subset checksumHash_size h_ne h_open h_do h_de h_ko h_ke x)
    (List.mem_append_left _)

/-- The honest proof of a present and an absent cell. -/
@[witness_for SmtMultiProof.opens_of_root]
theorem opens_of_root_witness : witness_type% SmtMultiProof.opens_of_root :=
  have h_do := bitsDistinct_of_decide (l := presentAndAbsent) (by decide) (by decide)
  ⟨checksumHash, checksumHash_size, proveCells checksumHash threeEntries presentAndAbsent,
   threeEntries, presentAndAbsent,
   SmtMultiProof.root_proveCells checksumHash_size true _ _ (by decide) presentAndAbsent_opens
     h_do threeEntries_distinct (by decide) (by decide),
   threeEntries_distinct, by decide, by decide,
   honest_collisionFree (by decide) presentAndAbsent_opens h_do threeEntries_distinct (by decide)
     (by decide) (by decide +kernel), trivial⟩

/-- The present cell alone. -/
theorem present_opens : ∀ o ∈ [opening 0x00 10], Opens checksumHash threeEntries o :=
  fun o ho => presentAndAbsent_opens o (by rw [List.mem_singleton.mp ho]; exact List.mem_cons_self)

/-- Two proofs that open `key 0x00`, one of them with the absent cell
    beside it. -/
@[witness_for SmtMultiProof.opened_unique]
theorem opened_unique_witness : witness_type% SmtMultiProof.opened_unique :=
  have h_do := bitsDistinct_of_decide (l := presentAndAbsent) (by decide) (by decide)
  have h_do' := bitsDistinct_of_decide (l := [opening 0x00 10]) (by decide) (by decide)
  ⟨checksumHash, checksumHash_size, proveCells checksumHash threeEntries presentAndAbsent,
   proveCells checksumHash threeEntries [opening 0x00 10],
   smtRoot checksumHash smtDepth threeEntries, presentAndAbsent, [opening 0x00 10],
   SmtMultiProof.root_proveCells checksumHash_size true _ _ (by decide) presentAndAbsent_opens
     h_do threeEntries_distinct (by decide) (by decide),
   SmtMultiProof.root_proveCells checksumHash_size true _ _ (by decide) present_opens
     h_do' threeEntries_distinct (by decide) (by decide),
   by decide, by decide,
   (collisionFreeOn_checksumHash (S := smtPreimages checksumHash smtDepth threeEntries ++
      floatPairs checksumHash threeEntries) (by decide +kernel)).mono
     fun x hx => (List.mem_append.mp hx).elim
       (preimages_proveCells_subset checksumHash_size (by decide) presentAndAbsent_opens h_do
         threeEntries_distinct (by decide) (by decide) x)
       (preimages_proveCells_subset checksumHash_size (by decide) present_opens h_do'
         threeEntries_distinct (by decide) (by decide) x),
   key 0x00, some (checksumHash ⟨#[10]⟩), some (checksumHash ⟨#[10]⟩),
   List.mem_cons_self, List.mem_cons_self, trivial⟩

/-- The three entries with the first one's value changed. -/
def changedEntries : SmtEntries := [entry 0x00 11, entry 0x81 20, entry 0x42 30]

/-- Their keys are separated too. -/
theorem changedEntries_distinct : BitsDistinctBelow smtDepth changedEntries :=
  bitsDistinct_of_decide (by decide) (by decide)

/-- The two trees agree away from `key 0x00`. -/
theorem changedEntries_agree :
    AgreeOffOpened [opening 0x00 10] threeEntries changedEntries := by
  intro p hp
  have h₁ : p.1 ≠ key 0x00 := fun h => hp ⟨opening 0x00 10, by simp, h.symm⟩
  have h_a : p ≠ entry 0x00 10 := fun h => h₁ (h ▸ rfl)
  have h_b : p ≠ entry 0x00 11 := fun h => h₁ (h ▸ rfl)
  simp [threeEntries, changedEntries, h_a, h_b]

/-- The gaps around one opened cell, in both trees. -/
@[witness_for multiSiblings_congr]
theorem multiSiblings_congr_witness : witness_type% multiSiblings_congr :=
  ⟨checksumHash, checksumHash_size, _, smtDepth, threeEntries, changedEntries, [opening 0x00 10],
   changedEntries_agree, threeEntries_distinct, changedEntries_distinct, trivial⟩

/-- The honest proof of one cell, whose value then changes. -/
@[witness_for SmtMultiProof.root_of_agree]
theorem root_of_agree_witness : witness_type% SmtMultiProof.root_of_agree :=
  have h_do := bitsDistinct_of_decide (l := [opening 0x00 10]) (by decide) (by decide)
  ⟨checksumHash, checksumHash_size, proveCells checksumHash threeEntries [opening 0x00 10],
   threeEntries, changedEntries, [opening 0x00 10],
   [opening 0x00 11],
   SmtMultiProof.root_proveCells checksumHash_size true _ _ (by decide) present_opens h_do
     threeEntries_distinct (by decide) (by decide),
   by decide, threeEntries_distinct, changedEntries_distinct, by decide,
   by decide, by decide, by decide,
   fun o ho => by rw [List.mem_singleton.mp ho]; exact ⟨⟨#[11]⟩, by decide, rfl⟩,
   changedEntries_agree,
   honest_collisionFree (by decide) present_opens h_do threeEntries_distinct (by decide)
     (by decide) (by decide +kernel), trivial⟩

/-! ## States -/

/-- The key actor 7 signs with. -/
def holderKey : PublicKey := ⟨#[1]⟩

/-- Actor 7 is registered, has a budget of 10 actions and holds 100 units
    of resource 1. -/
def oneHolder : ExtendedState :=
  { ExtendedState.empty with
    registry := KeyRegistry.empty.register 7 holderKey
    budgets := BudgetState.empty.credit 7 10
    base := { balances := (∅ : Std.TreeMap _ _ _).insert 1 ((∅ : Std.TreeMap _ _ _).insert 7 100) } }

/-- The same, after actor 7 emptied a balance of resource 3: a different
    state whose every cell reads the same. -/
def oneHolderEmptied : ExtendedState :=
  { oneHolder with
    base := { balances := oneHolder.base.balances.insert 3 ((∅ : Std.TreeMap _ _ _).insert 7 0) } }

/-- Every key of the two states fits its word. -/
theorem oneHolder_wellFormed :
    StateCellsWellFormed oneHolder ∧ StateCellsWellFormed oneHolderEmptied := by
  unfold StateCellsWellFormed CellTag.KeyBounded
  decide +kernel

/-- Two different states with one root. -/
@[witness_for commitExtendedStateWith_determines_cells]
theorem commitExtendedStateWith_determines_cells_witness :
    witness_type% commitExtendedStateWith_determines_cells :=
  ⟨checksumHash, checksumHash_size, oneHolder, oneHolderEmptied, oneHolder_wellFormed.1,
   oneHolder_wellFormed.2, separate, by decide +kernel, .nonce 0, trivial⟩

/-- Two different states whose every cell reads the same. -/
@[witness_for commitExtendedStateWith_eq_of_cells_agree]
theorem commitExtendedStateWith_eq_of_cells_agree_witness :
    witness_type% commitExtendedStateWith_eq_of_cells_agree :=
  have h_cf : CollisionFreeOn (stateCommitSmtPreimages checksumHash oneHolder oneHolderEmptied)
    (cutHash checksumHash) := separate
  have h_wf := fun es h => stateCellEntries_bitsDistinct checksumHash_size oneHolder
    oneHolderEmptied oneHolder_wellFormed.1 oneHolder_wellFormed.2
    (collisionFreeOn_of_cutHash h_cf.append_right) es h
  ⟨checksumHash, checksumHash_size, oneHolder, oneHolderEmptied, h_wf _ (.inl rfl),
   h_wf _ (.inr rfl),
   commitExtendedStateWith_determines_cells checksumHash_size _ _ oneHolder_wellFormed.1
     oneHolder_wellFormed.2 h_cf (by decide +kernel), trivial⟩

/-! ## A step

Actor 7 sends 30 of its 100 units to actor 8, whose balance cell is
absent before the step. -/

/-- The step's signed action. -/
def oneTransfer : SignedAction :=
  { action := .transfer 1 7 8 30, signer := 7, nonce := 0, sig := ByteArray.empty }

/-- Every field of the pre-state fits its head. -/
theorem oneHolder_canonical : ExtendedState.CanonicalBounds oneHolder where
  base_amt := by decide
  nonces_val := by decide
  registry_size := by decide
  lp_pol := by decide
  bs_cons_id := by decide
  bs_cons_rec := by decide
  bs_pend_id := by decide
  bs_pend_wd := by decide
  bs_nxt := by decide
  bs_tvlCap := by decide
  bs_totalLocked := by decide
  budget_val := BudgetState.balance_lt (by decide) (by decide)
  cost_val := by decide
  gov_room := by decide
  gov_effect := by decide

/-- The step's cell keys do not collide. -/
theorem oneTransfer_keys :
    CollisionFreeOn ((stepCells oneHolder oneTransfer oneHolder.bridge.nextWdId).map
      cellKeyPreimage) checksumHash :=
  collisionFreeOn_of_cutHash separate

/-- The step's cells, in path order. -/
abbrev oneTransferCells : List CellTag :=
  multiFrontierOf checksumHash oneTransfer.action oneTransfer.signer oneHolder.bridge.nextWdId

/-- The step's cells, the pre-state's and so the post-state's have distinct
    keys. -/
theorem oneTransfer_keyInjective :
    KeyInjectiveOn checksumHash (stepCells oneHolder oneTransfer oneHolder.bridge.nextWdId) :=
  stepCells_keyInjective _ _ _ oneHolder_wellFormed.1 (by decide) (by decide) oneTransfer_keys

/-- The transfer, applied to the pre-state's tree. -/
@[witness_for incrementalRoot_eq_commitExtendedState]
theorem incrementalRoot_eq_commitExtendedState_witness :
    witness_type% incrementalRoot_eq_commitExtendedState :=
  ⟨checksumHash, checksumHash_size, oneHolder, oneTransfer, 0,
   verifierWriteCells_eq_writeCellsAt oneHolder oneTransfer.action oneTransfer.signer rfl ▸
     oneTransfer_keyInjective.mono fun _ h => (List.mem_append.mp h).elim
       (fun h => List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _),
   trivial⟩

/-- The pre-state's root, from the honest proof. -/
@[witness_for multiFold_eq_commit_pre]
theorem multiFold_eq_commit_pre_witness : witness_type% multiFold_eq_commit_pre :=
  ⟨checksumHash, checksumHash_size, oneHolder, oneTransferCells, frontierOf_cons_ne_nil _ _,
   stateCellEntries_distinct checksumHash_size oneTransfer_keyInjective,
   fun t ht u hu h => oneTransfer_keyInjective u
     (List.mem_append_right _ (mem_stateCellTags_of_live _ u hu)) t
     (List.mem_append_left _ (mem_frontierOf _ t ht)) h,
   frontierOf_keys_nodup checksumHash_size _, trivial⟩

/-- The post-state's root, from the same proof. -/
@[witness_for multiFold_eq_commit_post]
theorem multiFold_eq_commit_post_witness : witness_type% multiFold_eq_commit_post :=
  have h_writes := oneTransfer_keyInjective.mono fun _ =>
    List.mem_append_left (stateCellTags oneHolder)
  have h_live := mem_stepCells_of_live oneHolder oneTransfer 0 rfl h_writes
  ⟨checksumHash, checksumHash_size, oneHolder, stepFunction oneHolder oneTransfer 0,
   oneTransferCells, frontierOf_cons_ne_nil _ _,
   stepFunction_off_frontier oneHolder oneTransfer 0 rfl h_writes,
   stateCellEntries_distinct checksumHash_size oneTransfer_keyInjective,
   stateCellEntries_bitsDistinct_of_live checksumHash_size _ fun t u ht hu =>
     oneTransfer_keyInjective t (h_live t ht) u (h_live u hu),
   fun t ht u hu h => oneTransfer_keyInjective u (h_live u hu) t
     (List.mem_append_left _ (mem_frontierOf _ t ht)) h,
   frontierOf_keys_nodup checksumHash_size _, trivial⟩

/-- **An honest bundle is collision-free with its state**, given one check
    of the state's own strings.  The proofs' strings are the tree's
    (`preimages_proveCells_subset`), so the kernel checks a list with no
    walk in it. -/
theorem honestTerminate_collisionFree {es : ExtendedState} {st : LedgerAction} {pk : PublicKey}
    (h_inj : KeyInjectiveOn checksumHash (stepCells es st es.bridge.nextWdId))
    (h_n : bundleNextWdId (stepMultiBundleWith checksumHash es st) = es.bridge.nextWdId)
    (h_pk : es.registry[st.signer]? = some pk)
    (h : checksumsSeparate
      ((smtPreimages checksumHash smtDepth (stateCellEntries checksumHash es) ++
        floatPairs checksumHash (stateCellEntries checksumHash es)) ++
        (stepCells es st es.bridge.nextWdId).map cellKeyPreimage ++
        getCellValue es (.registry st.signer) ::
          (multiFrontierOf checksumHash st.action st.signer es.bridge.nextWdId).map
            (getCellValue es)) = true) :
    CollisionFreeOn (terminatePreimages checksumHash es st (stepMultiBundleWith checksumHash es st)
      (getCellValue es (.registry st.signer))
      (proveStateCells checksumHash es [.registry st.signer])) (cutHash checksumHash) := by
  have h_reads := bundleReads_stepMultiBundle (H := checksumHash) es st
  have h_live {u : CellTag} (h : getCellValue es u ≠ canonicalAbsentValue u) :=
    List.mem_append_right (verifierCells st.action st.signer es.bridge.nextWdId)
      (mem_stateCellTags_of_live es u h)
  have h_de := stateCellEntries_bitsDistinct_of_live checksumHash_size es fun t u ht hu =>
    h_inj t (h_live ht) u (h_live hu)
  have h_key {ts : List CellTag} (h_ne : ts ≠ []) (h_nodup : (ts.map (smtCellKey checksumHash)).Nodup)
      (h_ts : ∀ t ∈ ts, ∀ u, getCellValue es u ≠ canonicalAbsentValue u →
        smtCellKey checksumHash u = smtCellKey checksumHash t → u = t) :=
    preimages_proveCells_subset checksumHash_size
      (fun h => h_ne (List.map_eq_nil_iff.mp h)) (opens_openedOf es ts h_ts)
      (bitsDistinctBelow_openedOf checksumHash_size es ts h_nodup) h_de
      (openedOf_key_size checksumHash_size _ _) (stateCellEntries_key_size checksumHash_size es)
  have h_frontier := h_key (frontierOf_cons_ne_nil _ _) (frontierOf_keys_nodup checksumHash_size _)
    fun t ht u hu h => h_inj u (h_live hu) t (List.mem_append_left _ (mem_frontierOf _ t ht)) h
  have h_registry := h_key (ts := [.registry st.signer]) (by simp) (by simp)
    fun t ht => List.mem_singleton.mp ht ▸ registry_key_apart h_pk h_inj
  have h_claims : claimedOpenings checksumHash (stepMultiBundleWith checksumHash es st)
        (multiFrontierOf checksumHash st.action st.signer es.bridge.nextWdId)
      = openedOf checksumHash es
        (multiFrontierOf checksumHash st.action st.signer es.bridge.nextWdId) :=
    List.map_congr_left fun t ht => by rw [h_reads t ht]; rfl
  refine (collisionFreeOn_checksumHash h).mono fun x hx => ?_
  unfold terminatePreimages verifierPreimages at hx
  simp only [h_n, h_claims, List.mem_append, List.mem_cons, List.mem_flatMap] at hx ⊢
  rcases hx with (((hx | hx) | hx) | ⟨t, ht, hx⟩) | hx | hx | hx
  · exact .inl (.inl (List.mem_append.mp (h_frontier x hx)))
  · exact .inl (.inl (.inl hx))
  · exact .inl (.inr hx)
  · rw [h_reads t ht] at hx
    exact .inr (.inr (List.mem_map.mpr ⟨t, ht, .symm (by simpa using hx)⟩))
  · exact .inr (.inl hx)
  · exact .inr (.inl hx)
  · exact .inl (.inl (List.mem_append.mp (h_registry x hx)))

/-- The transfer is admissible where every signature verifies and the
    table restricts nobody. -/
theorem oneTransfer_admissible :
    Bridge.BridgeAdmissibleWith (fun _ _ _ => true) unrestrictedTable.toPolicy ByteArray.empty
      oneHolder oneTransfer := by
  decide +kernel

/-! ## What the verifier says of an honest step

A transfer, a vote and a payout, each with the bundle an honest poster
builds. -/

/-- A step the verifier theorems apply to: its state fits its heads, and
    no two strings a verdict on the honest bundle depends on collide. -/
structure HonestStep (es : ExtendedState) (st : SignedAction) : Prop where
  /-- The game can settle it. -/
  adjudicable : FaultProofAdjudicable st.action = true
  /-- Every cell key fits its word. -/
  wellFormed : StateCellsWellFormed es
  /-- Every field of the state fits its head. -/
  canonical : ExtendedState.CanonicalBounds es
  /-- So does every field of the action. -/
  action : Action.fieldsBounded st.action
  /-- The step's cell keys do not collide. -/
  keys : CollisionFreeOn ((stepCells es st es.bridge.nextWdId).map cellKeyPreimage) checksumHash
  /-- Nor does anything else the verifier hashes. -/
  collisionFree : CollisionFreeOn
    (verifierPreimages checksumHash es st (stepMultiBundleWith checksumHash es st))
    (cutHash checksumHash)

namespace HonestStep

variable {es : ExtendedState} {st : SignedAction}

/-- An honest step, from what the kernel can check of it. -/
theorem of_checks {pk : PublicKey} (adjudicable : FaultProofAdjudicable st.action = true)
    (wellFormed : StateCellsWellFormed es) (canonical : ExtendedState.CanonicalBounds es)
    (action : Action.fieldsBounded st.action)
    (keys : CollisionFreeOn ((stepCells es st es.bridge.nextWdId).map cellKeyPreimage) checksumHash)
    (h_n : bundleNextWdId (stepMultiBundleWith checksumHash es st) = es.bridge.nextWdId)
    (h_pk : es.registry[st.signer]? = some pk)
    (h : checksumsSeparate
      ((smtPreimages checksumHash smtDepth (stateCellEntries checksumHash es) ++
        floatPairs checksumHash (stateCellEntries checksumHash es)) ++
        (stepCells es st es.bridge.nextWdId).map cellKeyPreimage ++
        getCellValue es (.registry st.signer) ::
          (multiFrontierOf checksumHash st.action st.signer es.bridge.nextWdId).map
            (getCellValue es)) = true) : HonestStep es st where
  adjudicable := adjudicable
  wellFormed := wellFormed
  canonical := canonical
  action := action
  keys := keys
  collisionFree := (honestTerminate_collisionFree (pk := pk)
    (stepCells_keyInjective _ _ _ wellFormed action canonical.bs_nxt keys) h_n h_pk h).mono
    fun _ => List.mem_append_left _

variable (idx : Nat) (h : HonestStep es st)
include idx h

/-- The honest bundle, and the root it proves. -/
theorem complete : witness_type% verifierPostRootMulti_complete :=
  ⟨checksumHash, checksumHash_size, es, st, idx, h.adjudicable, h.wellFormed, h.canonical, h.action,
   h.keys, trivial⟩

/-- The honest bundle, accepted. -/
theorem sound : witness_type% verifierPostRootMulti_sound :=
  ⟨checksumHash, checksumHash_size, es, st, idx, stepMultiBundleWith checksumHash es st, _,
   h.wellFormed, h.canonical, h.collisionFree,
   verifierPostRootMulti_complete checksumHash_size es st idx h.adjudicable h.wellFormed h.canonical
     h.action h.keys, trivial⟩

/-- The honest bundle, not refused. -/
theorem not_refused : witness_type% verifierPostRootMulti_eq_none_iff :=
  ⟨checksumHash, checksumHash_size, es, st, idx, stepMultiBundleWith checksumHash es st,
   h.wellFormed, h.canonical, h.action, h.collisionFree, trivial⟩

/-- The honest bundle, on which the verifier and the runtime agree. -/
theorem admits : witness_type% verifierAdmissible_iff :=
  have h_ok : bundleShapeOk checksumHash (commitExtendedStateWith checksumHash es) st.action
      st.signer (stepMultiBundleWith checksumHash es st) = true := by
    refine (Bool.eq_false_or_eq_true _).resolve_right fun h_shape => ?_
    have := (verifierPostRootMulti_eq_none_iff checksumHash_size es st idx _ h.wellFormed h.canonical
      h.action h.collisionFree).mpr (.inr h_shape)
    rw [verifierPostRootMulti_complete checksumHash_size es st idx h.adjudicable h.wellFormed
      h.canonical h.action h.keys] at this
    cases this
  ⟨checksumHash, checksumHash_size, (fun _ _ _ => true), unrestrictedTable, ByteArray.empty, es, st,
   idx, stepMultiBundleWith checksumHash es st, h.wellFormed, h.canonical, h.collisionFree,
   h.adjudicable, h_ok, trivial⟩

end HonestStep

/-- The transfer. -/
theorem oneTransfer_honest : HonestStep oneHolder oneTransfer :=
  .of_checks (pk := holderKey) rfl oneHolder_wellFormed.1 oneHolder_canonical (by decide)
    oneTransfer_keys (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Room 1 has one member, account 7, who opened proposal 0 a turn after
    joining: pay account 8 thirty of the treasury's hundred units.  The
    proposal has `approve` votes. -/
def oneRoom (approve : UInt64) : ExtendedState :=
  let rule : Governance.VoteRule :=
    { quorumBps := 5000, thresholdBps := 5000, minApprovals := 1, window := 1, delay := 0, grace := 1 }
  let governance : Governance.GovernanceState :=
    { Governance.GovernanceState.empty with
      rooms := (∅ : Std.TreeMap _ _ _).insert 1
        { registrar := 7, steward := 8, charterHash := ⟨Array.replicate 32 0⟩,
          exitAddress := EthAddress.zero, members := 1, charterRule := rule, payoutRule := rule }
      roles := (∅ : Std.TreeMap _ _ _).insert (1, 7) 0
      proposals := (∅ : Std.TreeMap _ _ _).insert (1, 0)
        { effect := .payout 1 8 30, rule, opened := 1, electorate := 1, approve, reject := 0,
          abstain := 0, outcome := .pending } }
  { oneHolder with
    base := setBalance oneHolder.base 1 (Governance.treasuryOf 1) 100
    governance }

/-- Account 7 approves. -/
def oneVote : SignedAction :=
  { action := .room (.castVote 1 0 .approve), signer := 7, nonce := 0, sig := ByteArray.empty }

/-- Account 7 enacts the payout. -/
def onePayout : SignedAction :=
  { action := .room (.enact 1 0 (.payout 1 8 30)), signer := 7, nonce := 0, sig := ByteArray.empty }

/-- Every field of the room's state fits its head. -/
theorem oneRoom_canonical {approve : UInt64} (h : approve = 0 ∨ approve = 1) :
    ExtendedState.CanonicalBounds (oneRoom approve) where
  base_amt := by rcases h with rfl | rfl <;> decide +kernel
  nonces_val := oneHolder_canonical.nonces_val
  registry_size := oneHolder_canonical.registry_size
  lp_pol := oneHolder_canonical.lp_pol
  bs_cons_id := oneHolder_canonical.bs_cons_id
  bs_cons_rec := oneHolder_canonical.bs_cons_rec
  bs_pend_id := oneHolder_canonical.bs_pend_id
  bs_pend_wd := oneHolder_canonical.bs_pend_wd
  bs_nxt := oneHolder_canonical.bs_nxt
  bs_tvlCap := oneHolder_canonical.bs_tvlCap
  bs_totalLocked := oneHolder_canonical.bs_totalLocked
  budget_val := oneHolder_canonical.budget_val
  cost_val := oneHolder_canonical.cost_val
  gov_room := by rcases h with rfl | rfl <;> decide +kernel
  gov_effect := by rcases h with rfl | rfl <;> decide +kernel

/-- So does every cell key. -/
theorem oneRoom_wellFormed {approve : UInt64} (h : approve = 0 ∨ approve = 1) :
    StateCellsWellFormed (oneRoom approve) := by
  unfold StateCellsWellFormed CellTag.KeyBounded
  rcases h with rfl | rfl <;> decide +kernel

/-- The vote. -/
theorem oneVote_honest : HonestStep (oneRoom 0) oneVote :=
  .of_checks (pk := holderKey) rfl (oneRoom_wellFormed (.inl rfl))
    (oneRoom_canonical (.inl rfl)) (by decide) (collisionFreeOn_of_cutHash separate)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The payout. -/
theorem onePayout_honest : HonestStep (oneRoom 1) onePayout :=
  .of_checks (pk := holderKey) rfl (oneRoom_wellFormed (.inr rfl))
    (oneRoom_canonical (.inr rfl)) (by decide) (collisionFreeOn_of_cutHash separate)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The transfer, accepted at its true root. -/
@[witness_for verifierPostRootMulti_complete]
theorem verifierPostRootMulti_complete_witness :
    witness_type% verifierPostRootMulti_complete := oneTransfer_honest.complete 0

/-- The vote, accepted at its true root. -/
@[witness_for verifierPostRootMulti_complete]
theorem verifierPostRootMulti_complete_vote_witness :
    witness_type% verifierPostRootMulti_complete := oneVote_honest.complete Governance.slotsPerTurn

/-- The payout, accepted at its true root. -/
@[witness_for verifierPostRootMulti_complete]
theorem verifierPostRootMulti_complete_payout_witness :
    witness_type% verifierPostRootMulti_complete := onePayout_honest.complete (2 * Governance.slotsPerTurn)

/-- The transfer, whose accepted root is the true one. -/
@[witness_for verifierPostRootMulti_sound]
theorem verifierPostRootMulti_sound_witness :
    witness_type% verifierPostRootMulti_sound := oneTransfer_honest.sound 0

/-- The vote, whose accepted root is the true one. -/
@[witness_for verifierPostRootMulti_sound]
theorem verifierPostRootMulti_sound_vote_witness :
    witness_type% verifierPostRootMulti_sound := oneVote_honest.sound Governance.slotsPerTurn

/-- The payout, whose accepted root is the true one. -/
@[witness_for verifierPostRootMulti_sound]
theorem verifierPostRootMulti_sound_payout_witness :
    witness_type% verifierPostRootMulti_sound := onePayout_honest.sound (2 * Governance.slotsPerTurn)

/-- The transfer, not refused. -/
@[witness_for verifierPostRootMulti_eq_none_iff]
theorem verifierPostRootMulti_eq_none_iff_witness :
    witness_type% verifierPostRootMulti_eq_none_iff := oneTransfer_honest.not_refused 0

/-- The vote, not refused. -/
@[witness_for verifierPostRootMulti_eq_none_iff]
theorem verifierPostRootMulti_eq_none_iff_vote_witness :
    witness_type% verifierPostRootMulti_eq_none_iff := oneVote_honest.not_refused Governance.slotsPerTurn

/-- The payout, not refused. -/
@[witness_for verifierPostRootMulti_eq_none_iff]
theorem verifierPostRootMulti_eq_none_iff_payout_witness :
    witness_type% verifierPostRootMulti_eq_none_iff := onePayout_honest.not_refused (2 * Governance.slotsPerTurn)

/-- The transfer, admitted by both sides or neither. -/
@[witness_for verifierAdmissible_iff]
theorem verifierAdmissible_iff_witness :
    witness_type% verifierAdmissible_iff := oneTransfer_honest.admits 0

/-- The vote, admitted by both sides or neither. -/
@[witness_for verifierAdmissible_iff]
theorem verifierAdmissible_iff_vote_witness :
    witness_type% verifierAdmissible_iff := oneVote_honest.admits Governance.slotsPerTurn

/-- The payout, admitted by both sides or neither. -/
@[witness_for verifierAdmissible_iff]
theorem verifierAdmissible_iff_payout_witness :
    witness_type% verifierAdmissible_iff := onePayout_honest.admits (2 * Governance.slotsPerTurn)

/-- The same transfer, which the guarded entry point admits. -/
@[witness_for apply_bridge_admissible_with_budget_eq]
theorem apply_bridge_admissible_with_budget_eq_witness :
    witness_type% apply_bridge_admissible_with_budget_eq :=
  ⟨(fun _ _ _ => true), unrestrictedTable.toPolicy, ByteArray.empty, oneHolder, oneTransfer, 0,
   oneTransfer_admissible, trivial⟩

/-! ## A slot -/

/-- The transfer as a poster lays it out: one slot. -/
def transferSlots : List Stream :=
  toSlots (projectSigned { oneTransfer with sig := ⟨Array.replicate wireSignatureSize 0⟩ }).encode

/-- The slot is read as the transfer. -/
theorem transferSlots_read : headResult postedCodec transferSlots =
    some (projectSigned { oneTransfer with sig := ⟨Array.replicate wireSignatureSize 0⟩ }) := by
  have h := headResult_toSlots postedCodec _ (posted_fits_slots
    (projectSigned { oneTransfer with sig := ⟨Array.replicate wireSignatureSize 0⟩ })
    ⟨oneTransfer_honest.action, rfl, rfl⟩) []
  rwa [List.append_nil] at h

/-- A deployment that takes every action a dispute can settle. -/
def provableTable : PolicyTable := { unrestrictedTable with faultProofOnly := true }

/-- Its runtime. -/
def provableConfig : RuntimeConfig :=
  { verify := fun _ _ _ => true, policy := provableTable.toPolicy, deploymentId := ByteArray.empty }

/-- The transfer's slot, with the bundle of an honest poster. -/
@[witness_for slot_step_total]
theorem slot_step_total_witness : witness_type% slot_step_total :=
  ⟨checksumHash, checksumHash_size, provableConfig, provableTable, rfl, rfl, oneHolder, 0,
   transferSlots, oneTransfer_honest.wellFormed, oneTransfer_honest.canonical,
   by simp only [slotKeyPreimages, transferSlots_read]; exact oneTransfer_honest.keys, trivial⟩

/-- The same slot and bundle, whose verdict is the root of the ledger that
    ran the transfer. -/
@[witness_for osp_adjudicates_runtimeStep]
theorem osp_adjudicates_runtimeStep_witness : witness_type% osp_adjudicates_runtimeStep :=
  ⟨checksumHash, checksumHash_size, provableConfig, provableTable, rfl, rfl, oneHolder, 0,
   transferSlots, slotBundle checksumHash oneHolder transferSlots, _,
   oneTransfer_honest.wellFormed, oneTransfer_honest.canonical,
   by simp only [slotPreimages, slotBundle, transferSlots_read]
      exact oneTransfer_honest.collisionFree,
   slot_step_total checksumHash_size provableConfig provableTable rfl rfl oneHolder 0
     transferSlots oneTransfer_honest.wellFormed oneTransfer_honest.canonical
     (by simp only [slotKeyPreimages, transferSlots_read]; exact oneTransfer_honest.keys),
   trivial⟩

/-! ## A segment -/

/-- A segment with the transfer's slot in it. -/
def transferSegment : List (Nat × ListEntry) := [(0, .posted transferSlots)]

/-- The state before it is one L1 can judge it from. -/
theorem transferSegment_ready : SegmentReady oneHolder transferSegment where
  cells := oneTransfer_honest.wellFormed
  bounds := oneTransfer_honest.canonical
  anchored := ⟨by decide, 7, holderKey, by decide +kernel⟩
  index := by decide
  nonces a := by
    have h_none : (ExtendedState.empty.nonces.next)[a]? = none := Std.TreeMap.getElem?_emptyc
    show expectsNonce ExtendedState.empty a + 1 < _
    unfold expectsNonce
    rw [h_none]
    decide

/-- The transfer's cell keys, the state's own among them, do not collide. -/
theorem transferSegment_keys : CollisionFreeOn ((stateCellTags oneHolder).map cellKeyPreimage ++
    segmentKeyPreimages provableConfig [] oneHolder transferSegment) checksumHash :=
  oneTransfer_honest.keys.mono fun x hx => by
    simp only [segmentKeyPreimages, transferSegment, ListEntry.action?, transferSlots_read,
      Option.map_some, Option.getD_some, List.append_nil, List.mem_append] at hx
    rcases hx with hx | hx
    · rw [stepCells, List.map_append]; exact List.mem_append_right _ hx
    · exact hx

/-- The transfer runs; the empty string, which is no root, is refuted. -/
@[witness_for refute_complete]
theorem refute_complete_witness : witness_type% refute_complete :=
  ⟨checksumHash, checksumHash_size, provableConfig, provableTable, rfl, rfl, [], oneHolder,
   transferSegment, .empty, transferSegment_ready, by simp [transferSegment, ListEntry.Fits],
   transferSegment_keys, trivial⟩

/-- No strings of the transfer's honest bundles collide. -/
theorem transferSegment_collisionFree :
    CollisionFreeOn ((stateCellTags oneHolder).map cellKeyPreimage ++
      segmentPreimages checksumHash provableConfig [] oneHolder transferSegment
        (segmentBundles checksumHash provableConfig [] oneHolder transferSegment))
      (cutHash checksumHash) :=
  oneTransfer_honest.collisionFree.mono fun x hx => by
    simp only [segmentPreimages, transferSegment, ListEntry.action?, transferSlots_read,
      segmentBundles, entryBundle, List.headD_cons,
      Option.map_some, Option.getD_some, List.append_nil, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [verifierPreimages, stepCells, List.map_append, List.mem_append]
      exact .inl (.inr (.inr hx))
    · exact hx

/-- The honest bundles for the transfer, and the root it leaves. -/
@[witness_for refute_sound]
theorem refute_sound_witness : witness_type% refute_sound :=
  ⟨checksumHash, checksumHash_size, provableConfig, provableTable, rfl, rfl, [], oneHolder,
   transferSegment,
   l1Root (commitExtendedStateWith checksumHash (runList provableConfig [] oneHolder transferSegment)),
   segmentBundles checksumHash provableConfig [] oneHolder transferSegment, transferSegment_ready,
   transferSegment_collisionFree,
   by
     rw [refute_complete checksumHash_size provableConfig provableTable rfl rfl [] oneHolder
       transferSegment _ transferSegment_ready (by simp [transferSegment, ListEntry.Fits])
       transferSegment_keys, if_pos rfl]
     decide,
   trivial⟩

/-! ## A dispute

Actor 7 sends actor 8 thirty units three times, and the last transfer is
disputed.  Each settlement theorem runs on that log: the sequencer's
upper claim is the true root in one game and, in the other, the root
before the transfer, as if it had never run. -/

/-- A verifier that accepts every signature, under no policy. -/
def disputeCfg : RuntimeConfig :=
  { verify := fun _ _ _ => true, policy := AuthorityPolicy.unrestricted,
    deploymentId := ByteArray.empty }

/-- Actor 7's transfer at nonce `n`, with a signature of the L1's width. -/
def transferAt (n : Nat) : SignedAction :=
  { oneTransfer with nonce := n, sig := ⟨(List.replicate 65 0).toArray⟩ }

/-- The three transfers. -/
def disputeLog : List SignedAction := [transferAt 0, transferAt 1, transferAt 2]

/-- The batch the sequencer committed. -/
def disputeBatch : List LogEntry :=
  disputeLog.map fun st => ⟨ByteArray.empty, st, ByteArray.empty⟩

/-- The state before the disputed transfer. -/
abbrev disputeState : ExtendedState := truthState disputeCfg oneHolder disputeLog 2

/-- A game down to the third entry, whose upper claim is the true root
    after `n` entries. -/
def disputeGame (n : Nat) : GameState :=
  { sequencer := 1, challenger := 2,
    range := {
      low := ⟨2, truthRoot checksumHash disputeCfg oneHolder disputeLog 2⟩
      high := ⟨3, truthRoot checksumHash disputeCfg oneHolder disputeLog n⟩ },
    pendingMidpoint := none, depth := 1, turn := .sequencer,
    sequencerBond := 1, challengerBond := 1, status := .inProgress,
    deploymentId := ByteArray.empty, actionsRoot := actionsRoot checksumHash 0 disputeBatch }

/-- The disputed transfer's inclusion proof. -/
abbrev disputeActionProof : SmtMultiProof := buildActionProof checksumHash 0 disputeBatch 2

/-- The runtime accepts the disputed transfer. -/
theorem dispute_admitted : ∃ es', runtimeStep disputeCfg disputeState 2 (transferAt 2) = .ok es' := by
  have h : (runtimeStep disputeCfg disputeState 2 (transferAt 2)).isOk = true := by decide +kernel
  match h_s : runtimeStep disputeCfg disputeState 2 (transferAt 2) with
  | .ok es'  => exact ⟨es', rfl⟩
  | .error _ => rw [h_s] at h; cases h

/-- The pre-state's cells are well formed. -/
theorem disputeState_wellFormed : StateCellsWellFormed disputeState := by
  unfold StateCellsWellFormed CellTag.KeyBounded
  decide +kernel

/-- The transfer is in the batch at index 2. -/
theorem dispute_committed :
    verifyActionProof checksumHash (actionsRoot checksumHash 0 disputeBatch) 2
      (actionLeafValue checksumHash (transferAt 2)) disputeActionProof = true :=
  verifyActionProof_buildActionProof checksumHash_size 0 disputeBatch 2
    ⟨ByteArray.empty, transferAt 2, ByteArray.empty⟩ rfl (by decide)
    (collisionFreeOn_of_cutHash separate)

/-- The pre-state's fields fit their heads. -/
theorem disputeState_canonical : ExtendedState.CanonicalBounds disputeState where
  base_amt := by decide +kernel
  nonces_val := by decide +kernel
  registry_size := by decide +kernel
  lp_pol := by decide +kernel
  bs_cons_id := by decide +kernel
  bs_cons_rec := by decide +kernel
  bs_pend_id := by decide +kernel
  bs_pend_wd := by decide +kernel
  bs_nxt := by decide +kernel
  bs_tvlCap := by decide +kernel
  bs_totalLocked := by decide +kernel
  budget_val := BudgetState.balance_lt (by decide) (by decide +kernel)
  cost_val := by decide +kernel
  gov_room := by decide +kernel
  gov_effect := by decide +kernel

/-- The disputed step's cell keys do not collide. -/
theorem dispute_keys :
    CollisionFreeOn ((stepCells disputeState (transferAt 2) disputeState.bridge.nextWdId).map
      cellKeyPreimage) checksumHash :=
  collisionFreeOn_of_cutHash separate

/-- Its cells have distinct keys. -/
theorem dispute_keyInjective : KeyInjectiveOn checksumHash
    (stepCells disputeState (transferAt 2) disputeState.bridge.nextWdId) :=
  stepCells_keyInjective _ _ _ disputeState_wellFormed (by decide) (by decide +kernel) dispute_keys

/-- No two strings of the honest terminal step collide. -/
theorem dispute_collisionFree :
    CollisionFreeOn (terminatePreimages checksumHash disputeState (transferAt 2)
      (stepMultiBundleWith checksumHash disputeState (transferAt 2))
      (getCellValue disputeState (.registry 7))
      (proveStateCells checksumHash disputeState [.registry 7])) (cutHash checksumHash) :=
  honestTerminate_collisionFree (pk := holderKey) dispute_keyInjective
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The step the sequencer runs. -/
abbrev disputeStep : KernelStep := buildKernelStep checksumHash disputeState (transferAt 2) 2

-- The elaborator compares the true roots by name; only the kernel evaluates them.
attribute [local irreducible] truthState truthRoot

/-- That step settles, whichever root the sequencer claimed. -/
theorem dispute_settles (n : Nat) :
    applyTransitionWith checksumHash disputeCfg.verify (disputeGame n)
        (.terminateOnSingleStep disputeStep disputeActionProof
          (getCellValue disputeState (.registry 7))
          (proveStateCells checksumHash disputeState [.registry 7]))
      = .ok { disputeGame n with
          status := outcome .sequencer
            (truthRoot checksumHash disputeCfg oneHolder disputeLog 3
              = truthRoot checksumHash disputeCfg oneHolder disputeLog n) } :=
  have ⟨es', h_admitted⟩ := dispute_admitted
  honest_terminate_settles checksumHash_size disputeCfg oneHolder es' disputeLog (disputeGame n)
    (transferAt 2) disputeActionProof rfl rfl rfl rfl rfl rfl dispute_committed rfl h_admitted
    disputeState_wellFormed disputeState_canonical rfl dispute_keys

/-- The sequencer that claimed the root before the transfer is wrong. -/
theorem dispute_disagree :
    inDisagreementWithTruth (truthRoot checksumHash disputeCfg oneHolder disputeLog)
      (disputeGame 2) :=
  ⟨rfl, by decide +kernel⟩

/-- The honest step, run in the false game. -/
@[witness_for terminate_ok_requires_authentication]
theorem terminate_ok_requires_authentication_witness :
    witness_type% terminate_ok_requires_authentication :=
  ⟨checksumHash, disputeCfg.verify, disputeGame 2, _, disputeStep, disputeActionProof, _, _,
   dispute_settles 2, trivial⟩

/-- The false game, which its own sequencer's honest step loses. -/
@[witness_for honest_challenger_wins_against_invalid_state_root]
theorem honest_challenger_wins_against_invalid_state_root_witness :
    witness_type% honest_challenger_wins_against_invalid_state_root :=
  have ⟨es', h_admitted⟩ := dispute_admitted
  ⟨checksumHash, checksumHash_size, disputeCfg, oneHolder, es', disputeLog, disputeGame 2, _,
   disputeStep, disputeActionProof, _, _, rfl, dispute_disagree, rfl, h_admitted,
   disputeState_wellFormed, disputeState_canonical, rfl, dispute_collisionFree,
   dispute_settles 2, trivial⟩

/-- No two strings the two openings of the disputed action hash collide. -/
theorem dispute_action_collisionFree :
    CollisionFreeOn (actionBindingPreimages checksumHash 2 (transferAt 2) (transferAt 2)
      disputeActionProof disputeActionProof) (cutHash checksumHash) := by
  let entries := batchActionEntries checksumHash 0 disputeBatch
  let opened := [openedAction checksumHash 2 (actionLeafValue checksumHash (transferAt 2))]
  have h_walk := preimages_proveCells_subset (entries := entries) (opened := opened)
    checksumHash_size (by simp [opened])
    (fun o ho => List.mem_singleton.mp ho ▸ opens_of_mem
      (mem_batchActionEntries 0 disputeBatch 2 ⟨.empty, transferAt 2, .empty⟩ rfl))
    (List.pairwise_singleton _ _)
    (batchActionEntries_bitsDistinct checksumHash_size 0 disputeBatch (by decide)
      (collisionFreeOn_of_cutHash separate))
    (fun o ho => List.mem_singleton.mp ho ▸ actionKey_size checksumHash_size 2)
    (batchActionEntries_keys_size checksumHash_size 0 disputeBatch)
  refine (collisionFreeOn_checksumHash (S :=
    actionLeafPreimage (StepVMCoherence.actionKindByte (transferAt 2).action) 7
        (StepVMCoherence.actionFieldsForL1 (transferAt 2).action) (transferAt 2).sig ::
      actionLeafValue checksumHash (transferAt 2) ::
      (smtPreimages checksumHash smtDepth entries ++ floatPairs checksumHash entries))
    (by decide +kernel)).mono fun x hx => ?_
  simp only [actionBindingPreimages, List.mem_cons, List.mem_append] at hx ⊢
  rcases hx with hx | hx | hx | hx | hx | hx
  · exact .inl hx
  · exact .inl hx
  · exact .inr (.inl hx)
  · exact .inr (.inl hx)
  · exact .inr (.inr (List.mem_append.mp (h_walk x hx)))
  · exact .inr (.inr (List.mem_append.mp (h_walk x hx)))

/-- The same game, with the batch's own proof of the transfer. -/
@[witness_for anchored_challenger_wins]
theorem anchored_challenger_wins_witness : witness_type% anchored_challenger_wins :=
  have ⟨es', h_admitted⟩ := dispute_admitted
  ⟨checksumHash, checksumHash_size, disputeCfg, oneHolder, es', disputeLog, disputeGame 2, _,
   disputeStep, disputeActionProof, disputeActionProof, _, _, transferAt 2, rfl, dispute_disagree,
   rfl, rfl, dispute_committed, h_admitted, disputeState_wellFormed, disputeState_canonical, rfl,
   dispute_action_collisionFree, dispute_collisionFree, dispute_settles 2, trivial⟩

/-- The true game. -/
@[witness_for honest_sequencer_wins]
theorem honest_sequencer_wins_witness : witness_type% honest_sequencer_wins :=
  have ⟨es', h_admitted⟩ := dispute_admitted
  ⟨checksumHash, checksumHash_size, disputeCfg, oneHolder, es', disputeLog, disputeGame 3,
   transferAt 2, disputeActionProof, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, dispute_committed,
   rfl, h_admitted, disputeState_wellFormed, disputeState_canonical, rfl, dispute_keys, trivial⟩

end LegalKernel.Meta.Witnesses
