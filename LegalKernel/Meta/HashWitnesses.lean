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
import LegalKernel.Bridge.WithdrawalRoot
import LegalKernel.FaultProof.HonestPreimages
import LegalKernel.FaultProof.Terminate

/-!
# Non-vacuity witnesses for the hash headlines

Remediation plan HP.4b.  Every headline here assumes a hash that does
not collide on the strings the theorem hashes.  Each witness runs the
theorem's own objects (a wrap, a withdrawal proof, a tree, a state root)
under `checksumHash` and has the kernel check that hypothesis along with
the rest.
-/

namespace LegalKernel.Meta.Witnesses

open LegalKernel LegalKernel.Authority LegalKernel.Encoding
open LegalKernel.FaultProof LegalKernel.Bridge

set_option maxRecDepth 100000

/-- `collisionFreeOn_checksumHash`, checked by the kernel. -/
macro "separate" : term => `(collisionFreeOn_checksumHash (by decide +kernel))

/-- The message actor 1 signs to send 3 units to actor 2. -/
def sampleMessage : Eip712Message := ⟨.transfer 0 1 2 3, 1, 0, emptyHash⟩

/-- One message wraps to one string. -/
@[witness_for eip712Wrap_injective]
theorem eip712Wrap_injective_witness : witness_type% eip712Wrap_injective :=
  ⟨checksumHash, checksumHash_size, sampleMessage, sampleMessage, emptyHash,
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

/-- Actor 7 holds 100 units of resource 1. -/
def oneHolder : ExtendedState :=
  { ExtendedState.empty with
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
  eb_val := by decide
  bp_val := fun _ _ _ _ h => by cases h; decide

/-- The step's cell keys do not collide. -/
theorem oneTransfer_keys :
    CollisionFreeOn ((stepCells oneHolder oneTransfer oneHolder.bridge.nextWdId).map
      cellKeyPreimage) checksumHash :=
  collisionFreeOn_of_cutHash separate

/-- The honest bundle for the step. -/
@[witness_for verifierPostRootMulti_complete]
theorem verifierPostRootMulti_complete_witness : witness_type% verifierPostRootMulti_complete :=
  ⟨checksumHash, checksumHash_size, oneHolder, oneTransfer, 0, rfl, oneHolder_wellFormed.1,
   oneHolder_canonical, by decide, oneTransfer_keys, trivial⟩

/-- The step's cells, in path order. -/
abbrev oneTransferCells : List CellTag :=
  multiFrontierOf checksumHash oneTransfer.action oneTransfer.signer oneHolder.bridge.nextWdId

/-- The honest bundle for the step. -/
abbrev oneTransferBundle : MultiBundle := stepMultiBundleWith checksumHash oneHolder oneTransfer

/-- The step's cells, the pre-state's and so the post-state's have distinct
    keys. -/
theorem oneTransfer_keyInjective :
    KeyInjectiveOn checksumHash (stepCells oneHolder oneTransfer oneHolder.bridge.nextWdId) :=
  stepCells_keyInjective _ _ _ oneHolder_wellFormed.1 (by decide) (by decide) oneTransfer_keys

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

/-- No two strings the verifier's run depends on collide.  The proof's
    own strings are the tree's (`preimages_proveCells_subset`), so the
    kernel checks a list with no walk in it. -/
theorem oneTransfer_collisionFree :
    CollisionFreeOn (verifierPreimages checksumHash oneHolder oneTransfer oneTransferBundle)
      (cutHash checksumHash) := by
  have h_inj := oneTransfer_keyInjective
  have h_live {u : CellTag} (h : getCellValue oneHolder u ≠ canonicalAbsentValue u) :=
    List.mem_append_right (verifierWriteCells oneTransfer.action oneTransfer.signer
      oneHolder.bridge.nextWdId) (mem_stateCellTags_of_live oneHolder u h)
  have h_claims : claimedOpenings checksumHash oneTransferBundle oneTransferCells
      = openedOf checksumHash oneHolder oneTransferCells :=
    List.map_congr_left fun t ht => by rw [bundleReads_stepMultiBundle _ _ t ht]; rfl
  have h_values : (oneTransferCells.flatMap fun t =>
        [(bundleValueAt oneTransferBundle t).getD .empty, getCellValue oneHolder t])
      = oneTransferCells.flatMap fun t => [getCellValue oneHolder t, getCellValue oneHolder t] :=
    congrArg List.flatten (List.map_congr_left fun t ht => by
      rw [bundleReads_stepMultiBundle _ _ t ht]; rfl)
  have h_n : bundleNextWdId oneTransferBundle = oneHolder.bridge.nextWdId := by decide +kernel
  unfold verifierPreimages
  simp only [h_n]
  rw [h_values, h_claims]
  refine (collisionFreeOn_checksumHash (S := (smtPreimages checksumHash smtDepth
      (stateCellEntries checksumHash oneHolder) ++ floatPairs checksumHash
      (stateCellEntries checksumHash oneHolder)) ++
      (stepCells oneHolder oneTransfer oneHolder.bridge.nextWdId).map cellKeyPreimage ++
      oneTransferCells.flatMap fun t => [getCellValue oneHolder t, getCellValue oneHolder t])
    (by decide +kernel)).mono ?_
  intro x hx
  simp only [List.mem_append] at hx ⊢
  rcases hx with ((hx | hx) | hx) | hx
  · refine .inl (.inl (List.mem_append.mp (preimages_proveCells_subset checksumHash_size ?_
      (opens_openedOf oneHolder _ fun t ht u hu h => h_inj u (h_live hu) t
        (List.mem_append_left _ (mem_frontierOf _ t ht)) h)
      (bitsDistinctBelow_openedOf checksumHash_size _ _
        (frontierOf_keys_nodup checksumHash_size _))
      (stateCellEntries_bitsDistinct_of_live checksumHash_size _ fun t u ht hu =>
        h_inj t (h_live ht) u (h_live hu))
      (openedOf_key_size checksumHash_size _ _) (stateCellEntries_key_size checksumHash_size _)
      x hx)))
    exact fun h => frontierOf_cons_ne_nil _ _ (List.map_eq_nil_iff.mp h)
  · exact .inl (.inl (.inl hx))
  · exact .inl (.inr hx)
  · exact .inr hx

/-- The honest bundle for the step, accepted. -/
@[witness_for verifierPostRootMulti_sound]
theorem verifierPostRootMulti_sound_witness : witness_type% verifierPostRootMulti_sound :=
  ⟨checksumHash, checksumHash_size, oneHolder, oneTransfer, 0, oneTransferBundle, _,
   oneHolder_wellFormed.1, oneHolder_canonical, by decide, oneTransfer_collisionFree,
   verifierPostRootMulti_complete checksumHash_size oneHolder oneTransfer 0 rfl
     oneHolder_wellFormed.1 oneHolder_canonical (by decide) oneTransfer_keys, trivial⟩

/-- The same bundle. -/
@[witness_for verifierPostRootMulti_eq_none_iff]
theorem verifierPostRootMulti_eq_none_iff_witness :
    witness_type% verifierPostRootMulti_eq_none_iff :=
  ⟨checksumHash, checksumHash_size, oneHolder, oneTransfer, 0, oneTransferBundle,
   oneHolder_wellFormed.1, oneHolder_canonical, by decide, oneTransfer_collisionFree, trivial⟩

end LegalKernel.Meta.Witnesses
