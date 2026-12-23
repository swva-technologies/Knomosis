-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.StateTree: the state root, updated per step
(Genesis Plan §15; remediation plan CK.5).

`commitExtendedState` rebuilds the tree from every cell of the state.  A
runtime that keeps the state's tree in memory only has to set the cells
an action writes: `stepTree` does that, and
`incrementalRoot_eq_commitExtendedState` says the hash it ends with is
the published root of the post-state.

This module is non-TCB.
-/

import LegalKernel.FaultProof.Frontier
import LegalKernel.FaultProof.SmtTree
import LegalKernel.FaultProof.StateCellsInjective
import LegalKernel.FaultProof.StepWriteSets

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Bridge

variable {H : ByteArray → ByteArray}

/-- The tree of a state's cells. -/
def stateTree (H : ByteArray → ByteArray) (es : ExtendedState) : SmtTree :=
  .ofEntries H smtDepth (stateCellEntries H es)

/-- The tree's hash is the published root. -/
theorem hash_stateTree (hH : Hash32 H) (es : ExtendedState) :
    (stateTree H es).hash = commitExtendedStateWith H es :=
  SmtTree.hash_ofEntries hH _ _

/-- What the tree holds for a cell: nothing when the value is the
    canonical absent one. -/
def presentValue (es : ExtendedState) (t : CellTag) : Option ByteArray :=
  let v := getCellValue es t
  if v = canonicalAbsentValue t then none else some v

/-- Set the listed cells to a state's values. -/
def SmtTree.refresh (H : ByteArray → ByteArray) (es : ExtendedState) (cells : List CellTag)
    (tree : SmtTree) : SmtTree :=
  cells.foldl (fun tree t => tree.set H (smtCellKey H t) (presentValue es t) smtDepth) tree

/-- **The post-state's tree**, from the pre-state's (`tree`): the cells
    `st` writes in `es`, set to their values in `es'`. -/
def stepTree (H : ByteArray → ByteArray) (es es' : ExtendedState) (st : LedgerAction)
    (tree : SmtTree) : SmtTree :=
  tree.refresh H es' (st.action.writeCellsAt es st.signer)

/-- A present value is the cell's own, and not the absent one. -/
private theorem presentValue_eq_some {es : ExtendedState} {t : CellTag} {v : ByteArray} :
    presentValue es t = some v ↔ getCellValue es t ≠ canonicalAbsentValue t ∧
      v = getCellValue es t := by
  unfold presentValue
  dsimp only
  split <;> simp_all [eq_comm]

/-- The list holds exactly the cells `g` gives a value. -/
private def Holds (H : ByteArray → ByteArray) (entries : SmtEntries)
    (g : CellTag → Option ByteArray) : Prop :=
  ∀ p, p ∈ entries ↔ ∃ t, p.1 = smtCellKey H t ∧ g t = some p.2

/-- A state's entries hold its present values. -/
private theorem holds_stateCellEntries (es : ExtendedState) :
    Holds H (stateCellEntries H es) (presentValue es) := by
  intro p
  rw [mem_stateCellEntries_iff]
  refine exists_congr fun t => ?_
  rw [presentValue_eq_some, Prod.ext_iff]
  exact ⟨fun ⟨h, h_k, h_v⟩ => ⟨h_k, h, h_v⟩, fun ⟨h_k, h, h_v⟩ => ⟨h, h_k, h_v⟩⟩

/-- Refreshing the tree of a list gives the tree of the list with the
    refreshed cells' new values.  `U` bounds the cells involved. -/
private theorem refresh_ofEntries (hH : Hash32 H) (es : ExtendedState) {U : List CellTag}
    (h_inj : KeyInjectiveOn H U) :
    ∀ (cells : List CellTag) (g : CellTag → Option ByteArray) (entries : SmtEntries),
      (∀ t ∈ cells, t ∈ U) → (∀ t v, g t = some v → t ∈ U) →
      BitsDistinctBelow smtDepth entries → Holds H entries g →
      ∃ entries', BitsDistinctBelow smtDepth entries' ∧
        Holds H entries' (fun t => if t ∈ cells then presentValue es t else g t) ∧
        (SmtTree.ofEntries H smtDepth entries).refresh H es cells = .ofEntries H smtDepth entries'
  | [], g, entries, _, _, h_wf, h_g => ⟨entries, h_wf, by simpa using h_g, rfl⟩
  | c :: cells, g, entries, h_c, h_U, h_wf, h_g => by
    have h_sep : SeparatedBelow smtDepth [(smtCellKey H c, ())] entries :=
      separatedBelow_of_size (fun p hp => by rw [List.mem_singleton.mp hp]; exact smtCellKey_size hH c)
        fun p hp => by
          obtain ⟨t, h_k, _⟩ := (h_g p).mp hp
          rw [h_k]; exact smtCellKey_size hH t
    obtain ⟨entries', h_wf', h_g', h_eq⟩ := refresh_ofEntries hH es h_inj cells
      (fun t => if t = c then presentValue es t else g t)
      (SmtTree.setEntry entries (smtCellKey H c) (presentValue es c))
      (fun t ht => h_c t (List.mem_cons_of_mem _ ht))
      (fun t v h => by
        dsimp only at h
        split at h
        · next h_t => exact h_t ▸ h_c c List.mem_cons_self
        · exact h_U t v h)
      (SmtTree.bitsDistinctBelow_setEntry _ h_wf h_sep)
      (fun p => by
        rw [SmtTree.mem_setEntry, h_g]
        constructor
        · rintro (⟨h_k, h_v⟩ | ⟨⟨t, h_k, h_v⟩, h_ne⟩)
          · exact ⟨c, h_k, (if_pos rfl).trans h_v⟩
          · exact ⟨t, h_k, (if_neg fun h : t = c => h_ne (h ▸ h_k)).trans h_v⟩
        · rintro ⟨t, h_k, h_v⟩
          dsimp only at h_v
          split at h_v
          · next h_t => subst h_t; exact .inl ⟨h_k, h_v⟩
          · next h_t =>
            exact .inr ⟨⟨t, h_k, h_v⟩, fun h => h_t (h_inj t (h_U t _ h_v) c
              (h_c c List.mem_cons_self) (h_k.symm.trans h))⟩)
    refine ⟨entries', h_wf', fun p => (h_g' p).trans (exists_congr fun t => ?_), ?_⟩
    · by_cases h_m : t ∈ cells <;> simp [h_m]
    · rw [← h_eq, ← SmtTree.set_ofEntries _ _ _ _ h_sep]; rfl

/-- **Refreshing the cells two states differ in turns one state's tree
    into the other's.** -/
theorem refresh_stateTree (hH : Hash32 H) (es es' : ExtendedState) (cells : List CellTag)
    (h_off : ∀ t, t ∉ cells → getCellValue es' t = getCellValue es t)
    (h_inj : KeyInjectiveOn H (cells ++ stateCellTags es)) :
    (stateTree H es).refresh H es' cells = stateTree H es' := by
  have h_live {t : CellTag} (h : getCellValue es t ≠ canonicalAbsentValue t) :=
    List.mem_append_right cells (mem_stateCellTags_of_live es t h)
  have h_live' {t : CellTag} (h : getCellValue es' t ≠ canonicalAbsentValue t) :
      t ∈ cells ++ stateCellTags es := by
    by_cases ht : t ∈ cells
    · exact List.mem_append_left _ ht
    · exact h_live (h_off t ht ▸ h)
  obtain ⟨entries', h_wf', h_g', h_eq⟩ := refresh_ofEntries hH es' h_inj cells (presentValue es)
    (stateCellEntries H es) (fun t => List.mem_append_left _)
    (fun t v h => h_live (presentValue_eq_some.mp h).1)
    (stateCellEntries_bitsDistinct_of_live hH es fun t u ht hu => h_inj t (h_live ht) u (h_live hu))
    (holds_stateCellEntries es)
  have h_wf := stateCellEntries_bitsDistinct_of_live hH es' fun t u ht hu =>
    h_inj t (h_live' ht) u (h_live' hu)
  refine h_eq.trans (SmtTree.ofEntries_perm _ _ _ (perm_of_nodup_of_mem_iff _ _
    (nodup_of_bitsDistinct h_wf') (nodup_of_bitsDistinct h_wf) fun p => ?_) h_wf')
  rw [h_g', holds_stateCellEntries es' p]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  dsimp only
  split
  · rfl
  · next ht => simp only [presentValue, h_off t ht]

/-- The tree of the pre-state steps to the tree of the post-state. -/
theorem stepTree_stateTree (hH : Hash32 H) (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (h_inj : KeyInjectiveOn H (st.action.writeCellsAt es st.signer ++ stateCellTags es)) :
    stepTree H es (stepFunction es st idx) st (stateTree H es) =
      stateTree H (stepFunction es st idx) :=
  refresh_stateTree hH es _ _ (writeSetComplete_stepFunction es st idx) h_inj

/-- **The incremental root is the published one.**  `h_inj` is on the
    keys of the cells the step writes and the state holds. -/
@[headline "CK.5" "The incremental root is the published root"]
theorem incrementalRoot_eq_commitExtendedState (hH : Hash32 H) (es : ExtendedState)
    (st : LedgerAction) (idx : Nat)
    (h_inj : KeyInjectiveOn H (st.action.writeCellsAt es st.signer ++ stateCellTags es)) :
    (stepTree H es (stepFunction es st idx) st (stateTree H es)).hash =
      commitExtendedStateWith H (stepFunction es st idx) := by
  rw [stepTree_stateTree hH es st idx h_inj, hash_stateTree hH]

end FaultProof
end LegalKernel
