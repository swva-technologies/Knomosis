-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.MultiProof: opening a state's cells (Genesis Plan
§15; remediation plan RX.8).

`SmtProof.lean` opens cells of an arbitrary tree.  This module reads it
at the state: `openedOf es ts` is what the cells `ts` hold in `es`, and
the lemmas below discharge the tree theorems' side conditions from facts
about cells.

  * `multiFold_eq_commit_pre`, `multiFold_eq_commit_post`: the honest
    proof for `ts` walks the pre-state's values to the pre-state's root,
    and any state that differs only at `ts` to that state's root.
  * `opens_getCellValue`: a cell opened against a state's root holds the
    value the state reads there, present or absent.

This module is non-TCB.
-/

import LegalKernel.FaultProof.Frontier
import LegalKernel.FaultProof.SmtProof
import LegalKernel.FaultProof.StateCellsInjective
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Runtime

/-! ## What a cell opens to -/

/-- A cell opened at a value: its key, and the value's digest, or `none`
    where the value is the canonical absent one and the tree holds no
    entry. -/
def openedAtWith (H : ByteArray → ByteArray) (t : CellTag) (value : ByteArray) : OpenedCell :=
  (smtCellKeyWith H t, if value = canonicalAbsentValue t then none else some (H value))

/-- A cell opened at a value, under `hashBytes`. -/
def openedAt (t : CellTag) (value : ByteArray) : OpenedCell := openedAtWith hashBytes t value

/-- The generic opening at `hashBytes` is `openedAt`. -/
@[simp, api] theorem openedAtWith_hashBytes (t : CellTag) (value : ByteArray) :
    openedAtWith hashBytes t value = openedAt t value := rfl

/-- The key a cell opens at. -/
@[simp, api] theorem openedAt_fst (t : CellTag) (value : ByteArray) :
    (openedAt t value).1 = smtCellKey t := rfl

/-- What a list of cells holds in a state, under a hash `H`. -/
def openedOfWith (H : ByteArray → ByteArray) (es : ExtendedState) (ts : List CellTag) :
    List OpenedCell :=
  ts.map (fun t => openedAtWith H t (getCellValue es t))

/-- What a list of cells holds in a state. -/
def openedOf (es : ExtendedState) (ts : List CellTag) : List OpenedCell :=
  openedOfWith hashBytes es ts

/-- The generic openings at `hashBytes` are `openedOf`. -/
@[simp, api] theorem openedOfWith_hashBytes (es : ExtendedState) (ts : List CellTag) :
    openedOfWith hashBytes es ts = openedOf es ts := rfl

/-- `openedOf` unfolded. -/
theorem openedOf_eq (es : ExtendedState) (ts : List CellTag) :
    openedOf es ts = ts.map (fun t => openedAt t (getCellValue es t)) := rfl

/-- The keys of a state's openings are the cells'. -/
theorem openedOf_keys_eq (es : ExtendedState) (ts : List CellTag) :
    (openedOf es ts).map Prod.fst = ts.map smtCellKey := by
  simp [openedOf_eq, Function.comp_def]

/-- Opened keys are 32 bytes. -/
theorem openedOf_key_size (es : ExtendedState) (ts : List CellTag) :
    ∀ o ∈ openedOf es ts, o.1.size = 32 := by
  intro o ho
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp ho
  exact smtCellKey_size t

/-- **A state's own openings open in its tree.**

    The absent case is where the key hypothesis is spent: a cell reads
    as absent exactly when the tree holds no entry at its key, which
    needs no live cell to share that key. -/
theorem opens_openedOf (es : ExtendedState) (ts : List CellTag)
    (h_key : ∀ t ∈ ts, ∀ u ∈ stateCellTags es, smtCellKey u = smtCellKey t → u = t) :
    ∀ o ∈ openedOf es ts, Opens hashBytes (stateCellEntries es) o := by
  intro o ho
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ho
  by_cases h_abs : getCellValue es t = canonicalAbsentValue t
  · simp only [openedAtWith, if_pos h_abs, Opens]
    intro v h_v
    obtain ⟨u, hu, h_eq, hu_ne⟩ := stateCellEntries_spec es _ h_v
    have h_u : u = t := h_key t ht u hu (congrArg Prod.fst h_eq).symm
    exact hu_ne (h_u ▸ h_abs)
  · simp only [openedAtWith, if_neg h_abs]
    have h_tag : t ∈ stateCellTags es :=
      Classical.byContradiction fun h_c => h_abs (getCellValue_of_not_mem es t h_c)
    exact opens_of_mem (mem_stateCellEntries_of_ne_absent es t h_tag h_abs)

/-- **A cell opened against a state's tree holds what the state reads.**

    `value` is the claim; the conclusion is that it is the state's own.
    The key hypothesis covers live cells only, and the digest one covers
    the two values. -/
theorem opens_getCellValue (es : ExtendedState) (t : CellTag) (value : ByteArray)
    (h_key : ∀ u ∈ stateCellTags es, smtCellKey u = smtCellKey t → u = t)
    (h_cf : CollisionFreeOn [value, getCellValue es t] hashBytes)
    (h : Opens hashBytes (stateCellEntries es) (openedAt t value)) :
    value = getCellValue es t := by
  by_cases h_v : value = canonicalAbsentValue t
  · simp only [openedAt, openedAtWith, if_pos h_v, Opens] at h
    refine Classical.byContradiction fun h_ne => ?_
    have h_live : getCellValue es t ≠ canonicalAbsentValue t := fun h_a => h_ne (h_v.trans h_a.symm)
    have h_tag : t ∈ stateCellTags es :=
      Classical.byContradiction fun h_c => h_live (getCellValue_of_not_mem es t h_c)
    exact h _ (mem_stateCellEntries_of_ne_absent es t h_tag h_live)
  · simp only [openedAt, openedAtWith, if_neg h_v, Opens] at h
    obtain ⟨v, h_mem, h_hash⟩ := h
    obtain ⟨u, hu, h_eq, _⟩ := stateCellEntries_spec es _ h_mem
    have h_u : u = t := h_key u hu (congrArg Prod.fst h_eq).symm
    have h_val : v = getCellValue es t := h_u ▸ congrArg Prod.snd h_eq
    rw [h_val] at h_hash
    exact h_cf.apply (by simp) (by simp) h_hash.symm

/-- **Agreement away from the opened cells**, from agreement away from
    the opened TAGS: `h_agree` is `WriteSetComplete` at a step's write
    set, and it needs no hash hypothesis, since an unopened key is an
    unopened tag. -/
theorem agreeOffOpened_openedOf (pre post : ExtendedState) (ts : List CellTag)
    (h_agree : ∀ t : CellTag, t ∉ ts → getCellValue post t = getCellValue pre t) :
    AgreeOffOpened (openedOf pre ts) (stateCellEntries pre) (stateCellEntries post) := by
  intro p hp
  have h_off : ∀ u : CellTag, smtCellKey u = p.1 → u ∉ ts := by
    intro u h_key hu
    exact hp ⟨openedAt u (getCellValue pre u), List.mem_map_of_mem hu, h_key⟩
  constructor
  · intro h_pre
    obtain ⟨u, _, rfl, hu_ne⟩ := stateCellEntries_spec pre p h_pre
    have h_eq := h_agree u (h_off u rfl)
    have hu_ne' : getCellValue post u ≠ canonicalAbsentValue u := by rw [h_eq]; exact hu_ne
    have h_tag : u ∈ stateCellTags post :=
      Classical.byContradiction fun h_c => hu_ne' (getCellValue_of_not_mem post u h_c)
    have := mem_stateCellEntries_of_ne_absent post u h_tag hu_ne'
    rwa [h_eq] at this
  · intro h_post
    obtain ⟨u, _, rfl, hu_ne⟩ := stateCellEntries_spec post p h_post
    have h_eq := h_agree u (h_off u rfl)
    rw [h_eq] at hu_ne ⊢
    exact mem_stateCellEntries_of_ne_absent pre u
      (Classical.byContradiction fun h_c => hu_ne (getCellValue_of_not_mem pre u h_c)) hu_ne

/-- **The opened cells are distinguishable** when their keys are distinct:
    a frontier's are (`frontierOf_keys_nodup`). -/
theorem bitsDistinctBelow_openedOf (es : ExtendedState) (ts : List CellTag)
    (h_nodup : (ts.map smtCellKey).Nodup) :
    BitsDistinctBelow smtDepth (openedOf es ts) := by
  refine bitsDistinctBelow_of_keys_pairwise_ne (openedOf_key_size es ts) ?_
  rw [openedOf_eq, List.pairwise_map]
  exact List.pairwise_map.mp h_nodup

/-! ## One proof, two state roots -/

/-- The honest proof that opens the cells `ts` in a state, under a hash
    `H`. -/
def proveStateCellsWith (H : ByteArray → ByteArray) (es : ExtendedState) (ts : List CellTag) :
    SmtMultiProof :=
  proveCells H (stateCellEntriesWith H es) (openedOfWith H es ts)

/-- The honest proof that opens the cells `ts` in a state. -/
def proveStateCells (es : ExtendedState) (ts : List CellTag) : SmtMultiProof :=
  proveStateCellsWith hashBytes es ts

/-- **The pre-state's root**: the honest proof walks the state's own
    values to its published root, under the strict walk a verifier
    runs. -/
@[headline_owed "M" "One wire, two roots" "VS.10"]
theorem multiFold_eq_commit_pre (es : ExtendedState) (ts : List CellTag) (h_ne : ts ≠ [])
    (h_wf : BitsDistinctBelow smtDepth (stateCellEntries es))
    (h_key : ∀ t ∈ ts, ∀ u ∈ stateCellTags es, smtCellKey u = smtCellKey t → u = t)
    (h_nodup : (ts.map smtCellKey).Nodup) :
    (proveStateCells es ts).root hashBytes true (openedOf es ts)
      = some (commitExtendedState es) :=
  SmtMultiProof.root_proveCells hashBytes_size true _ _
    (fun h_c => h_ne (List.map_eq_nil_iff.mp h_c)) (opens_openedOf es ts h_key)
    (bitsDistinctBelow_openedOf es ts h_nodup) h_wf (openedOf_key_size es ts)
    (stateCellEntries_key_size es)

/-- **The post-state's root, from the pre-state's proof.**

    The statement the L1 needs: one proof, built from the pre-state
    alone, walks the values a step leaves at `ts` to the root of the
    state the step produces. -/
@[headline_owed "M" "One wire, two roots" "VS.10"]
theorem multiFold_eq_commit_post (es es' : ExtendedState) (ts : List CellTag) (h_ne : ts ≠ [])
    (h_agree : ∀ t : CellTag, t ∉ ts → getCellValue es' t = getCellValue es t)
    (h_wf : BitsDistinctBelow smtDepth (stateCellEntries es))
    (h_wf' : BitsDistinctBelow smtDepth (stateCellEntries es'))
    (h_key : ∀ t ∈ ts, ∀ u ∈ stateCellTags es', smtCellKey u = smtCellKey t → u = t)
    (h_nodup : (ts.map smtCellKey).Nodup) :
    (proveStateCells es ts).root hashBytes false (openedOf es' ts)
      = some (commitExtendedState es') :=
  SmtMultiProof.root_proveCells_of_agree hashBytes_size
    (fun h_c => h_ne (List.map_eq_nil_iff.mp h_c)) (bitsDistinctBelow_openedOf es ts h_nodup)
    h_wf h_wf' (openedOf_key_size es ts) (stateCellEntries_key_size es)
    (stateCellEntries_key_size es') ((openedOf_keys_eq es' ts).trans (openedOf_keys_eq es ts).symm)
    (opens_openedOf es' ts h_key) (agreeOffOpened_openedOf es es' ts h_agree)

/-! ## One cell

The signer's registry entry is opened on its own at the terminal
step. -/

/-- Does `value` open at cell `t` against `root`? -/
def verifyStateCell (root : StateCommit) (t : CellTag) (value : ByteArray)
    (p : SmtMultiProof) : Bool :=
  p.root hashBytes true [openedAt t value] == some root

/-- **The honest opening of one cell verifies**, live or absent. -/
@[api]
theorem verifyStateCell_proveStateCells (es : ExtendedState) (t : CellTag)
    (h_wf : BitsDistinctBelow smtDepth (stateCellEntries es))
    (h_key : ∀ u ∈ stateCellTags es, smtCellKey u = smtCellKey t → u = t) :
    verifyStateCell (commitExtendedState es) t (getCellValue es t) (proveStateCells es [t])
      = true :=
  beq_iff_eq.mpr (multiFold_eq_commit_pre es [t] (by simp) h_wf
    (fun _ hu => List.mem_singleton.mp hu ▸ h_key) (List.pairwise_singleton _ _))

/-- **A verified opening is the state's own value**, whoever built the
    proof. -/
@[api]
theorem verifyStateCell_sound (es : ExtendedState) (t : CellTag) (value : ByteArray)
    (p : SmtMultiProof) (h_wf : BitsDistinctBelow smtDepth (stateCellEntries es))
    (h_key : ∀ u ∈ stateCellTags es, smtCellKey u = smtCellKey t → u = t)
    (h_cf : CollisionFreeOn (value :: getCellValue es t ::
      (p.preimages hashBytes [openedAt t value] ++
        smtPreimages hashBytes smtDepth (stateCellEntries es))) (cutHash hashBytes))
    (h : verifyStateCell (commitExtendedState es) t value p = true) :
    value = getCellValue es t := by
  have h_open := (SmtMultiProof.opens_of_root hashBytes_size (beq_iff_eq.mp h) h_wf
    (fun _ ho => List.mem_singleton.mp ho ▸ smtCellKey_size t) (stateCellEntries_key_size es)
    (h_cf.mono (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))).1
    (openedAt t value) (by simp)
  exact opens_getCellValue es t value h_key
    ((collisionFreeOn_of_cutHash h_cf).mono (by simp)) h_open

end FaultProof
end LegalKernel
