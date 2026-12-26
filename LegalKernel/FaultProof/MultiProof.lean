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
def openedAt (H : ByteArray → ByteArray) (t : CellTag) (value : ByteArray) : OpenedCell :=
  (smtCellKey H t, if value = canonicalAbsentValue t then none else some (H value))

variable {H : ByteArray → ByteArray}

/-- The key a cell opens at. -/
@[simp, api] theorem openedAt_fst (t : CellTag) (value : ByteArray) :
    (openedAt H t value).1 = smtCellKey H t := rfl

/-- What a list of cells holds in a state, under a hash `H`. -/
def openedOf (H : ByteArray → ByteArray) (es : ExtendedState) (ts : List CellTag) :
    List OpenedCell :=
  ts.map (fun t => openedAt H t (getCellValue es t))

/-- `openedOf` unfolded. -/
theorem openedOf_eq (es : ExtendedState) (ts : List CellTag) :
    openedOf H es ts = ts.map (fun t => openedAt H t (getCellValue es t)) := rfl

/-- The keys of a state's openings are the cells'. -/
theorem openedOf_keys_eq (es : ExtendedState) (ts : List CellTag) :
    (openedOf H es ts).map Prod.fst = ts.map (smtCellKey H) := by
  simp [openedOf_eq, Function.comp_def]

/-- Opened keys are 32 bytes. -/
theorem openedOf_key_size (hH : Hash32 H) (es : ExtendedState) (ts : List CellTag) :
    ∀ o ∈ openedOf H es ts, o.1.size = 32 := by
  intro o ho
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp ho
  exact smtCellKey_size hH t

/-- **A state's own openings open in its tree.**

    The absent case is where the key hypothesis is spent: a cell reads
    as absent exactly when the tree holds no entry at its key, which
    needs no live cell to share that key. -/
theorem opens_openedOf (es : ExtendedState) (ts : List CellTag)
    (h_key : ∀ t ∈ ts, ∀ u, getCellValue es u ≠ canonicalAbsentValue u →
      smtCellKey H u = smtCellKey H t → u = t) :
    ∀ o ∈ openedOf H es ts, Opens H (stateCellEntries H es) o := by
  intro o ho
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ho
  by_cases h_abs : getCellValue es t = canonicalAbsentValue t
  · simp only [openedAt, ite_eq_left h_abs, Opens]
    intro v h_v
    obtain ⟨u, _, h_eq, hu_ne⟩ := stateCellEntries_spec es _ h_v
    have h_u : u = t := h_key t ht u hu_ne (congrArg Prod.fst h_eq).symm
    exact hu_ne (h_u ▸ h_abs)
  · simp only [openedAt, ite_eq_right h_abs]
    have h_tag : t ∈ stateCellTags es := mem_stateCellTags_of_live es t h_abs
    exact opens_of_mem (mem_stateCellEntries_of_ne_absent es t h_tag h_abs)

/-- **A cell opened against a state's tree holds what the state reads.**

    `value` is the claim; the conclusion is that it is the state's own.
    The key hypothesis covers live cells only, and the digest one covers
    the two values. -/
theorem opens_getCellValue (es : ExtendedState) (t : CellTag) (value : ByteArray)
    (h_key : ∀ u, getCellValue es u ≠ canonicalAbsentValue u →
      smtCellKey H u = smtCellKey H t → u = t)
    (h_cf : CollisionFreeOn [value, getCellValue es t] H)
    (h : Opens H (stateCellEntries H es) (openedAt H t value)) :
    value = getCellValue es t := by
  by_cases h_v : value = canonicalAbsentValue t
  · simp only [openedAt, ite_eq_left h_v, Opens] at h
    refine Classical.byContradiction fun h_ne => ?_
    have h_live : getCellValue es t ≠ canonicalAbsentValue t := fun h_a => h_ne (h_v.trans h_a.symm)
    have h_tag : t ∈ stateCellTags es := mem_stateCellTags_of_live es t h_live
    exact h _ (mem_stateCellEntries_of_ne_absent es t h_tag h_live)
  · simp only [openedAt, ite_eq_right h_v, Opens] at h
    obtain ⟨v, h_mem, h_hash⟩ := h
    obtain ⟨u, _, h_eq, hu⟩ := stateCellEntries_spec es _ h_mem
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
    AgreeOffOpened (openedOf H pre ts) (stateCellEntries H pre) (stateCellEntries H post) := by
  intro p hp
  have h_off : ∀ u : CellTag, smtCellKey H u = p.1 → u ∉ ts := by
    intro u h_key hu
    exact hp ⟨openedAt H u (getCellValue pre u), List.mem_map_of_mem hu, h_key⟩
  constructor
  · intro h_pre
    obtain ⟨u, _, rfl, hu_ne⟩ := stateCellEntries_spec pre p h_pre
    have h_eq := h_agree u (h_off u rfl)
    have hu_ne' : getCellValue post u ≠ canonicalAbsentValue u := by rw [h_eq]; exact hu_ne
    have h_tag : u ∈ stateCellTags post := mem_stateCellTags_of_live post u hu_ne'
    have := mem_stateCellEntries_of_ne_absent (H := H) post u h_tag hu_ne'
    rwa [h_eq] at this
  · intro h_post
    obtain ⟨u, _, rfl, hu_ne⟩ := stateCellEntries_spec post p h_post
    have h_eq := h_agree u (h_off u rfl)
    rw [h_eq] at hu_ne ⊢
    exact mem_stateCellEntries_of_ne_absent pre u (mem_stateCellTags_of_live pre u hu_ne) hu_ne

/-- **The opened cells are distinguishable** when their keys are distinct:
    a frontier's are (`frontierOf_keys_nodup`). -/
theorem bitsDistinctBelow_openedOf (hH : Hash32 H) (es : ExtendedState) (ts : List CellTag)
    (h_nodup : (ts.map (smtCellKey H)).Nodup) :
    BitsDistinctBelow smtDepth (openedOf H es ts) := by
  refine bitsDistinctBelow_of_keys_pairwise_ne (openedOf_key_size hH es ts) ?_
  rw [openedOf_eq, List.pairwise_map]
  exact List.pairwise_map.mp h_nodup

/-! ## One proof, two state roots -/

/-- The honest proof that opens the cells `ts` in a state, under a hash
    `H`. -/
def proveStateCells (H : ByteArray → ByteArray) (es : ExtendedState) (ts : List CellTag) :
    SmtMultiProof :=
  proveCells H (stateCellEntries H es) (openedOf H es ts)

/-- **The pre-state's root**: the honest proof walks the state's own
    values to its published root, under the strict walk a verifier
    runs. -/
@[headline "M" "One wire, two roots"]
theorem multiFold_eq_commit_pre (hH : Hash32 H) (es : ExtendedState) (ts : List CellTag)
    (h_ne : ts ≠ [])
    (h_wf : BitsDistinctBelow smtDepth (stateCellEntries H es))
    (h_key : ∀ t ∈ ts, ∀ u, getCellValue es u ≠ canonicalAbsentValue u →
      smtCellKey H u = smtCellKey H t → u = t)
    (h_nodup : (ts.map (smtCellKey H)).Nodup) :
    (proveStateCells H es ts).root H true (openedOf H es ts)
      = some (commitExtendedStateWith H es) :=
  SmtMultiProof.root_proveCells hH true _ _
    (fun h_c => h_ne (List.map_eq_nil_iff.mp h_c)) (opens_openedOf es ts h_key)
    (bitsDistinctBelow_openedOf hH es ts h_nodup) h_wf (openedOf_key_size hH es ts)
    (stateCellEntries_key_size hH es)

/-- **The post-state's root, from the pre-state's proof.**

    The statement the L1 needs: one proof, built from the pre-state
    alone, walks the values a step leaves at `ts` to the root of the
    state the step produces. -/
@[headline "M" "One wire, two roots"]
theorem multiFold_eq_commit_post (hH : Hash32 H) (es es' : ExtendedState) (ts : List CellTag)
    (h_ne : ts ≠ [])
    (h_agree : ∀ t : CellTag, t ∉ ts → getCellValue es' t = getCellValue es t)
    (h_wf : BitsDistinctBelow smtDepth (stateCellEntries H es))
    (h_wf' : BitsDistinctBelow smtDepth (stateCellEntries H es'))
    (h_key : ∀ t ∈ ts, ∀ u, getCellValue es' u ≠ canonicalAbsentValue u →
      smtCellKey H u = smtCellKey H t → u = t)
    (h_nodup : (ts.map (smtCellKey H)).Nodup) :
    (proveStateCells H es ts).root H false (openedOf H es' ts)
      = some (commitExtendedStateWith H es') :=
  SmtMultiProof.root_proveCells_of_agree hH
    (fun h_c => h_ne (List.map_eq_nil_iff.mp h_c)) (bitsDistinctBelow_openedOf hH es ts h_nodup)
    h_wf h_wf' (openedOf_key_size hH es ts) (stateCellEntries_key_size hH es)
    (stateCellEntries_key_size hH es') ((openedOf_keys_eq es' ts).trans (openedOf_keys_eq es ts).symm)
    (opens_openedOf es' ts h_key) (agreeOffOpened_openedOf es es' ts h_agree)

/-! ## One cell

The signer's registry entry is opened on its own at the terminal
step. -/

/-- Does `value` open at cell `t` against `root`? -/
def verifyStateCell (H : ByteArray → ByteArray) (root : StateCommit) (t : CellTag) (value : ByteArray)
    (p : SmtMultiProof) : Bool :=
  p.root H true [openedAt H t value] == some root

/-- **The honest opening of one cell verifies**, live or absent. -/
@[api]
theorem verifyStateCell_proveStateCells (hH : Hash32 H) (es : ExtendedState) (t : CellTag)
    (h_wf : BitsDistinctBelow smtDepth (stateCellEntries H es))
    (h_key : ∀ u, getCellValue es u ≠ canonicalAbsentValue u →
      smtCellKey H u = smtCellKey H t → u = t) :
    verifyStateCell H (commitExtendedStateWith H es) t (getCellValue es t) (proveStateCells H es [t])
      = true :=
  beq_iff_eq.mpr (multiFold_eq_commit_pre hH es [t] (by simp) h_wf
    (fun _ hu => List.mem_singleton.mp hu ▸ h_key) (List.pairwise_singleton _ _))

/-- **A verified opening is the state's own value**, whoever built the
    proof. -/
@[api]
theorem verifyStateCell_sound (hH : Hash32 H) (es : ExtendedState) (t : CellTag) (value : ByteArray)
    (p : SmtMultiProof) (h_wf : BitsDistinctBelow smtDepth (stateCellEntries H es))
    (h_key : ∀ u, getCellValue es u ≠ canonicalAbsentValue u →
      smtCellKey H u = smtCellKey H t → u = t)
    (h_cf : CollisionFreeOn (value :: getCellValue es t ::
      (p.preimages H [openedAt H t value] ++
        smtPreimages H smtDepth (stateCellEntries H es))) (cutHash H))
    (h : verifyStateCell H (commitExtendedStateWith H es) t value p = true) :
    value = getCellValue es t := by
  have h_open := (SmtMultiProof.opens_of_root hH (beq_iff_eq.mp h) h_wf
    (fun _ ho => List.mem_singleton.mp ho ▸ smtCellKey_size hH t) (stateCellEntries_key_size hH es)
    (h_cf.mono (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))).1
    (openedAt H t value) (by simp)
  exact opens_getCellValue es t value h_key
    ((collisionFreeOn_of_cutHash h_cf).mono (by simp)) h_open

end FaultProof
end LegalKernel
