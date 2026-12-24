-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.TreeProof: proofs read off the tree in memory
(Genesis Plan §15; remediation plan DG.4a).

`proveCells` builds a proof from every entry of the state.  A runtime
that keeps the state's tree already has the hash of every subtree, so
`SmtTree.prove` only walks down to the opened cells.
`stepBundle_stateTree` says that this gives the same bundle for a step.

This module is non-TCB.
-/

import LegalKernel.FaultProof.StateTree
import LegalKernel.FaultProof.Terminate

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Bridge

variable {H : ByteArray → ByteArray}

namespace SmtTree

/-- The gaps beside the opened keys: `multiSiblings`, on trees. -/
def siblings {α : Type} (H : ByteArray → ByteArray) :
    Nat → SmtTree → List (ByteArray × α) → List ByteArray
  | _,     _, []      => []
  | 0,     _, _ :: _  => []
  | d + 1, t, o :: os =>
    let (l, r) := t.halves d
    if (lowHalf d (o :: os)).isEmpty then siblings H d r (highHalf d (o :: os)) ++ [l.hash H]
    else if (highHalf d (o :: os)).isEmpty then siblings H d l (lowHalf d (o :: os)) ++ [r.hash H]
    else siblings H d l (lowHalf d (o :: os)) ++ siblings H d r (highHalf d (o :: os))

/-- The opening of a lone entry beside a half with none: `loneLeaf`, on
    trees. -/
def lone : SmtTree → SmtTree → List OpenedCell
  | empty, leaf k v => [(k, some v)]
  | _,     _        => []

/-- The neighbours that are opened as well: `gapWitnesses`, on trees. -/
def neighbours {α : Type} : Nat → SmtTree → List (ByteArray × α) → List OpenedCell
  | _,     _, []      => []
  | 0,     _, _ :: _  => []
  | d + 1, t, o :: os =>
    let (l, r) := t.halves d
    if (lowHalf d (o :: os)).isEmpty then lone r l ++ neighbours d r (highHalf d (o :: os))
    else if (highHalf d (o :: os)).isEmpty then neighbours d l (lowHalf d (o :: os)) ++ lone l r
    else neighbours d l (lowHalf d (o :: os)) ++ neighbours d r (highHalf d (o :: os))

/-- **The honest proof**, from the tree: `proveCells`. -/
def prove (H : ByteArray → ByteArray) (t : SmtTree) (opened : List OpenedCell) : SmtMultiProof :=
  let ws := neighbours smtDepth t opened
  buildMultiProof (ws.filterMap fun w => w.2.map (w.1, ·)) (siblings H smtDepth t (opened ++ ws))

/-- A list's tree has its gaps. -/
private theorem siblings_ofEntries {α : Type} (hH : Hash32 H) :
    ∀ (d : Nat) (entries : SmtEntries) (opened : List (ByteArray × α)),
      siblings H d (ofEntries H d entries) opened = multiSiblings H d entries opened
  | _,     _,       []      => by simp [siblings, multiSiblings]
  | 0,     _,       _ :: _  => rfl
  | d + 1, entries, o :: os => by
    simp only [siblings, multiSiblings, halves_ofEntries, siblings_ofEntries hH d,
      hash_ofEntries hH]

/-- What the tree of separated entries is, by how many there are. -/
private theorem shape_ofEntries (hH : Hash32 H) {d : Nat} {entries : SmtEntries}
    (h_wf : BitsDistinctBelow d entries) :
    match entries with
    | []          => ofEntries H d entries = empty
    | [e]         => ofEntries H d entries = leaf e.1 (H e.2)
    | _ :: _ :: _ => ∃ h l r, ofEntries H d entries = node h l r := by
  match entries with
  | []           => exact ofEntries_nil d
  | [e]          => exact ofEntries_singleton d e
  | e :: f :: es =>
    -- A tree that is no node has a hash that floats, and its list one entry.
    have h_hash := hash_ofEntries hH d (e :: f :: es)
    have h_many : ¬ floats (smtRoot H d (e :: f :: es)) = true := fun h => by
      have := smtRoot_floats hH d _ h_wf h
      simp at this
    cases h_t : ofEntries H d (e :: f :: es) with
    | empty      => rw [h_t] at h_hash; exact absurd (h_hash ▸ floats_emptyHash) h_many
    | leaf k v   => rw [h_t] at h_hash; exact absurd (h_hash ▸ floats_leafHash hH k v) h_many
    | node h l r => exact ⟨h, l, r, rfl⟩

/-- A lone entry is a leaf beside the empty tree. -/
private theorem lone_ofEntries (hH : Hash32 H) {d : Nat} {beside gap : SmtEntries}
    (h_b : BitsDistinctBelow d beside) (h_g : BitsDistinctBelow d gap) :
    lone (ofEntries H d beside) (ofEntries H d gap) = loneLeaf H beside gap := by
  have h_b := shape_ofEntries hH h_b
  have h_g := shape_ofEntries hH h_g
  match beside, gap with
  | [],          []          => simp [lone, loneLeaf]
  | [],          [e]         => simp only at h_b h_g; rw [h_b, h_g]; rfl
  | [],          _ :: _ :: _ => obtain ⟨_, _, _, h⟩ := h_g; simp only at h_b; rw [h_b, h]; rfl
  | [e],         _           => simp only at h_b; rw [h_b]; rfl
  | _ :: _ :: _, _           => obtain ⟨_, _, _, h⟩ := h_b; rw [h]; rfl

/-- A list's tree has its neighbours. -/
private theorem neighbours_ofEntries {α : Type} (hH : Hash32 H) :
    ∀ (d : Nat) (entries : SmtEntries) (opened : List (ByteArray × α)),
      BitsDistinctBelow d entries →
        neighbours d (ofEntries H d entries) opened = gapWitnesses H d entries opened
  | _,     _,       [],      _    => by simp [neighbours, gapWitnesses]
  | 0,     _,       _ :: _,  _    => rfl
  | d + 1, entries, o :: os, h_wf => by
    simp only [neighbours, gapWitnesses, halves_ofEntries,
      neighbours_ofEntries hH d _ _ h_wf.low, neighbours_ofEntries hH d _ _ h_wf.high,
      lone_ofEntries hH h_wf.low h_wf.high, lone_ofEntries hH h_wf.high h_wf.low]

/-- The proof from a list's tree is the proof from the list. -/
private theorem prove_ofEntries (hH : Hash32 H) (entries : SmtEntries) (opened : List OpenedCell)
    (h_wf : BitsDistinctBelow smtDepth entries) :
    prove H (ofEntries H smtDepth entries) opened = proveCells H entries opened := by
  unfold prove proveCells
  rw [neighbours_ofEntries hH _ _ _ h_wf]
  simp only [siblings_ofEntries hH]

end SmtTree

/-- **The bundle an honest party shows for a step**, from the tree of the
    state before it: `stepMultiBundleWith`. -/
def stepBundle (H : ByteArray → ByteArray) (es : ExtendedState) (tree : SmtTree)
    (st : LedgerAction) : MultiBundle :=
  let ts := multiFrontierOf H st es.bridge.nextWdId
  { cells := ts.map fun t => (t, getCellValue es t), proof := tree.prove H (openedOf H es ts) }

/-- The tree in memory gives the proof that the state's cells do.  `h_inj` is
    on the keys of the cells that the state holds. -/
theorem prove_stateTree (hH : Hash32 H) (es : ExtendedState) (ts : List CellTag)
    (h_inj : KeyInjectiveOn H (stateCellTags es)) :
    (stateTree H es).prove H (openedOf H es ts) = proveStateCells H es ts :=
  SmtTree.prove_ofEntries hH _ _ <| stateCellEntries_bitsDistinct_of_live hH es fun t u ht hu =>
    h_inj t (mem_stateCellTags_of_live es t ht) u (mem_stateCellTags_of_live es u hu)

/-- **The tree in memory gives the honest bundle.**  `h_inj` is on the keys
    of the cells that the state holds. -/
@[api] theorem stepBundle_stateTree (hH : Hash32 H) (es : ExtendedState) (st : LedgerAction)
    (h_inj : KeyInjectiveOn H (stateCellTags es)) :
    stepBundle H es (stateTree H es) st = stepMultiBundleWith H es st := by
  simp only [stepBundle, stepMultiBundleWith, prove_stateTree hH es _ h_inj]

end FaultProof
end LegalKernel
