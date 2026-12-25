-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Contract

/-!
Knomosis.StepVMRoot.Honest: the contract refuses a call with more than 32
cells and witnesses, which the specification does not; no honest bundle has
more than 24 (MV.1d).
-/

namespace Knomosis.StepVMRoot

open LegalKernel LegalKernel.FaultProof LegalKernel.Authority LegalKernel.Runtime

variable {H : ByteArray → ByteArray}

/-- An empty tree has no neighbour to open. -/
theorem gapWitnesses_empty {α : Type} : ∀ (d : Nat) (opened : List (ByteArray × α)), gapWitnesses H d [] opened = []
  | _, [] => by cases ‹Nat› <;> rfl
  | 0, _ :: _ => rfl
  | d + 1, o :: os => by
    rw [gapWitnesses_succ (by simp)]
    split <;> split <;> simp [loneLeaf, lowHalf, highHalf, gapWitnesses_empty d]

/-- The two halves hold no more than the whole. -/
theorem halves_le {α : Type} (d : Nat) (l : List (ByteArray × α)) : (lowHalf d l).length + (highHalf d l).length ≤ l.length := by
  unfold lowHalf highHalf
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.filter_cons, List.length_cons]; split <;> split <;> simp_all <;> omega

/-- **An honest prover opens no more neighbours than cells.** -/
theorem gapWitnesses_le {α : Type} : ∀ (d : Nat) (entries : SmtEntries) (opened : List (ByteArray × α)),
    (gapWitnesses H d entries opened).length ≤ opened.length
  | d, _, [] => by cases d <;> simp [gapWitnesses]
  | 0, _, _ :: _ => by simp [gapWitnesses]
  | d + 1, entries, o :: os => by
    have lone (a b : SmtEntries) : (loneLeaf H a b).length ≤ 1 ∧ (a ≠ [] → loneLeaf H a b = []) := by
      unfold loneLeaf; split <;> simp_all
    have hh := halves_le d (o :: os)
    have h1 := gapWitnesses_le d (lowHalf d entries) (lowHalf d (o :: os))
    have h2 := gapWitnesses_le d (highHalf d entries) (highHalf d (o :: os))
    have hne : 1 ≤ (o :: os).length := by simp
    rw [gapWitnesses_succ (by simp), List.length_append]
    split <;> split
    · rename_i a b
      rcases level_cases d (List.cons_ne_nil o os) with h | h | h <;> simp_all
    · have h3 := lone (highHalf d entries) (lowHalf d entries)
      by_cases he : highHalf d entries = []
      · have h4 : (gapWitnesses H d (highHalf d entries) (highHalf d (o :: os))).length = 0 := by rw [he, gapWitnesses_empty]; rfl
        omega
      · rw [h3.2 he]; simp only [List.length_nil]; omega
    · have h3 := lone (lowHalf d entries) (highHalf d entries)
      by_cases he : lowHalf d entries = []
      · have h4 : (gapWitnesses H d (lowHalf d entries) (lowHalf d (o :: os))).length = 0 := by rw [he, gapWitnesses_empty]; rfl
        omega
      · rw [h3.2 he]; simp only [List.length_nil]; omega
    · omega

/-- **No honest bundle is too long for the contract**, which takes 32. -/
theorem honest_short (hH : Bridge.Hash32 H) (es : ExtendedState) (st : LedgerAction) :
    (stepMultiBundleWith H es st).cells.length + (stepMultiBundleWith H es st).proof.witnesses.length ≤ 24 := by
  have h1 : (multiFrontierOf H st es.bridge.nextWdId).length ≤ 12 := by
    have hnd := (frontierOf_keys_nodup hH (verifierCells st es.bridge.nextWdId)).of_map
    exact (hnd.subperm fun t ht => mem_frontierOf _ t ht).length_le.trans few_cells
  unfold stepMultiBundleWith proveStateCells proveCells buildMultiProof
  simp only [List.length_map]
  refine Nat.le_trans (Nat.add_le_add_left ((List.length_filterMap_le _ _).trans (gapWitnesses_le _ _ _)) _) ?_
  rw [FaultProof.openedOf, List.length_map]
  omega

end Knomosis.StepVMRoot
