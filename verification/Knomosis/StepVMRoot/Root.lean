-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Gaps
import Knomosis.StepVMRoot.Walk

/-!
Knomosis.StepVMRoot.Root: the walk over words is `SmtMultiProof.root` (MV.1b).

The specification walks the opened cells and the witnesses in the order they
come, and the code sorts them first.  The order does not matter, and two cells
with one path make both refuse.
-/

namespace Knomosis.StepVMRoot

open Jaune Knomosis.Evm LegalKernel.FaultProof LegalKernel.Bridge

/-! ### The order of the cells -/

/-- The left half of a reordered list. -/
theorem lowHalf_perm {α : Type} {d : Nat} {l l' : List (ByteArray × α)} (h : l.Perm l') :
    (lowHalf d l).Perm (lowHalf d l') := h.filter _

/-- Its right half. -/
theorem highHalf_perm {α : Type} {d : Nat} {l l' : List (ByteArray × α)} (h : l.Perm l') :
    (highHalf d l).Perm (highHalf d l') := h.filter _

/-- The number of gaps does not depend on the order. -/
theorem gapCount_perm {α : Type} : ∀ (d : Nat) {l l' : List (ByteArray × α)}, l.Perm l' →
    gapCount d l = gapCount d l'
  | d, [], l', h => by rw [h.nil_eq]
  | d, _ :: _, [], h => absurd h.length_eq (by simp)
  | 0, _ :: _, _ :: _, _ => by simp only [gapCount]
  | d + 1, o :: os, o' :: os', h => by
    simp only [gapCount, (lowHalf_perm h).isEmpty_eq, (highHalf_perm h).isEmpty_eq,
      gapCount_perm d (lowHalf_perm h), gapCount_perm d (highHalf_perm h)]

/-- It depends on the keys' bits alone. -/
theorem gapCount_congr {ι α β : Type} {f : ι → ByteArray × α} {f' : ι → ByteArray × β} :
    ∀ (d : Nat) (l : List ι), (∀ i ∈ l, ∀ d, keyBit (f i).1 d = keyBit (f' i).1 d) →
    gapCount d (l.map f') = gapCount d (l.map f)
  | _, [], _ => by simp only [List.map_nil, gapCount]
  | 0, _ :: _, _ => rfl
  | d + 1, i :: l, h => by
    have h1 : lowHalf d ((i :: l).map f) = ((i :: l).filter fun i => !keyBit (f i).1 d).map f := by
      rw [lowHalf, List.filter_map]; rfl
    have h2 : lowHalf d ((i :: l).map f') = ((i :: l).filter fun i => !keyBit (f i).1 d).map f' := by
      rw [lowHalf, List.filter_map]
      exact congrArg _ (List.filter_congr fun j hj => by simp [h j hj d])
    have h3 : highHalf d ((i :: l).map f) = ((i :: l).filter fun i => keyBit (f i).1 d).map f := by
      rw [highHalf, List.filter_map]; rfl
    have h4 : highHalf d ((i :: l).map f') = ((i :: l).filter fun i => keyBit (f i).1 d).map f' := by
      rw [highHalf, List.filter_map]
      exact congrArg _ (List.filter_congr fun j hj => by simp [h j hj d])
    have h5 := gapCount_congr d ((i :: l).filter fun i => !keyBit (f i).1 d)
      fun j hj => h j (List.mem_filter.1 hj).1
    have h6 := gapCount_congr d ((i :: l).filter fun i => keyBit (f i).1 d)
      fun j hj => h j (List.mem_filter.1 hj).1
    rw [List.map_cons] at h1 h2 h3 h4
    simp only [List.map_cons, gapCount]
    rw [h1, h2, h3, h4, h5, h6]
    simp only [List.isEmpty_map]

/-- Nor does the walk. -/
theorem multiWalk_perm {H : ByteArray → ByteArray} {strict : Bool} : ∀ (d : Nat)
    {l l' : List OpenedCell} (sibs : List ByteArray), l.Perm l' →
    multiWalk H strict d l sibs = multiWalk H strict d l' sibs
  | d, [], l', sibs, h => by rw [h.nil_eq]
  | d, _ :: _, [], sibs, h => absurd h.length_eq (by simp)
  | 0, [o], l', sibs, h => by rw [List.singleton_perm.1 h]
  | 0, _ :: _ :: _, [_], _, h => absurd h.length_eq (by simp)
  | 0, _ :: _ :: _, _ :: _ :: _, _, _ => by simp only [multiWalk]
  | d + 1, o :: os, o' :: os', sibs, h => by
    have h1 : multiWalk H strict d (lowHalf d (o :: os)) = multiWalk H strict d (lowHalf d (o' :: os')) :=
      funext fun s => multiWalk_perm d s (lowHalf_perm h)
    have h2 : multiWalk H strict d (highHalf d (o :: os)) =
        multiWalk H strict d (highHalf d (o' :: os')) :=
      funext fun s => multiWalk_perm d s (highHalf_perm h)
    rw [multiWalk, multiWalk, (lowHalf_perm h).isEmpty_eq, (highHalf_perm h).isEmpty_eq, h1, h2]

/-- **Two cells with one path are refused.** -/
theorem walkCells_dup {gap : Nat → U256} : ∀ (d : Nat) (cs : List Cell) (g : Nat),
    ¬ (cs.map Cell.path).Nodup → walkCells gap d cs g = none
  | _, [], _, h => absurd List.nodup_nil h
  | 0, [_], _, h => absurd (List.nodup_singleton _) h
  | 0, _ :: _ :: _, _, _ => by rw [walkCells]
  | d + 1, c :: cs, g, h => by
    have hor : ¬ ((lows d (c :: cs)).map Cell.path).Nodup ∨
        ¬ ((highs d (c :: cs)).map Cell.path).Nodup := by
      by_contra hc
      obtain ⟨h1, h2⟩ := not_or.1 hc
      refine h ?_
      have hp := (List.filter_append_perm (fun c : Cell => !c.path.toNat.testBit d) (c :: cs)).map
        Cell.path
      rw [← hp.nodup_iff, List.map_append, List.nodup_append]
      refine ⟨not_not.1 h1, by simpa [highs] using h2, fun a ha b hb hab => ?_⟩
      simp only [List.mem_map, List.mem_filter, Bool.not_eq_true', Bool.not_not] at ha hb
      obtain ⟨x, ⟨-, hx⟩, rfl⟩ := ha
      obtain ⟨y, ⟨-, hy⟩, rfl⟩ := hb
      rw [hab] at hx
      simp_all
    rw [walkCells_succ gap (List.cons_ne_nil _ _)]
    rcases hor with h1 | h1
    · have hn : lows d (c :: cs) ≠ [] := fun e => h1 (by rw [e]; exact List.nodup_nil)
      rw [ite_eq_right hn, walkCells_dup d _ g h1]
      simp
    · have hn : highs d (c :: cs) ≠ [] := fun e => h1 (by rw [e]; exact List.nodup_nil)
      rw [ite_eq_right hn]
      simp [walkCells_dup d _ _ h1]

/-! ### The proof's root -/

/-- An opened cell before and after, and the code's. -/
abbrev Opened : Type := OpenedCell × OpenedCell × Cell

/-- They agree. -/
def Opened.Ok (t : Opened) : Prop :=
  Agree t.1 t.2.2.path t.2.2.pre ∧ Agree t.2.1 t.2.2.path t.2.2.post

/-- **What the walk reaches is the proof's root**, before and after; where the walk refuses or
leaves some of the proof, there is no root. -/
theorem root_eq {cd : Bytes} {W sib : Nat → U256} {ws : List (ByteArray × ByteArray)}
    {a n b k : Nat} {os wts : List Opened} {cs : List Cell}
    (hW : ∀ j, 32 * j < n → W j = reverse (Bytes.toU256 (cd.sliceD (a + 32 * j) 32 0)))
    (hsib : ∀ i < k, sib i = Bytes.toU256 (cd.sliceD (b + 32 * i) 32 0))
    (hws : ∀ w ∈ ws, w.1.size = 32 ∧ w.2.size = 32)
    (hok : ∀ t ∈ os ++ wts, t.Ok)
    (h1 : (wireAt cd ws a n b k).witnessCells = wts.map (·.1))
    (h2 : (wireAt cd ws a n b k).witnessCells = wts.map (·.2.1))
    (hcs : cs.Perm ((os ++ wts).map (·.2.2))) :
    let Used := fun g => n = (g + 7) / 8 ∧
      (g % 8 ≠ 0 → (cd.getD (a + (n - 1)) 0).toNat >>> (g % 8) = 0) ∧ k = taken W g
    let P := wireAt cd ws a n b k
    (∀ r, walkCells (gapOf W sib) 256 cs 0 = some r → Used r.1 →
      P.root keccak true (os.map (·.1)) = some (wordBytes r.2.1) ∧
      P.root keccak false (os.map (·.2.1)) = some (wordBytes r.2.2)) ∧
    (∀ x, P.root keccak true (os.map (·.1)) = some x →
      ∃ r, walkCells (gapOf W sib) 256 cs 0 = some r ∧ Used r.1 ∧ x = wordBytes r.2.1) := by
  intro Used P
  obtain ⟨l, rfl, hl⟩ : ∃ l : List Opened, cs = l.map (·.2.2) ∧ l.Perm (os ++ wts) := by
    have hcs' := hcs
    rw [← congrFun (congrFun (List.eq_map_comp_perm (fun t : Opened => t.2.2)) cs) (os ++ wts)] at hcs'
    obtain ⟨l, h1, h2⟩ := hcs'
    exact ⟨l, h1, h2⟩
  have hw := walkCells_spec (o := fun t : Opened => t.1) (o' := fun t => t.2.1)
    (c := fun t => t.2.2) (gapOf W sib) 256 l 0 [] (fun t ht => (hok t (hl.mem_iff.1 ht)).1)
    (fun t ht => (hok t (hl.mem_iff.1 ht)).2)
  have e1 : os.map (·.1) ++ P.witnessCells = (os ++ wts).map (·.1) := by
    rw [h1, List.map_append]
  have e2 : os.map (·.2.1) ++ P.witnessCells = (os ++ wts).map (·.2.1) := by
    rw [h2, List.map_append]
  have g1 : gapCount smtDepth ((os ++ wts).map (·.1)) = gapCount 256 (l.map (·.1)) :=
    gapCount_perm _ (hl.symm.map _)
  have g2 : gapCount smtDepth ((os ++ wts).map (·.2.1)) = gapCount 256 (l.map (·.1)) := by
    refine (gapCount_perm 256 (hl.symm.map _)).trans ?_
    exact gapCount_congr 256 l fun t ht d => by
      have := hok t (hl.mem_iff.1 ht)
      rw [this.1.1 d, this.2.1 d]
  generalize gapCount 256 (l.map (·.1)) = gaps at hw g1 g2
  have hwf := isWellFormedFor_wireAt (b := b) (k := k) gaps hW hws
  rw [List.append_nil] at hw
  have hroot : ∀ (strict : Bool) (f : Opened → OpenedCell),
      gapCount smtDepth ((os ++ wts).map f) = gaps → os.map f ++ P.witnessCells = (os ++ wts).map f →
      P.root keccak strict (os.map f) = if Used gaps then
        match multiWalk keccak strict 256 (l.map f) (gapsFrom (gapOf W sib) 0 gaps) with
        | some (r, []) => some r
        | _ => none
      else none := by
    intro strict f hf1 hf2
    unfold SmtMultiProof.root
    simp only [hf2, hf1]
    by_cases hu : Used gaps
    · rw [ite_eq_left hu, ite_eq_left (hwf.2 hu)]
      rw [expandMultiProof_eq (W := W) (sib := sib) gaps
        (fun g hg => gapBit_wireAt hW (by have := hu.1; omega)) fun i hi => ?_,
        multiWalk_perm smtDepth _ ((hl.symm.map f))]
      · rfl
      · have hik : i < k := by rw [hu.2.2]; exact hi
        show ((List.range k).map fun i => bytesAt cd (b + 32 * i) 32).toArray[i]? = _
        rw [hsib i hik, wordBytes_slice]
        simp [hik]
    · rw [ite_eq_right hu, ite_eq_right (fun h => hu (hwf.1 h))]
  constructor
  · intro r hr hu
    obtain ⟨h3, h4⟩ := hw.2 r hr
    rw [Nat.zero_add] at h3
    rw [h3] at hu
    rw [hroot true _ g1 e1, hroot false _ g2 e2, ite_eq_left hu, ite_eq_left hu, hw.1, h4, hr]
    exact ⟨rfl, rfl⟩
  · intro x hx
    rw [hroot true _ g1 e1] at hx
    split at hx
    · rename_i hu
      rw [hw.1] at hx
      cases hr : walkCells (gapOf W sib) 256 (l.map fun t => t.2.2) 0 with
      | none => rw [hr] at hx; cases hx
      | some r =>
        rw [hr] at hx
        refine ⟨r, rfl, ?_, (Option.some.inj hx).symm⟩
        have := (hw.2 r hr).1
        rw [Nat.zero_add] at this
        rwa [this]
    · cases hx

end Knomosis.StepVMRoot
