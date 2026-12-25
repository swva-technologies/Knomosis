-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Walk
import LegalKernel.FaultProof.SmtProof

/-!
Knomosis.StepVMRoot.WalkSpec: the walk over words is `multiWalk`, the
specification's walk over byte strings (MV.1b).

One list of items stands for the opened cells in three ways: as words, and as
the specification's opened cells before and after.
-/

namespace Knomosis.StepVMRoot

open Jaune Knomosis.Evm LegalKernel.FaultProof LegalKernel.Bridge

/-- The gaps from `g` on, as the specification's byte strings. -/
def gapsFrom (gap : Nat → U256) (g n : Nat) : List ByteArray :=
  (List.range n).map fun j => wordBytes (gap (g + j))

/-- The gaps of two subtrees are those of the first and then those of the second. -/
theorem gapsFrom_add (gap : Nat → U256) (g m n : Nat) :
    gapsFrom gap g (m + n) = gapsFrom gap g m ++ gapsFrom gap (g + m) n := by
  simp only [gapsFrom, List.range_add, List.map_append, List.map_map, Function.comp_def,
    Nat.add_assoc]

/-- The specification's refusal, over words. -/
theorem loneLeafGap_wordBytes (s r : U256) :
    loneLeafGap (wordBytes s) (wordBytes r) = true ↔ r = 0 ∧ s ≠ 0 ∧ Floats s := by
  simp only [loneLeafGap, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, ← wordBytes_zero,
    wordBytes_inj, floats_wordBytes]
  tauto

/-- The next gap. -/
theorem gapsFrom_one (gap : Nat → U256) (g : Nat) : gapsFrom gap g 1 = [wordBytes (gap g)] := rfl

/-- An opened cell and its word: one path, and one hash. -/
def Agree (o : OpenedCell) (path h : U256) : Prop :=
  (∀ d, keyBit o.1 d = path.toNat.testBit d) ∧ openedHash keccak o = wordBytes h

variable {ι : Type} {o o' : ι → OpenedCell} {c : ι → Cell} {l : List ι}

/-- The specification's left half is the walk's. -/
theorem lowHalf_map (h : ∀ i ∈ l, ∀ d, keyBit (o i).1 d = (c i).path.toNat.testBit d) (d : Nat) :
    lowHalf d (l.map o) = (l.filter fun i => !(c i).path.toNat.testBit d).map o := by
  rw [lowHalf, List.filter_map]
  exact congrArg _ (List.filter_congr fun i hi => by simp [h i hi d])

/-- So is its right half. -/
theorem highHalf_map (h : ∀ i ∈ l, ∀ d, keyBit (o i).1 d = (c i).path.toNat.testBit d) (d : Nat) :
    highHalf d (l.map o) = (l.filter fun i => (c i).path.toNat.testBit d).map o := by
  rw [highHalf, List.filter_map]
  exact congrArg _ (List.filter_congr fun i hi => by simp [h i hi d])

/-- **The walk over words is the specification's.**  On the `pre` side it is the strict walk, with
its refusals.  Where that walk succeeds, the walk of the `post` side does too, on the same gaps. -/
theorem walkCells_spec (gap : Nat → U256) : ∀ (d : Nat) (l : List ι) (g : Nat)
    (tail : List ByteArray),
    (∀ i ∈ l, Agree (o i) (c i).path (c i).pre) → (∀ i ∈ l, Agree (o' i) (c i).path (c i).post) →
    multiWalk keccak true d (l.map o) (gapsFrom gap g (gapCount d (l.map o)) ++ tail) =
        (walkCells gap d (l.map c) g).map (fun r => (wordBytes r.2.1, tail)) ∧
      ∀ r, walkCells gap d (l.map c) g = some r → r.1 = g + gapCount d (l.map o) ∧
        multiWalk keccak false d (l.map o') (gapsFrom gap g (gapCount d (l.map o)) ++ tail) =
          some (wordBytes r.2.2, tail) := by
  intro d
  induction d with
  | zero =>
    intro l g tail h h'
    match l with
    | [] => exact ⟨rfl, fun r hr => by cases hr⟩
    | [i] =>
      refine ⟨?_, fun r hr => ?_⟩
      · change some (openedHash keccak (o i), tail) = _
        rw [(h i (by simp)).2]; rfl
      · cases hr
        refine ⟨rfl, ?_⟩
        change some (openedHash keccak (o' i), tail) = _
        rw [(h' i (by simp)).2]
    | _ :: _ :: _ => exact ⟨rfl, fun r hr => by cases hr⟩
  | succ d ih =>
    intro l g tail h h'
    rcases eq_or_ne l [] with rfl | hl
    · exact ⟨rfl, fun r hr => by cases hr⟩
    have b := fun i hi => (h i hi).1
    have b' := fun i hi => (h' i hi).1
    have hne : l.map o ≠ [] := by simpa using hl
    have hc : l.map c ≠ [] := by simpa using hl
    have hlow : lows d (l.map c) = (l.filter fun i => !(c i).path.toNat.testBit d).map c := by
      rw [lows, List.filter_map]; rfl
    have hhigh : highs d (l.map c) = (l.filter fun i => (c i).path.toNat.testBit d).map c := by
      rw [highs, List.filter_map]; rfl
    have low := lowHalf_map b d
    have high := highHalf_map b d
    have low' := lowHalf_map b' d
    have high' := highHalf_map b' d
    rw [walkCells_succ gap hc, hlow, hhigh]
    generalize hL : (l.filter fun i => !(c i).path.toNat.testBit d) = L at *
    generalize hR : (l.filter fun i => (c i).path.toNat.testBit d) = R at *
    have mL : ∀ i ∈ L, i ∈ l := fun i hi => by rw [← hL] at hi; exact List.mem_of_mem_filter hi
    have mR : ∀ i ∈ R, i ∈ l := fun i hi => by rw [← hR] at hi; exact List.mem_of_mem_filter hi
    have hL' := fun g tail => ih L g tail (fun i hi => h i (mL i hi)) (fun i hi => h' i (mL i hi))
    have hR' := fun g tail => ih R g tail (fun i hi => h i (mR i hi)) (fun i hi => h' i (mR i hi))
    simp only [List.map_eq_nil_iff]
    rcases level_cases d hne with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
    · -- a gap on the left
      have x' : lowHalf d (l.map o') = [] := by rw [low, List.map_eq_nil_iff] at x; rw [low', x]; rfl
      have y' : highHalf d (l.map o') ≠ [] := by
        rw [high, ne_eq, List.map_eq_nil_iff] at y; rwa [high', ne_eq, List.map_eq_nil_iff]
      rw [multiWalk_gapLow x y, multiWalk_gapLow x' y', gapCount_gapLow x y, gapsFrom_add,
        List.append_assoc, high, high', ite_eq_left (by rwa [low, List.map_eq_nil_iff] at x)]
      rw [(hR' _ _).1]
      cases hw : walkCells gap d (R.map c) g with
      | none => exact ⟨rfl, fun r hr => by cases hr⟩
      | some r =>
        obtain ⟨e, hp⟩ := (hR' g (gapsFrom gap (g + gapCount d (R.map o)) 1 ++ tail)).2 r hw
        rw [hp, ← e, gapsFrom_one]
        simp only [Option.map_some, List.singleton_append, Option.bind_some, Bool.true_and,
          Bool.false_and, Bool.false_eq_true, ite_false, beside, loneLeafGap_wordBytes,
          joinHash_wordBytes, ite_true]
        by_cases hr : r.2.1 = 0 ∧ gap r.1 ≠ 0 ∧ Floats (gap r.1)
        · simp only [ite_eq_left hr]
          exact ⟨rfl, fun r hr => by cases hr⟩
        · simp only [ite_eq_right hr]
          refine ⟨rfl, fun q hq => ?_⟩
          cases hq
          exact ⟨by omega, rfl⟩
    · -- a gap on the right
      have x' : lowHalf d (l.map o') ≠ [] := by
        rw [low, ne_eq, List.map_eq_nil_iff] at x; rwa [low', ne_eq, List.map_eq_nil_iff]
      have y' : highHalf d (l.map o') = [] := by
        rw [high, List.map_eq_nil_iff] at y; rw [high', y]; rfl
      rw [multiWalk_gapHigh x y, multiWalk_gapHigh x' y', gapCount_gapHigh x y, gapsFrom_add,
        List.append_assoc, low, low', ite_eq_right (by rwa [low, ne_eq, List.map_eq_nil_iff] at x),
        ite_eq_left (by rwa [high, List.map_eq_nil_iff] at y)]
      rw [(hL' _ _).1]
      cases hw : walkCells gap d (L.map c) g with
      | none => exact ⟨rfl, fun r hr => by cases hr⟩
      | some r =>
        obtain ⟨e, hp⟩ := (hL' g (gapsFrom gap (g + gapCount d (L.map o)) 1 ++ tail)).2 r hw
        rw [hp, ← e, gapsFrom_one]
        simp only [Option.map_some, List.singleton_append, Option.bind_some, Bool.true_and,
          Bool.false_and, Bool.false_eq_true, ite_false, beside, loneLeafGap_wordBytes,
          joinHash_wordBytes]
        by_cases hr : r.2.1 = 0 ∧ gap r.1 ≠ 0 ∧ Floats (gap r.1)
        · simp only [ite_eq_left hr]
          exact ⟨rfl, fun r hr => by cases hr⟩
        · simp only [ite_eq_right hr]
          refine ⟨rfl, fun q hq => ?_⟩
          cases hq
          exact ⟨by omega, rfl⟩
    · -- both halves opened
      have x' : lowHalf d (l.map o') ≠ [] := by
        rw [low, ne_eq, List.map_eq_nil_iff] at x; rwa [low', ne_eq, List.map_eq_nil_iff]
      have y' : highHalf d (l.map o') ≠ [] := by
        rw [high, ne_eq, List.map_eq_nil_iff] at y; rwa [high', ne_eq, List.map_eq_nil_iff]
      rw [multiWalk_merge x y, multiWalk_merge x' y', gapCount_merge x y, gapsFrom_add,
        List.append_assoc, low, low', high, high',
        ite_eq_right (by rwa [low, ne_eq, List.map_eq_nil_iff] at x),
        ite_eq_right (by rwa [high, ne_eq, List.map_eq_nil_iff] at y), (hL' _ _).1]
      cases hw : walkCells gap d (L.map c) g with
      | none => exact ⟨rfl, fun r hr => by cases hr⟩
      | some r =>
        obtain ⟨e, hp⟩ := (hL' g (gapsFrom gap (g + gapCount d (L.map o)) (gapCount d (R.map o)) ++
          tail)).2 r hw
        rw [hp, ← e]
        simp only [Option.map_some, Option.bind_some]
        rw [(hR' _ _).1]
        cases hw' : walkCells gap d (R.map c) r.1 with
        | none => exact ⟨rfl, fun r hr => by cases hr⟩
        | some r' =>
          obtain ⟨e', hp'⟩ := (hR' r.1 tail).2 r' hw'
          rw [hp']
          simp only [Option.map_some, joinHash_wordBytes, true_and]
          intro q hq
          cases hq
          exact ⟨by simp only; omega, rfl⟩

end Knomosis.StepVMRoot
