-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Climb
import Knomosis.StepVMRoot.WalkSpec

/-!
Knomosis.StepVMRoot.Gaps: the gaps the code reads are the ones the proof's
wire stands for (MV.1b).

The code takes a gap's hash from the gap mask and the next sibling as it goes
along.  Gap by gap that is `gapOf`, and the list of those is
`expandMultiProof`.
-/

namespace Knomosis.StepVMRoot

open Jaune Knomosis.Evm LegalKernel.FaultProof LegalKernel.Bridge

/-- Bit `g` of the gap mask, given as words. -/
def bitAt (W : Nat → U256) (g : Nat) : Bool := (W (g / 256)).toNat.testBit (g % 256)

/-- How many of the first gaps have a sibling. -/
def taken (W : Nat → U256) : Nat → Nat
  | 0 => 0
  | g + 1 => taken W g + if bitAt W g then 1 else 0

/-- **Gap `g`**: its sibling, or the empty subtree. -/
def gapOf (W sib : Nat → U256) (g : Nat) : U256 := if bitAt W g then sib (taken W g) else 0

/-- **The climb is `rise`** over those gaps. -/
theorem climb_eq_rise {path : U256} {W sib : Nat → U256} (k : Nat) :
    ∀ (lvl g : Nat) (pre post : U256), climb path W sib k lvl g (taken W g) pre post =
      (rise (gapOf W sib) path k lvl g pre post).map fun r => (taken W (g + k), r.1, r.2) := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro lvl g pre post
    have hs : taken W (g + 1) = taken W g + if bitAt W g then 1 else 0 := rfl
    rw [climb, rise, show g + (k + 1) = g + 1 + k by omega]
    change (if bitAt W g = true then _ else _) = _
    by_cases hb : bitAt W g = true
    · rw [ite_eq_left hb, gapOf, ite_eq_left hb]
      rw [ite_eq_left hb] at hs
      split
      · rfl
      · rw [← hs, ih]
    · rw [ite_eq_right hb, gapOf, ite_eq_right hb, ite_eq_right (by simp)]
      rw [ite_eq_right hb, Nat.add_zero] at hs
      have h := ih (lvl + 1) (g + 1) (side path lvl 0 pre) (side path lvl 0 post)
      rwa [hs] at h

/-- The counts agree. -/
theorem gapPopcount_eq {W : Nat → U256} {p : SmtMultiProof} (n : Nat)
    (hb : ∀ g < n, p.gapBit g = bitAt W g) : p.gapPopcount n = taken W n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih fun g hg => hb g (by omega)
    unfold SmtMultiProof.gapPopcount at h ⊢
    rw [List.range_succ, List.filter_append, List.length_append, h, taken]
    simp only [List.filter_cons, List.filter_nil, hb n (by omega)]
    split <;> rfl

/-- **The wire stands for the gaps that the code reads.** -/
theorem expandMultiProof_eq {W sib : Nat → U256} {p : SmtMultiProof} (n : Nat)
    (hb : ∀ g < n, p.gapBit g = bitAt W g)
    (hs : ∀ i < taken W n, p.siblings[i]? = some (wordBytes (sib i))) :
    expandMultiProof n p = gapsFrom (gapOf W sib) 0 n := by
  suffices h : ∀ m ≤ n, (List.range m).foldl
      (fun (acc : List ByteArray × Nat) g =>
        if p.gapBit g then (acc.1 ++ [p.siblings[acc.2]?.getD emptyHash], acc.2 + 1)
        else (acc.1 ++ [emptyHash], acc.2)) ([], 0) = (gapsFrom (gapOf W sib) 0 m, taken W m) by
    unfold expandMultiProof
    rw [h n (Nat.le_refl n)]
  have hmono : ∀ a b, a ≤ b → taken W a ≤ taken W b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [taken]; omega
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hle := hmono (m + 1) n hm
    rw [List.range_succ, List.foldl_append, ih (by omega), gapsFrom_add]
    simp only [List.foldl_cons, List.foldl_nil, gapsFrom_one, Nat.zero_add, hb m (by omega), gapOf]
    rw [taken] at hle ⊢
    split
    · rename_i h
      rw [ite_eq_left h] at hle
      rw [hs _ (by omega), Option.getD_some]
    · rw [wordBytes_zero, Nat.add_zero]

/-! ### The wire in the call data -/

/-- Bytes of call data, one by one. -/
theorem sliceD_eq_map (cd : Bytes) (a n : Nat) :
    cd.sliceD a n 0 = (List.range n).map fun j => cd.getD (a + j) 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.sliceD_succ, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg _ (List.map_congr_left fun j _ => ?_)
    simp only [Function.comp, Nat.succ_eq_add_one]
    congr 1
    omega

/-- `n` bytes of call data from `a` on; past its end they are zero. -/
def bytesAt (cd : Bytes) (a n : Nat) : ByteArray := ⟨(cd.sliceD a n 0).toArray⟩

/-- How many they are. -/
theorem bytesAt_size (cd : Bytes) (a n : Nat) : (bytesAt cd a n).size = n := by
  simp [bytesAt, ByteArray.size, sliceD_eq_map]

/-- One of them. -/
theorem bytesAt_getElem (cd : Bytes) (a n i : Nat) (h : i < (bytesAt cd a n).size) :
    (bytesAt cd a n)[i] = cd.getD (a + i) 0 := by
  show ((cd.sliceD a n 0).toArray)[i]'h = _
  simp [sliceD_eq_map]

/-- A word of call data is its 32 bytes. -/
theorem wordBytes_slice (cd : Bytes) (a : Nat) :
    wordBytes (Bytes.toU256 (cd.sliceD a 32 0)) = bytesAt cd a 32 := by
  rw [wordBytes, Blanc.Lift.Bytes.toBytes_toU256 _ (by simp [sliceD_eq_map]), bytesAt]

/-- The bits of a word of the gap mask are those of its bytes, lowest first. -/
theorem testBit_maskWord (cd : Bytes) (a : Nat) {i : Nat} (hi : i < 256) :
    (reverse (Bytes.toU256 (cd.sliceD a 32 0))).toNat.testBit i =
      (cd.getD (a + i / 8) 0).toNat.testBit (i % 8) := by
  have hb : (Bytes.toU256 (cd.sliceD a 32 0)).toBytes.getD (i / 8) 0 = cd.getD (a + i / 8) 0 := by
    rw [Blanc.Lift.Bytes.toBytes_toU256 _ (by simp [sliceD_eq_map]), sliceD_eq_map]
    simp [List.getD_eq_getElem?_getD, show i / 8 < 32 by omega]
  rw [testBit_reverse _ i hi, ← hb, U256.toNat_getD_toBytes, ite_eq_left (by omega),
    show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    show 248 - 8 * (i / 8) + i % 8 = 8 * (31 - i / 8) + i % 8 by omega]
  simp [show i % 8 < 8 by omega]

/-- The proof that the call data holds: the gap mask at `a`, the siblings at `b`. -/
def wireAt (cd : Bytes) (ws : List (ByteArray × ByteArray)) (a n b k : Nat) :
    SmtMultiProof where
  witnesses := ws
  gapMask := bytesAt cd a n
  siblings := ((List.range k).map fun i => bytesAt cd (b + 32 * i) 32).toArray

/-- A bit of the wire's gap mask is one of its byte's. -/
theorem gapBit_byte {cd : Bytes} {ws : List (ByteArray × ByteArray)} {a n b k g : Nat}
    (hg : g / 8 < n) : (wireAt cd ws a n b k).gapBit g =
      (cd.getD (a + g / 8) 0).toNat.testBit (g % 8) := by
  have hs : g / 8 < (bytesAt cd a n).size := by rwa [bytesAt_size]
  rw [SmtMultiProof.gapBit, show (wireAt cd ws a n b k).gapMask = bytesAt cd a n from rfl,
    maskBit_eq_testBit _ _ hs, bytesAt_getElem]

/-- It is one of the code's word's. -/
theorem gapBit_wireAt {cd : Bytes} {W : Nat → U256} {ws : List (ByteArray × ByteArray)}
    {a n b k g : Nat}
    (hW : ∀ j, 32 * j < n → W j = reverse (Bytes.toU256 (cd.sliceD (a + 32 * j) 32 0)))
    (hg : g / 8 < n) : (wireAt cd ws a n b k).gapBit g = bitAt W g := by
  rw [gapBit_byte hg, bitAt, hW _ (by omega), testBit_maskWord cd _ (Nat.mod_lt _ (by omega)),
    show a + 32 * (g / 256) + g % 256 / 8 = a + g / 8 by omega, show g % 256 % 8 = g % 8 by omega]

/-- **When the wire has the right shape**, in the code's terms. -/
theorem isWellFormedFor_wireAt {cd : Bytes} {W : Nat → U256}
    {ws : List (ByteArray × ByteArray)} {a n b k : Nat} (gaps : Nat)
    (hW : ∀ j, 32 * j < n → W j = reverse (Bytes.toU256 (cd.sliceD (a + 32 * j) 32 0)))
    (hws : ∀ w ∈ ws, w.1.size = 32 ∧ w.2.size = 32) :
    (wireAt cd ws a n b k).isWellFormedFor gaps = true ↔
      n = (gaps + 7) / 8 ∧ (gaps % 8 ≠ 0 → (cd.getD (a + (n - 1)) 0).toNat >>> (gaps % 8) = 0) ∧
        k = taken W gaps := by
  have hbit : ∀ g, g / 8 < n → (wireAt cd ws a n b k).gapBit g =
      (cd.getD (a + g / 8) 0).toNat.testBit (g % 8) := fun g => gapBit_byte
  have hbit' : ∀ g, g / 8 < n → (wireAt cd ws a n b k).gapBit g = bitAt W g :=
    fun g => gapBit_wireAt hW
  have hbyte := (cd.getD (a + (n - 1)) 0).toNat_lt
  have h4 : (wireAt cd ws a n b k).siblings.all (fun s => s.size == 32) = true := by
    simp [wireAt, bytesAt_size]
  unfold SmtMultiProof.isWellFormedFor
  rw [h4]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true']
  rw [show (wireAt cd ws a n b k).gapMask.size = n from bytesAt_size ..,
    show (wireAt cd ws a n b k).siblings.size = k by simp [wireAt]]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩
    refine ⟨h1, fun hr => ?_, ?_⟩
    · apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_shiftRight, Nat.zero_testBit]
      by_cases hj : gaps % 8 + j < 8
      · have h := (h2 (gaps + j) (by omega)).resolve_left (by omega)
        rwa [hbit _ (by omega), show (gaps + j) / 8 = n - 1 by omega,
          show (gaps + j) % 8 = gaps % 8 + j by omega] at h
      · exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hbyte (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ gaps % 8 + j)))
    · rw [h3]; exact gapPopcount_eq gaps fun g hg => hbit' g (by omega)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨⟨⟨h1, fun g hg => ?_⟩, ?_⟩, trivial⟩, fun w hw => hws w hw⟩
    · by_cases hgn : g < gaps
      · exact Or.inl hgn
      · refine Or.inr ?_
        have h := congrArg (·.testBit (g % 8 - gaps % 8)) (h2 (by omega))
        simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at h
        rwa [hbit g (by omega), show g / 8 = n - 1 by omega,
          show g % 8 = gaps % 8 + (g % 8 - gaps % 8) by omega]
    · rw [h3]; exact (gapPopcount_eq gaps fun g hg => hbit' g (by omega)).symm

end Knomosis.StepVMRoot
