-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.HonestPreimages: what an honest proof hashes
(Genesis Plan §15; remediation plan HP.4b).

The soundness theorems assume the hash does not collide on the strings
the verifier hashes and the strings the tree hashes.  For an honest proof
the first list adds almost nothing to the second: the walk retraces the
tree, and where the tree floats a lone leaf past an empty sibling the
walk pairs the two.  So the hypothesis about an honest proof is one about
the tree's entries alone (`preimages_proveCells_subset`), however many
levels the walk has.

This module is non-TCB.
-/

import LegalKernel.FaultProof.SmtProof

namespace LegalKernel
namespace FaultProof

open LegalKernel.Bridge

variable {H : ByteArray → ByteArray}

/-- A lone leaf's pairs with an empty sibling, and two empty siblings'. -/
def floatPairs (H : ByteArray → ByteArray) (entries : SmtEntries) : List ByteArray :=
  (emptyHash ++ emptyHash) :: entries.flatMap fun e =>
    [emptyHash ++ leafHash H e.1 (H e.2), leafHash H e.1 (H e.2) ++ emptyHash]

/-- Fewer entries float fewer pairs. -/
private theorem floatPairs_mono {e₁ e₂ : SmtEntries} (h : ∀ p ∈ e₁, p ∈ e₂) :
    ∀ x ∈ floatPairs H e₁, x ∈ floatPairs H e₂ := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact List.mem_cons_self
  · obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e, h e he, hx⟩)

/-- A level's pair is the tree's node, or floats. -/
private theorem node_mem (d : Nat) (entries : SmtEntries) :
    smtRoot H d (lowHalf d entries) ++ smtRoot H d (highHalf d entries)
      ∈ smtPreimages H (d + 1) entries ++ floatPairs H entries := by
  by_cases h : entries.length ≤ 1
  · refine List.mem_append_right _ ?_
    match entries, h with
    | [],  _ => simp [floatPairs, lowHalf, highHalf]
    | [e], _ =>
      cases h_bit : keyBit e.1 d <;>
        simp [floatPairs, lowHalf, highHalf, h_bit]
  · exact List.mem_append_left _ (smtPreimages_succ h ▸ List.mem_cons_self)

/-- A half's pre-images are the whole's. -/
private theorem half_subset (d : Nat) (entries : SmtEntries) :
    (∀ x ∈ smtPreimages H d (lowHalf d entries), x ∈ smtPreimages H (d + 1) entries) ∧
      (∀ x ∈ smtPreimages H d (highHalf d entries), x ∈ smtPreimages H (d + 1) entries) := by
  by_cases h : entries.length ≤ 1
  · match entries, h with
    | [],  _ => simp [lowHalf, highHalf, smtPreimages]
    | [e], _ => cases h_bit : keyBit e.1 d <;> simp [lowHalf, highHalf, h_bit, smtPreimages]
  · rw [smtPreimages_succ h]
    exact ⟨fun x hx => by simp [hx], fun x hx => by simp [hx]⟩

/-- An entry's leaf pre-image is the tree's, when keys are distinct. -/
private theorem leaf_mem : ∀ (d : Nat) (entries : SmtEntries), BitsDistinctBelow d entries →
    ∀ e ∈ entries, e.1 ++ H e.2 ∈ smtPreimages H d entries := by
  intro d
  induction d with
  | zero =>
    intro entries h_d e he
    match entries, length_le_one_of_bitsDistinctBelow_zero h_d with
    | [f], _ => rw [List.mem_singleton.mp he]; simp
  | succ k ih =>
    intro entries h_d e he
    cases h_bit : keyBit e.1 k with
    | false => exact (half_subset k entries).1 _ (ih _ h_d.low e (mem_lowHalf.mpr ⟨he, h_bit⟩))
    | true  => exact (half_subset k entries).2 _ (ih _ h_d.high e (mem_highHalf.mpr ⟨he, h_bit⟩))

/-- **The honest walk retraces the tree.** -/
private theorem walkPairs_subset (hH : Hash32 H) (strict : Bool) :
    ∀ (d : Nat) (entries : SmtEntries) (opened : List OpenedCell) (tail : List ByteArray),
      opened ≠ [] → (∀ o ∈ opened, Opens H entries o) →
      BitsDistinctBelow d opened → BitsDistinctBelow d entries →
      SeparatedBelow d opened entries → (strict = true → Guarded d entries opened) →
      ∀ x ∈ walkPairs H strict d opened (multiSiblings H d entries opened ++ tail),
        x ∈ smtPreimages H d entries ++ floatPairs H entries := by
  intro d
  induction d with
  | zero =>
    intro _ opened _ _ _ _ _ _ _ x hx
    match opened with
    | []     => cases hx
    | _ :: _ => cases hx
  | succ k ih =>
    intro entries opened tail h_ne h_open h_do h_de h_sep h_g x hx
    have o_l : ∀ o ∈ lowHalf k opened, Opens H (lowHalf k entries) o := fun o ho =>
      (opens_low_iff (mem_lowHalf.mp ho).2).mpr (h_open o (mem_lowHalf.mp ho).1)
    have o_h : ∀ o ∈ highHalf k opened, Opens H (highHalf k entries) o := fun o ho =>
      (opens_high_iff (mem_highHalf.mp ho).2).mpr (h_open o (mem_highHalf.mp ho).1)
    -- What a half's walk hashes, the whole tree does.
    have up_l : ∀ y ∈ smtPreimages H k (lowHalf k entries) ++ floatPairs H (lowHalf k entries),
        y ∈ smtPreimages H (k + 1) entries ++ floatPairs H entries := fun y hy =>
      List.mem_append.mpr ((List.mem_append.mp hy).imp ((half_subset k entries).1 y)
        (floatPairs_mono (fun p hp => (mem_lowHalf.mp hp).1) y))
    have up_h : ∀ y ∈ smtPreimages H k (highHalf k entries) ++ floatPairs H (highHalf k entries),
        y ∈ smtPreimages H (k + 1) entries ++ floatPairs H entries := fun y hy =>
      List.mem_append.mpr ((List.mem_append.mp hy).imp ((half_subset k entries).2 y)
        (floatPairs_mono (fun p hp => (mem_highHalf.mp hp).1) y))
    rcases multiWalk_succ_cases
        (multiWalk_append hH strict (k + 1) entries opened tail h_ne h_open h_do h_de h_sep h_g)
      with ⟨s, r', h_l, h_h, h_w, _, _, h_p⟩ | ⟨s, l', h_l, h_h, h_w, _, _, h_p⟩ |
        ⟨l', r', mid, h_l, h_h, h_w, h_w', _, h_p⟩ <;> rw [h_p] at hx
    · have h_go := (guarded_gapLow (entries := entries) h_l h_h).mp
      rw [multiSiblings_gapLow h_l h_h, List.append_assoc, List.singleton_append] at h_w hx
      have g := fun hs => (h_go (h_g hs)).1
      rw [multiWalk_append hH strict k _ _ _ h_h o_h h_do.high h_de.high h_sep.high g] at h_w
      obtain ⟨rfl, h_s⟩ := Prod.mk.inj (Option.some.inj h_w)
      obtain ⟨rfl, _⟩ := List.cons.inj h_s
      rcases List.mem_cons.mp hx with rfl | hx
      · exact node_mem k entries
      · exact up_h x (ih _ _ _ h_h o_h h_do.high h_de.high h_sep.high g x hx)
    · have h_go := (guarded_gapHigh (entries := entries) h_l h_h).mp
      rw [multiSiblings_gapHigh h_l h_h, List.append_assoc, List.singleton_append] at h_w hx
      have g := fun hs => (h_go (h_g hs)).1
      rw [multiWalk_append hH strict k _ _ _ h_l o_l h_do.low h_de.low h_sep.low g] at h_w
      obtain ⟨rfl, h_s⟩ := Prod.mk.inj (Option.some.inj h_w)
      obtain ⟨rfl, _⟩ := List.cons.inj h_s
      rcases List.mem_cons.mp hx with rfl | hx
      · exact node_mem k entries
      · exact up_l x (ih _ _ _ h_l o_l h_do.low h_de.low h_sep.low g x hx)
    · have h_go := (guarded_merge (entries := entries) h_l h_h).mp
      rw [multiSiblings_merge h_l h_h, List.append_assoc] at h_w hx
      have g := fun hs => h_go (h_g hs)
      rw [multiWalk_append hH strict k _ _ _ h_l o_l h_do.low h_de.low h_sep.low
        (fun hs => (g hs).1)] at h_w
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h_w)
      rw [multiWalk_append hH strict k _ _ _ h_h o_h h_do.high h_de.high h_sep.high
        (fun hs => (g hs).2)] at h_w'
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h_w')
      rcases List.mem_cons.mp hx with rfl | hx
      · exact node_mem k entries
      · exact (List.mem_append.mp hx).elim
          (fun hx => up_l x (ih _ _ _ h_l o_l h_do.low h_de.low h_sep.low
            (fun hs => (g hs).1) x hx))
          (fun hx => up_h x (ih _ _ _ h_h o_h h_do.high h_de.high h_sep.high
            (fun hs => (g hs).2) x hx))

/-- **An honest proof hashes the tree's own strings**, up to the pairs of
    lone leaves and empty siblings.  Collision-freeness for the verifier
    of an honest proof is thus a condition on the entries alone. -/
theorem preimages_proveCells_subset (hH : Hash32 H) {entries : SmtEntries}
    {opened : List OpenedCell} (h_ne : opened ≠ [])
    (h_open : ∀ o ∈ opened, Opens H entries o)
    (h_do : BitsDistinctBelow smtDepth opened) (h_de : BitsDistinctBelow smtDepth entries)
    (h_ko : ∀ o ∈ opened, o.1.size = 32) (h_ke : ∀ e ∈ entries, e.1.size = 32) :
    ∀ x ∈ (proveCells H entries opened).preimages H opened,
      x ∈ smtPreimages H smtDepth entries ++ floatPairs H entries := by
  obtain ⟨_, h_g⟩ := proveCells_shape hH entries opened h_ke
  obtain ⟨h_dist, h_guard⟩ := gapWitnesses_complete (H := H) smtDepth entries opened h_do
  have h_all : ∀ o ∈ opened ++ gapWitnesses H smtDepth entries opened,
      Opens H entries o ∧ o.1.size = 32 := by
    intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact ⟨h_open o ho, h_ko o ho⟩
    · obtain ⟨e, he, rfl⟩ := mem_gapWitnesses _ _ _ _ ho
      exact ⟨opens_of_mem he, h_ke e he⟩
  intro x hx
  rw [SmtMultiProof.preimages, h_g, witnessCells_proveCells, walkPreimages] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨⟨k, vh⟩, ho, hx⟩ := List.mem_filterMap.mp hx
    cases vh with
    | none    => cases hx
    | some vh =>
      obtain ⟨v, h_v, rfl⟩ := (h_all _ ho).1
      rw [← Option.some.inj hx]
      exact List.mem_append_left _ (leaf_mem _ _ h_de _ h_v)
  · refine walkPairs_subset hH true smtDepth entries _ []
      (fun h_c => h_ne (List.append_eq_nil_iff.mp h_c).1) (fun o ho => (h_all o ho).1) h_dist h_de
      (separatedBelow_of_size (fun o ho => (h_all o ho).2) h_ke) (fun _ => h_guard) x ?_
    rwa [List.append_nil]

end FaultProof
end LegalKernel
