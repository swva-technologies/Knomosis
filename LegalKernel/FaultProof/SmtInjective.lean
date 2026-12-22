-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.SmtInjective: equal roots have equal entries
(Genesis Plan §15; remediation plan RX.8).

`smtRoot_perm_of_eq_under_collision_free` is what makes a published root
a commitment: two well-formed entry lists with one root are permutations
of one another, given that the cut hash does not collide on the finite
list of pre-images the two trees hash (`smtPreimages`).

The proof follows the root's kind.  A root that floats comes from at most
one entry on each side, and the leaf hash determines that entry.  A root
that does not is a node on each side, and the node hash determines both
halves' roots.

This module is non-TCB.
-/

import LegalKernel.FaultProof.Smt
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace FaultProof

open LegalKernel.Bridge

/-- **The pre-images a root hashes**: each leaf's value and its `key ++
    value digest`, and the two children of every branching node. -/
def smtPreimages (H : ByteArray → ByteArray) : Nat → SmtEntries → List ByteArray
  | _,     []           => []
  | _,     [e]          => [e.1 ++ H e.2, e.2]
  | 0,     _ :: _ :: _  => []
  | d + 1, e :: f :: es =>
    (smtRoot H d (lowHalf d (e :: f :: es)) ++ smtRoot H d (highHalf d (e :: f :: es))) ::
      (smtPreimages H d (lowHalf d (e :: f :: es)) ++
        smtPreimages H d (highHalf d (e :: f :: es)))

variable {H : ByteArray → ByteArray}

/-- The pre-images of one entry's tree. -/
@[simp, api] theorem smtPreimages_singleton (d : Nat) (e : ByteArray × ByteArray) :
    smtPreimages H d [e] = [e.1 ++ H e.2, e.2] := by
  cases d <;> rfl

/-- The pre-images of a tree that branches. -/
theorem smtPreimages_succ {d : Nat} {entries : SmtEntries} (h : ¬ entries.length ≤ 1) :
    smtPreimages H (d + 1) entries =
      (smtRoot H d (lowHalf d entries) ++ smtRoot H d (highHalf d entries)) ::
        (smtPreimages H d (lowHalf d entries) ++ smtPreimages H d (highHalf d entries)) := by
  match entries, h with
  | [],          h => exact absurd (by simp) h
  | [_],         h => exact absurd (by simp) h
  | _ :: _ :: _, _ => rfl

/-- **The root determines the entries.**  Two well-formed entry lists
    with one root are permutations of one another.

    A permutation and not an equality because the tree does not see the
    order (`smtRoot_perm`); keys are distinct on both sides, so this is
    equality as maps. -/
@[headline_owed "B-3" "SMT root injectivity" "HP.4b"]
theorem smtRoot_perm_of_eq_under_collision_free (hH : Hash32 H) :
    ∀ (d : Nat) (e₁ e₂ : SmtEntries),
      BitsDistinctBelow d e₁ → BitsDistinctBelow d e₂ →
      (∀ p ∈ e₁, p.1.size = 32) → (∀ p ∈ e₂, p.1.size = 32) →
      CollisionFreeOn (smtPreimages H d e₁ ++ smtPreimages H d e₂) (cutHash H) →
      smtRoot H d e₁ = smtRoot H d e₂ → e₁.Perm e₂ := by
  intro d
  induction d with
  | zero =>
    intro e₁ e₂ h_wf₁ h_wf₂ h_k₁ h_k₂ h_cf h
    exact perm_of_floating hH 0 (length_le_one_of_bitsDistinctBelow_zero h_wf₁)
      (length_le_one_of_bitsDistinctBelow_zero h_wf₂) h_k₁ h_k₂ h_cf h
  | succ k ih =>
    intro e₁ e₂ h_wf₁ h_wf₂ h_k₁ h_k₂ h_cf h
    cases h_f : floats (smtRoot H (k + 1) e₁) with
    | true =>
      exact perm_of_floating hH (k + 1) (smtRoot_floats hH _ _ h_wf₁ h_f)
        (smtRoot_floats hH _ _ h_wf₂ (h ▸ h_f)) h_k₁ h_k₂ h_cf h
    | false =>
      have h_f₂ : floats (smtRoot H (k + 1) e₂) = false := h ▸ h_f
      have h_big : ∀ e : SmtEntries, floats (smtRoot H (k + 1) e) = false → ¬ e.length ≤ 1 := by
        intro e he h_len
        rw [floats_smtRoot_of_length_le_one hH _ h_len] at he; cases he
      rw [smtPreimages_succ (h_big _ h_f), smtPreimages_succ (h_big _ h_f₂)] at h_cf
      -- The two nodes hash the same pair, so the halves agree in turn.
      rw [smtRoot_succ_of_not_floats hH h_f, smtRoot_succ_of_not_floats hH h_f₂] at h
      obtain ⟨h_low, h_high⟩ := nodeHash_inj hH h_cf (by simp) (by simp)
        (by rw [smtRoot_size hH, smtRoot_size hH]) h
      have h_cf_low := h_cf.mono (S' := smtPreimages H k (lowHalf k e₁) ++
        smtPreimages H k (lowHalf k e₂)) (by intro x hx; simp at hx ⊢; grind)
      have h_cf_high := h_cf.mono (S' := smtPreimages H k (highHalf k e₁) ++
        smtPreimages H k (highHalf k e₂)) (by intro x hx; simp at hx ⊢; grind)
      have p_low := ih _ _ h_wf₁.low h_wf₂.low (fun p hp => h_k₁ p (mem_lowHalf.mp hp).1)
        (fun p hp => h_k₂ p (mem_lowHalf.mp hp).1) h_cf_low h_low
      have p_high := ih _ _ h_wf₁.high h_wf₂.high (fun p hp => h_k₁ p (mem_highHalf.mp hp).1)
        (fun p hp => h_k₂ p (mem_highHalf.mp hp).1) h_cf_high h_high
      exact (perm_halves k e₁).symm.trans ((p_low.append p_high).trans (perm_halves k e₂))
where
  /-- The case of at most one entry on each side: the leaf hash
      determines it. -/
  perm_of_floating (hH : Hash32 H) (d : Nat) {e₁ e₂ : SmtEntries}
      (h₁ : e₁.length ≤ 1) (h₂ : e₂.length ≤ 1)
      (h_k₁ : ∀ p ∈ e₁, p.1.size = 32) (h_k₂ : ∀ p ∈ e₂, p.1.size = 32)
      (h_cf : CollisionFreeOn (smtPreimages H d e₁ ++ smtPreimages H d e₂) (cutHash H))
      (h : smtRoot H d e₁ = smtRoot H d e₂) : e₁.Perm e₂ := by
    match e₁, e₂, h₁, h₂ with
    | [],  [],  _, _ => exact List.Perm.refl _
    | [],  [b], _, _ =>
      rw [smtRoot_nil, smtRoot_singleton] at h
      exact absurd h.symm (leafHash_ne_emptyHash hH _ _)
    | [a], [],  _, _ =>
      rw [smtRoot_nil, smtRoot_singleton] at h
      exact absurd h (leafHash_ne_emptyHash hH _ _)
    | [a], [b], _, _ =>
      rw [smtRoot_singleton, smtRoot_singleton] at h
      rw [smtPreimages_singleton, smtPreimages_singleton] at h_cf
      obtain ⟨h_key, h_val⟩ := leafHash_inj hH h_cf (by simp) (by simp)
        (by rw [h_k₁ a (by simp), h_k₂ b (by simp)]) h
      have h_v : a.2 = b.2 := hash_inj_of_cutHash h_cf (by simp) (by simp) h_val
      rw [show a = b from Prod.ext h_key h_v]

end FaultProof
end LegalKernel
