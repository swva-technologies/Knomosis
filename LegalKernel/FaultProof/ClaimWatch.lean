-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.FaultProof.ClaimChainProofs
import LegalKernel.Meta.Attributes

/-!
LegalKernel.FaultProof.ClaimWatch: what an honest party sends about a claim
(remediation plan DG.4b; `docs/planning/refutation_protocol_design.md` §2).

`watch` looks for the first segment after which a claim has another root than
the ledger.  The root before that segment is the true one, so L1 can be shown
the segment, and `watch_burns` says that this burns the bond.  A claim with a
start that did not settle needs no segment.  `isTrue_of_watch_none` says that
nothing false is left alone.

`runtime/knomosis-l1/src/watcher.rs` follows the same rule, held to this one
by `claim_watch.json`.

This module is **not** part of the trusted computing base.
-/

namespace LegalKernel
namespace FaultProof
namespace ClaimChain

variable {Root : Type}

/-- The segments of a period, in the order the ledger runs them. -/
def segmentsOf (c : ClaimChain Root) (period : Nat) : List SegmentId :=
  (List.range periodTurns).flatMap fun turn =>
    (List.range (c.segments period turn)).map fun j => ⟨period, turn, j⟩

/-- They are the period's segments. -/
theorem mem_segmentsOf {c : ClaimChain Root} {p : Nat} {s : SegmentId} :
    s ∈ c.segmentsOf p ↔ s.period = p ∧ c.isSegment s = true := by
  simp only [segmentsOf, List.mem_flatMap, List.mem_map, List.mem_range, isSegment_iff]
  constructor
  · rintro ⟨t, h_t, j, h_j, rfl⟩; exact ⟨rfl, h_t, h_j⟩
  · rintro ⟨rfl, h_t, h_j⟩; exact ⟨_, h_t, _, h_j, rfl⟩

/-- One segment comes before another of its period. -/
private def Earlier (s s' : SegmentId) : Prop :=
  s.turn < s'.turn ∨ s.turn = s'.turn ∧ s.segment < s'.segment

/-- They are in that order. -/
private theorem segmentsOf_ordered (c : ClaimChain Root) (p : Nat) :
    (c.segmentsOf p).Pairwise Earlier := by
  refine List.pairwise_flatMap.mpr ⟨fun t _ => ?_, ?_⟩
  · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => .inr ⟨rfl, h⟩)
  · refine List.pairwise_lt_range.imp fun h s h_s s' h_s' => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h_s
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h_s'
    exact .inl h

variable [DecidableEq Root]

/-- The first segment after which a claim has another root than the
    ledger. -/
def Claim.firstFalse (L : Ledger Root) (c : ClaimChain Root) (k : Claim Root) :
    Option SegmentId :=
  (c.segmentsOf k.period).find? fun s => k.element s.place ≠ some (L.after s (L.before c s))

/-- **What an honest party sends about a claim**, if anything. -/
def watch (L : Ledger Root) (c : ClaimChain Root) (k : Claim Root) : Option (Transaction Root) :=
  if (k.period = 0 ∨ c.marker < k.period + ringPeriods) ∧
      (c.rootBefore k.period).any (· ≠ k.start) then
    some (.burnStart k.bond k.period)
  else if k.since.isSome ∧ c.marker ≤ k.period ∧ k.start = L.rootAt c k.period then
    (k.firstFalse L c).map (.refute k.bond)
  else none

/-- Before the first false root every root is true. -/
private theorem before_firstFalse {L : Ledger Root} {c : ClaimChain Root} {k : Claim Root}
    (h_start : k.start = L.rootAt c k.period) {s : SegmentId} (h : k.firstFalse L c = some s) :
    c.before k s = some (L.before c s) := by
  obtain ⟨-, as, bs, h_l, h_as⟩ := List.find?_eq_some_iff_append.mp h
  obtain ⟨p, t, j⟩ := s
  obtain ⟨h_p, h_s⟩ := mem_segmentsOf.mp (h_l ▸ List.mem_append_right as (List.mem_cons_self ..))
  obtain rfl : p = k.period := h_p
  obtain ⟨h_t, h_j⟩ := isSegment_iff.mp h_s
  refine before_eq h_start t j h_t h_j fun t' j' h_lt h_j' => ?_
  -- An earlier segment is in the front part, where every root is true.
  have h_mem : (⟨k.period, t', j'⟩ : SegmentId) ∈ as ++ ⟨k.period, t, j⟩ :: bs :=
    h_l ▸ mem_segmentsOf.mpr ⟨rfl, isSegment_iff.mpr
      ⟨by replace h_t : t < periodTurns := h_t; show t' < _; omega, h_j'⟩⟩
  have h_order := List.pairwise_append.mp (h_l ▸ c.segmentsOf_ordered k.period)
  rcases List.mem_append.mp h_mem with h_in | h_in
  · simpa using h_as _ h_in
  · exfalso
    rcases List.mem_cons.mp h_in with h_eq | h_in
    · cases h_eq; omega
    · have := (List.pairwise_cons.mp h_order.2.1).1 _ h_in
      unfold Earlier at this
      simp only at this
      omega

/-- **What is sent is taken**, and burns the bond. -/
@[api] theorem watch_burns {R : Refuter Root} {L : Ledger Root} {c : ClaimChain Root}
    (h_R : R.Decides L c) {k : Claim Root} (h_k : c.claimOf k.bond k.period = some k)
    {t : Transaction Root} (h : watch L c k = some t) : c.act R t = some (c.burn k.bond) := by
  unfold watch at h
  split at h
  · next h_no =>
    obtain ⟨h_ring, h_start⟩ := h_no
    obtain rfl := Option.some.inj h
    obtain ⟨root, h_root, h_ne⟩ : ∃ r, c.rootBefore k.period = some r ∧ r ≠ k.start := by
      cases h_r : c.rootBefore k.period with
      | none => rw [h_r] at h_start; cases h_start
      | some r => rw [h_r] at h_start; exact ⟨r, rfl, of_decide_eq_true h_start⟩
    simp only [act, h_k, h_root, bind, Option.bind, guard]
    rw [ite_eq_left ⟨h_ring, fun h => h_ne h.symm⟩]
    rfl
  · split at h
    · next h_ok =>
      obtain ⟨h_since, h_m, h_start⟩ := h_ok
      obtain ⟨s, h_s, rfl⟩ := Option.map_eq_some_iff.mp h
      have h_before := before_firstFalse h_start h_s
      obtain ⟨h_p, h_seg⟩ := mem_segmentsOf.mp (List.mem_of_find?_eq_some h_s)
      have h_ne : k.element s.place ≠ some (L.after s (L.before c s)) := by
        simpa using List.find?_some h_s
      simp only [act, h_p, h_k, bind, Option.bind, guard]
      rw [ite_eq_left ⟨h_since, h_m, h_seg, by rw [h_before]; exact (h_R s _ h_seg).mpr h_ne⟩]
      rfl
    · cases h

/-- **Nothing false is left alone**: a claim that could settle next, and
    about which there is nothing to send, is true. -/
@[api] theorem isTrue_of_watch_none {L : Ledger Root} {c : ClaimChain Root} {k : Claim Root}
    (h_since : k.since.isSome) (h_m : c.marker ≤ k.period)
    (h_start : k.start = L.rootAt c k.period)
    (h_settled : ∀ r, c.rootBefore k.period = some r → r = L.rootAt c k.period)
    (h : watch L c k = none) : k.IsTrue L c := by
  unfold watch at h
  rw [ite_eq_right, ite_eq_left ⟨h_since, h_m, h_start⟩, Option.map_eq_none_iff] at h
  · refine ⟨h_start, fun s h_p h_s => ?_⟩
    simpa using List.find?_eq_none.mp h s (mem_segmentsOf.mpr ⟨h_p, h_s⟩)
  · rintro ⟨-, h_any⟩
    cases h_r : c.rootBefore k.period with
    | none => rw [h_r] at h_any; cases h_any
    | some r =>
      rw [h_r] at h_any
      exact of_decide_eq_true h_any ((h_settled r h_r).trans h_start.symm)

end ClaimChain
end FaultProof
end LegalKernel
