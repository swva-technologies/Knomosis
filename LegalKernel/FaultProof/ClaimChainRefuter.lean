-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.FaultProof.ClaimChainProofs
import LegalKernel.FaultProof.Refutation

/-!
LegalKernel.FaultProof.ClaimChainRefuter: the claim chain over the ledger
itself (remediation plan RF.3; `docs/planning/refutation_protocol_design.md`
§8).

`ClaimChainProofs` speaks of any refuter that decides what follows a true
root.  Here the roots are those of the ledger, the refuter is
`refuteSegment` on what somebody showed L1, and it does decide it.

This module is **not** part of the trusted computing base.
-/

namespace LegalKernel
namespace FaultProof
namespace ClaimChain

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Runtime

variable {H : ByteArray → ByteArray}

/-- Two ledgers whose roots correspond along one of them correspond before
    every segment. -/
theorem before_map {A B : Type} (e : A → B) {L : Ledger A} {M : Ledger B}
    {cs : ClaimChain A} {c : ClaimChain B} (h_genesis : c.genesis = e cs.genesis)
    (h_slots : c.slots = cs.slots)
    (h : ∀ s, M.after s (e (L.before cs s)) = e (L.after s (L.before cs s))) (s : SegmentId) :
    M.before c s = e (L.before cs s) := by
  have h_segments (p t : Nat) : c.segments p t = cs.segments p t := by
    unfold segments; rw [h_slots]
  have segments (p t : Nat) (r : B)
      (h_r : r = e (L.runTurns cs p t (L.rootAt cs p))) :
      ∀ n, M.runSegments p t n r = e (L.runSegments p t n (L.runTurns cs p t (L.rootAt cs p))) := by
    intro n
    induction n with
    | zero => exact h_r
    | succ n ih =>
      show M.after ⟨p, t, n⟩ (M.runSegments p t n r) = _
      rw [ih]; exact h ⟨p, t, n⟩
  have turns (p : Nat) (h : M.rootAt c p = e (L.rootAt cs p)) :
      ∀ n, M.runTurns c p n (M.rootAt c p) = e (L.runTurns cs p n (L.rootAt cs p)) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      show M.runSegments p n (c.segments p n) _ = _
      rw [h_segments]; exact segments p n _ ih _
  have periods : ∀ p, M.rootAt c p = e (L.rootAt cs p) := by
    intro p
    induction p with
    | zero => exact h_genesis
    | succ p ih => exact turns p ih periodTurns
  exact segments _ _ _ (turns _ (periods _) _) s.segment

/-- What L1 knows and what the ledger ran: the deployment, the deposits, the
    state at genesis and the entries of every segment. -/
structure Setting where
  /-- The deployment. -/
  cfg : RuntimeConfig
  /-- Its policy, as L1 has it. -/
  table : PolicyTable
  /-- The deposits L1 recorded. -/
  record : List L1Deposit
  /-- The state at genesis. -/
  genesis : ExtendedState
  /-- The entries of a segment. -/
  entries : SegmentId → List (Nat × ListEntry)

namespace Setting

variable (S : Setting) (c : ClaimChain ByteArray)

/-- The ledger's state before a segment. -/
def stateBefore (s : SegmentId) : ExtendedState :=
  (Ledger.mk fun s es => runList S.cfg S.record es (S.entries s)).before
    { init S.genesis with slots := c.slots } s

/-- A state's root as a claim holds it. -/
def element (H : ByteArray → ByteArray) (es : ExtendedState) : ByteArray :=
  l1Root (commitExtendedStateWith H es)

/-- What the ledger does with a segment, seen in roots.  From a root that is
    not the ledger's it does nothing, which nobody looks at. -/
def ledger (H : ByteArray → ByteArray) : Ledger ByteArray where
  after s r :=
    if r = element H (S.stateBefore c s) then
      element H (runList S.cfg S.record (S.stateBefore c s) (S.entries s))
    else r

/-- The refuter: some of the bundles `shown` for the segment make
    `refuteSegment` say so.  An element that is missing is the empty
    string, which is no root. -/
def refuter (H : ByteArray → ByteArray) (shown : SegmentId → List (List MultiBundle)) :
    Refuter ByteArray where
  refuted s pre post := (shown s).any fun bundles =>
    refuteSegment H S.cfg.verify S.table S.cfg.deploymentId S.record (S.entries s)
      (pre.getD .empty) (post.getD .empty) bundles = .refuted

/-- After the ledger's own root before a segment comes its root after it. -/
theorem ledger_after (s : SegmentId) :
    (S.ledger c H).after s (element H (S.stateBefore c s)) =
      element H (runList S.cfg S.record (S.stateBefore c s) (S.entries s)) := by
  simp only [ledger, if_true]

/-- The true root before a segment is the root of the ledger's state
    there. -/
theorem ledger_before (h_genesis : c.genesis = element H S.genesis) (s : SegmentId) :
    (S.ledger c H).before c s = element H (S.stateBefore c s) := by
  refine before_map (element H) (L := ⟨fun s es => runList S.cfg S.record es (S.entries s)⟩)
    (cs := { init S.genesis with slots := c.slots }) h_genesis rfl (S.ledger_after c) s

/-- A state's root is not the empty string. -/
theorem element_ne_empty (h : Hash32 H) (es : ExtendedState) : element H es ≠ .empty := by
  intro h_eq
  have h_root := isL1Root_l1Root (smtRoot_size h smtDepth (stateCellEntries H es))
  have h_same : l1Root (smtRoot H smtDepth (stateCellEntries H es)) = ByteArray.empty := h_eq
  rw [h_same] at h_root
  exact absurd h_root (by decide)

/-- A segment of an empty turn has no entries, so its root stays. -/
@[api] theorem ledger_idle (h : ∀ s, c.slots (s.period * periodTurns + s.turn) = 0 → S.entries s = []) :
    (S.ledger c H).Idle c := by
  intro s r h_s
  show (if _ then _ else _) = _
  split
  · next h_r => rw [h s h_s, h_r]; rfl
  · rfl

/-- What L1 needs in order to judge every segment of a chain, and what must
    not have happened: a collision among the strings of the ledger's cells
    and of the bundles somebody showed. -/
structure Sound (H : ByteArray → ByteArray) (shown : SegmentId → List (List MultiBundle)) :
    Prop where
  /-- The hash has 32 bytes. -/
  hash : Hash32 H
  /-- L1 has the deployment's policy. -/
  policy : S.cfg.policy = S.table.toPolicy
  /-- It lets in only what a dispute can settle. -/
  provable : S.table.faultProofOnly = true
  /-- The chain starts at the ledger's genesis. -/
  genesis : c.genesis = element H S.genesis
  /-- Every segment can be judged. -/
  ready : ∀ s, c.isSegment s = true → SegmentReady (S.stateBefore c s) (S.entries s)
  /-- Every queued action and deposit has the widths L1 read it with. -/
  fits : ∀ s, c.isSegment s = true → ∀ e ∈ S.entries s, e.2.Fits S.record
  /-- Somebody who knows the ledger shows the honest bundles. -/
  honest : ∀ s, c.isSegment s = true →
    segmentBundles H S.cfg S.record (S.stateBefore c s) (S.entries s) ∈ shown s
  /-- Nobody showed a collision. -/
  collisionFree : ∀ s, c.isSegment s = true → ∀ bundles ∈ shown s,
    CollisionFreeOn ((stateCellTags (S.stateBefore c s)).map cellKeyPreimage ++
      segmentPreimages H S.cfg S.record (S.stateBefore c s) (S.entries s) bundles) (cutHash H)
  /-- The cells of the ledger do not collide either. -/
  keys : ∀ s, c.isSegment s = true →
    CollisionFreeOn ((stateCellTags (S.stateBefore c s)).map cellKeyPreimage ++
      segmentKeyPreimages S.cfg S.record (S.stateBefore c s) (S.entries s)) H

/-- **The refuter of the ledger decides.**  After a true root it refutes
    exactly what is not the true root after the segment, which is all that
    `settled_root_true`, `honest_bond_safe` and `true_claim_settles` ask. -/
@[headline "RF" "The ledger's own refuter decides every segment"]
theorem refuter_decides {shown : SegmentId → List (List MultiBundle)} (h : S.Sound c H shown) :
    (S.refuter H shown).Decides (S.ledger c H) c := by
  intro s post h_s
  have h_after : (S.ledger c H).after s ((S.ledger c H).before c s) =
      element H (runList S.cfg S.record (S.stateBefore c s) (S.entries s)) := by
    rw [S.ledger_before c h.genesis]; exact S.ledger_after c s
  rw [h_after, S.ledger_before c h.genesis]
  -- An element that is missing is not a root either.
  have h_post : post ≠ some (element H (runList S.cfg S.record (S.stateBefore c s) (S.entries s))) ↔
      post.getD .empty ≠ element H (runList S.cfg S.record (S.stateBefore c s) (S.entries s)) := by
    cases post with
    | some e => simp
    | none =>
      exact iff_of_true (by simp) fun h_eq => element_ne_empty h.hash _ h_eq.symm
  rw [h_post]
  simp only [refuter, List.any_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨bundles, h_b, h_ref⟩
    exact (refute_sound h.hash S.cfg S.table h.policy h.provable S.record _ _ _ bundles
      (h.ready s h_s) (h.collisionFree s h_s bundles h_b)
      (fun h_bad => nomatch h_ref.symm.trans h_bad)).mp h_ref
  · intro h_ne
    refine ⟨_, h.honest s h_s, ?_⟩
    exact (refute_complete h.hash S.cfg S.table h.policy h.provable S.record _ _ _
      (h.ready s h_s) (h.fits s h_s) (h.keys s h_s)).trans (if_neg h_ne)

end Setting
end ClaimChain
end FaultProof
end LegalKernel
