-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.FaultProof.ClaimChainProofs

/-!
LegalKernel.FaultProof.ClaimChainExit: a chain that somebody looks after is
never closed (remediation plan §10.7, BF.8a; Genesis Plan §12.4).

Anybody may give notice at a period with a batch that takes no claim any more,
and close the chain for good when the period is still unsettled a day after the
time of its last claim was over (`ClaimChain.Transaction.close`).  The bridge then pays everybody out
(`FaultProof/Exit.lean`) and everything after the last settled root is lost,
so it must not happen while the chain works.  `exit_only_when_stuck` says what
"works" takes: one honest claimant, one watcher whose refutations land within
a day, and somebody who settles what can be settled.

This module is **not** part of the trusted computing base.
-/

namespace LegalKernel
namespace FaultProof
namespace ClaimChain

variable {Root : Type} [DecidableEq Root]

/-- **What it takes to keep a chain going**, asked before every transaction of
    a run:

    * the claimant with the bond `bond` has made its claim of the period at the
      marker before the last block in which one can be made, if it has a batch;
    * nothing can be refuted in a claim that has been complete for a day, which
      is what a rival shown last leaves;
    * the claimant's claim, if it can settle, has settled within the day that
      `close` leaves.

    Each is one transaction that anybody can send; none asks for anything of
    the others who use the chain. -/
def Attended (R : Refuter Root) (bond : Nat) :
    ClaimChain Root → List (Moment × Transaction Root) → Prop
  | _, [] => True
  | c, t :: ts =>
    (c.hasBatch c.marker = true → exitOpens c.marker ≤ t.1.block →
      ∃ k ∈ c.claims, k.bond = bond ∧ k.period = c.marker ∧ k.since.isSome = true) ∧
    (∀ k ∈ c.claims, c.marker ≤ k.period → k.since.any (· + (standBlocks - rivalBlocks) ≤ t.1) = true →
      ∀ s : SegmentId, s.period = k.period → c.isSegment s = true →
        R.refuted s (c.before k s) (k.element s.place) = false) ∧
    (c.notice.any (fun n => n.1 = c.marker ∧ n.2 + noticeBlocks ≤ t.1) = true →
      (c.step R t.1 (.settle (some bond))).isNone = true) ∧
    Attended R bond (c.next R t) ts

/-- Whether a run is attended can be checked. -/
instance decidableAttended (R : Refuter Root) (bond : Nat) :
    (c : ClaimChain Root) → (ts : List (Moment × Transaction Root)) → Decidable (Attended R bond c ts)
  | _, [] => .isTrue trivial
  | c, t :: ts =>
    have := decidableAttended R bond (c.next R t) ts
    inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- What a notice says: its period has a batch and takes no claim any more, and
    every complete claim of it was complete when the notice was given. -/
private structure Noticed (c : ClaimChain Root) : Prop where
  /-- A claim is complete by now. -/
  since : ∀ k ∈ c.claims, ∀ m, k.since = some m → m ≤ c.now
  /-- The period's batch. -/
  batch : ∀ p m, c.notice = some (p, m) → c.hasBatch p = true
  /-- No claim any more. -/
  over : ∀ p m, c.notice = some (p, m) → exitOpens p ≤ c.now.block
  /-- Its claims came before. -/
  claims : ∀ p m, c.notice = some (p, m) → ∀ k ∈ c.claims, k.period = p →
    ∀ m', k.since = some m' → m' ≤ m

omit [DecidableEq Root] in
/-- Waiting changes nothing. -/
private theorem Noticed.wait {c : ClaimChain Root} (h : Noticed c) {now : Moment}
    (h_now : c.now ≤ now) : Noticed { c with now } where
  since k h_k m h_m := Moment.le_trans (h.since k h_k m h_m) h_now
  batch := h.batch
  over p m h_n := Nat.le_trans (h.over p m h_n) h_now.1
  claims := h.claims

/-- Every transaction keeps it. -/
private theorem Noticed.effect {R : Refuter Root} {c c' : ClaimChain Root} {t : Transaction Root}
    (h : Noticed c) (e : Effect R c t c') : Noticed c' := by
  have h_batch (p : Nat) (m : Moment) (h_n : c.notice = some (p, m)) : c'.hasBatch p = true := by
    rw [e.later.hasBatch (Nat.le_trans (Nat.add_le_add_left (by decide) _) (h.over p m h_n))]
    exact h.batch p m h_n
  cases e with
  | put k h_bond h_marker h_has h_closed h_open h_since =>
    refine ⟨fun x h_x m h_m => ?_, h_batch, h.over, fun p m h_n x h_x h_p => ?_⟩
    all_goals rcases mem_putClaim.mp h_x with rfl | ⟨h_x, -⟩
    · exact h_since m h_m ▸ Moment.le_refl _
    · exact h.since x h_x m h_m
    · exact absurd (h_p ▸ h.over p m h_n) (Nat.not_le_of_lt h_open)
    · exact h.claims p m h_n x h_x h_p
  | burn b =>
    exact ⟨fun x h_x => h.since x (mem_burn.mp h_x).1, h_batch, h.over,
      fun p m h_n x h_x => h.claims p m h_n x (mem_burn.mp h_x).1⟩
  | rival k k' s =>
    refine ⟨fun x h_x => ?_, h_batch, h.over, fun p m h_n x h_x => ?_⟩
    all_goals
      obtain ⟨y, h_y, rfl⟩ := List.mem_map.mp h_x
    · split <;> exact h.since y h_y
    · split <;> exact h.claims p m h_n y h_y
  | notice h_has h_block =>
    refine ⟨h.since, fun p m h_n => ?_, fun p m h_n => ?_, fun p m h_n k h_k _ m' h_m => ?_⟩
    all_goals cases h_n
    · exact h_has
    · exact h_block
    · exact h.since k h_k m' h_m
  | _ => exact ⟨h.since, h_batch, h.over, h.claims⟩

/-- An attended run is watched. -/
private theorem Attended.watched {R : Refuter Root} {bond : Nat}
    (ts : List (Moment × Transaction Root)) :
    ∀ {c : ClaimChain Root}, Attended R bond c ts → Watched R c ts := by
  induction ts with
  | nil => exact fun _ => trivial
  | cons t ts ih =>
    intro c h
    refine ⟨fun k h_k h_p _ h_time => h.2.1 k h_k (Nat.le_of_eq h_p.symm) ?_, ih h.2.2.2⟩
    obtain ⟨b, h_b, h_le⟩ := Option.any_eq_true _ _ |>.mp h_time
    refine Option.any_eq_true _ _ |>.mpr ⟨b, h_b, decide_eq_true ?_⟩
    exact Moment.add_le (of_decide_eq_true h_le) (Moment.le_refl _) (by decide)

/-- The step from one transaction to the next: a chain that can still settle is
    not closed. -/
private theorem open_next {R : Refuter Root} {L : Ledger Root} {c f : ClaimChain Root}
    {t : Moment × Transaction Root} {ts : List (Moment × Transaction Root)} {bond : Nat}
    (h_R : R.Decides L f) (h_later : Later c f) (h_inv : c.Inv) (h_truthful : c.Truthful L f)
    (h_in : Noticed c) (h_true : c.BondTrue L f bond) (h : Attended R bond c (t :: ts))
    (h_open : c.closed = none) : (c.next R t).closed = none := by
  obtain ⟨h_claim, h_watch, h_settle, -⟩ := h
  unfold next
  cases h_step : c.step R t.1 t.2 with
  | none => exact h_open
  | some c' =>
    obtain ⟨h_block, e, -, -⟩ := step_inv h_inv h_step
    cases e with
    | close m h_notice h_time =>
      exfalso
      have h_notice : c.notice = some (c.marker, m) := h_notice
      have h_time : m + noticeBlocks ≤ t.1 := h_time
      obtain ⟨k, h_k, rfl, h_p, h_since⟩ := h_claim (h_in.batch _ m h_notice)
        (Nat.le_trans (h_in.over _ m h_notice) h_block.1)
      -- The time of every complete claim of the period is over.
      have over {k : Claim Root} (h_k : k ∈ c.claims) (h_p : k.period = c.marker)
          (h_since : k.since.isSome = true) {n : Nat} (h_n : n ≤ standBlocks) :
          k.since.any (· + n ≤ t.1) = true := by
        obtain ⟨b, h_b⟩ := Option.isSome_iff_exists.mp h_since
        exact Option.any_eq_true _ _ |>.mpr ⟨b, h_b, decide_eq_true
          (Moment.add_le h_time (h_in.claims _ m h_notice k h_k h_p b h_b)
            (Nat.le_trans h_n (Nat.le_add_right _ _)))⟩
      rcases h_inv.settles_or_refutes h_truthful h_later h_R h_open h_k h_p
        ((h_true k h_k rfl).2 h_since) h_block (over h_k h_p h_since (Nat.le_refl _)) with
        ⟨c', h_c', -⟩ | ⟨r, -, -, s, c', h_s, h_c', -⟩
      · have := h_settle (by rw [h_notice]; exact decide_eq_true ⟨rfl, h_time⟩)
        rw [h_c'] at this; cases this
      · unfold step at h_c'
        rw [ite_eq_left h_block] at h_c'
        simp only [act] at h_c'
        obtain ⟨k', h_k', h_c'⟩ := Option.bind_eq_some_iff.mp h_c'
        obtain ⟨⟨h_since', h_m, h_seg, h_ref⟩, -⟩ := guard_bind_eq_some.mp h_c'
        obtain ⟨h_mem, -, h_p'⟩ := claimOf_some h_k'
        have := h_watch k' h_mem (h_p' ▸ h_m)
          (over h_mem (h_p'.trans h_s) h_since' (by decide)) s h_p'.symm h_seg
        exact Bool.false_ne_true (this.symm.trans h_ref)
    | _ => exact h_open

/-- So is the whole run. -/
private theorem open_run {R : Refuter Root} {L : Ledger Root} {f : ClaimChain Root} {bond : Nat}
    (h_R : R.Decides L f) (h_idle : L.Idle f) (ts : List (Moment × Transaction Root)) :
    ∀ {c : ClaimChain Root}, c.Inv → c.Truthful L f → Later (c.run R ts) f → Noticed c →
      Honest R L f bond c ts → Attended R bond c ts → c.closed = none →
        (c.run R ts).closed = none := by
  induction ts with
  | nil => exact fun _ _ _ _ _ _ h => h
  | cons t ts ih =>
    intro c h_inv h_truthful h_later h_in h_honest h h_open
    have h₁ := next_inv R t h_inv
    have h_f : Later (c.next R t) f := (run_inv R ts h₁.2).1.trans h_later
    refine ih h₁.2 (run_truthful h_R h_idle [t] h_inv h_truthful h_f ⟨h.watched.1, trivial⟩)
      h_later ?_ h_honest.2 h.2.2.2
      (open_next h_R (h₁.1.trans h_f) h_inv h_truthful h_in h_honest.1 h h_open)
    show Noticed ((c.step R t.1 t.2).getD c)
    cases h_step : c.step R t.1 t.2 with
    | none => exact h_in
    | some c' =>
      obtain ⟨h_now, e, -⟩ := step_inv h_inv h_step
      exact (h_in.wait h_now).effect e

/-- **The exit opens only when the chain is stuck.**  While one claimant is
    honest and in time, one watcher's refutations land within a day, and what
    can settle is settled, no run of transactions closes the chain.

    So a chain that was closed had nobody to claim its roots, nobody to refute
    a false one, or a refuter that no longer works. -/
@[headline "BF" "The exit opens only when the chain is stuck"]
theorem exit_only_when_stuck (R : Refuter Root) (L : Ledger Root) (genesis : Root)
    (ts : List (Moment × Transaction Root)) (bond : Nat)
    (h_R : R.Decides L ((init genesis).run R ts)) (h_idle : L.Idle ((init genesis).run R ts))
    (h_honest : Honest R L ((init genesis).run R ts) bond (init genesis) ts)
    (h_attended : Attended R bond (init genesis) ts) :
    ((init genesis).run R ts).closed = none := by
  exact open_run h_R h_idle ts (.init genesis) (.init L _ genesis) (.refl _)
    ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
      (fun _ _ h => nomatch h)⟩
    h_honest h_attended rfl

end ClaimChain
end FaultProof
end LegalKernel
