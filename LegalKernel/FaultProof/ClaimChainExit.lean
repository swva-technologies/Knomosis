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

Anybody may close the chain for good once a period with a batch is still
unsettled a day after the time of its last claim was over
(`ClaimChain.Transaction.close`).  The bridge then pays everybody out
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
    * nothing can be refuted in a claim that has been complete for a day;
    * the claimant's claim, if it can settle, has settled within the day that
      `close` waits.

    Each is one transaction that anybody can send; none asks for anything of
    the others who use the chain. -/
def Attended (R : Refuter Root) (bond : Nat) :
    ClaimChain Root → List (Nat × Transaction Root) → Prop
  | _, [] => True
  | c, t :: ts =>
    (c.hasBatch c.marker = true → exitOpens c.marker ≤ t.1 →
      ∃ k ∈ c.claims, k.bond = bond ∧ k.period = c.marker ∧ k.since.isSome = true) ∧
    (∀ k ∈ c.claims, c.marker ≤ k.period → k.since.any (· + cutoffBlocks ≤ t.1) = true →
      ∀ s : SegmentId, s.period = k.period → c.isSegment s = true →
        R.refuted s (c.before k s) (k.element s.place) = false) ∧
    (exitOpens c.marker + noticeBlocks ≤ t.1 →
      (c.step R t.1 (.settle (some bond))).isNone = true) ∧
    Attended R bond (c.next R t) ts

/-- Whether a run is attended can be checked. -/
instance decidableAttended (R : Refuter Root) (bond : Nat) :
    (c : ClaimChain Root) → (ts : List (Nat × Transaction Root)) → Decidable (Attended R bond c ts)
  | _, [] => .isTrue trivial
  | c, t :: ts =>
    have := decidableAttended R bond (c.next R t) ts
    inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

omit [DecidableEq Root] in
/-- The time of every complete claim is over before the exit opens. -/
private def InTime (c : ClaimChain Root) : Prop :=
  ∀ k ∈ c.claims, ∀ b, k.since = some b → b + standBlocks ≤ exitOpens k.period

/-- Every transaction keeps it. -/
private theorem InTime.effect {R : Refuter Root} {c c' : ClaimChain Root} {t : Transaction Root}
    (h : InTime c) (e : Effect R c t c') : InTime c' := by
  cases e with
  | put k h_bond h_marker h_batch h_closed h_time =>
    intro x h_x
    rcases mem_putClaim.mp h_x with rfl | ⟨h_x, -⟩
    · exact h_time
    · exact h x h_x
  | burn b => exact fun x h_x => h x (mem_burn.mp h_x).1
  | rival k k' s =>
    intro x h_x
    obtain ⟨y, h_y, rfl⟩ := List.mem_map.mp h_x
    split <;> exact h y h_y
  | _ => exact h

/-- An attended run is watched. -/
private theorem Attended.watched {R : Refuter Root} {bond : Nat}
    (ts : List (Nat × Transaction Root)) :
    ∀ {c : ClaimChain Root}, Attended R bond c ts → Watched R c ts := by
  induction ts with
  | nil => exact fun _ => trivial
  | cons t ts ih =>
    intro c h
    refine ⟨fun k h_k h_p _ h_time => h.2.1 k h_k (Nat.le_of_eq h_p.symm) ?_, ih h.2.2.2⟩
    obtain ⟨b, h_b, h_le⟩ := Option.any_eq_true _ _ |>.mp h_time
    refine Option.any_eq_true _ _ |>.mpr ⟨b, h_b, decide_eq_true ?_⟩
    have := of_decide_eq_true h_le
    simp only [standBlocks, cutoffBlocks] at *
    omega

/-- The step from one transaction to the next: a chain that can still settle is
    not closed. -/
private theorem open_next {R : Refuter Root} {L : Ledger Root} {c f : ClaimChain Root}
    {t : Nat × Transaction Root} {ts : List (Nat × Transaction Root)} {bond : Nat}
    (h_R : R.Decides L f) (h_later : Later c f) (h_inv : c.Inv) (h_truthful : c.Truthful L f)
    (h_in : InTime c) (h_true : c.BondTrue L f bond) (h : Attended R bond c (t :: ts))
    (h_open : c.closed = none) : (c.next R t).closed = none := by
  obtain ⟨h_claim, h_watch, h_settle, -⟩ := h
  unfold next
  cases h_step : c.step R t.1 t.2 with
  | none => exact h_open
  | some c' =>
    obtain ⟨h_block, e, -, -⟩ := step_inv h_inv h_step
    cases e with
    | close h_batch h_time =>
      exfalso
      have h_time : exitOpens c.marker + noticeBlocks ≤ t.1 := h_time
      obtain ⟨k, h_k, rfl, h_p, h_since⟩ := h_claim h_batch (Nat.le_of_add_right_le h_time)
      -- The time of every complete claim of the period is over.
      have over {k : Claim Root} (h_k : k ∈ c.claims) (h_p : k.period = c.marker)
          (h_since : k.since.isSome = true) {n : Nat} (h_n : n ≤ standBlocks) :
          k.since.any (· + n ≤ t.1) = true := by
        obtain ⟨b, h_b⟩ := Option.isSome_iff_exists.mp h_since
        have := h_in k h_k b h_b
        rw [h_p] at this
        exact Option.any_eq_true _ _ |>.mpr ⟨b, h_b, decide_eq_true (by omega)⟩
      rcases h_inv.settles_or_refutes h_truthful h_later h_R h_open h_k h_p
        ((h_true k h_k rfl).2 h_since) h_block (over h_k h_p h_since (Nat.le_refl _)) with
        ⟨c', h_c', -⟩ | ⟨r, -, -, s, c', h_s, h_c', -⟩
      · have := h_settle h_time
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
    (h_R : R.Decides L f) (h_idle : L.Idle f) (ts : List (Nat × Transaction Root)) :
    ∀ {c : ClaimChain Root}, c.Inv → c.Truthful L f → Later (c.run R ts) f → InTime c →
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
    show InTime ((c.step R t.1 t.2).getD c)
    cases h_step : c.step R t.1 t.2 with
    | none => exact h_in
    | some c' => exact InTime.effect (c := { c with block := t.1 }) h_in (step_inv h_inv h_step).2.1

/-- **The exit opens only when the chain is stuck.**  While one claimant is
    honest and in time, one watcher's refutations land within a day, and what
    can settle is settled, no run of transactions closes the chain.

    So a chain that was closed had nobody to claim its roots, nobody to refute
    a false one, or a refuter that no longer works. -/
@[headline "BF" "The exit opens only when the chain is stuck"]
theorem exit_only_when_stuck (R : Refuter Root) (L : Ledger Root) (genesis : Root)
    (ts : List (Nat × Transaction Root)) (bond : Nat)
    (h_R : R.Decides L ((init genesis).run R ts)) (h_idle : L.Idle ((init genesis).run R ts))
    (h_honest : Honest R L ((init genesis).run R ts) bond (init genesis) ts)
    (h_attended : Attended R bond (init genesis) ts) :
    ((init genesis).run R ts).closed = none := by
  exact open_run h_R h_idle ts (.init genesis) (.init L _ genesis) (.refl _)
    (fun _ h => nomatch h) h_honest h_attended rfl

end ClaimChain
end FaultProof
end LegalKernel
