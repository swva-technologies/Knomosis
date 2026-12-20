-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Meta.Vacuity

/-!
# Fixture for the vacuity-gate self-test (QG.2)

The gate's negative controls.  `ShortTrace` has the shape of the
retired `ResponseTrace`: a `Nat`-indexed trace whose step constructor
can fire only once, so no trace of length 2 exists.  A headline over it
looks witnessed by the empty trace, and the gate must still fail it.
Loaded only by `LegalKernel.Test.Meta.Registry`; not scanned by the
gate's default run (test modules are skipped).
-/

namespace LegalKernel.Test.Meta.VacuityFixture

/-- A trace that can take at most one step: `step` requires the
    `pending` flag and clears it. -/
inductive ShortTrace : Bool → Nat → Bool → Prop
  /-- The empty trace. -/
  | refl (p : Bool) : ShortTrace p 0 p
  /-- One step, which consumes the pending flag. -/
  | step {k : Nat} : ShortTrace true k true → ShortTrace true (k + 1) false

/-- No trace of length 2 or more exists. -/
theorem shortTrace_length_le_one {p q : Bool} {k : Nat} (h : ShortTrace p k q) : k ≤ 1 := by
  cases h with
  | refl => exact Nat.zero_le _
  | step h' => cases h' with
    | refl => exact Nat.le_refl _

/-- A headline over `ShortTrace` that claims to be about traces of
    length at least 2.  Its hypotheses are satisfiable only at k ≤ 1. -/
@[headline Fixture "short-trace headline" minIndex k 2]
theorem short_trace_headline (p q : Bool) (k : Nat) (h : ShortTrace p k q) : k ≤ 1 :=
  shortTrace_length_le_one h

/-- The vacuous witness: the empty trace at `k = 0`.  The gate must
    reject it, because its type lacks the `2 ≤ k` conjunct. -/
@[witness_for short_trace_headline]
theorem short_trace_empty_witness :
    ∃ (p q : Bool) (k : Nat) (_ : ShortTrace p k q), True :=
  ⟨true, true, 0, .refl true, trivial⟩

/-- A headline with two hypotheses. -/
@[headline Fixture "two hypotheses"]
theorem two_hypotheses (n : Nat) (h₁ : 0 < n) (h₂ : n < 2) : n = 1 := by omega

/-- A witness for a weaker set of hypotheses (it drops `n < 2`); the
    gate must reject it. -/
@[witness_for two_hypotheses]
theorem two_hypotheses_weak_witness : ∃ (n : Nat) (_ : 0 < n), True :=
  ⟨5, by decide, trivial⟩

/-- A headline with a hypothesis and no witness at all. -/
@[headline Fixture "unwitnessed"]
theorem unwitnessed (n : Nat) (h : n = 3) : n + 1 = 4 := by omega

/-- A correctly witnessed headline, using `witness_type%`. -/
@[headline Fixture "witnessed"]
theorem witnessed (n : Nat) (h : n = 3) : n * 2 = 6 := by omega

/-- Its witness. -/
@[witness_for witnessed]
theorem witnessed_witness : witness_type% witnessed := ⟨3, rfl, trivial⟩

/-- A trace that can take any number of steps. -/
inductive Ticks : Nat → Prop
  /-- The empty run. -/
  | zero : Ticks 0
  /-- One more step. -/
  | succ {k : Nat} : Ticks k → Ticks (k + 1)

/-- A `minIndex` headline whose hypotheses are inhabited at length 2. -/
@[headline Fixture "long-trace headline" minIndex k 2]
theorem long_trace_headline (k : Nat) (_h : Ticks k) : 0 ≤ k := Nat.zero_le _

/-- Its witness: a run of length 2, with the `2 ≤ k` bound discharged. -/
@[witness_for long_trace_headline]
theorem long_trace_witness :
    ∃ (k : Nat) (_ : 2 ≤ k) (_ : Ticks k), True :=
  ⟨2, Nat.le_refl 2, .succ (.succ .zero), trivial⟩

end LegalKernel.Test.Meta.VacuityFixture
