-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Meta.ClaimWitnesses
import LegalKernel.FaultProof.ClaimChainExit
import LegalKernel.Test.Framework

/-!
LegalKernel.Test.FaultProof.ClaimChainControls: what goes wrong in the
claim chain when something it needs is taken away (remediation plan RF.4;
Genesis Plan §12.4; `docs/planning/refutation_protocol_design.md` §8).

Two kinds of control.  The first drops one hypothesis of a settlement
theorem and refutes what is left.  The second changes one rule of the
machine, runs an attack on it, and runs the same attack on the machine as
it is.  Every run is over a ledger of numbers whose first segment adds one
and whose others do nothing, so the true root is 1 from the first segment
on.
-/

namespace LegalKernel.Test.FaultProof.ClaimChainControls

open LegalKernel.Test
open LegalKernel.FaultProof LegalKernel.FaultProof.ClaimChain
open LegalKernel.Meta.Witnesses (countingLedger countingRefuter countingRefuter_decides
  counting_idle)

set_option maxRecDepth 100000

/-- The runs' transactions, with their moments. -/
abbrev Run := List (Moment × Transaction Nat)

/-- The elements of a claim that says `root` after every segment, in a period
    whose turns have one segment each. -/
def always (root : Nat) : List (Option Nat) := List.replicate 60 (some root)

/-! ## Hypotheses

Each statement is the theorem's own, without one hypothesis. -/

/-- A batch, and a false claim that nobody refutes. -/
def unwatched : Run :=
  [ (0, .bond), (1, .record 0 1 false), (1825, .claim 0 0 0 (always 7) true),
    (52225, .settle (some 0)) ]

/-- **Without a watcher a false root settles.** -/
theorem settled_root_needs_watcher :
    ¬ ∀ (R : Refuter Nat) (L : Ledger Nat) (genesis : Nat) (ts : Run),
      R.Decides L ((init genesis).run R ts) → L.Idle ((init genesis).run R ts) →
      ∀ p x, ((init genesis).run R ts).settled[p]? = some x →
        x.root = L.rootAt ((init genesis).run R ts) (p + 1) := fun h =>
  absurd (h countingRefuter countingLedger 0 unwatched (countingRefuter_decides _)
    (counting_idle _ (by decide +kernel)) 0 ⟨7, 52225, always 7⟩ (by decide +kernel))
    (by decide +kernel)

/-- **With a refuter that never refutes, too**, and then watching is easy. -/
theorem settled_root_needs_refuter :
    ¬ ∀ (R : Refuter Nat) (L : Ledger Nat) (genesis : Nat) (ts : Run),
      L.Idle ((init genesis).run R ts) → Watched R (init genesis) ts →
      ∀ p x, ((init genesis).run R ts).settled[p]? = some x →
        x.root = L.rootAt ((init genesis).run R ts) (p + 1) := fun h =>
  absurd (h ⟨fun _ _ _ => false⟩ countingLedger 0 unwatched
    (counting_idle _ (by decide +kernel)) (by decide +kernel) 0 ⟨7, 52225, always 7⟩
    (by decide +kernel)) (by decide +kernel)

/-- **A ledger that acts in a turn without a batch** leaves the root an empty
    period settles at behind. -/
theorem settled_root_needs_idle :
    ¬ ∀ (R : Refuter Nat) (L : Ledger Nat) (genesis : Nat) (ts : Run),
      R.Decides L ((init genesis).run R ts) → Watched R (init genesis) ts →
      ∀ p x, ((init genesis).run R ts).settled[p]? = some x →
        x.root = L.rootAt ((init genesis).run R ts) (p + 1) := fun h =>
  absurd (h countingRefuter countingLedger 0 [(1825, .settle none)] (countingRefuter_decides _)
    (by decide +kernel) 0 ⟨0, 1825, []⟩ (by decide +kernel)) (by decide +kernel)

/-- An honest claim beside the false one that settles. -/
def outrun : Run :=
  [ (0, .bond), (0, .bond), (1, .record 0 1 false), (1825, .claim 0 0 0 (always 7) true),
    (1825, .claim 1 0 0 (always 1) true) ]

/-- **Without a watcher an honest claimant loses its bond**: the false claim
    settles, and then the true one is what differs from the settled roots. -/
theorem honest_bond_needs_watcher :
    ¬ ∀ (R : Refuter Nat) (L : Ledger Nat) (genesis : Nat) (ts us : Run) (bond : Nat),
      R.Decides L ((init genesis).run R (ts ++ us)) →
      L.Idle ((init genesis).run R (ts ++ us)) →
      bond ∈ ((init genesis).run R ts).bonds →
      Honest R L ((init genesis).run R (ts ++ us)) bond ((init genesis).run R ts) us →
      (∀ now, (now, .release bond) ∉ us) →
      bond ∈ ((init genesis).run R (ts ++ us)).bonds := fun h =>
  absurd (h countingRefuter countingLedger 0 outrun
    [(52225, .settle (some 0)), (52226, .burnSettled 1 ⟨0, 0, 0⟩)] 1 (countingRefuter_decides _)
    (counting_idle _ (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by simp))
    (by decide +kernel)

/-- A true claim, and a false one shown against it that nobody removes. -/
def blocked : Run :=
  [ (0, .bond), (0, .bond), (1, .record 0 1 false), (1825, .claim 0 0 0 (always 1) true),
    (1826, .claim 1 0 0 (always 7) true), (1827, .showRival 0 1 ⟨0, 0, 0⟩), (200000, .giveNotice), (300000, .close) ]

/-- **With a refuter that never refutes, anybody can close the chain**, however
    well it is attended: the false claim holds the true one up for good. -/
theorem open_chain_needs_refuter :
    ¬ ∀ (R : Refuter Nat) (L : Ledger Nat) (genesis : Nat) (ts : Run) (bond : Nat),
      L.Idle ((init genesis).run R ts) →
      Honest R L ((init genesis).run R ts) bond (init genesis) ts →
      Attended R bond (init genesis) ts → ((init genesis).run R ts).closed = none := fun h =>
  absurd (h ⟨fun _ _ _ => false⟩ countingLedger 0 blocked 0
    (counting_idle _ (by decide +kernel)) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

/-- **Without a watcher, too**, though the refuter would refute the claim. -/
theorem open_chain_needs_attendance :
    ¬ ∀ (R : Refuter Nat) (L : Ledger Nat) (genesis : Nat) (ts : Run) (bond : Nat),
      R.Decides L ((init genesis).run R ts) → L.Idle ((init genesis).run R ts) →
      Honest R L ((init genesis).run R ts) bond (init genesis) ts →
      ((init genesis).run R ts).closed = none := fun h =>
  absurd (h countingRefuter countingLedger 0 blocked 0 (countingRefuter_decides _)
    (counting_idle _ (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

/-! ## Rules

`act` with one transaction judged otherwise. -/

/-- A run in which `rule` says what a transaction does. -/
def runBy (rule : ClaimChain Nat → Transaction Nat → Option (ClaimChain Nat))
    (c : ClaimChain Nat) (ts : Run) : ClaimChain Nat :=
  ts.foldl (fun c t => if c.now ≤ t.1 then (rule { c with now := t.1 } t.2).getD c else c) c

/-- The machine's own rule. -/
abbrev real : ClaimChain Nat → Transaction Nat → Option (ClaimChain Nat) := act countingRefuter

/-- With its own rule it is the machine. -/
theorem runBy_real (c : ClaimChain Nat) (ts : Run) : runBy real c ts = c.run countingRefuter ts := by
  unfold runBy run step
  congr; funext c t; split <;> rfl

/-- Can anybody delete a claim now, by a refutation or by its start? -/
def exposed (c : ClaimChain Nat) : Prop :=
  ∃ k ∈ c.claims, (real c (.burnStart k.bond k.period)).isSome = true ∨
    ¬ ∀ s : SegmentId, s.period = k.period → c.isSegment s = true →
      countingRefuter.refuted s (c.before k s) (k.element s.place) = false

/-- It can be checked. -/
instance (c : ClaimChain Nat) : Decidable (exposed c) := by unfold exposed; infer_instance

/-! ### Rivals judged by their blobs -/

/-- Claims with different blobs are rivals. -/
def rivalsByBlob (c : ClaimChain Nat) : Transaction Nat → Option (ClaimChain Nat)
  | .showRival bond rival s => do
    let k ← c.claimOf bond s.period
    let k' ← c.claimOf rival s.period
    guard (c.closed = none ∧ c.marker ≤ s.period ∧ k'.since.isSome ∧ k.start = k'.start ∧
      k.elements ≠ k'.elements ∧ k.since.any (fun m => ¬ m + rivalBlocks ≤ c.now))
    pure { c with claims := c.claims.map fun x =>
      if x.bond = bond ∧ x.period = s.period then { x with rivals := rival :: x.rivals } else x }
  | t => real c t

/-- Two true claims, one with an element nobody looks at, each shown against
    the other. -/
def twoTrue : Run :=
  [ (0, .bond), (0, .bond), (1, .record 0 1 false), (1825, .claim 0 0 0 (always 1) true),
    (1825, .claim 1 0 0 (always 1 ++ [some 9]) true), (1826, .showRival 0 1 ⟨0, 0, 0⟩),
    (1826, .showRival 1 0 ⟨0, 0, 0⟩) ]

/-- **Judged by their blobs, two true claims block each other** whatever the
    block, and nobody can delete either.  Judged by their roots they do
    not. -/
theorem rivals_judged_by_roots :
    let c := runBy rivalsByBlob (init 0) twoTrue
    c.claims.length = 2 ∧ (∀ k ∈ c.claims, k.IsTrue countingLedger c) ∧ ¬ exposed c ∧
      (∀ now, ∀ k ∈ c.claims, { c with now }.canSettle k = false) ∧
      ((init 0).run countingRefuter (twoTrue ++ [(52225, .settle (some 0))])).marker = 1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun now k h_k => ?_,
    by decide +kernel⟩
  have h : ∀ k ∈ (runBy rivalsByBlob (init 0) twoTrue).claims,
      k.rivals.all (· ∉ (runBy rivalsByBlob (init 0) twoTrue).bonds) = false := by decide +kernel
  unfold canSettle
  rw [h k h_k, Bool.and_false, Bool.false_and]

/-! ### A refutation that removes one claim -/

/-- The bond burns and its other claims stay. -/
def burnOne (c : ClaimChain Nat) : Transaction Nat → Option (ClaimChain Nat)
  | .refute bond s => do
    let c' ← real c (.refute bond s)
    pure { c' with claims := c.claims.filter fun k => ¬ (k.bond = bond ∧ k.period = s.period) }
  | t => real c t

/-- One bond, two false claims, and a refutation of the first. -/
def manyUnderOne : Run :=
  [ (0, .bond), (1, .record 0 1 false), (1801, .record 60 1 false),
    (3625, .claim 0 0 0 (always 7) true), (3625, .claim 0 1 1 (always 7) true),
    (3626, .refute 0 ⟨0, 0, 0⟩) ]

/-- **If a refutation removed one claim, the next would have no bond to pay
    for it.**  As it is, the first removes them all. -/
theorem refutation_removes_all :
    let c := runBy burnOne (init 0) manyUnderOne
    c.bonds = [] ∧ exposed c ∧ (c.claims.any (·.since.isSome)) = true ∧
      ((init 0).run countingRefuter manyUnderOne).claims = [] := by
  decide +kernel

/-! ### A joined claim with the clock of the other -/

/-- Who joins a claim has its clock. -/
def sharedClock (c : ClaimChain Nat) : Transaction Nat → Option (ClaimChain Nat)
  | .join bond period start other => do
    let c' ← real c (.join bond period start other)
    let k ← c.claimOf other period
    pure { c' with claims := c'.claims.map fun x =>
      if x.bond = bond ∧ x.period = period then { x with since := k.since } else x }
  | t => real c t

/-- Bond 0 claims the first period truly.  Bond 1 claims the second from a
    false start, and truly from there, so nothing refutes it and its start can
    be judged only once the first period has settled. -/
def falseStart : Run :=
  [ (0, .bond), (0, .bond), (0, .bond), (1, .record 0 1 false), (1801, .record 60 1 false),
    (3625, .claim 0 0 0 (always 1) true), (3625, .claim 1 1 5 (always 5) true) ]

/-- Then, in one block, bond 2 joins that claim with the true start. -/
def joinedLate : Run :=
  [(54025, .settle (some 0)), (54025, .join 2 1 1 1), (54025, .settle (some 2))]

/-- **With one clock for equal claims a false root settles unseen**: there is
    nothing to delete before the block it settles in.  As it is the claim has
    seven days before it, and anybody can delete it. -/
theorem claims_have_own_clocks :
    ¬ exposed (runBy sharedClock (init 0) falseStart) ∧
      (runBy sharedClock (init 0) (falseStart ++ joinedLate)).settled.map (·.root) = [1, 5] ∧
      ((init 0).run countingRefuter (falseStart ++ joinedLate)).settled.map (·.root) = [1] ∧
      exposed ((init 0).run countingRefuter (falseStart ++ joinedLate)) := by
  decide +kernel

/-! ### Claims without an age limit for their data -/

/-- Blocks for which L1 serves a blob: 4,096 epochs. -/
def servedBlocks : Nat := 4096 * 32

/-- A claim may be joined however old its blobs are.  The marker's rule and
    the exit's stay. -/
def oldData (c : ClaimChain Nat) : Transaction Nat → Option (ClaimChain Nat)
  | .join bond period start other => do
    guard (c.closed = none ∧ bond ∈ c.bonds ∧ c.marker ≤ period ∧ c.hasBatch period ∧
      periodCloses period ≤ c.now.block ∧ c.now.block < exitOpens period ∧
      c.claimOf bond period = none)
    let k ← c.claimOf other period
    guard k.since.isSome
    pure (c.putClaim ⟨bond, period, start, k.elements, k.oldest, some c.now, []⟩)
  | t => real c t

/-- Bond 2 joins the claim with the false start once its blobs are gone, and
    bond 0 has let the first period wait. -/
def joinedUnserved : Run :=
  let late : Moment := 3625
  [ (late + servedBlocks, .join 2 1 1 1), (late + servedBlocks, .settle (some 0)),
    (late + servedBlocks + standBlocks, .settle (some 2)) ]

/-- **Without the age limit a false root settles unseen**: while its blobs
    were served there was nothing to delete, and the claim that is false came
    when nobody could read them any more.  As it is that claim is refused. -/
theorem data_has_age_limit :
    ¬ exposed (runBy oldData (init 0) falseStart) ∧
      (runBy oldData (init 0) (falseStart ++ joinedUnserved)).settled.map (·.root) = [1, 5] ∧
      (∀ k ∈ (runBy oldData (init 0) (falseStart ++ joinedUnserved)).claims, k.bond = 2 →
        k.since.any (k.oldest + servedBlocks ≤ ·.block) = true) ∧
      ((init 0).run countingRefuter (falseStart ++ joinedUnserved)).settled.map (·.root) = [1] ∧
      ((init 0).run countingRefuter (falseStart ++ joinedUnserved)).claims.all (·.bond ≠ 2) := by
  decide +kernel

/-! ### The pause, judged when data is posted -/

/-- A posting is refused if posting is paused in its own block. -/
def pausedNow (c : ClaimChain Nat) : Transaction Nat → Option (ClaimChain Nat)
  | .record turn slots blob => do
    guard (blob = true → c.now.block ≤ periodOpens c.marker + pauseBlocks)
    real c (.record turn slots blob)
  | t => real c t

/-- A chain whose first period does not settle. -/
def stuck : ClaimChain Nat := (init 0).run countingRefuter [(1, .record 0 1 false)]

/-- **Judged when it is posted, a sequencer whose turn opened for data can be
    kept from posting it.**  Judged at the turn's opening it can post in every
    block until the turn closes. -/
theorem pause_judged_at_opening :
    stuck.paused 2160 = false ∧
      (∀ i < turnCloses 2160 - (turnOpens 2160 + 1),
        let c := { stuck with now := ⟨turnOpens 2160 + 1 + i, 0⟩ }
        pausedNow c (.record 2160 1 true) = none ∧
          (real c (.record 2160 1 true)).isSome = true) := by
  decide +kernel

/-- The controls are theorems, checked when this module is built.  What is
    left to run is that the compiled machine agrees with them. -/
def tests : List TestCase :=
  [ { name := "each attack works on the changed rule and not on the machine"
    , body := do
        let roots := fun (c : ClaimChain Nat) => c.settled.map (·.root)
        assertEq (expected := [1, 5])
          (actual := roots (runBy sharedClock (init 0) (falseStart ++ joinedLate))) "shared clock"
        assertEq (expected := [1, 5])
          (actual := roots (runBy oldData (init 0) (falseStart ++ joinedUnserved))) "old data"
        for attack in [joinedLate, joinedUnserved] do
          assertEq (expected := [1])
            (actual := roots (runBy real (init 0) (falseStart ++ attack))) "the machine's rules"
    }
  ]

end LegalKernel.Test.FaultProof.ClaimChainControls
