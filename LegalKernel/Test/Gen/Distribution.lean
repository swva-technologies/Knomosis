-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Test.Framework
import LegalKernel.Test.Gen.Case

/-!
LegalKernel.Test.Gen.Distribution — the generator's own distribution
test (remediation plan §11.1 MX.1, Genesis Plan §15D.9).

A differential corpus is only as good as the cases it reaches.  Over a
fixed 3,000-case stream this suite checks that the generator is
deterministic in its seed, that every state it draws is well formed,
and that it reaches every shape the MX corpora depend on:

* every live action kind, each both accepted and refused by
  `runtimeStep`, and all three verdicts overall;
* both outcomes of the kernel precondition for every kind that has
  one, and only the true outcome for the kinds whose precondition is
  `True` (which pins the classification below to the laws);
* step frontiers holding present and absent cells together;
* duplicate-cell shapes (two writes naming one cell), for each kind
  that can produce one, and accepted;
* epoch boundaries, accepted and refused;
* writes past a fixed-width head, for every kind that can make one.
-/

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Test
open LegalKernel.Test.Gen

namespace LegalKernel.Test.Gen.DistributionTests

/-- The seed the suite draws from. -/
def seed : Nat := 20261220

/-- The cases the suite classifies. -/
def corpus : List GenCase := genCases seed 3000

/-- A case's inputs as text, for comparing two draws. -/
def fingerprint (c : GenCase) : String :=
  s!"{reprStr c.es}|{reprStr c.st.action}|{c.st.signer}|{c.st.nonce}|{c.st.sig.toList}|{c.idx}"

/-- The kinds whose transition has a real precondition: every kind
    whose `toTransition` is a law other than `freezeResource`. -/
def kindsWithPrecondition : List Nat := [0, 1, 2, 5, 6, 7, 13, 14, 19, 20, 21, 22, 24, 25]

/-- The kinds that can name one cell twice: a self-transfer, a deposit
    whose recipient is the pool, a budget purchase or refund signed by
    or for the pool's own row, a reclaim or swap whose parties coincide. -/
def kindsWithDuplicates : List Nat := [0, 19, 20, 21, 22, 24, 25]

/-- The kinds the width gate can refuse: the two that register a key, a
    withdrawal, a declared policy, and the three that grant budget. -/
def kindsWithWidths : List Nat := [4, 12, 14, 15, 19, 20, 21]

/-- The cases of kind `k`. -/
def ofKind (k : Nat) : List GenCase := corpus.filter (·.st.action.tag == k)

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "Gen: a seed names one case stream; another seed names another"
    , body := do
        let a := (genCases seed 40).map fingerprint
        let b := (genCases seed 40).map fingerprint
        let c := (genCases (seed + 1) 40).map fingerprint
        assert (a == b) "same seed, same cases"
        assert (a != c) "different seed, different cases"
    }
  , { name := "Gen: every generated state is well formed"
    , body := do
        for c in corpus do
          assert (wellFormed c.es) s!"ill-formed state: {fingerprint c}"
    }
  , { name := "Gen: every live kind is drawn, accepted and refused"
    , body := do
        for k in liveActionTags do
          let ks := ofKind k
          assert (ks.any (·.verdict == .accepted)) s!"kind {k} never accepted"
          assert (ks.any (·.verdict != .accepted)) s!"kind {k} never refused"
        assert (corpus.all (liveActionTags.contains ·.st.action.tag)) "a retired index was drawn"
        for v in [StepVerdict.accepted, .notAdmissible, .budgetRejected] do
          assert (corpus.any (·.verdict == v)) s!"verdict {reprStr v} never reached"
    }
  , { name := "Gen: both precondition outcomes for every kind that has one"
    , body := do
        for k in liveActionTags do
          let ks := ofKind k
          assert (ks.any (·.preHolds)) s!"kind {k}: precondition never holds"
          if k ∈ kindsWithPrecondition then
            assert (ks.any (!·.preHolds)) s!"kind {k}: precondition never fails"
          else
            assert (ks.all (·.preHolds)) s!"kind {k}: a trivial precondition failed"
    }
  , { name := "Gen: frontiers hold present and absent cells together"
    , body := do
        let both (c : GenCase) := let (p, a) := c.presentAbsent; p > 0 && a > 0
        assert (corpus.any both) "no frontier mixes present and absent cells"
        assert (corpus.any (fun c => both c && c.verdict == .accepted))
          "no accepted step mixes present and absent cells"
        assert (corpus.any (fun c => c.presentAbsent.2 == 0)) "no frontier is fully present"
    }
  , { name := "Gen: duplicate-cell shapes for every kind that can make one"
    , body := do
        for k in kindsWithDuplicates do
          assert ((ofKind k).any (·.duplicateCells)) s!"kind {k}: no duplicate-cell shape"
        assert (corpus.any (fun c => c.duplicateCells && c.verdict == .accepted))
          "no accepted step has a duplicate-cell shape"
        assert (corpus.all (fun c => !c.duplicateCells || c.st.action.tag ∈ kindsWithDuplicates))
          "a kind outside the list produced a duplicate"
    }
  , { name := "Gen: crossing writes for every kind that can make one"
    , body := do
        for k in liveActionTags do
          let ks := ofKind k
          assert (ks.any (!·.crossing)) s!"kind {k}: every write crosses its width"
          assert (ks.any (·.crossing) == kindsWithWidths.contains k)
            s!"kind {k}: crossing writes {if k ∈ kindsWithWidths then "missing" else "unexpected"}"
        assert (corpus.all (fun c => !c.crossing || c.verdict != .accepted))
          "a crossing write was accepted"
    }
  , { name := "Gen: epoch boundaries, accepted and refused"
    , body := do
        let bs := corpus.filter (·.epochBoundary)
        assert (bs.any (·.verdict == .accepted)) "no accepted step at an epoch boundary"
        assert (bs.any (·.verdict != .accepted)) "no refused step at an epoch boundary"
        assert (corpus.any (fun c =>
            (match c.es.budgetPolicy with | .bounded _ _ _ el => el > 0) && !c.epochBoundary))
          "no step inside an epoch"
    }
  ]

end LegalKernel.Test.Gen.DistributionTests
