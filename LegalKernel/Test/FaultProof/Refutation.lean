-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


/-
LegalKernel.Test.FaultProof.Refutation: what L1 says of a segment of a
claim, against the ledger, on generated segments (Genesis Plan §12.4;
remediation plan RF.2a, RF.2b).
-/

import LegalKernel.FaultProof.Refutation
import LegalKernel.Test.Framework
import LegalKernel.Test.Gen.Segments

namespace LegalKernel.Test.FaultProof.Refutation

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.FaultProof
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.Gen
open LegalKernel.Test.FaultProof.SlotVerifier (table)
open LegalKernel.Test.Gen.Segments

/-- `e` with one byte changed. -/
def spoil (e : ByteArray) (i : Nat) : ByteArray := e.set! i (e.get! i ^^^ 1)

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "the true root is upheld and every other element refuted"
    , body := do
        let mut moved := 0
        let mut queued := 0
        let mut deposited := 0
        for g in genSegments 11 100 do
          assert (g.verdict g.after = .upheld) "the true root"
          -- One wrong byte, a byte on top, and no blob for the place.
          for false_ in [spoil g.after 1, spoil g.after 31, spoil g.after 0, .empty] do
            assert (g.verdict false_ = .refuted) "a false one"
          let mut es := g.es
          for (idx, e) in g.seg do
            let next := e.run config g.record es idx
            if commitExtendedState next != commitExtendedState es then
              moved := moved + 1
              match e with
              | .queued .. => queued := queued + 1
              | .deposit _ => deposited := deposited + 1
              | .posted _ => pure ()
            es := next
          if g.before != g.after then
            assert (g.verdict g.before = .refuted) "a claim that nothing happened"
        assert (moved ≥ 100 && queued ≥ 20 && deposited ≥ 20)
          s!"{moved} entries ran, {queued} queued and {deposited} deposits"
    }
  , { name := "what does not open proves nothing, except against what is no root"
    , body := do
        let mut tried := 0
        for g in genSegments 12 40 do
          for ((_, e), i) in g.seg.zipIdx do
            -- A kind no dispute settles is refused before any cell is read.
            if (e.action? g.record g.es).any (FaultProofAdjudicable ·.action) then
              let b := g.bundles.getD i emptyBundle
              let bad := g.bundles.set i { b with cells := b.cells.drop 1 }
              tried := tried + 1
              for claimed in [g.after, spoil g.after 5] do
                assert (g.verdict claimed bad = .badWitness) "a cell is missing"
              assert (g.verdict .empty bad = .refuted) "no cell is needed"
        assert (tried ≥ 100) s!"{tried} tried"
    }
  , { name := "a refutation may stop and go on between any two entries"
    , body := do
        for g in genSegments 13 20 do
          for k in List.range (g.seg.length + 1) do
            let run (root : StateCommit) := advance hashBytes verify table genDeploymentId
              g.record root (g.seg.take k) (g.bundles.take k)
            let some reached := run (wholeRoot g.before) | throw (IO.userError "no root")
            for claimed in [g.after, spoil g.after 9] do
              assertEq (repr (g.verdict claimed)).pretty
                (repr (refuteFrom hashBytes verify table genDeploymentId g.record reached
                  (g.seg.drop k) claimed (g.bundles.drop k))).pretty s!"after {k}"
    }
  , { name := "API stability: the theorems about a segment"
    , body := do
        let _ : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ (cfg : RuntimeConfig)
            (T : PolicyTable), cfg.policy = T.toPolicy → T.faultProofOnly = true →
            ∀ (record : List L1Deposit) (es : ExtendedState) (seg : List (Nat × ListEntry))
            (post : ByteArray) (bundles : List MultiBundle), SegmentReady es seg →
            CollisionFreeOn ((stateCellTags es).map cellKeyPreimage ++
              segmentPreimages H cfg record es seg bundles) (cutHash H) →
            refuteSegment H cfg.verify T cfg.deploymentId record seg
              (l1Root (commitExtendedStateWith H es)) post bundles ≠ .badWitness →
            (refuteSegment H cfg.verify T cfg.deploymentId record seg
                (l1Root (commitExtendedStateWith H es)) post bundles = .refuted ↔
              post ≠ l1Root (commitExtendedStateWith H (runList cfg record es seg))) :=
          refute_sound
        let _ : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ (cfg : RuntimeConfig)
            (T : PolicyTable), cfg.policy = T.toPolicy → T.faultProofOnly = true →
            ∀ (record : List L1Deposit) (es : ExtendedState) (seg : List (Nat × ListEntry))
            (post : ByteArray), SegmentReady es seg → (∀ e ∈ seg, e.2.Fits record) →
            CollisionFreeOn ((stateCellTags es).map cellKeyPreimage ++
              segmentKeyPreimages cfg record es seg) H →
            refuteSegment H cfg.verify T cfg.deploymentId record seg
                (l1Root (commitExtendedStateWith H es)) post (segmentBundles H cfg record es seg) =
              if post = l1Root (commitExtendedStateWith H (runList cfg record es seg))
              then .upheld else .refuted :=
          refute_complete
        let _ : ∀ (cfg : RuntimeConfig) (record : List L1Deposit)
            (seg rest : List (Nat × ListEntry)) (es : ExtendedState),
            SegmentReady es (seg ++ rest) → SegmentReady (runList cfg record es seg) rest :=
          SegmentReady.run
        pure ()
    }
  ]

end LegalKernel.Test.FaultProof.Refutation
