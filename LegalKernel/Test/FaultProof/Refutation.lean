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
import LegalKernel.Test.FaultProof.SlotVerifier

namespace LegalKernel.Test.FaultProof.Refutation

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.FaultProof
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.Gen
open LegalKernel.Test.MockCrypto
open LegalKernel.Test.FaultProof.SlotVerifier (table config)

/-- Eight entries, the state before them and the bridge's deposits. -/
structure GenSegment where
  /-- The state before. -/
  es : ExtendedState
  /-- The deposits L1 recorded. -/
  record : List L1Deposit
  /-- The entries. -/
  seg : List (Nat × ListEntry)

/-- A deposit, plain or with a part that buys budget. -/
def genDeposit : Gen L1Deposit := do
  let recipient ← genActor
  if ← chance 1 2 then
    pure ⟨recipient, ← genResource, ← range 1 40, 0, 0⟩
  else
    let pool := weiPerBudgetUnit * (← range 1 5)
    pure ⟨recipient, 0, ← range 1 40, pool, ← range 0 pool⟩

/-- An entry: mostly a posted or queued action aimed at `es`, else a
    deposit (one L1 never recorded among them), or a slot that holds
    nothing. -/
def genEntry (es : ExtendedState) (idx deposits : Nat) : Gen ListEntry := do
  let kind ← pick 0 liveActionTags
  let (signer, action) ← if kind ≥ 26 then genRoomStep es (Governance.turnOf idx) kind
    else do
      let signer ← preferredSigner kind
      pure (signer, ← genActionOfKind es signer kind)
  let sig := mockSign ByteArray.empty ByteArray.empty
  weighted (pure (.posted []))
    [ (5, pure (.posted (toSlots (PostedAction.encode { action, signer, sig })))),
      (3, pure (.queued signer action)),
      (3, do pure (.deposit (← range 0 deposits))),
      (1, pure (.posted [List.replicate 124 0])) ]

/-- A segment, each entry aimed at the state the ones before it leave. -/
def genSegment : Gen GenSegment := do
  let es ← genState
  let es := { es with registry := es.registry.insert 4 (mockPubKey 4) }
  let record ← replicateGen 8 genDeposit
  let first := (← range 0 9) * Governance.slotsPerTurn
  let mut now := es
  let mut seg := []
  for idx in List.range' first 8 do
    let entry ← genEntry now idx record.length
    now := entry.run config record now idx
    seg := seg ++ [(idx, entry)]
  pure { es, record, seg }

/-- The first `n` segments of the stream `seed` names. -/
def genSegments (seed n : Nat) : List GenSegment := (replicateGen n genSegment).run' seed

namespace GenSegment

/-- The bundles an honest party shows. -/
def bundles (g : GenSegment) : List MultiBundle :=
  segmentBundles hashBytes config g.record g.es g.seg

/-- The root before, as L1 holds it. -/
def before (g : GenSegment) : ByteArray := l1Root (commitExtendedState g.es)

/-- The true root after. -/
def after (g : GenSegment) : ByteArray :=
  l1Root (commitExtendedState (runList config g.record g.es g.seg))

/-- What L1 says of a claimed root. -/
def verdict (g : GenSegment) (post : ByteArray) (bundles : List MultiBundle := g.bundles) :
    Verdict :=
  refuteSegment hashBytes mockVerify table genDeploymentId g.record g.seg g.before post bundles

end GenSegment

/-- `e` with one byte changed. -/
def spoil (e : ByteArray) (i : Nat) : ByteArray := e.set! i (e.get! i ^^^ 1)

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "the true root is upheld and every other element refuted"
    , body := do
        let mut moved := 0
        let mut queued := 0
        let mut deposited := 0
        for g in genSegments 11 60 do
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
            let run (root : StateCommit) := advance hashBytes mockVerify table genDeploymentId
              g.record root (g.seg.take k) (g.bundles.take k)
            let some reached := run (wholeRoot g.before) | throw (IO.userError "no root")
            for claimed in [g.after, spoil g.after 9] do
              assertEq (repr (g.verdict claimed)).pretty
                (repr (refuteFrom hashBytes mockVerify table genDeploymentId g.record reached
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
