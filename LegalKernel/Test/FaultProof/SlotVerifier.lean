-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


/-
LegalKernel.Test.FaultProof.SlotVerifier: the verdict on a slot against
the runtime, on generated steps and spoiled bytes (Genesis Plan §15B;
remediation plan AD.2c, AD.4).
-/

import LegalKernel.FaultProof.SlotVerifier
import LegalKernel.Test.Framework
import LegalKernel.Test.Gen.Case
import LegalKernel.Test.Gen.Wire

namespace LegalKernel.Test.FaultProof.SlotVerifier

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.FaultProof
open LegalKernel.Runtime
open LegalKernel.Test
open LegalKernel.Test.Gen
open LegalKernel.Test.MockCrypto

/-- The generated deployment, taking only what a dispute can settle. -/
def table : PolicyTable := { genTable with faultProofOnly := true }

/-- Its runtime. -/
def config : RuntimeConfig := 
  { verify := mockVerify, policy := table.toPolicy, deploymentId := genDeploymentId }

/-- The verdict on a row of slots. -/
def verdict (es : ExtendedState) (idx : Nat) (slots : List Stream) (b : MultiBundle) :
    Option StateCommit :=
  slotPostRoot hashBytes mockVerify table genDeploymentId (commitExtendedState es) idx slots b

/-- The honest bundle reaches the root of what the ledger does. -/
def settles (es : ExtendedState) (idx : Nat) (slots : List Stream) : Bool :=
  verdict es idx slots (slotBundle hashBytes es slots)
    == some (commitExtendedState (slotStep config es idx slots))

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "a posted step gets the runtime's root"
    , body := do
        let mut moved := 0
        let mut still := 0
        for c in genCases 31 400 do
          let p := { projectSigned c.st with sig := mockSign ByteArray.empty ByteArray.empty }
          let slots := toSlots p.encode
          assert (settles c.es c.idx slots) s!"kind {p.action.tag}, signer {p.signer}"
          match runtimeStep config c.es c.idx (expandProjection c.es p) with
          | .ok es' =>
            assertEq (commitExtendedState es')
              (commitExtendedState (slotStep config c.es c.idx slots)) "the ledger ran it"
            moved := moved + 1
          | .error _ => still := still + 1
        assert (moved ≥ 50 && still ≥ 50) s!"{moved} run, {still} refused"
    }
  , { name := "spoiled bytes get a root, and leave the state alone"
    , body := do
        let some c := (genCases 5 1).head? | throw (IO.userError "no case")
        let windows := (liveActionTags.flatMapM fun k => replicateGen 6 (wireWindow k)).run' 17
        for els in windows do
          let slots := slotsOfElements els
          assert (settles c.es c.idx slots) "a verdict"
          if (headResult postedCodec slots).isNone then
            assertEq (some (commitExtendedState c.es))
              (verdict c.es c.idx slots ⟨[], ⟨[], .empty, #[]⟩⟩) "no cells needed"
    }
  , { name := "a bundle that leaves a cell out gets no verdict"
    , body := do
        for c in (genCases 7 60).filter (FaultProofAdjudicable ·.st.action) do
          let p := { projectSigned c.st with sig := mockSign ByteArray.empty ByteArray.empty }
          let slots := toSlots p.encode
          if (headResult postedCodec slots).isSome then
            let b := slotBundle hashBytes c.es slots
            assert ((verdict c.es c.idx slots { b with cells := b.cells.drop 1 }).isNone)
              s!"kind {p.action.tag}"
    }
  , { name := "API stability: the two theorems about a slot"
    , body := do
        let _ : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ (cfg : RuntimeConfig)
            (T : PolicyTable), cfg.policy = T.toPolicy → T.faultProofOnly = true →
            ∀ (es : ExtendedState) (idx : Nat) (slots : List Stream) (b : MultiBundle)
            (r : StateCommit), StateCellsWellFormed es → ExtendedState.CanonicalBounds es →
            CollisionFreeOn (slotPreimages H es slots b) (cutHash H) →
            slotPostRoot H cfg.verify T cfg.deploymentId (commitExtendedStateWith H es) idx
              slots b = some r →
            r = commitExtendedStateWith H (slotStep cfg es idx slots) :=
          osp_adjudicates_runtimeStep
        let _ : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ (cfg : RuntimeConfig)
            (T : PolicyTable), cfg.policy = T.toPolicy → T.faultProofOnly = true →
            ∀ (es : ExtendedState) (idx : Nat) (slots : List Stream),
            StateCellsWellFormed es → ExtendedState.CanonicalBounds es →
            CollisionFreeOn (slotKeyPreimages es slots) H →
            slotPostRoot H cfg.verify T cfg.deploymentId (commitExtendedStateWith H es) idx
              slots (slotBundle H es slots)
              = some (commitExtendedStateWith H (slotStep cfg es idx slots)) :=
          slot_step_total
        pure ()
    }
  ]

end LegalKernel.Test.FaultProof.SlotVerifier
