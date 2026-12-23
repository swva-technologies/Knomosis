-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.FaultProof.VerifierAdmission — the verifier's admission
check against the runtime's verdict on generated steps (Genesis Plan
§15B; remediation plan AD.2a, AD.2b).
-/

import LegalKernel.FaultProof.VerifierAdmission
import LegalKernel.Test.Framework
import LegalKernel.Test.Gen.Case

namespace LegalKernel.Test.FaultProof.VerifierAdmission

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.FaultProof
open LegalKernel.Test
open LegalKernel.Test.Gen
open LegalKernel.Test.MockCrypto

/-- The check on a case, from a reader. -/
def check (c : GenCase) (read : CellValueReader) : Bool :=
  verifierAdmissible mockVerify genTable genDeploymentId read c.st c.idx

/-- The reader that opens exactly the cells `ts` of the case's pre-state. -/
def opens (c : GenCase) (ts : List CellTag) : CellValueReader :=
  fun t => if t ∈ ts then some (getCellValue c.es t) else none

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "the opened cells decide admission as the runtime does"
    , body := do
        let cases := (genCases 20261223 2000).filter (FaultProofAdjudicable ·.st.action)
        let mut verdicts : List StepVerdict := []
        for c in cases do
          let cells := admissionCells c.st.action c.st.signer
          assertEq (expected := c.verdict == .accepted) (actual := check c (opens c cells))
            s!"kind {c.st.action.tag}, signer {c.st.signer}"
          verdicts := c.verdict :: verdicts
        for v in [StepVerdict.accepted, .notAdmissible, .budgetRejected] do
          assert (verdicts.contains v) s!"the cases reach {repr v}"
    }
  , { name := "a cell left out admits nothing"
    , body := do
        for c in (genCases 7 300).filter (FaultProofAdjudicable ·.st.action) do
          let cells := (admissionCells c.st.action c.st.signer).eraseDups
          for t in cells do
            assert (!check c (opens c (cells.erase t))) s!"without {repr t}"
    }
  , { name := "a bulk action is never admitted"
    , body := do
        for c in (genCases 11 600).filter (!FaultProofAdjudicable ·.st.action) do
          assert (!check c fun t => some (getCellValue c.es t)) s!"kind {c.st.action.tag}"
    }
  , { name := "API stability: verifierAdmissible_iff"
    , body := do
        let _ : ∀ {H : ByteArray → ByteArray}, Hash32 H →
            ∀ (verify : PublicKey → ByteArray → Signature → Bool) (T : PolicyTable)
            (d : ByteArray) (es : ExtendedState) (st : SignedAction) (idx : Nat)
            (b : MultiBundle),
            StateCellsWellFormed es → ExtendedState.CanonicalBounds es →
            CollisionFreeOn (verifierPreimages H es st b) (cutHash H) →
            FaultProofAdjudicable st.action = true →
            bundleShapeOk H (commitExtendedStateWith H es) st.action st.signer b = true →
            (verifierAdmissible verify T d (bundleValueAt b) st idx = true ↔
              BridgeAdmissibleWith verify T.toPolicy d es st ∧ stepGatesAdmit es st idx = true) :=
          verifierAdmissible_iff
        pure ()
    }
  ]

end LegalKernel.Test.FaultProof.VerifierAdmission
