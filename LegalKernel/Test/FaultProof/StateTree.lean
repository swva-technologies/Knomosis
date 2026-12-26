-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.FaultProof.StateTree: the tree a runtime keeps, against
the root and the proofs recomputed from the whole state (Genesis Plan §15).
-/

import LegalKernel.FaultProof.TreeProof
import LegalKernel.FaultProof.WitnessAbi
import LegalKernel.Test.Framework
import LegalKernel.Test.Gen.Case

open LegalKernel
open LegalKernel.Authority (ExtendedState LedgerAction)
open LegalKernel.Bridge
open LegalKernel.FaultProof
open LegalKernel.Runtime (hashBytes)
open LegalKernel.Test
open LegalKernel.Test.Gen

namespace LegalKernel.Test.FaultProof.StateTree

/-- Every key and hash a tree stores, in order. -/
private def shape : SmtTree → List ByteArray
  | .empty      => []
  | .leaf k h   => [k, h]
  | .node h l r => h :: (shape l ++ shape r)

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "stepping the tree gives the post-state's tree, for every action kind"
    , body := do
        let cases := genCases 5150 600
        assertThat (liveActionTags.all fun k => cases.any (·.st.action.tag == k))
          "the corpus reaches every live action kind"
        for c in cases do
          let post := stepFunction c.es c.st c.idx
          let tree := stepTree hashBytes c.es post c.st (stateTree hashBytes c.es)
          assertThat (tree.hash hashBytes == commitExtendedState post)
            s!"kind {c.st.action.tag}: the incremental root is the published one"
          assertThat (shape tree == shape (stateTree hashBytes post))
            s!"kind {c.st.action.tag}: and so is every subtree"
          assertThat ((stepAbi (stepBundle hashBytes c.es (stateTree hashBytes c.es) c.st)).encode ==
              (stepAbi (stepMultiBundle c.es c.st)).encode)
            s!"kind {c.st.action.tag}: and the proof of its cells"
    }
  , { name := "clearing the last cell of a pair leaves the other's leaf"
    , body := do
        let k₁ := hashBytes (ByteArray.mk #[1])
        let k₂ := hashBytes (ByteArray.mk #[2])
        let v := ByteArray.mk #[7]
        let one := SmtTree.empty.set hashBytes k₁ (some v) smtDepth
        let two := one.set hashBytes k₂ (some v) smtDepth
        assertThat (two.hash hashBytes != one.hash hashBytes) "the second entry moves the root"
        assertThat (shape (two.set hashBytes k₂ none smtDepth) == shape one)
          "clearing it restores the tree"
    }
  , { name := "the tree's proof opens the neighbours that the whole state's does"
    , body := do
        let mut shown := 0
        for c in genCases 77 200 do
          let bundle := stepBundle hashBytes c.es (stateTree hashBytes c.es) c.st
          shown := shown + bundle.proof.witnesses.length
        assertThat (shown > 200) s!"only {shown} neighbours"
        let _ : ∀ {H : ByteArray → ByteArray} (_ : Hash32 H) (es : ExtendedState) (st : LedgerAction),
            KeyInjectiveOn H (stateCellTags es) →
              stepBundle H es (stateTree H es) st = stepMultiBundleWith H es st :=
          @stepBundle_stateTree
    }
  ]

end LegalKernel.Test.FaultProof.StateTree
