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
the root recomputed from the whole state (Genesis Plan §15).
-/

import LegalKernel.FaultProof.StateTree
import LegalKernel.Test.Framework
import LegalKernel.Test.Gen.Case

open LegalKernel
open LegalKernel.FaultProof
open LegalKernel.Runtime (hashBytes)
open LegalKernel.Test
open LegalKernel.Test.Gen

namespace LegalKernel.Test.FaultProof.StateTree

/-- Every key and hash a tree holds, in order. -/
private def shape : SmtTree → List ByteArray
  | .empty      => []
  | .leaf k h   => [k, h]
  | .node h l r => h :: (shape l ++ shape r)

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "stepping the tree gives the post-state's tree, for every action kind"
    , body := do
        let cases := genCases 5150 600
        assert (liveActionTags.all fun k => cases.any (·.st.action.tag == k))
          "the corpus reaches every live action kind"
        for c in cases do
          let post := stepFunction c.es c.st c.idx
          let tree := stepTree hashBytes c.es post c.st (stateTree hashBytes c.es)
          assert (tree.hash == commitExtendedState post)
            s!"kind {c.st.action.tag}: the incremental root is the published one"
          assert (shape tree == shape (stateTree hashBytes post))
            s!"kind {c.st.action.tag}: and so is every subtree"
    }
  , { name := "clearing the last cell of a pair leaves the other's leaf"
    , body := do
        let k₁ := hashBytes (ByteArray.mk #[1])
        let k₂ := hashBytes (ByteArray.mk #[2])
        let v := ByteArray.mk #[7]
        let one := SmtTree.empty.set hashBytes k₁ (some v) smtDepth
        let two := one.set hashBytes k₂ (some v) smtDepth
        assert (two.hash != one.hash) "the second entry moves the root"
        assert (shape (two.set hashBytes k₂ none smtDepth) == shape one)
          "clearing it restores the tree"
    }
  ]

end LegalKernel.Test.FaultProof.StateTree
