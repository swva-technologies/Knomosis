-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.FaultProof.CellStore
import LegalKernel.FaultProof.Terminate
import LegalKernel.Test.Framework

/-!
LegalKernel.Test.FaultProof.HashGeneric — the hash-generic SMT layer
(remediation plan HP.4a, Genesis Plan §12).

The tree, the frontier and the verifier are defined over an explicit
`H : ByteArray → ByteArray`.  This suite checks that they use it: under
a second 32-byte hash the state root changes, the honest proof still
reaches that hash's root and opens no other tree, and the verifier over
it accepts the honest bundle.  A definition that called `hashBytes`
somewhere inside would mix two hashes and fail.
-/

open LegalKernel
open LegalKernel.FaultProof
open LegalKernel.Authority
open LegalKernel.Runtime
open LegalKernel.Test

namespace LegalKernel.Test.FaultProof.HashGeneric

/-- A second 32-byte hash: `hashBytes` of a domain-separated input. -/
def otherHash (b : ByteArray) : ByteArray := hashBytes (ByteArray.mk #[0x48, 0x34] ++ b)

/-- A state with live entries on one resource. -/
def base : ExtendedState :=
  let st : LegalKernel.State :=
    { balances := (∅ : Std.TreeMap ResourceId BalanceMap compare).insert 1
                    ((((∅ : BalanceMap).insert 7 100).insert 8 40).insert 10 5) }
  { ExtendedState.empty with base := st }

/-- Cells including an absent one (`balance 1 9`) and leaving one out
    (`balance 1 10`), in `H`'s path order. -/
def cellsWith (H : ByteArray → ByteArray) : List CellTag :=
  frontierOf H [.balance 1 7, .balance 1 8, .balance 1 9, .nonce 7]

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "a second hash gives a different root"
    , body := do
        assertThat ((commitExtendedStateWith otherHash base).toList
                  != (commitExtendedState base).toList) "the root depends on H"
        assertThat ((smtCellKey otherHash (.balance 1 7)).toList
                  != (smtCellKey hashBytes (.balance 1 7)).toList) "the keys depend on H"
    }
  , { name := "under a second hash the honest proof reaches that hash's root"
    , body := do
        let H := otherHash
        let ts := cellsWith H
        let p := proveStateCells H base ts
        assertEq (expected := some (commitExtendedStateWith H base).toList)
          (actual := (p.root H true (openedOf H base ts)).map ByteArray.toList)
          "walk = root under H"
        -- Negative control: the proof is `H`'s and nothing else's.
        assertThat (p.root hashBytes true (openedOf hashBytes base ts) != some (commitExtendedState base))
          "it does not open the tree of hashBytes"
    }
  , { name := "under a second hash the verifier accepts the honest bundle"
    , body := do
        let H := otherHash
        let st : SignedAction := ⟨.transfer 1 7 8 5, 7, 0, ByteArray.empty, {}⟩
        let b := stepMultiBundleWith H base st
        let post := productionApplyBudget base st 0
        assertEq (expected := some (commitExtendedStateWith H post).toList)
          (actual := (verifierPostRootMultiWith H (commitExtendedStateWith H base) st 0
            b).map ByteArray.toList)
          "verifier under H = the post-state root under H"
    }
  ]

end LegalKernel.Test.FaultProof.HashGeneric
