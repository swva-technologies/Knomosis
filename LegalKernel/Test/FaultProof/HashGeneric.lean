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

Every definition the verifier-soundness work rests on exists over an
explicit `H : ByteArray → ByteArray`, and the `hashBytes` names are
those definitions at `H := hashBytes`, by `rfl`.  This suite pins both
halves:

* the specialisations are definitional (term-level `rfl` pins, so a
  later edit that makes one a separate definition fails to elaborate);
* the layer is genuinely parametric: under a second 32-byte hash the
  state root changes, yet the merged walk over that hash's honest
  gaps still reaches that hash's root, the wire compressed against
  that hash's empty sub-trees expands back under it, and the verifier
  over it accepts the honest compressed bundle.  A definition that still called
  `hashBytes` somewhere inside would break the second check, since its
  walk and root would mix two hashes.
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
                    (((∅ : BalanceMap).insert 7 100).insert 8 40) }
  { ExtendedState.empty with base := st }

/-- Cells including an absent one (`balance 1 9`), in `H`'s path order. -/
def cellsWith (H : ByteArray → ByteArray) : List CellTag :=
  frontierOfWith H [.balance 1 7, .balance 1 8, .balance 1 9, .nonce 7]

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "HP.4a: the hashBytes names are the generic definitions at hashBytes, by rfl"
    , body := do
        let _ : ∀ t : CellTag, smtCellKey t = smtCellKeyWith hashBytes t := fun _ => rfl
        let _ : ∀ (t : CellTag) (v : ByteArray), openedAt t v = openedAtWith hashBytes t v :=
          fun _ _ => rfl
        let _ : ∀ es : ExtendedState, stateCellEntries es = stateCellEntriesWith hashBytes es :=
          fun _ => rfl
        let _ : ∀ (es : ExtendedState) (ts : List CellTag),
            openedOf es ts = openedOfWith hashBytes es ts := fun _ _ => rfl
        let _ : ∀ (es : ExtendedState) (ts : List CellTag),
            proveStateCells es ts = proveStateCellsWith hashBytes es ts := fun _ _ => rfl
        let _ : ∀ es : ExtendedState, commitExtendedState es = commitExtendedStateWith hashBytes es :=
          fun _ => rfl
        let _ : ∀ ts : List CellTag, frontierOf ts = frontierOfWith hashBytes ts := fun _ => rfl
        let _ : ∀ ts : List CellTag, pathSorted ts = pathSortedWith hashBytes ts := fun _ => rfl
        let _ : ∀ es₁ es₂ : ExtendedState,
            stateCommitSmtPreimages es₁ es₂ = stateCommitSmtPreimagesWith hashBytes es₁ es₂ :=
          fun _ _ => rfl
        let _ : ∀ (es : ExtendedState) (st : SignedAction),
            stepMultiBundle es st = stepMultiBundleWith hashBytes es st := fun _ _ => rfl
        let _ : ∀ (pre : StateCommit) (a : Action) (s : ActorId) (i : Nat) (b : MultiBundle),
            verifierPostRootMulti pre a s i b = verifierPostRootMultiWith hashBytes pre a s i b :=
          fun _ _ _ _ _ => rfl
        pure ()
    }
  , { name := "HP.4a: compiled specialisations agree with the generic definitions"
    , body := do
        assertEq (expected := (commitExtendedStateWith hashBytes base).toList)
          (actual := (commitExtendedState base).toList) "root"
        assertEq (expected := (stateCellEntriesWith hashBytes base).length)
          (actual := (stateCellEntries base).length) "entries"
        assertEq (expected := (cellsWith hashBytes).map (fun t => (smtCellKey t).toList))
          (actual := (cellsWith hashBytes).map (fun t => (smtCellKeyWith hashBytes t).toList))
          "keys"
    }
  , { name := "HP.4a: a second hash gives a different root"
    , body := do
        assert ((commitExtendedStateWith otherHash base).toList
                  != (commitExtendedState base).toList) "the root depends on H"
        assert ((smtCellKeyWith otherHash (.balance 1 7)).toList
                  != (smtCellKey (.balance 1 7)).toList) "the keys depend on H"
    }
  , { name := "HP.4a: under a second hash the honest proof reaches that hash's root"
    , body := do
        let H := otherHash
        let ts := cellsWith H
        let p := proveStateCellsWith H base ts
        assertEq (expected := some (commitExtendedStateWith H base).toList)
          (actual := (p.root H true (openedOfWith H base ts)).map ByteArray.toList)
          "walk = root under H"
        -- Negative control: the proof is `H`'s and nothing else's.
        assert (p.root hashBytes true (openedOf base ts) != some (commitExtendedState base))
          "it does not open the tree of hashBytes"
    }
  , { name := "HP.4a: under a second hash the verifier accepts the honest bundle"
    , body := do
        let H := otherHash
        let st : SignedAction := ⟨.transfer 1 7 8 5, 7, 0, ByteArray.empty⟩
        let b := stepMultiBundleWith H base st
        let post := productionApplyBudget base st 0
        assertEq (expected := some (commitExtendedStateWith H post).toList)
          (actual := (verifierPostRootMultiWith H (commitExtendedStateWith H base) st.action
            st.signer 0 b).map ByteArray.toList)
          "verifier under H = the post-state root under H"
    }
  ]

end LegalKernel.Test.FaultProof.HashGeneric
