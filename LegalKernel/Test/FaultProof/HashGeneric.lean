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
        let _ : ∀ (d : Nat) (e : List (ByteArray × ByteArray)),
            smtRootListAux d e = smtRootListAuxWith hashBytes d e := fun _ _ => rfl
        let _ : ∀ (d : Nat) (o : List OpenedLeaf) (s : List ByteArray),
            multiWalk d o s = multiWalkWith hashBytes d o s := fun _ _ _ => rfl
        let _ : ∀ (d : Nat) (e : SmtEntries) (o : List OpenedLeaf),
            multiSiblings d e o = multiSiblingsWith hashBytes d e o := fun _ _ _ => rfl
        let _ : ∀ t : CellTag, smtCellKey t = smtCellKeyWith hashBytes t := fun _ => rfl
        let _ : ∀ (t : CellTag) (v : ByteArray), cellLeaf t v = cellLeafWith hashBytes t v :=
          fun _ _ => rfl
        let _ : ∀ es : ExtendedState, stateCellEntries es = stateCellEntriesWith hashBytes es :=
          fun _ => rfl
        let _ : ∀ (es : ExtendedState) (ts : List CellTag),
            openedOf es ts = openedOfWith hashBytes es ts := fun _ _ => rfl
        let _ : ∀ es : ExtendedState, commitExtendedState es = commitExtendedStateWith hashBytes es :=
          fun _ => rfl
        let _ : ∀ ts : List CellTag, frontierOf ts = frontierOfWith hashBytes ts := fun _ => rfl
        let _ : ∀ ts : List CellTag, pathSorted ts = pathSortedWith hashBytes ts := fun _ => rfl
        let _ : ∀ (d : Nat) (e : SmtEntries),
            smtRootPreimages d e = smtRootPreimagesWith hashBytes d e := fun _ _ => rfl
        let _ : ∀ d : Nat, emptyRootPreimages d = emptyRootPreimagesWith hashBytes d :=
          fun _ => rfl
        let _ : ∀ es₁ es₂ : ExtendedState,
            stateCommitSmtPreimages es₁ es₂ = stateCommitSmtPreimagesWith hashBytes es₁ es₂ :=
          fun _ _ => rfl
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
  , { name := "HP.4a: under a second hash the honest walk reaches that hash's root"
    , body := do
        let H := otherHash
        let opened := openedOfWith H base (cellsWith H)
        let entries := stateCellEntriesWith H base
        match multiWalkWith H smtDepth opened (multiSiblingsWith H smtDepth entries opened) with
        | some (root, []) =>
          assertEq (expected := (commitExtendedStateWith H base).toList) (actual := root.toList)
            "walk = root under H"
        | _ => throw <| IO.userError "the walk under H did not complete exactly"
    }
  , { name := "HP.4a: under a second hash the compressed wire round-trips and the verifier accepts"
    , body := do
        let H := otherHash
        let opened := openedOfWith H base (cellsWith H)
        let levels := multiGapLevels smtDepth opened
        let gaps := multiSiblingsWith H smtDepth (stateCellEntriesWith H base) opened
        let wire := buildMultiProofWith H levels gaps
        -- The wire is compressed: some gap is `H`'s canonical empty
        -- sub-tree, so the wire carries fewer siblings than gaps.
        assert (wire.siblings.size < gaps.length) "the wire under H is compressed"
        assertEq (expected := gaps.map ByteArray.toList)
          (actual := (expandMultiProofWith H levels wire).map ByteArray.toList)
          "expansion under H recovers the gaps"
        -- Negative control: expanding against `hashBytes`'s empty
        -- sub-trees does not.
        assert ((expandMultiProof levels wire).map ByteArray.toList
                  != gaps.map ByteArray.toList) "the hashBytes expansion differs"
        -- The verifier under H accepts the honest bundle under H and
        -- lands on the post-state's root under H.
        let st : SignedAction := ⟨.transfer 1 7 8 5, 7, 0, ByteArray.empty⟩
        let b := stepMultiBundleWith H base st
        assert (b.proof.siblings.size < (multiGapLevels smtDepth
          (openedOfWith H base (multiFrontierOfWith H st.action st.signer
            base.bridge.nextWdId))).length) "the step bundle is compressed"
        let post := productionApplyBudget base st 0
        match verifierPostRootMultiWith H (commitExtendedStateWith H base) st.action st.signer 0 b with
        | some r =>
          assertEq (expected := (commitExtendedStateWith H post).toList) (actual := r.toList)
            "verifier under H = the post-state root under H"
        | none => throw <| IO.userError "the verifier under H refused the honest bundle under H"
    }
  , { name := "HP.4a: proof-wire specialisations are definitional"
    , body := do
        let _ : ∀ (l : List Nat) (g : List ByteArray),
            buildMultiProof l g = buildMultiProofWith hashBytes l g := fun _ _ => rfl
        let _ : ∀ (l : List Nat) (p : SmtMultiProof),
            expandMultiProof l p = expandMultiProofWith hashBytes l p := fun _ _ => rfl
        let _ : ∀ (es : ExtendedState) (st : SignedAction),
            stepMultiBundle es st = stepMultiBundleWith hashBytes es st := fun _ _ => rfl
        let _ : ∀ (H : ByteArray → ByteArray) (levels : List Nat) (gaps : List ByteArray),
            gaps.length = levels.length →
            expandMultiProofWith H levels (buildMultiProofWith H levels gaps) = gaps :=
          @expandMultiProofWith_buildMultiProofWith
        let _ : ∀ (H : ByteArray → ByteArray) (levels : List Nat) (gaps : List ByteArray),
            (∀ g < levels.length, (gaps[g]!).size = 32) →
            (buildMultiProofWith H levels gaps).isWellFormedFor levels = true :=
          @isWellFormedFor_buildMultiProofWith
        pure ()
    }
  ]

end LegalKernel.Test.FaultProof.HashGeneric
