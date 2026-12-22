-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.FaultProof.Terminate — the openings-only verifier
against the sequencer's fold.

`verifierPostRootMulti` holds a pre-root and a bundle; `stepMultiBundle`
holds the state.  The property that matters is that they AGREE on the
honest bundle — otherwise an honest sequencer's bundle would not
verify, which is the failure the whole workstream exists to remove —
and that the verifier refuses every dishonest one.

The negative cases are the point.  A verifier that agreed on the honest
bundle and accepted everything else would pass the first test and be
worthless: it would let a responder fold to a root of their choosing.
-/

import LegalKernel.FaultProof.CellStore
import LegalKernel.FaultProof.Terminate
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.Runtime (hashBytes)
open LegalKernel.Bridge (Hash32 CollisionFreeOn)
open LegalKernel.FaultProof
open LegalKernel.Authority
open LegalKernel.Test

namespace LegalKernel.Test.FaultProof.Terminate

/-- A populated two-resource state with a policy whose free tier
    actually admits a consume.  The same base the cross-stack
    write-bundle goldens use, for the same reason: over an empty one
    the interesting variants no-op and every check passes vacuously. -/
def base : ExtendedState :=
  let st : LegalKernel.State :=
    { balances :=
        ((∅ : Std.TreeMap ResourceId BalanceMap compare).insert 1
           ((((∅ : BalanceMap).insert 7 100).insert 8 40).insert 9 25)).insert 2
           ((∅ : BalanceMap).insert 9 60) }
  { base          := st
  , nonces        := { next := (∅ : Std.TreeMap ActorId Nonce compare).insert 7 3 }
  , registry      := (∅ : KeyRegistry).insert 7 (ByteArray.mk #[1, 2, 3])
  , bridge        := { LegalKernel.Bridge.BridgeState.empty with nextWdId := 5 }
  , epochBudgets  := (∅ : EpochBudgetState).insert 7
                       { lastSeenEpoch := 2, budgetBalance := 50 }
  , budgetPolicy  := .bounded 100 1 2 0 }

/-- Sign an action as actor 7. -/
def sign (a : Authority.Action) : SignedAction :=
  { action := a, signer := 7, nonce := 3, sig := ByteArray.empty }

/-- The probe set.  Every distinct SHAPE the verifier has to handle,
    not every variant: the two-cell chain and its coinciding case, the
    failing precondition, the state-keyed cell, the duplicate
    epoch-budget cell, the two-resource swap, and each of the
    action-field-derived cells. -/
def probes : List (String × Authority.Action) :=
  [ ("transfer",            .transfer 1 7 8 30)
    -- Two writes at the SAME cell: the second opening is against the
    -- root the first produced, and both must land the same value.
  , ("selfTransfer",        .transfer 1 7 7 30)
  , ("mint",                .mint 1 8 5)
  , ("burn",                .burn 1 8 5)
    -- The precondition FAILS, so `step_impl` is the identity on the
    -- balances and the fold still has to reach the published root.
  , ("burnNoop",            .burn 1 8 999999)
  , ("reward",              .reward 1 8 5)
  , ("freezeResource",      .freezeResource 1)
  , ("withdraw",            .withdraw 1 7 5 LegalKernel.Bridge.EthAddress.zero)
  , ("deposit",             .deposit 1 8 5 3)
  , ("depositWithFee",      .depositWithFee 1 8 9 5 2 3 4 1)
    -- The recipient IS the signer, so the epoch-budget cell appears
    -- twice in the write set.
  , ("depositWithFeeSelf",  .depositWithFee 1 7 9 5 2 3 5 1)
  , ("topUpActionBudget",   .topUpActionBudget 1 10 4 9)
    -- The delegated form's `recipient ≠ payer` conjunct FAILS.
  , ("topUpActionBudgetForSelf", .topUpActionBudgetFor 7 1 10 4 9)
  , ("topUpActionBudgetFor", .topUpActionBudgetFor 8 1 10 4 9)
    -- The chain runs pool-first while the write set leads with the
    -- claimant: the two orders are opposite, and a verifier that
    -- confused them computes the mirror of the law.
  , ("claimBudgetRefund",   .claimBudgetRefund 1 2 3 9)
  , ("registerIdentity",    .registerIdentity 8 (ByteArray.mk (Array.replicate 33 2)))
  , ("replaceKey",          .replaceKey 8 (ByteArray.mk (Array.replicate 33 3)))
  , ("declareLocalPolicy",  .declareLocalPolicy Authority.LocalPolicy.empty)
  , ("revokeLocalPolicy",   .revokeLocalPolicy) ]

/-- Run the verifier on the honest bundle for one probe. -/
def runProbe (a : Authority.Action) : Option StateCommit :=
  stepMultiPostRoot base (sign a) 0

/-- Tests over the honest bundle.

    The chained verifier these once drove — one opening per WRITE
    against a RUNNING root — is retired on all three stacks; the cases
    that were about the CHAIN (order is consensus, an opening goes
    stale) went with it, and the cases that are about ADJUDICATION are
    here, restated against the multiproof.  The multiproof's own
    refusals live in `multiTests` below. -/
def coreTests : List TestCase :=
  [ { name := "the verifier reaches the published post-root on every probe"
    , body := do
        -- The target is computed from the state the step produces,
        -- independently of anything the fold does.
        for (name, a) in probes do
          let st := sign a
          let expected := commitExtendedState (stepFunction base st 0)
          assertEq (expected := some expected.toList)
            (actual := (runProbe a).map ByteArray.toList)
            s!"{name}: the verifier must reach the published post-root"
    }
  , { name := "the verifier reaches the published post-root across an epoch boundary"
    , body := do
        -- Epochs of two entries: index 4 opens one, 3 and 5 do not.  The
        -- boundary step writes the policy cell and prices the action in
        -- the new epoch, so both cells must follow the advance.
        let ticking : ExtendedState := { base with budgetPolicy := .bounded 100 1 2 2 }
        for idx in [3, 4, 5] do
          for (name, a) in probes do
            let st := sign a
            let expected := commitExtendedState (stepFunction ticking st idx)
            assertEq (expected := some expected.toList)
              (actual := (stepMultiPostRoot ticking st idx).map ByteArray.toList)
              s!"{name} at index {idx}: the verifier must reach the published post-root"
    }
  , { name := "every probe MOVES the root"
    , body := do
        -- Without this the agreement above would be satisfied by a
        -- verifier that returned its input: every action advances the
        -- signer's nonce, so no probe's post-root is its pre-root —
        -- including the two whose LAW no-ops.
        for (name, a) in probes do
          let got := runProbe a
          if got = some (commitExtendedState base) then
            throw <| IO.userError s!"{name}: the fold left the root alone"
    }
  , { name := "the two bulk variants are refused"
    , body := do
        -- Not an adjudication outcome: their write set is the actor set
        -- at a resource, which an L1 holding only the pre-root cannot
        -- enumerate.  A multiproof does not make it enumerable, so the
        -- exclusion is unchanged.
        for a in [Authority.Action.distributeOthers 1 7 30,
                  Authority.Action.proportionalDilute 1 7 30] do
          assertEq (expected := true)
            (actual := (stepMultiPostRoot base (sign a) 0).isNone)
            "a bulk variant must be refused"
    }
  , { name := "the verifier's cell list is the complete one"
    , body := do
        -- Deriving from the proven counter reaches exactly
        -- `writeCellsAt`, so the frontier check is a check against
        -- COMPLETENESS rather than against a weaker static
        -- declaration.
        for (name, a) in probes do
          assertEq
            (expected := (a.writeCellsAt base 7).map (fun t => t.kindIndex))
            (actual := (verifierWriteCells a 7 base.bridge.nextWdId).map
                         (fun t => t.kindIndex))
            s!"{name}: the derived cell list must be the complete one"
    }
  , { name := "the honest bundle reads back the state"
    , body := do
        -- The bridge between `bundleValueAt` — a lookup over a
        -- SUBMITTED list — and `getCellValue`, which is what every
        -- `VerifierWrites` correctness theorem is stated against.
        for (name, a) in probes do
          let st := sign a
          let b := stepMultiBundle base st
          for t in multiFrontierOf hashBytes a 7 base.bridge.nextWdId do
            assertEq (expected := some (getCellValue base t).toList)
              (actual := (bundleValueAt b t).map ByteArray.toList)
              s!"{name}: the bundle must read back the state at every frontier cell"
    }
  , { name := "the honest bundle plans what the state plans"
    , body := do
        -- The reader congruence, value-level: the bundle's PARTIAL
        -- balance reader and the state's TOTAL one produce the same
        -- plan for every probe, because the cells a derivation reads
        -- are cells the frontier opens.
        for (name, a) in probes do
          let st := sign a
          let b := stepMultiBundle base st
          assertEq (expected := plannedBalances (stateBalanceReader base) a 7)
            (actual := plannedBalances (bundleBalanceReader b) a 7)
            s!"{name}: the bundle's plan must be the state's"
    }
  , { name := "the bundle reader is PARTIAL away from the frontier"
    , body := do
        -- The other half, and the one that makes the congruence's
        -- membership hypothesis load-bearing rather than decorative: a
        -- cell the frontier does not open reads back nothing, so an
        -- omitted opening cannot be passed off as a zero balance.
        let st := sign (.transfer 1 7 8 30)
        let b := stepMultiBundle base st
        assertEq (expected := none) (actual := bundleBalanceReader b 2 99)
          "an unopened balance cell must read as none, not as zero"
        assertEq (expected := some 0) (actual := stateBalanceReader base 2 99)
          "...while the state's reader defaults it, which is the difference"
    }
  , { name := "the derived value is the post-state's, at every frontier cell"
    , body := do
        -- The composition, value-level: for every probe and every cell
        -- the frontier opens, what the
        -- verifier DERIVES from the bundle's proven pre-values is what
        -- the step actually leaves in the cell.
        for (name, a) in probes do
          let st := sign a
          let b := stepMultiBundle base st
          let post := stepFunction base st 0
          match plannedBalances (stateBalanceReader base) a 7 with
          | none      => throw <| IO.userError s!"{name}: the plan aborted"
          | some plan =>
            for t in multiFrontierOf hashBytes a 7 base.bridge.nextWdId do
              assertEq (expected := some (getCellValue post t).toList)
                (actual := (derivedCellValue (bundleValueAt b)
                  (getCellValue base .budgetPolicy) a 7 0 plan t).map ByteArray.toList)
                s!"{name}: the derivation must reach the post-state at {repr t}"
    }
  , { name := "the honest merged fold lands on the published post-root"
    , body := do
        -- The headline, value-level: hand the verifier the PRE-state's
        -- wire and the POST-state's leaves and the single merged walk
        -- reaches `commitExtendedState` of the state the step
        -- produces.  Checked here on every probe; the theorem below is
        -- the same statement with its side conditions named.
        for (name, a) in probes do
          let st := sign a
          let ts := multiFrontierOf hashBytes a 7 base.bridge.nextWdId
          let post := stepFunction base st 0
          assertEq (expected := some (commitExtendedState post).toList)
            (actual := ((proveStateCells hashBytes base ts).root hashBytes false
              (openedOf hashBytes post ts)).map ByteArray.toList)
            s!"{name}: the fold must land on the published post-root"
    }
  , { name := "...and the same wire reproduces the PRE-root"
    , body := do
        -- One wire, two roots.  Without this the case above would be
        -- satisfied by a wire built from the post-state, which is not a
        -- wire any verifier holds.
        for (name, a) in probes do
          let ts := multiFrontierOf hashBytes a 7 base.bridge.nextWdId
          assertEq (expected := some (commitExtendedState base).toList)
            (actual := ((proveStateCells hashBytes base ts).root hashBytes true
              (openedOf hashBytes base ts)).map ByteArray.toList)
            s!"{name}: the same wire must reproduce the pre-root"
    }
  , { name := "API stability: soundness, completeness and refusal"
    , body := do
        let _sound : ∀ {H : ByteArray → ByteArray}, Hash32 H →
            ∀ (es : ExtendedState) (st : SignedAction) (idx : Nat) (b : MultiBundle)
              (r : StateCommit),
            StateCellsWellFormed es → ExtendedState.CanonicalBounds es →
            CollisionFreeOn (verifierPreimages H es st b) (cutHash H) →
            verifierPostRootMultiWith H (commitExtendedStateWith H es) st.action st.signer idx b
              = some r →
            r = commitExtendedStateWith H (stepFunction es st idx) :=
          @verifierPostRootMulti_sound
        let _complete : ∀ {H : ByteArray → ByteArray}, Hash32 H →
            ∀ (es : ExtendedState) (st : SignedAction) (idx : Nat),
            FaultProofAdjudicable st.action = true →
            StateCellsWellFormed es → ExtendedState.CanonicalBounds es →
            Encoding.Action.fieldsBounded st.action →
            CollisionFreeOn ((stepCells es st es.bridge.nextWdId).map cellKeyPreimage) H →
            verifierPostRootMultiWith H (commitExtendedStateWith H es) st.action st.signer idx
                (stepMultiBundleWith H es st)
              = some (commitExtendedStateWith H (stepFunction es st idx)) :=
          @verifierPostRootMulti_complete
        let _refuses : ∀ {H : ByteArray → ByteArray}, Hash32 H →
            ∀ (es : ExtendedState) (st : SignedAction) (idx : Nat) (b : MultiBundle),
            StateCellsWellFormed es → ExtendedState.CanonicalBounds es →
            Encoding.Action.fieldsBounded st.action →
            CollisionFreeOn (verifierPreimages H es st b) (cutHash H) →
            (verifierPostRootMultiWith H (commitExtendedStateWith H es) st.action st.signer idx b
                = none ↔
              FaultProofAdjudicable st.action = false ∨
                bundleShapeOk H (commitExtendedStateWith H es) st.action st.signer b = false) :=
          @verifierPostRootMulti_eq_none_iff
        pure ()
    }
  ]

/-! ## The multiproof verifier

These cases exercise what the multiproof makes newly possible and newly
refusable: an accepted permutation, a refused duplicate, a refused
short wire, a refused padding bit. -/

/-- The zero-gap wire — what `buildMultiProof` produces from no gaps
    at all.  Used by the cases the verifier refuses on the CELL SET,
    before it reads a byte of the wire, so what it carries is
    immaterial; built rather than written out so it stays whatever the
    builder produces. -/
def zeroGapWire : SmtMultiProof := buildMultiProof [] []

/-- Set bit `g` of a gap mask, LSB-first within each byte — the
    tamper the padding check exists to catch. -/
def setMaskBit (m : ByteArray) (g : Nat) : ByteArray :=
  if h : g / 8 < m.size then
    m.set (g / 8) ((m[g / 8]'h) ||| UInt8.ofNat (2 ^ (g % 8))) h
  else m

/-- The number of gaps an honest bundle's wire answers. -/
def probeGaps (a : Authority.Action) (p : SmtMultiProof) : Nat :=
  gapCount smtDepth
    (openedOf hashBytes base (multiFrontierOf hashBytes a 7 base.bridge.nextWdId) ++ p.witnessCells)

/-- Tests for the multiproof path. -/
def multiTests : List TestCase :=
  [ { name := "a permuted bundle yields the same root"
    , body := do
        -- The relaxation `pathSort` bought, at the verifier.  Every
        -- opening is against the SAME root, so order carries no
        -- information — and the chained fold's
        -- `test_reordered_bundle_reverts` becomes this.
        for (name, a) in probes do
          let st := sign a
          let honest := stepMultiBundle base st
          let flipped : MultiBundle := { honest with cells := honest.cells.reverse }
          assertEq
            (expected := (stepMultiPostRoot base st 0).map ByteArray.toList)
            (actual := (verifierPostRootMulti (commitExtendedState base) a st.signer 0
                          flipped).map ByteArray.toList)
            s!"{name}: reversing the bundle changed the root"
    }
  , { name := "the multiproof refuses a forged pre-value"
    , body := do
        -- The pre-side fold is what binds the submitted values to the
        -- published root.  Without it a responder could claim any
        -- pre-value and derive a post-root of their choosing.
        for (name, a) in probes do
          let st := sign a
          let honest := stepMultiBundle base st
          let forged : MultiBundle :=
            { honest with
                cells := match honest.cells with
                         | []            => []
                         | (t, v) :: rest => (t, v ++ ByteArray.mk #[0xFF]) :: rest }
          assertEq (expected := true)
            (actual := (verifierPostRootMulti (commitExtendedState base) a st.signer 0
                          forged).isNone)
            s!"{name}: a forged pre-value was accepted"
    }
  , { name := "a wire short by one sibling is refused, not padded"
    , body := do
        -- The sibling count follows from the opened keys, so a short
        -- wire is short rather than padded.
        for (name, a) in probes do
          let st := sign a
          let honest := stepMultiBundle base st
          if honest.proof.siblings.size == 0 then
            throw <| IO.userError s!"{name}: the honest wire carries no sibling to drop"
          let short : MultiBundle :=
            { honest with
                proof := { honest.proof with siblings := honest.proof.siblings.pop } }
          assertEq (expected := true)
            (actual := (verifierPostRootMulti (commitExtendedState base) a st.signer 0
                          short).isNone)
            s!"{name}: a short wire was accepted"
    }
  , { name := "a mask bit past the last gap is refused"
    , body := do
        -- The malleability slot the exact-shape check closes: a set
        -- bit in the final byte's padding would draw a sibling the
        -- walk never consumes, so two wires would encode one proof.
        for (name, a) in probes do
          let st := sign a
          let honest := stepMultiBundle base st
          let g := probeGaps a honest.proof
          -- Only probes whose gap count does not fill its last byte
          -- have a padding bit to set; the others have nothing to
          -- test and are skipped rather than asserted about.
          if g % 8 != 0 then
            let tampered : MultiBundle :=
              { honest with
                  proof := { honest.proof with gapMask := setMaskBit honest.proof.gapMask g } }
            assertEq (expected := true)
              (actual := (verifierPostRootMulti (commitExtendedState base) a st.signer 0
                            tampered).isNone)
              s!"{name}: a set padding bit was accepted"
    }
  , { name := "the frontier includes the policy cell"
    , body := do
        -- Every step may advance the epoch, so every step writes it.
        let f := multiFrontierOf hashBytes (.transfer 1 7 8 30) 7 0
        assertEq (expected := true)
          (actual := f.any (fun t => smtCellKey hashBytes t == smtCellKey hashBytes .budgetPolicy))
          "the policy cell is in the frontier"
        assertEq (expected := true) (actual := pathSorted hashBytes f)
          "and the frontier is still strictly sorted"
    }
  , { name := "a cell's pre-value is read by cell, not by occurrence"
    , body := do
        -- `preStateValueAt`'s first-occurrence rule existed because a
        -- later write's opening was against the RUNNING state.  With
        -- one opening per cell there is nothing to disambiguate, and
        -- the lookup says so directly.
        let b : MultiBundle :=
          { cells := [(.nonce 7, natCellValue 3), (.budgetPolicy, ByteArray.empty)]
          , proof := zeroGapWire }
        assertEq (expected := some (natCellValue 3).toList)
          (actual := (bundleValueAt b (.nonce 7)).map ByteArray.toList)
          "the opened cell reads back"
        assertEq (expected := (none : Option (List UInt8)))
          (actual := (bundleValueAt b (.nonce 8)).map ByteArray.toList)
          "an unopened cell reads nothing, rather than a default"
    }
  , { name := "a non-adjudicable action is refused before any work"
    , body := do
        let b : MultiBundle := { cells := [], proof := zeroGapWire }
        assertEq (expected := true)
          (actual := (verifierPostRootMulti (ByteArray.mk #[]) 
                        (.distributeOthers 1 7 30) 7 0 b).isNone)
          "distributeOthers is refused"
        assertEq (expected := true)
          (actual := (verifierPostRootMulti (ByteArray.mk #[])
                        (.proportionalDilute 1 7 30) 7 0 b).isNone)
          "proportionalDilute is refused"
    }
  , { name := "a bundle whose cells are not the step's is refused"
    , body := do
        -- The shape check, at the verifier rather than in isolation.
        -- Order is free; content is not.
        let b : MultiBundle := { cells := [(.nonce 7, natCellValue 3)], proof := zeroGapWire }
        assertEq (expected := true)
          (actual := (verifierPostRootMulti (ByteArray.mk #[])
                        (.transfer 1 7 8 30) 7 0 b).isNone)
          "a bundle missing the balance and policy cells is refused"
    }
  ]

/-! ## The hypotheses of soundness are needed

`verifierPostRootMulti_sound` assumes a collision-free hash and a state
whose cell keys and values fit their encodings.  Each case drops one and
shows a bundle the verifier accepts at a root that is not the
post-state's.  An action the log cannot carry needs no hypothesis: the
width gate makes it a no-op. -/

/-- Accepted, at a root that is not the post-state's. -/
def steered (H : ByteArray → ByteArray) (es : ExtendedState) (st : SignedAction)
    (b : MultiBundle) : Bool :=
  match verifierPostRootMultiWith H (commitExtendedStateWith H es) st.action st.signer 0 b with
  | some r => r != commitExtendedStateWith H (stepFunction es st 0)
  | none   => false

/-- The honest bundle of `es` with cell `t`'s value replaced. -/
def claiming (H : ByteArray → ByteArray) (es : ExtendedState) (st : SignedAction) (t : CellTag)
    (v : ByteArray) : MultiBundle :=
  let b := stepMultiBundleWith H es st
  { b with cells := b.cells.map fun c => if c.1 == t then (t, v) else c }

/-- Two deposit ids that agree modulo `2 ^ 256`, the width of a cell
    key. -/
def narrowId : Nat := 9
@[inherit_doc narrowId] def wideId : Nat := 2 ^ 256 + narrowId

/-- `base` with one consumed deposit. -/
def withDeposit (d : Nat) : ExtendedState :=
  { base with bridge := { base.bridge with
      consumed := base.bridge.consumed.insert d
        { resource := 1, userAmount := 5, poolAmount := 0, budgetGrant := 0 } } }

/-- Tests for the necessity of each hypothesis. -/
def necessityTests : List TestCase :=
  [ { name := "a colliding hash steers the root"
    , body := do
        -- `H` gives actor 7's balance of 100 and a false one of 90 the
        -- same digest, so the bundle can claim either.
        let enc (n : Nat) := ByteArray.mk (Encoding.encodeAmount n).toArray
        let H := fun x => hashBytes (if x == enc 90 then enc 100 else x)
        let st := sign (.transfer 1 7 8 30)
        assert (!steered H base st (stepMultiBundleWith H base st)) "the honest bundle is right"
        assert (steered H base st (claiming H base st (.balance 1 7) (enc 90)))
          "the false balance is accepted"
    }
  , { name := "an action wider than a cell key steers nothing"
    , body := do
        -- The deposit id aliases one the state has consumed.
        let es := withDeposit narrowId
        let st := sign (.deposit 1 8 5 wideId)
        assert (!decide (Encoding.Action.fieldsBounded st.action)) "the action is too wide"
        let b := claiming hashBytes es st (.bridgeConsumed wideId)
          (getCellValue es (.bridgeConsumed narrowId))
        assertEq (expected := some (commitExtendedState es))
          (actual := verifierPostRootMulti (commitExtendedState es) st.action st.signer 0 b)
          "the aliased record opens, and the step is a no-op"
        assert (!steered hashBytes es st b) "so is the published one"
    }
  , { name := "a state key wider than its word steers the root"
    , body := do
        let es := withDeposit wideId
        let st := sign (.deposit 1 8 5 narrowId)
        assert (steered hashBytes es st (claiming hashBytes es st (.bridgeConsumed narrowId)
          (getCellValue es (.bridgeConsumed wideId)))) "the aliased record is accepted"
    }
  , { name := "a balance wider than its head steers the root"
    , body := do
        -- The cell encodes the balance modulo `2 ^ 256`, so the honest
        -- bundle itself reads 5 and the transfer looks unfunded.
        let es : ExtendedState := { base with base := setBalance base.base 1 7 (2 ^ 256 + 5) }
        let st := sign (.transfer 1 7 8 30)
        assert (steered hashBytes es st (stepMultiBundle es st)) "the no-op is accepted"
    }
  ]

/-- Tests. -/
def tests : List TestCase := coreTests ++ multiTests ++ necessityTests

end LegalKernel.Test.FaultProof.Terminate
