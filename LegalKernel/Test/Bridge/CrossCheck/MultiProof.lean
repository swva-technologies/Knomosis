-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.CrossCheck.MultiProof: the multiproof wire,
pinned across the stacks.

Each probe is a real `ExtendedState`, a frontier of its cells, the wire
Lean builds from it, and both roots that wire serves: the pre-state's,
which the L1 checks its input against, and the post-state's, which is the
answer.  The Solidity consumer folds the same bytes and must reach the
same two values.

The probes are chosen for what they discriminate:

  * `single`: one cell, so no merge;
  * `pair`, `triple`: merges at two different depths;
  * `absent`: a cell the state does not hold, which the step writes;
  * `wide`: seven cells across five kinds, and a present balance swept to
    zero, so a leaf leaves the tree;
  * `allOpened`: every live cell of a small state, so no sibling is sent;
  * `loneLeaf`: an absent cell in a tree of one leaf, so the wire names
    that leaf as a witness;
  * `firstCell`: the first write to an empty tree.

The refusals are wires that reach the published root and must still be
rejected: each hides a live leaf behind an absent claim, which only the
strict walk catches.
-/

import LegalKernel.FaultProof.MultiProof
import LegalKernel.FaultProof.CellStore
import LegalKernel.Test.Bridge.CrossCheck.Framework
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.Runtime (hashBytes)
open LegalKernel.FaultProof
open LegalKernel.Authority
open LegalKernel.Test
open LegalKernel.Test.Bridge.CrossCheck

namespace LegalKernel.Test.Bridge.CrossCheck.MultiProof

/-- The fixture this suite owns. -/
def fixtureName : String := "smt_multi_proof.json"

/-- The state the probes open against: at least one live entry in
    every keyed sub-state and every singleton off its canonical absent
    value, plus enough spare balances that a small frontier leaves a
    substantial sibling set behind.

    Both halves matter.  Every kind live is what makes the corpus
    exercise the leaf of each of the fifteen value shapes; the spare
    balances are what make the *mask* non-trivial.  A state whose only
    live cells are the ones a probe opens produces an all-zero gap mask
    and an empty sibling list, so the "draw this sibling from the wire"
    branch never runs — the first draft of this corpus was exactly that
    sparse and one of its five probes carried zero siblings. -/
def rich : ExtendedState :=
  let st : LegalKernel.State :=
    { balances :=
        ((∅ : Std.TreeMap ResourceId BalanceMap compare).insert 1
            (((((∅ : BalanceMap).insert 7 100).insert 8 40).insert 12 7).insert 33 9
              |>.insert 250 1)).insert 2
            (((∅ : BalanceMap).insert 7 5).insert 91 2) }
  { base          := st
  , nonces        := { next := ((∅ : Std.TreeMap ActorId Nonce compare).insert 7 3).insert 8 1 }
  , registry      := (∅ : KeyRegistry).insert 7 (ByteArray.mk #[1, 2, 3])
  , localPolicies := (∅ : LocalPolicies).insert 7 Authority.LocalPolicy.empty
  , bridge        :=
      { LegalKernel.Bridge.BridgeState.empty with
          nextWdId              := 5
        , ammDisabled           := true
        , boldCircuitClosed     := true
        , boldTvlCap            := 9_000
        , boldTotalLockedValue  := 1_500
        , consumed              :=
            (∅ : Std.TreeMap LegalKernel.Bridge.DepositId
                   LegalKernel.Bridge.DepositRecord compare).insert 11
              { resource := 1, userAmount := 40, poolAmount := 10
              , budgetGrant := 2 }
        , pending               :=
            (∅ : Std.TreeMap LegalKernel.Bridge.WithdrawalId
                   LegalKernel.Bridge.PendingWithdrawal compare).insert 4
              { resource := 1
              , recipient := LegalKernel.Bridge.EthAddress.zero
              , amount := 25, l2LogIndex := 9 } }
  , epochBudgets  := (∅ : EpochBudgetState).insert 7
                       { lastSeenEpoch := 2, budgetBalance := 50 }
  , budgetPolicy  := .bounded 10 3 4 0 }

/-- A deliberately minimal state: two live balances and nothing else,
    every singleton at its canonical absent value.  It exists for the
    one probe that opens EVERY live cell, whose gap mask is therefore
    all zeros and whose sibling list is empty — the complementary
    branch to `rich`'s. -/
def sparse : ExtendedState :=
  let st : LegalKernel.State :=
    { balances := (∅ : Std.TreeMap ResourceId BalanceMap compare).insert 1
                    (((∅ : BalanceMap).insert 7 100).insert 8 40) }
  { ExtendedState.empty with base := st }

/-- A state whose tree is empty: every cell at its canonical absent
    value. -/
def bare : ExtendedState := { ExtendedState.empty with budgetPolicy := .bounded 0 0 0 0 }

/-- A state whose tree is one leaf. -/
def lone : ExtendedState := setCell bare (.balance 1 7) (amountCellValue 100)

/-- One probe: a name, the state it opens against, the cells its
    frontier opens, and the single write its step performs. -/
structure Probe where
  /-- The probe's name, for failure messages on both stacks. -/
  name  : String
  /-- The pre-state.  Per-probe rather than shared: the fixture
      publishes only roots, leaves and the wire, so the consumer never
      sees a state and probes are free to disagree about it. -/
  state : ExtendedState
  /-- The cells opened, before deduplication and sorting. -/
  cells : List CellTag
  /-- The cell the step writes.  **Must be one of `cells`.**  A write
      to a cell the wire does not open moves the post-root by an amount
      no sibling in the wire accounts for — `AgreeOffOpened` failing —
      so the fold cannot reach it and the probe would pin nothing.
      That is a real authoring hazard rather than a hypothetical: the
      first draft of this corpus wrote one fixed cell for every probe
      and two of the five did not open it.  Asserted below, not
      assumed. -/
  wrote : CellTag
  /-- The value written, in the reader's own byte form. -/
  value : ByteArray

/-- The probes. -/
def probes : List Probe :=
  [ -- The degenerate case, so a regression that broke only the merge
    -- is still visible against the m = 1 path.
    { name := "single",  state := rich, cells := [.nonce 7]
    , wrote := .nonce 7,        value := natCellValue 9 }
    -- Two balances of one resource: a merge deep in the tree.
  , { name := "pair",    state := rich, cells := [.balance 1 7, .balance 1 8]
    , wrote := .balance 1 7,    value := amountCellValue 55 }
    -- Three cells across two kinds: merges at two different depths.
  , { name := "triple",  state := rich, cells := [.balance 1 7, .balance 1 8, .nonce 7]
    , wrote := .nonce 7,        value := natCellValue 11 }
    -- A frontier including a cell the state does NOT hold, whose leaf
    -- is the canonical empty one -- and the step WRITES it, so the
    -- probe pins the absent -> present transition.
  , { name := "absent",  state := rich, cells := [.balance 1 7, .balance 1 99, .nonce 7]
    , wrote := .balance 1 99,   value := amountCellValue 21 }
    -- Six cells across five kinds, and the write goes the other way: a
    -- balance swept to zero, so a present leaf leaves the tree.
    -- `openedAt` branches on absence, so the two directions are
    -- different code paths.
  , { name := "wide",    state := rich
    , cells := [.balance 1 7, .balance 1 8, .balance 1 12, .nonce 7,
                .budgetPolicy, .bridgePending 4, .epochBudget 7]
    , wrote := .balance 1 12,   value := amountCellValue 0 }
    -- Every live cell opened: the gap mask is all zeros and the
    -- sibling list is empty, so the walk takes the canonical
    -- empty-subtree branch at every single gap.
    -- `.budgetPolicy` is on the list because `ExtendedState.empty`
    -- carries `.bounded 0 1 0`, which is NOT the canonical absent
    -- `.bounded 0 0 0` -- so even the emptiest state has a live
    -- singleton, and omitting it leaves one sibling on the wire.
  , { name := "allOpened", state := sparse
    , cells := [.balance 1 7, .balance 1 8, .budgetPolicy]
    , wrote := .balance 1 8,    value := amountCellValue 41 }
    -- The absent cell's path meets the tree's only leaf.
  , { name := "loneLeaf",  state := lone, cells := [.balance 1 9]
    , wrote := .balance 1 9,    value := amountCellValue 3 }
  , { name := "firstCell", state := bare, cells := [.nonce 7]
    , wrote := .nonce 7,        value := natCellValue 1 }
  ]

/-- The post-state a probe's step reaches.  One write, at a cell the
    probe's own wire opens. -/
def postOf (p : Probe) : ExtendedState := setCell p.state p.wrote p.value

/-- A probe's frontier and the wire that opens it.  Computed in one
    place so the emitter and the tests that check it cannot drift. -/
def wireOf (p : Probe) : List CellTag × SmtMultiProof :=
  let ts := frontierOf hashBytes p.cells
  (ts, proveStateCells hashBytes p.state ts)

/-- How many gaps a wire answers. -/
def gapsOf (opened : List OpenedCell) (wire : SmtMultiProof) : Nat :=
  gapCount smtDepth (opened ++ wire.witnessCells)

/-- A wire's columns. -/
def wireJson (opened : List OpenedCell) (wire : SmtMultiProof) : List (String × Json) :=
  [ ("proof", proofJson wire)
    -- Forge's JSON cheatcodes read a path, not an array length.
  , ("cellCount", Json.num opened.length) ]

/-- A probe's JSON. -/
def probeJson (p : Probe) : Json :=
  let (ts, wire) := wireOf p
  let post := postOf p
  let leaf := fun (es : ExtendedState) (t : CellTag) =>
    hexFromBytes (openedHash hashBytes (openedAt hashBytes t (getCellValue es t)))
  Json.obj <|
    [ ("name", Json.str p.name)
    , ("preStateRootHex",  Json.str (hexFromBytes (commitExtendedState p.state)))
    , ("postStateRootHex", Json.str (hexFromBytes (commitExtendedState post))) ]
    ++ wireJson (openedOf hashBytes p.state ts) wire
    ++ [ ("cells", Json.arr (ts.map (fun t => Json.obj
          [ ("smtKeyHex",   Json.str (hexFromBytes (smtCellKey hashBytes t)))
          , ("preLeafHex",  Json.str (leaf p.state t))
          , ("postLeafHex", Json.str (leaf post t)) ]))) ]

/-- A wire the strict walk must refuse: it opens one cell as absent and
    reaches the root. -/
structure Refusal where
  /-- The refusal's name. -/
  name  : String
  /-- The state whose root the wire reaches. -/
  state : ExtendedState
  /-- The cell claimed absent. -/
  cell  : CellTag
  /-- The wire. -/
  wire  : SmtMultiProof

/-- The refusals.  In a tree of one leaf that leaf is the root, so it
    reaches the root as the sibling of an absent cell at any level. -/
def refusals : List Refusal :=
  let leaf := commitExtendedState lone
  let at_ := fun (g : Nat) => buildMultiProof [] ((List.replicate smtDepth emptyHash).set g leaf)
  [ -- The leaf is the opened cell's own.
    { name := "liveCellAtBottom", state := lone, cell := .balance 1 7, wire := at_ 0 }
  , { name := "liveCellAtTop",    state := lone, cell := .balance 1 7, wire := at_ 255 }
    -- The leaf is a neighbour's, sent without its key.
  , { name := "unnamedNeighbour", state := lone, cell := .balance 1 9
    , wire := buildMultiProof []
        (multiSiblings hashBytes smtDepth (stateCellEntries hashBytes lone)
          (openedOf hashBytes lone [.balance 1 9])) } ]

/-- What a refusal opens. -/
def Refusal.opened (r : Refusal) : List OpenedCell := [(smtCellKey hashBytes r.cell, none)]

/-- A refusal's JSON. -/
def refusalJson (r : Refusal) : Json :=
  Json.obj <|
    [ ("name", Json.str r.name)
    , ("rootHex", Json.str (hexFromBytes (commitExtendedState r.state)))
    , ("smtKeyHex", Json.str (hexFromBytes (smtCellKey hashBytes r.cell))) ]
    ++ wireJson r.opened r.wire

/-- The fixture. -/
def buildFixture : Json :=
  Json.obj
    [ ("identifier", Json.str "knomosis/smt-multi-proof/v2")
    , ("isKeccak256Linked", Json.bool LegalKernel.Bridge.isKeccak256Linked)
    , ("count", Json.num probes.length)
    , ("probes", Json.arr (probes.map probeJson))
    , ("refusalCount", Json.num refusals.length)
    , ("refusals", Json.arr (refusals.map refusalJson))
    ]

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "every probe's wire folds to both of its roots"
    , body := do
        -- If this fails, the corpus is wrong and the Solidity consumer
        -- would be pinned to a lie.
        for p in probes do
          let (ts, wire) := wireOf p
          let post := postOf p
          let walk := fun (strict : Bool) (es : ExtendedState) =>
            (wire.root hashBytes strict (openedOf hashBytes es ts)).map ByteArray.toList
          assertEq (expected := some (commitExtendedState p.state).toList)
            (actual := walk true p.state) s!"{p.name}: pre-root"
          assertEq (expected := some (commitExtendedState post).toList)
            (actual := walk false post) s!"{p.name}: post-root"
    }
  , { name := "every refusal reaches the root and the strict walk refuses it"
    , body := do
        for r in refusals do
          let walk := fun (strict : Bool) =>
            (r.wire.root hashBytes strict r.opened).map ByteArray.toList
          assertEq (expected := some (commitExtendedState r.state).toList)
            (actual := walk false) s!"{r.name}: reaches the root"
          assertEq (expected := none) (actual := walk true) s!"{r.name}: is refused"
    }
  , { name := "the probes exercise merges"
    , body := do
        -- A merge is a gap the wire does not carry: fewer than one per
        -- level per cell.
        for p in probes do
          let (ts, wire) := wireOf p
          let cells := ts.length + wire.witnesses.length
          let gaps := gapsOf (openedOf hashBytes p.state ts) wire
          assertEq (expected := decide (cells > 1)) (actual := decide (gaps < smtDepth * cells)) p.name
    }
  , { name := "the probes send, omit and name neighbours"
    , body := do
        let siblings := fun (n : String) =>
          (probes.filter (·.name == n)).map (fun p => (wireOf p).2.siblings.size)
        let witnesses := fun (n : String) =>
          (probes.filter (·.name == n)).map (fun p => (wireOf p).2.witnesses.length)
        assertEq (expected := [0]) (actual := siblings "allOpened") "allOpened sends no sibling"
        assertEq (expected := [0]) (actual := siblings "loneLeaf") "loneLeaf sends no sibling"
        assertEq (expected := [1]) (actual := witnesses "loneLeaf") "loneLeaf names one neighbour"
        for n in ["single", "pair", "triple", "absent", "wide"] do
          assert ((siblings n).all (· > 0)) s!"{n} sends siblings"
    }
  , { name := "every probe writes a cell its own wire opens"
    , body := do
        -- The guard on the authoring hazard `Probe.wrote` documents.  A
        -- probe whose write lands outside its frontier violates
        -- `AgreeOffOpened`, and the fold then CORRECTLY fails to reach
        -- the post-root -- so without this check the symptom is a
        -- root mismatch that reads like a multiproof bug.
        for p in probes do
          assertEq (expected := true)
            (actual := (frontierOf hashBytes p.cells).contains p.wrote)
            s!"{p.name}: the written cell is on the frontier"
    }
  , { name := "every probe's write actually moves the root"
    , body := do
        -- Otherwise a probe degenerates to pre = post and its
        -- post-root column pins nothing the pre-root column does not.
        -- `wide` is the one at risk: it sweeps a balance to ZERO, and
        -- a zero balance reads back as the canonical absent value --
        -- so if actor 12 held nothing the write would be inert.
        for p in probes do
          assertEq (expected := false)
            (actual := (commitExtendedState p.state).toList
                         == (commitExtendedState (postOf p)).toList)
            s!"{p.name}: the write moves the published root"
    }
  , { name := "the two absence directions are both exercised"
    , body := do
        -- `absent` runs empty -> present and `wide` runs present ->
        -- empty.  `openedAt` branches on absence, so these are
        -- different code paths and a corpus carrying only one of them
        -- leaves the other unpinned.
        for p in probes do
          if p.name == "absent" then
            assertEq (expected := (canonicalAbsentValue p.wrote).toList)
              (actual := (getCellValue p.state p.wrote).toList)
              "absent: the written cell starts absent"
            assertEq (expected := false)
              (actual := (getCellValue (postOf p) p.wrote).toList
                          == (canonicalAbsentValue p.wrote).toList)
              "absent: the written cell ends present"
          if p.name == "wide" then
            assertEq (expected := false)
              (actual := (getCellValue p.state p.wrote).toList
                          == (canonicalAbsentValue p.wrote).toList)
              "wide: the written cell starts present"
            assertEq (expected := (canonicalAbsentValue p.wrote).toList)
              (actual := (getCellValue (postOf p) p.wrote).toList)
              "wide: the written cell ends absent"
    }
  , { name := "fixture file write / verify cycle succeeds"
    , body := do
        writeHashDependentFixture fixtureName buildFixture.encodeIndented
    }
  ]

end LegalKernel.Test.Bridge.CrossCheck.MultiProof
