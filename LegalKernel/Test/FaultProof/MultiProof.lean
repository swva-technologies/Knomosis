-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.FaultProof.MultiProof: one proof for many cells
(`FaultProof/{SmtWalk,SmtProof,MultiProof}.lean`).

The walk runs on a populated state and on trees whose shape is chosen so
that every branch of it is taken.  The refusals are the point: an absent
cell beside a lone leaf must name that leaf, a wire of the wrong shape is
refused rather than padded, and no edit of an honest proof still walks to
the root it was built for.
-/

import LegalKernel.FaultProof.CellStore
import LegalKernel.FaultProof.MultiProof
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.FaultProof
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Runtime
open LegalKernel.Test

namespace LegalKernel.Test.FaultProof.MultiProof

/-- A state with live entries. -/
def base : ExtendedState :=
  let st : LegalKernel.State :=
    { balances := (∅ : Std.TreeMap ResourceId BalanceMap compare).insert 1
                    (((∅ : BalanceMap).insert 7 100).insert 8 40) }
  { ExtendedState.empty with base := st }

/-- The cells a transfer opens; `balance 1 9` is a fresh actor's, which
    the state does not hold. -/
def cells : List CellTag :=
  frontierOf hashBytes [.balance 1 7, .balance 1 8, .balance 1 9, .nonce 7]

/-- A 32-byte key with first byte `a` and last byte `b`. -/
def key (a b : UInt8) : ByteArray :=
  ByteArray.mk ((Array.replicate 32 (0 : UInt8)).set! 0 a |>.set! 31 b)

/-- An entry opened at its own value. -/
def opened (e : ByteArray × ByteArray) : OpenedCell := (e.1, some (hashBytes e.2))

/-- Twenty entries spread over the tree. -/
def tree : SmtEntries :=
  (List.range 20).map (fun i =>
    (hashBytes (ByteArray.mk #[UInt8.ofNat i]), ByteArray.mk #[UInt8.ofNat i, 1]))

/-- The bytes of an optional root. -/
def bytes (r : Option ByteArray) : Option (List UInt8) := r.map ByteArray.toList

/-- The root of a tree, as the walk returns it. -/
def rootOf (entries : SmtEntries) : Option (List UInt8) :=
  bytes (some (smtRoot hashBytes smtDepth entries))

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "a state's proof walks to its published root"
    , body := do
        let p := proveStateCells hashBytes base cells
        let root := bytes (some (commitExtendedState base))
        assertEq (expected := root) (actual := bytes (p.root hashBytes true (openedOf hashBytes base cells)))
          "strictly"
        assertEq (expected := root) (actual := bytes (p.root hashBytes false (openedOf hashBytes base cells)))
          "and without the refusal"
    }
  , { name := "an absent cell opens as absent"
    , body := do
        assertEq (expected := (canonicalAbsentValue (.balance 1 9)).toList)
          (actual := (getCellValue base (.balance 1 9)).toList) "the cell is absent"
        assertEq (expected := true)
          (actual := (openedAt hashBytes (.balance 1 9) (getCellValue base (.balance 1 9))).2.isNone)
          "and opens to no digest"
    }
  , { name := "one proof serves both roots"
    , body := do
        let ts : List CellTag := frontierOf hashBytes [.nonce 7, .balance 1 9]
        let post := setCell (setCell base (.nonce 7) (natCellValue 4)) (.balance 1 9)
          (natCellValue 12)
        let p := proveStateCells hashBytes base ts
        assertEq (expected := bytes (some (commitExtendedState base)))
          (actual := bytes (p.root hashBytes true (openedOf hashBytes base ts))) "the pre-state's root"
        assertEq (expected := bytes (some (commitExtendedState post)))
          (actual := bytes (p.root hashBytes false (openedOf hashBytes post ts))) "the post-state's root"
        assertThat (commitExtendedState base != commitExtendedState post) "the write moved the root"
    }
  , { name := "a write can empty a cell"
    , body := do
        let ts : List CellTag := [.balance 1 8]
        let post := setCell base (.balance 1 8) (canonicalAbsentValue (.balance 1 8))
        assertEq (expected := bytes (some (commitExtendedState post)))
          (actual := bytes ((proveStateCells hashBytes base ts).root hashBytes false (openedOf hashBytes post ts)))
          "the emptied cell leaves the tree"
    }
  , { name := "every subset of a tree opens, present or absent"
    , body := do
        let absent : List OpenedCell :=
          (List.range 6).map (fun i => (hashBytes (ByteArray.mk #[UInt8.ofNat i, 9]), none))
        for n in [1, 2, 3, 7, 20] do
          for m in [0, 1, 6] do
            let cs := (tree.take n).map opened ++ absent.take m
            assertEq (expected := rootOf tree)
              (actual := bytes ((proveCells hashBytes tree cs).root hashBytes true cs))
              s!"{n} present and {m} absent"
    }
  , { name := "the empty tree opens an absent cell"
    , body := do
        let cs : List OpenedCell := [(key 1 1, none)]
        let p := proveCells hashBytes [] cs
        assertEq (expected := rootOf []) (actual := bytes (p.root hashBytes true cs)) "the root"
        assertEq (expected := (0, 0)) (actual := (p.siblings.size, p.witnesses.length))
          "from an empty mask alone"
    }
  , { name := "an absent cell beside a lone leaf names the leaf"
    , body := do
        -- The tree is one leaf, so its root is that leaf and an absent
        -- cell's path meets it as a sibling at the level the keys part.
        let e := (key 0 1, ByteArray.mk #[5])
        let cs : List OpenedCell := [(key 0 0, none)]
        let p := proveCells hashBytes [e] cs
        assertEq (expected := [e.1.toList]) (actual := p.witnesses.map (·.1.toList)) "the witness"
        assertEq (expected := rootOf [e]) (actual := bytes (p.root hashBytes true cs)) "accepted"
        -- Sent as a bare sibling, the leaf could be the opened cell's own
        -- value passing for a neighbour's.
        let gaps := multiSiblings hashBytes smtDepth [e] cs
        let bare := buildMultiProof [] gaps
        assertEq (expected := none) (actual := bytes (bare.root hashBytes true cs))
          "refused without the witness"
        assertEq (expected := rootOf [e]) (actual := bytes (bare.root hashBytes false cs))
          "by the strict walk alone"
    }
  , { name := "a live cell cannot be opened as absent"
    , body := do
        let e := (key 0 1, ByteArray.mk #[5])
        -- The attack the refusal stops: claim the live cell is absent and
        -- offer its own leaf as the sibling at some level.
        for g in [0, 100, 255] do
          let gaps := (List.replicate smtDepth emptyHash).set g
            (leafHash hashBytes e.1 (hashBytes e.2))
          let forged := buildMultiProof [] gaps
          assertEq (expected := rootOf [e])
            (actual := bytes (forged.root hashBytes false [(e.1, none)])) "would reach the root"
          assertEq (expected := none)
            (actual := bytes (forged.root hashBytes true [(e.1, none)])) s!"gap {g} is refused"
        -- As a witness it is the opened key twice.
        let twice : SmtMultiProof :=
          { buildMultiProof [] [] with witnesses := [(e.1, hashBytes e.2)] }
        assertEq (expected := none) (actual := bytes (twice.root hashBytes true [(e.1, none)]))
          "a witness for the opened key is refused"
    }
  , { name := "a wire of another shape is refused"
    , body := do
        let cs := (tree.take 3).map opened
        let p := proveCells hashBytes tree cs
        let n := gapCount smtDepth (cs ++ p.witnessCells)
        assertEq (expected := true) (actual := p.isWellFormedFor n) "the honest wire fits"
        let bad : List (String × SmtMultiProof) :=
          [ ("a sibling short", { p with siblings := p.siblings.pop })
          , ("a sibling over", { p with siblings := p.siblings.push emptyHash })
          , ("a mask byte over", { p with gapMask := p.gapMask ++ ByteArray.mk #[0] })
          , ("a mask byte short", { p with gapMask := p.gapMask.extract 0 (p.gapMask.size - 1) })
          , ("a 31-byte sibling",
              { p with siblings := p.siblings.set! 0 ((p.siblings[0]!).extract 0 31) })
          , ("a 31-byte witness key",
              { p with witnesses := [(emptyHash.extract 0 31, emptyHash)] }) ]
        for (label, q) in bad do
          assertEq (expected := none) (actual := bytes (q.root hashBytes true cs)) label
        assertEq (expected := none) (actual := bytes (p.root hashBytes true [])) "nothing opened"
        assertEq (expected := none) (actual := bytes (p.root hashBytes true (cs ++ cs.take 1)))
          "a cell opened twice"
    }
  , { name := "a mask bit past the last gap is refused"
    , body := do
        -- One cell of a one-entry tree: 256 gaps leave no padding, so
        -- open two that part low enough to leave some.
        let a := (key 0 0, ByteArray.mk #[1])
        let b := (key 1 0, ByteArray.mk #[2])
        let cs := [opened a, opened b]
        let p := proveCells hashBytes [a, b] cs
        let n := gapCount smtDepth cs
        assertThat (n % 8 != 0) "the mask has padding"
        assertEq (expected := rootOf [a, b]) (actual := bytes (p.root hashBytes true cs)) "honest"
        assertEq (expected := none)
          (actual := bytes ({ p with gapMask := setBitmaskBit p.gapMask n }.root hashBytes true cs))
          "a padding bit"
    }
  , { name := "no edit of an honest proof reaches the root"
    , body := do
        let cs := (tree.take 2).map opened
        let p := proveCells hashBytes tree cs
        let root := rootOf tree
        for i in List.range p.siblings.size do
          let q := { p with siblings := p.siblings.set! i (hashBytes (p.siblings[i]!)) }
          assertThat (bytes (q.root hashBytes true cs) != root) s!"sibling {i} moved"
        let other := cs.set 0 ((cs[0]!).1, some (hashBytes (ByteArray.mk #[42])))
        assertThat (bytes (p.root hashBytes true other) != root) "another value"
        assertThat (bytes (p.root hashBytes true (cs.set 0 ((cs[0]!).1, none))) != root) "no value"
        assertThat (bytes (p.root hashBytes true (cs.set 0 (key 3 3, (cs[0]!).2))) != root)
          "another key"
    }
  , { name := "the wire carries only the siblings that hold something"
    , body := do
        let cs := (tree.take 1).map opened
        let p := proveCells hashBytes tree cs
        assertEq (expected := smtDepth) (actual := gapCount smtDepth cs) "one gap per level"
        assertThat (p.siblings.size ≤ 12) "a path among 20 entries is a few siblings"
        assertEq (expected := 32) (actual := p.gapMask.size) "and one mask bit per gap"
    }
  , { name := "one cell opens on its own"
    , body := do
        let root := commitExtendedState base
        for t in [CellTag.balance 1 7, .balance 1 9, .nonce 7] do
          let p := proveStateCells hashBytes base [t]
          assertEq (expected := true)
            (actual := verifyStateCell hashBytes root t (getCellValue base t) p) s!"{repr t}"
          assertEq (expected := false)
            (actual := verifyStateCell hashBytes root t (natCellValue 777) p) s!"{repr t} at another value"
          assertEq (expected := false)
            (actual := verifyStateCell hashBytes root (.nonce 8) (natCellValue 777) p) "at another cell"
    }
  , { name := "API: proof signatures"
    , body := do
        let _roundTrip : ∀ (ws : List (ByteArray × ByteArray)) (gaps : List ByteArray),
            expandMultiProof gaps.length (buildMultiProof ws gaps) = gaps :=
          @expandMultiProof_buildMultiProof
        let _complete : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ (strict : Bool)
            (entries : SmtEntries) (opened : List OpenedCell), opened ≠ [] →
            (∀ o ∈ opened, Opens H entries o) →
            BitsDistinctBelow smtDepth opened → BitsDistinctBelow smtDepth entries →
            (∀ o ∈ opened, o.1.size = 32) → (∀ e ∈ entries, e.1.size = 32) →
            (proveCells H entries opened).root H strict opened
              = some (smtRoot H smtDepth entries) :=
          @SmtMultiProof.root_proveCells
        let _sound : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ {p : SmtMultiProof}
            {entries : SmtEntries} {opened : List OpenedCell},
            p.root H true opened = some (smtRoot H smtDepth entries) →
            BitsDistinctBelow smtDepth entries →
            (∀ o ∈ opened, o.1.size = 32) → (∀ e ∈ entries, e.1.size = 32) →
            CollisionFreeOn (p.preimages H opened ++ smtPreimages H smtDepth entries)
              (cutHash H) →
            (∀ o ∈ opened ++ p.witnessCells, Opens H entries o) ∧
              expandMultiProof (gapCount smtDepth (opened ++ p.witnessCells)) p
                = multiSiblings H smtDepth entries (opened ++ p.witnessCells) :=
          @SmtMultiProof.opens_of_root
        let _unique : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ {p q : SmtMultiProof}
            {r : ByteArray} {o₁ o₂ : List OpenedCell},
            p.root H true o₁ = some r → q.root H true o₂ = some r →
            (∀ o ∈ o₁, o.1.size = 32) → (∀ o ∈ o₂, o.1.size = 32) →
            CollisionFreeOn (p.preimages H o₁ ++ q.preimages H o₂) (cutHash H) →
            ∀ {k : ByteArray} {v₁ v₂ : Option ByteArray},
            (k, v₁) ∈ o₁ → (k, v₂) ∈ o₂ → v₁ = v₂ :=
          @SmtMultiProof.opened_unique
        let _both : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ {p : SmtMultiProof}
            {entries entries' : SmtEntries} {opened opened' : List OpenedCell},
            p.root H true opened = some (smtRoot H smtDepth entries) → opened ≠ [] →
            BitsDistinctBelow smtDepth entries → BitsDistinctBelow smtDepth entries' →
            (∀ o ∈ opened, o.1.size = 32) →
            (∀ e ∈ entries, e.1.size = 32) → (∀ e ∈ entries', e.1.size = 32) →
            opened'.map Prod.fst = opened.map Prod.fst →
            (∀ o ∈ opened', Opens H entries' o) → AgreeOffOpened opened entries entries' →
            CollisionFreeOn (p.preimages H opened ++ smtPreimages H smtDepth entries)
              (cutHash H) →
            p.root H false opened' = some (smtRoot H smtDepth entries') :=
          @SmtMultiProof.root_of_agree
        let _post : ∀ {H : ByteArray → ByteArray}, Hash32 H →
            ∀ (es es' : ExtendedState) (ts : List CellTag), ts ≠ [] →
            (∀ t : CellTag, t ∉ ts → getCellValue es' t = getCellValue es t) →
            BitsDistinctBelow smtDepth (stateCellEntries H es) →
            BitsDistinctBelow smtDepth (stateCellEntries H es') →
            (∀ t ∈ ts, ∀ u, getCellValue es' u ≠ canonicalAbsentValue u →
              smtCellKey H u = smtCellKey H t → u = t) →
            (ts.map (smtCellKey H)).Nodup →
            (proveStateCells H es ts).root H false (openedOf H es' ts)
              = some (commitExtendedStateWith H es') :=
          @multiFold_eq_commit_post
        let _cell : ∀ {H : ByteArray → ByteArray}, Hash32 H →
            ∀ (es : ExtendedState) (t : CellTag) (value : ByteArray) (p : SmtMultiProof),
            BitsDistinctBelow smtDepth (stateCellEntries H es) →
            (∀ u, getCellValue es u ≠ canonicalAbsentValue u →
              smtCellKey H u = smtCellKey H t → u = t) →
            CollisionFreeOn (value :: getCellValue es t ::
              (p.preimages H [openedAt H t value] ++
                smtPreimages H smtDepth (stateCellEntries H es))) (cutHash H) →
            verifyStateCell H (commitExtendedStateWith H es) t value p = true →
            value = getCellValue es t :=
          @verifyStateCell_sound
        pure ()
    }
  ]

end LegalKernel.Test.FaultProof.MultiProof
