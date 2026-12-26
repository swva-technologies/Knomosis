-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.FaultProof.Smt: the path-compressed tree and its
injectivity (`FaultProof/{Smt,SmtInjective}.lean`).

The roots are checked against values computed by hand from the hashes
alone, so a tree that compressed the wrong levels would be caught here
rather than agreed with.  The negative controls exhibit why distinct keys
are a hypothesis, and why a node beside an empty sibling is hashed.
-/

import LegalKernel.FaultProof.SmtInjective
import LegalKernel.Test.Framework

open LegalKernel
open LegalKernel.FaultProof
open LegalKernel.Bridge
open LegalKernel.Runtime
open LegalKernel.Test

namespace LegalKernel.Test.FaultProof.Smt

/-- A 32-byte key whose first byte is `a` and last byte is `b`: the last
    byte decides the top levels of the tree, the first byte the bottom
    ones. -/
def key (a b : UInt8) : ByteArray :=
  ByteArray.mk ((Array.replicate 32 (0 : UInt8)).set! 0 a |>.set! 31 b)

/-- A one-byte value. -/
def val (v : UInt8) : ByteArray := ByteArray.mk #[v]

/-- The leaf of an entry under the linked hash. -/
def leafOf (e : ByteArray × ByteArray) : ByteArray := leafHash hashBytes e.1 (hashBytes e.2)

/-- The full-depth root under the linked hash. -/
def rootOf (entries : SmtEntries) : ByteArray := smtRoot hashBytes smtDepth entries

/-- Compare two hashes by value. -/
def same (expected actual : ByteArray) (label : String) : IO Unit :=
  assertEq (expected := expected.toList) (actual := actual.toList) label

/-- A hash joined with an empty sibling at each of `n` levels, with the
    sibling on the right: what a node costs on the way up. -/
def climb (n : Nat) (h : ByteArray) : ByteArray :=
  (List.range n).foldl (fun acc _ => joinHash hashBytes acc emptyHash) h

/-- Tests. -/
def tests : List TestCase :=
  [ { name := "key bits read the most significant bit of each byte first"
    , body := do
        assertEq (expected := [0]) (actual := (List.range smtDepth).filter (keyBit (key 0x80 0)))
          "0x80 in byte 0 is bit 0"
        assertEq (expected := [7]) (actual := (List.range smtDepth).filter (keyBit (key 1 0)))
          "0x01 in byte 0 is bit 7"
        assertEq (expected := [255]) (actual := (List.range smtDepth).filter (keyBit (key 0 1)))
          "0x01 in byte 31 is bit 255"
        assertEq (expected := false) (actual := keyBit (key 0xff 0xff) 256)
          "past the end reads false"
    }
  , { name := "a hash carries its kind in its last byte"
    , body := do
        let l := leafOf (key 1 0, val 1)
        let n := nodeHash hashBytes l l
        assertEq (expected := [32, 32, 32]) (actual := [emptyHash.size, l.size, n.size]) "widths"
        assertEq (expected := [some 0, some 1, some 2])
          (actual := [emptyHash, l, n].map (fun h : ByteArray => h.toList.getLast?)) "kind bytes"
        assertEq (expected := [true, true, false]) (actual := [emptyHash, l, n].map floats)
          "everything but a node floats"
        assertEq (expected := ((hashBytes (key 1 0 ++ hashBytes (val 1))).extract 0 31).toList)
          (actual := (l.extract 0 31).toList) "the rest is 31 bytes of the hash"
    }
  , { name := "a join passes a leaf up and hashes a node"
    , body := do
        let l := leafOf (key 1 0, val 1)
        let n := nodeHash hashBytes l l
        same l (joinHash hashBytes emptyHash l) "empty beside leaf"
        same l (joinHash hashBytes l emptyHash) "leaf beside empty"
        same emptyHash (joinHash hashBytes emptyHash emptyHash) "empty beside empty"
        same (nodeHash hashBytes emptyHash n) (joinHash hashBytes emptyHash n) "empty beside node"
        same (nodeHash hashBytes n emptyHash) (joinHash hashBytes n emptyHash) "node beside empty"
        same (nodeHash hashBytes l l) (joinHash hashBytes l l) "leaf beside leaf"
    }
  , { name := "no entry and one entry cost no level"
    , body := do
        let e := (key 5 6, val 7)
        for d in [0, 1, 9, 255, 256] do
          same emptyHash (smtRoot hashBytes d []) s!"empty at depth {d}"
          same (leafOf e) (smtRoot hashBytes d [e]) s!"singleton at depth {d}"
    }
  , { name := "two entries that part at the top level are one node"
    , body := do
        -- Bit 255 is the first level the tree splits on.
        let lo := (key 0 0, val 1)
        let hi := (key 0 1, val 2)
        same (nodeHash hashBytes (leafOf lo) (leafOf hi)) (rootOf [lo, hi]) "one node"
        same (rootOf [lo, hi]) (rootOf [hi, lo]) "in either order"
    }
  , { name := "a node below the top is hashed at every level above it"
    , body := do
        -- Bit 252 parts the two, so their node sits three levels down,
        -- on the clear side of bits 255, 254 and 253.
        let lo := (key 0 0, val 1)
        let hi := (key 0 8, val 2)
        let node := nodeHash hashBytes (leafOf lo) (leafOf hi)
        same (climb 3 node) (rootOf [lo, hi]) "three levels above the node"
        -- NEGATIVE CONTROL: were a node to float like a leaf, the same
        -- pair of leaves parting at another level would share this root.
        assertThat (node.toList != (rootOf [lo, hi]).toList) "the level is part of the root"
    }
  , { name := "three entries"
    , body := do
        -- `a` and `b` part at bit 254, `c` leaves both at bit 255.
        let a := (key 0 0, val 1)
        let b := (key 0 2, val 2)
        let c := (key 0 1, val 3)
        same (nodeHash hashBytes (nodeHash hashBytes (leafOf a) (leafOf b)) (leafOf c))
          (rootOf [c, a, b]) "the node of a and b beside the leaf of c"
    }
  , { name := "every key, value, insertion and removal moves the root"
    , body := do
        let base := (List.range 16).map (fun i => (key (UInt8.ofNat i) 0, val (UInt8.ofNat i)))
        let changed : List SmtEntries :=
          [ base, base.drop 1, (key 99 0, val 0) :: base, (key 0 0, val 77) :: base.drop 1
          , (key 98 0, val 0) :: base.drop 1, [] ]
        let roots := changed.map (fun e => (rootOf e).toList)
        assertEq (expected := roots.length) (actual := roots.eraseDups.length) "all differ"
        same (rootOf base) (rootOf base.reverse) "order does not matter"
    }
  , { name := "NEGATIVE CONTROL: two entries with one key vanish"
    , body := do
        -- Why `BitsDistinctBelow` is a hypothesis: such a bucket reaches
        -- depth 0 with two entries and hashes as if it held none.
        same emptyHash (rootOf [(key 4 0, val 1), (key 4 0, val 2)]) "the duplicate is lost"
    }
  , { name := "the pre-images are one pair per leaf and one per node"
    , body := do
        let lo := (key 0 0, val 1)
        let hi := (key 0 8, val 2)
        assertEq (expected := 2) (actual := (smtPreimages hashBytes smtDepth [lo]).length) "leaf"
        -- Two leaves, their node, and the three levels above it.
        assertEq (expected := 8) (actual := (smtPreimages hashBytes smtDepth [lo, hi]).length)
          "two leaves"
        assertEq (expected := 0) (actual := (smtPreimages hashBytes smtDepth []).length) "empty"
    }
  , { name := "API: tree and injectivity signatures"
    , body := do
        let _bits : ∀ {k₁ k₂ : ByteArray}, k₁.size = 32 → k₂.size = 32 →
            (∀ i, i < smtDepth → keyBit k₁ i = keyBit k₂ i) → k₁ = k₂ :=
          @byteArray_eq_of_keyBits_eq
        let _distinct : ∀ {α : Type} {l : List (ByteArray × α)}, (∀ p ∈ l, p.1.size = 32) →
            l.Pairwise (fun a b => a.1 ≠ b.1) → BitsDistinctBelow smtDepth l :=
          @bitsDistinctBelow_of_keys_pairwise_ne
        let _split : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ (d : Nat) (entries : SmtEntries),
            smtRoot H (d + 1) entries =
              joinHash H (smtRoot H d (lowHalf d entries)) (smtRoot H d (highHalf d entries)) :=
          @smtRoot_succ
        let _size : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ (d : Nat) (entries : SmtEntries),
            (smtRoot H d entries).size = 32 :=
          @smtRoot_size
        let _perm : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ (d : Nat) (e e' : SmtEntries),
            e.Perm e' → BitsDistinctBelow d e → smtRoot H d e = smtRoot H d e' :=
          @smtRoot_perm
        let _empty : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ {d : Nat} {entries : SmtEntries},
            BitsDistinctBelow d entries → (smtRoot H d entries = emptyHash ↔ entries = []) :=
          @smtRoot_eq_emptyHash_iff
        let _leaf : ∀ {H : ByteArray → ByteArray}, Hash32 H →
            ∀ {k₁ v₁ k₂ v₂ : ByteArray} {S : List ByteArray}, CollisionFreeOn S (cutHash H) →
            k₁ ++ v₁ ∈ S → k₂ ++ v₂ ∈ S → k₁.size = k₂.size →
            leafHash H k₁ v₁ = leafHash H k₂ v₂ → k₁ = k₂ ∧ v₁ = v₂ :=
          @leafHash_inj
        let _inj : ∀ {H : ByteArray → ByteArray}, Hash32 H → ∀ (d : Nat) (e₁ e₂ : SmtEntries),
            BitsDistinctBelow d e₁ → BitsDistinctBelow d e₂ →
            (∀ p ∈ e₁, p.1.size = 32) → (∀ p ∈ e₂, p.1.size = 32) →
            CollisionFreeOn (smtPreimages H d e₁ ++ smtPreimages H d e₂) (cutHash H) →
            smtRoot H d e₁ = smtRoot H d e₂ → e₁.Perm e₂ :=
          @smtRoot_perm_of_eq_under_collision_free
        pure ()
    }
  ]

end LegalKernel.Test.FaultProof.Smt
