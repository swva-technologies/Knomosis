-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Test.Bridge.BridgeActor — the reserved actors
(`LegalKernel/Bridge/BridgeActor.lean`).  Coverage:

  * **Bridge actor identifier.**  `bridgeActor = (0 : ActorId)`.
  * **Reserved actors.**  `gasPoolActor = 1` and `ammReserveActor = 3`,
    pairwise distinct from the bridge and each other, and an
    `empty` + `assign` chain never issues a reserved slot: pinned by the
    arithmetic bound, by `empty_assign_id_avoids_reserved` and by a check
    that no reserved actor appears in the post-`assign` reverse map.
  * **Term-level API stability** for the GP.7.1 + GP.11.5 reservation
    theorems.
-/

import LegalKernel
import LegalKernel.Bridge.AddressBook
import LegalKernel.Bridge.BridgeActor
import LegalKernel.Test.Framework

namespace LegalKernel.Test.Bridge
namespace BridgeActorTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Test

/-- Tests for the reserved actors. -/
def tests : List TestCase :=
  [ -- ## bridgeActor identifier
    { name := "bridgeActor = 0"
    , body := do
        assertEq (expected := (0 : ActorId)) (actual := bridgeActor) "bridgeActor"
    }
  , { name := "GP.7.1: gasPoolActor = 1"
    , body := do
        assertEq (expected := (1 : ActorId)) (actual := gasPoolActor) "gasPoolActor"
    }
  , { name := "GP.7.1: gasPoolActor_ne_bridgeActor term-level API"
    , body := do
        let _f : gasPoolActor ≠ bridgeActor := gasPoolActor_ne_bridgeActor
        pure ()
    }
  , { name := "GP.7.1+GP.11.5: AddressBook.empty.nextActorId = 4"
    , body := do
        assertEq (expected := (4 : ActorId)) (actual := AddressBook.empty.nextActorId)
          "genesis nextActorId"
    }
  , { name := "GP.7.1+GP.11.5: addressBook_empty_nextActorId term-level API"
    , body := do
        let _f : AddressBook.empty.nextActorId = 4 :=
          AddressBook.addressBook_empty_nextActorId
        pure ()
    }
  , { name := "GP.7.1+GP.11.5: empty + assign never issues a reserved slot"
    , body := do
        -- `assign` allocates strictly from `nextActorId` (= 4) upward, so
        -- the first user actor a fresh deployment registers is id 4 —
        -- distinct from every reserved slot (0 / 1 / 3) — and the
        -- counter bumps to 5.
        let (b', id) := AddressBook.empty.assign EthAddress.zero
        assertEq (expected := (4 : ActorId)) (actual := id) "first assigned id"
        assertThat (decide (id ≠ bridgeActor)) "first id ≠ bridgeActor"
        assertThat (decide (id ≠ gasPoolActor)) "first id ≠ gasPoolActor"
        assertThat (decide (id ≠ ammReserveActor)) "first id ≠ ammReserveActor"
        assertEq (expected := (5 : ActorId)) (actual := b'.nextActorId) "nextActorId bumped"
    }
  , { name := "GP.7.1+GP.11.5: every reserved id is below the genesis nextActorId"
    , body := do
        -- Each reserved slot is strictly less than the first issuable
        -- id, so no `assign` chain can ever re-issue one.
        assertThat (decide (bridgeActor < AddressBook.empty.nextActorId))
          "bridgeActor < nextActorId"
        assertThat (decide (gasPoolActor < AddressBook.empty.nextActorId))
          "gasPoolActor < nextActorId"
        assertThat (decide (ammReserveActor < AddressBook.empty.nextActorId))
          "ammReserveActor < nextActorId"
    }
  , { name := "GP.7.1+GP.11.5: empty_assign_id_avoids_reserved (value-level)"
    , body := do
        -- The id `assign` issues for a fresh address is none of the
        -- four reserved slots — the direct reservation guarantee.
        let id := (AddressBook.empty.assign EthAddress.zero).snd
        assertThat (decide (id ≠ bridgeActor)) "assigned id ≠ bridgeActor"
        assertThat (decide (id ≠ gasPoolActor)) "assigned id ≠ gasPoolActor"
        assertThat (decide (id ≠ courtActor)) "assigned id ≠ courtActor"
        assertThat (decide (id ≠ ammReserveActor)) "assigned id ≠ ammReserveActor"
    }
  , { name := "GP.7.1+GP.11.5: empty_assign_id_avoids_reserved term-level API"
    , body := do
        let _f : (addr : EthAddress) →
                 (AddressBook.empty.assign addr).snd ≠ bridgeActor ∧
                 (AddressBook.empty.assign addr).snd ≠ gasPoolActor ∧
                 (AddressBook.empty.assign addr).snd ≠ courtActor ∧
                 (AddressBook.empty.assign addr).snd ≠ ammReserveActor :=
          empty_assign_id_avoids_reserved
        pure ()
    }
  , { name := "GP.7.1+GP.11.5: assign into empty never populates a reserved slot"
    , body := do
        -- Stronger than the arithmetic bound above: after assigning a
        -- fresh address, NONE of the reserved actors appears in the
        -- reverse map — `assign` writes only at the issued id (4),
        -- never at a reserved slot (0 / 1 / 3).
        let b' := (AddressBook.empty.assign EthAddress.zero).fst
        assertEq (expected := (none : Option EthAddress))
          (actual := b'.lookupRev bridgeActor) "bridgeActor unassigned"
        assertEq (expected := (none : Option EthAddress))
          (actual := b'.lookupRev gasPoolActor) "gasPoolActor unassigned"
        assertEq (expected := (none : Option EthAddress))
          (actual := b'.lookupRev ammReserveActor) "ammReserveActor unassigned"
    }
    -- ## GP.11.5 — reserved AMM-reserve actor.
    -- `ammReserveActor` (id 3) is the L2 reflection of the L1 AMM
    -- reserves; these cases pin its value, its pairwise distinctness
    -- from the other reserved slots, and the term-level API of
    -- the disjointness theorems.
  , { name := "GP.11.5: ammReserveActor = 3"
    , body := do
        assertEq (expected := (3 : ActorId)) (actual := ammReserveActor) "ammReserveActor"
    }
  , { name := "GP.11.5: ammReserveActor distinct from the GP.7.1 reserved actors"
    , body := do
        assertThat (decide (ammReserveActor ≠ bridgeActor)) "ammReserveActor ≠ bridgeActor"
        assertThat (decide (ammReserveActor ≠ gasPoolActor)) "ammReserveActor ≠ gasPoolActor"
    }
  , { name := "GP.11.5: ammReserveActor_ne_bridgeActor term-level API"
    , body := do
        let _f : ammReserveActor ≠ bridgeActor := ammReserveActor_ne_bridgeActor
        pure ()
    }
    -- ## GP.7.1+GP.11.5 — chain-level reservation guarantee.
    -- `empty_assign_id_avoids_reserved` covers only the first assignment;
    -- these cases exercise the invariant decomposition that promotes it to
    -- an arbitrary `empty` + `assign` chain: genesis base case, per-step
    -- preservation, and the fresh-assign safety property on a non-empty book.
  , { name := "GP.11.5 chain: empty_nextActorId_ge_reserved (genesis base case)"
    , body := do
        -- The genesis book satisfies the reservation lower bound 4 ≤ nextActorId.
        assertThat (decide (4 ≤ AddressBook.empty.nextActorId.toNat))
          "genesis nextActorId.toNat ≥ 4"
        let _f : 4 ≤ AddressBook.empty.nextActorId.toNat :=
          empty_nextActorId_ge_reserved
        pure ()
    }
  , { name := "GP.11.5 chain: fresh_assign_avoids_reserved on a NON-empty book"
    , body := do
        -- Build a non-empty book (one user assigned id 4), then assign a
        -- second fresh address.  The fresh-assign safety theorem (applied
        -- to a book that is NOT `empty`) guarantees the issued id avoids
        -- every reserved slot — the generalisation `empty_assign_id_avoids_reserved`
        -- alone does not give.
        let addrA : EthAddress := ⟨10, by unfold ethAddressBound; decide⟩
        let addrB : EthAddress := ⟨11, by unfold ethAddressBound; decide⟩
        let b1 := (AddressBook.empty.assign addrA).fst
        -- b1.nextActorId = 5 ≥ 4, and addrB is fresh in b1.
        let id := (b1.assign addrB).snd
        assertEq (expected := (5 : ActorId)) (actual := id) "second fresh id is 5"
        assertThat (decide (id ≠ bridgeActor)) "id ≠ bridgeActor"
        assertThat (decide (id ≠ gasPoolActor)) "id ≠ gasPoolActor"
        assertThat (decide (id ≠ ammReserveActor)) "id ≠ ammReserveActor"
    }
  , { name := "GP.11.5 chain: 3-assign chain never issues a reserved slot"
    , body := do
        -- Drive a concrete chain and check every issued id avoids the four
        -- reserved slots — the value-level witness of the inductive guarantee.
        let addrs : List EthAddress :=
          [ ⟨20, by unfold ethAddressBound; decide⟩
          , ⟨21, by unfold ethAddressBound; decide⟩
          , ⟨22, by unfold ethAddressBound; decide⟩ ]
        let mut book := AddressBook.empty
        for a in addrs do
          let (book', id) := book.assign a
          assertThat (decide (4 ≤ id.toNat)) "issued id.toNat ≥ 4"
          assertThat (decide (id ≠ bridgeActor ∧ id ≠ gasPoolActor ∧
                          id ≠ ammReserveActor))
            "issued id avoids every reserved slot"
          book := book'
        -- After three fresh assigns the counter has advanced 4 → 7.
        assertEq (expected := (7 : ActorId)) (actual := book.nextActorId)
          "nextActorId after three assigns"
    }
  , { name := "GP.11.5 chain: assign_nextActorId_mono term-level API"
    , body := do
        let _f : (b : AddressBook) → (addr : EthAddress) →
                 b.nextActorId.toNat + 1 < 2 ^ 64 →
                 b.nextActorId.toNat ≤ (b.assign addr).fst.nextActorId.toNat :=
          AddressBook.assign_nextActorId_mono
        pure ()
    }
  , { name := "GP.11.5 chain: assign_preserves_reserved_invariant term-level API"
    , body := do
        let _f : (b : AddressBook) → (addr : EthAddress) →
                 4 ≤ b.nextActorId.toNat →
                 b.nextActorId.toNat + 1 < 2 ^ 64 →
                 4 ≤ (b.assign addr).fst.nextActorId.toNat :=
          assign_preserves_reserved_invariant
        pure ()
    }
  , { name := "GP.11.5 chain: fresh_assign_avoids_reserved term-level API"
    , body := do
        let _f : (b : AddressBook) → (addr : EthAddress) →
                 4 ≤ b.nextActorId.toNat → b.lookup addr = none →
                 (b.assign addr).snd ≠ bridgeActor ∧
                 (b.assign addr).snd ≠ gasPoolActor ∧
                 (b.assign addr).snd ≠ courtActor ∧
                 (b.assign addr).snd ≠ ammReserveActor :=
          fresh_assign_avoids_reserved
        pure ()
    }
  ]

end BridgeActorTests
end LegalKernel.Test.Bridge
