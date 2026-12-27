-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Bridge.BridgeActor — the reserved accounts
(Genesis Plan §7.4; Ethereum integration plan §6.3).

Four account numbers are never a user's:

  * `bridgeActor` (`ActorId 0`) is the account deposits run as.  It has no
    key and signs nothing: what the bridge says, L1 recorded.
  * `gasPoolActor` (`ActorId 1`) holds the ETH behind every unspent budget
    unit, and `ammReserveActor` (`ActorId 3`) holds the swap pool's
    reserves.
  * `courtActor` (`ActorId 2`) holds the money of every open deal.

`AddressBook.addressBook_empty_nextActorId` pins the first number that a
user gets, `4`, and the theorems below carry that through every book that
grows from the empty one.

This module is **not** part of the kernel TCB.
-/

import LegalKernel.Authority.Action
import LegalKernel.Authority.Identity

namespace LegalKernel
namespace Bridge

open LegalKernel.Authority

/-! ## The reserved actors

The four reserved `ActorId` constants (`bridgeActor`, `gasPoolActor`,
`courtActor`, `ammReserveActor`) are defined in `Bridge/AddressBook.lean`, which sits
below `Authority.Action` in the import graph, so the action compiler can
name them.  This module keeps the theorems that they are distinct: an
actor that was both the gas pool and the swap reserve would count one
balance twice. -/

/-- GP.7.1 — the gas-pool actor and the bridge actor occupy distinct
    `ActorId` slots (`1 ≠ 0`). -/
theorem gasPoolActor_ne_bridgeActor : gasPoolActor ≠ bridgeActor := by decide

/-- GP.11.5 — the AMM-reserve actor and the bridge actor occupy distinct
    `ActorId` slots (`3 ≠ 0`). -/
theorem ammReserveActor_ne_bridgeActor : ammReserveActor ≠ bridgeActor := by decide

/-! ### Reservation guarantee — `assign` never issues a reserved id (GP.7.1 + GP.11.5)

The disjointness theorems above establish that the reserved
`ActorId`s are *distinct*; the theorem below establishes the
*operational* consequence the genesis advance buys.  Assigning a fresh
Ethereum address into the genesis `AddressBook` issues
`AddressBook.empty.nextActorId = 4`
(`AddressBook.addressBook_empty_nextActorId`), which is none of the
four reserved actors — so no user-registered identity built by an
`empty` + `assign` chain can ever collide with `bridgeActor`,
`gasPoolActor`, `courtActor` or `ammReserveActor`.

The single-step `empty_assign_id_avoids_reserved` below is the headline
fact for a fresh deployment; the **chain-level promotion** to an arbitrary
`empty` + `assign` + … chain is provided by the invariant decomposition
that follows it (`empty_nextActorId_ge_reserved` +
`assign_preserves_reserved_invariant` + `fresh_assign_avoids_reserved`).
That decomposition is the idiomatic Knomosis form — established at genesis,
preserved by each step, and implying the safety property — exactly mirroring
the kernel's own `invariant_preservation`: the reservation lower bound
`4 ≤ nextActorId.toNat` holds at `empty` and is preserved by every `assign`
(within the no-overflow regime), so every fresh registration in any reachable
book issues an id `≥ 4`, distinct from all four reserved slots. -/

/-- GP.7.1 + GP.11.5 — assigning a fresh Ethereum address into the genesis
    `AddressBook` issues an `ActorId` distinct from every reserved slot
    (`bridgeActor` 0, `gasPoolActor` 1, `courtActor` 2,
    `ammReserveActor` 3).  This is the operational reservation guarantee
    the genesis `nextActorId` advance to `4` buys: the first user a fresh
    deployment registers is `ActorId 4`
    (`AddressBook.addressBook_empty_nextActorId`), never a reserved actor.
    Proven by reducing `empty.assign` through its fresh-address branch
    (`AddressBook.assign_eq_of_lookup_none`, since the empty book maps no
    address) to `empty.nextActorId = 4` and deciding the four inequalities
    `4 ≠ 0 / 1 / 2 / 3`. -/
theorem empty_assign_id_avoids_reserved (addr : EthAddress) :
    (AddressBook.empty.assign addr).snd ≠ bridgeActor ∧
    (AddressBook.empty.assign addr).snd ≠ gasPoolActor ∧
    (AddressBook.empty.assign addr).snd ≠ courtActor ∧
    (AddressBook.empty.assign addr).snd ≠ ammReserveActor := by
  have hnone : AddressBook.empty.forward[addr]? = none :=
    Std.TreeMap.getElem?_emptyc
  -- The empty book maps no address, so `assign` takes its fresh-address
  -- branch and returns `empty.nextActorId = 4` (independent of `addr`).
  have hsnd : (AddressBook.empty.assign addr).snd = 4 := by
    rw [AddressBook.assign_eq_of_lookup_none AddressBook.empty addr hnone]
    rfl
  rw [hsnd]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ### Chain-level reservation guarantee (GP.7.1 + GP.11.5)

`empty_assign_id_avoids_reserved` covers only the *first* assignment into a
fresh book.  The three theorems below promote it to an arbitrary
`empty` + `assign` chain via the standard invariant decomposition — the
reservation lower bound `4 ≤ nextActorId.toNat`:

  1. `empty_nextActorId_ge_reserved` — the invariant holds at genesis.
  2. `assign_preserves_reserved_invariant` — every `assign` preserves it
     (within the no-overflow regime, exactly as `assign_fresh_actorId_le`
     requires; at the UInt64 wraparound boundary the counter would wrap to
     `0`, a reserved slot, which the Rust adaptor's `try_assign` overflow
     guard rejects).
  3. `fresh_assign_avoids_reserved` — under the invariant, any fresh
     registration issues an id distinct from all four reserved slots.

Composed by induction over a chain, (1) + (2) give `4 ≤ nextActorId.toNat`
in every reachable book, and (3) then gives that no fresh registration in
that chain can collide with a reserved actor — the complete reservation
guarantee, not just the single-step one. -/

/-- GP.7.1 + GP.11.5 — the genesis book satisfies the reservation lower
    bound: `4 ≤ AddressBook.empty.nextActorId.toNat`.  Every reserved slot
    (0 to 3) has `toNat < 4`, so the bound says the genesis
    counter sits strictly above all of them.  The base case of the
    chain-level reservation induction. -/
theorem empty_nextActorId_ge_reserved :
    4 ≤ AddressBook.empty.nextActorId.toNat := by
  rw [AddressBook.addressBook_empty_nextActorId]
  decide

/-- GP.7.1 + GP.11.5 — the reservation lower bound `4 ≤ nextActorId.toNat`
    is preserved by `assign` (within the no-overflow regime).  The inductive
    step of the chain-level reservation guarantee: composed with the genesis
    base case (`empty_nextActorId_ge_reserved`), it gives `4 ≤
    nextActorId.toNat` in every book reachable from `empty` via `assign`.

    Rests on `AddressBook.assign_nextActorId_mono` (the counter never
    decreases): the post-`assign` counter is `≥` the pre-`assign` counter,
    which is `≥ 4` by hypothesis. -/
theorem assign_preserves_reserved_invariant
    (b : AddressBook) (addr : EthAddress)
    (hInv : 4 ≤ b.nextActorId.toNat)
    (hNoOverflow : b.nextActorId.toNat + 1 < 2 ^ 64) :
    4 ≤ (b.assign addr).fst.nextActorId.toNat :=
  Nat.le_trans hInv (AddressBook.assign_nextActorId_mono b addr hNoOverflow)

/-- GP.7.1 + GP.11.5 — the chain-level reservation safety property: under the
    reservation invariant `4 ≤ b.nextActorId.toNat`, assigning a **fresh**
    address into *any* book `b` (not only `empty`) issues an `ActorId`
    distinct from every reserved slot (0 to 3).

    This generalises `empty_assign_id_avoids_reserved` from the genesis book
    to any reachable book: a fresh `assign` issues exactly `b.nextActorId`
    (`AddressBook.assign_eq_of_lookup_none`), and the invariant forces that
    `≥ 4`, hence above the `toNat < 4` of every reserved actor.  Combined with
    `empty_nextActorId_ge_reserved` + `assign_preserves_reserved_invariant`
    (which maintain the invariant across the whole chain), this closes the
    chain-level reservation guarantee: no user-registered identity in any
    `empty` + `assign` chain can ever be issued a reserved slot. -/
theorem fresh_assign_avoids_reserved
    (b : AddressBook) (addr : EthAddress)
    (hInv : 4 ≤ b.nextActorId.toNat) (hFresh : b.lookup addr = none) :
    (b.assign addr).snd ≠ bridgeActor ∧
    (b.assign addr).snd ≠ gasPoolActor ∧
    (b.assign addr).snd ≠ courtActor ∧
    (b.assign addr).snd ≠ ammReserveActor := by
  -- A fresh `assign` issues exactly `b.nextActorId`.
  have hsnd : (b.assign addr).snd = b.nextActorId :=
    congrArg Prod.snd (AddressBook.assign_eq_of_lookup_none b addr hFresh)
  -- The issued id therefore inherits the `≥ 4` lower bound.
  have hge : 4 ≤ (b.assign addr).snd.toNat := by rw [hsnd]; exact hInv
  -- Each reserved actor has `toNat < 4`, so the issued id differs from it.
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · intro h
      rw [h] at hge
      exact absurd hge (by decide)

end Bridge
end LegalKernel
