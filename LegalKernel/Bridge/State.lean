-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Bridge.State — Workstream C.1 (`docs/dev_history/ethereum_integration_plan.md` §7.1).

The bridge ledger that tracks the L1 ↔ L2 deposit / withdrawal flow.
A `BridgeState` carries:

  * `consumed`   — the set of L1 deposit-receipt hashes that have
                   been credited on L2, indexed by the canonical
                   numeric (BE-decoded) form of the receipt hash.
                   Each entry is a `DepositRecord` carrying the
                   `(resource, amount)`
                   metadata required by the bridge accounting
                   theorems (§7.6 / §15E).
  * `pending`    — the set of withdrawal requests awaiting L1
                   redemption, indexed by an internal monotonically-
                   increasing `WithdrawalId`.  Each entry is a
                   `PendingWithdrawal` carrying the
                   `(resource, recipient, amount, position)` data.
  * `nextWdId`   — the next withdrawal id to assign on the next
                   `withdraw` action.

Design notes:

  * `DepositId : Type := Nat` (rather than the integration plan's
    sketch of `ByteArray`).  The runtime adaptor parses a 32-byte
    L1 deposit-receipt hash and converts it to its canonical big-
    endian numeric form at the bridge boundary; conversion is
    injective on fixed-length 32-byte inputs.  The Nat
    representation lets `consumed` be a `Std.TreeMap Nat _ compare`
    (using Lean core's lawful `compare` on `Nat`) without having to
    introduce a custom `ByteArray` comparator and re-prove the
    `TransCmp` / `LawfulEqCmp` laws for it.  Documented as a
    deviation from §7.1.1 in the integration plan.

  * `DepositRecord` is the audit-2 amendment to §7.1.1 (the original
    sketch tracked `consumed : TreeMap DepositId Unit`, but the
    bridge accounting theorem requires per-deposit metadata, so the
    value type is a record of the resource and the amount).

  * `BridgeState` is a structural record; deployments construct
    `BridgeState.empty` at genesis and let the kernel-side machinery
    update it through `applyActionToBridgeState` (defined in
    `LegalKernel/Bridge/Admissible.lean` to keep this module
    Authority-layer-independent).

This module is **not** part of the kernel TCB.  Bugs here would
weaken the bridge's accounting guarantees but cannot violate any
kernel invariant.

Coverage map:

  * §7.1.1 (WU C.1.1) — `DepositId`, `WithdrawalId`,
    `DepositRecord`, `PendingWithdrawal`, `BridgeState`,
    `BridgeState.empty`, the four `empty_*_*` smoke-test
    theorems.
-/

import LegalKernel.Kernel
import LegalKernel.RBMapLemmas
import LegalKernel.Bridge.AddressBook

open Std

namespace LegalKernel
namespace Bridge

/-! ## DepositId / WithdrawalId scalar types -/

/-- A deposit's number.  The L1 inbox numbers the deposits it takes from 0 on,
    without gaps. -/
abbrev DepositId : Type := Nat

/-- A monotonically-increasing per-bridge withdrawal index.  Assigned
    at L2-side `withdraw` time and used as the L1-redemption
    coordinate. -/
abbrev WithdrawalId : Type := Nat

/-! ## PendingWithdrawal -/

/-- One pending L2 withdrawal, awaiting L1 redemption. -/
structure PendingWithdrawal where
  /-- The resource being withdrawn. -/
  resource    : ResourceId
  /-- The L1 recipient address (raw bytes; resolved by the runtime
      adaptor via `EthAddress.ofBytes`). -/
  recipient   : EthAddress
  /-- The withdrawn amount. -/
  amount      : Amount
  /-- The highest fee its owner accepts from who pays it on L1 before the
      bridge does. -/
  maxFee      : Amount
  /-- The place of the withdrawal in L1's list of actions, which says the
      turn it was made in. -/
  position    : Nat
  /-- The withdrawal's id: its key in `BridgeState.pending`.  Two
      withdrawals of the same amount to the same address differ in it, so
      L1 can pay each record once.  `BridgeState.appendWithdrawal` sets it
      to the key it inserts at, whatever it was. -/
  wdId        : WithdrawalId := 0
  deriving Repr, DecidableEq

/-! ## BridgeState -/

/-- The bridge's ledger on L2.

    Deposits are credited in the order of their numbers, so the number of the
    next says which have been.  `BridgeState.empty` is the genesis state. -/
structure BridgeState where
  /-- The number of the next deposit to credit: how many have been. -/
  nextDeposit : DepositId
  /-- The set of pending L2 withdrawals awaiting L1 redemption. -/
  pending  : TreeMap WithdrawalId PendingWithdrawal compare
  /-- The next withdrawal id to assign on the next `withdraw`
      action.  Monotonically increases; never reused. -/
  nextWdId : WithdrawalId
  deriving Repr

namespace BridgeState

/-- The genesis bridge state: nothing credited, nothing pending, next
    withdrawal id 0. -/
def empty : BridgeState where
  nextDeposit := 0
  pending  := ∅
  nextWdId := 0

/-- §7.1.1 smoke-test: `BridgeState.empty.pending` is the empty
    `TreeMap`. -/
theorem empty_pending_empty :
    (empty.pending : TreeMap WithdrawalId PendingWithdrawal compare) = ∅ := rfl

/-- §7.1.1 smoke-test: `BridgeState.empty.nextWdId = 0`. -/
theorem empty_nextWdId_zero :
    empty.nextWdId = 0 := rfl

/-! ## Convenience accessors / mutators -/

/-- Count the deposit that was credited. -/
@[inline] def countDeposit (bs : BridgeState) : BridgeState :=
  { bs with nextDeposit := bs.nextDeposit + 1 }

/-- Insert a pending withdrawal at `bs.nextWdId` and bump the
    counter.

    The inserted record's `wdId` is OVERWRITTEN with the key rather
    than taken from the caller.  That is what makes "the leaf's claimed
    id is the key it sits at" unrepresentable-to-violate here, instead
    of an invariant maintained by convention at each call site — and
    the L1 binds a submitted proof's index to that field, so a
    disagreement would be a redemption failure rather than a caught
    error. -/
@[inline] def appendWithdrawal (bs : BridgeState) (wd : PendingWithdrawal) :
    BridgeState :=
  { bs with
    pending  := bs.pending.insert bs.nextWdId { wd with wdId := bs.nextWdId }
    nextWdId := bs.nextWdId + 1 }

/-- `appendWithdrawal` inserts a record whose `wdId` IS the key it
    occupies.  The structural invariant, stated so consumers can use
    it rather than re-deriving it. -/
theorem appendWithdrawal_wdId_eq_key (bs : BridgeState) (wd : PendingWithdrawal) :
    ((bs.appendWithdrawal wd).pending[bs.nextWdId]?).map (·.wdId)
      = some bs.nextWdId := by
  simp [appendWithdrawal]

end BridgeState

end Bridge
end LegalKernel
