-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.Cell: `CellTag`, the cells of a state
(Workstream H §12 / WU H.3.1).

The L1 step VM does not hold the `ExtendedState`, only the 32-byte
state commitment.  When the bisection game narrows to a single disputed
step, the responding party opens every cell the step writes against
that commitment (`MultiProof.lean`), and a `CellTag` names each one.

**Granularity rationale (WU H.3 design notes).**  Cells are tagged
by their logical sub-state + key:

  * `balance r a`   — the actor `a`'s balance at resource `r`
                      (inner BalanceMap leaf).
  * `nonce a`       — actor `a`'s next-expected nonce.
  * `registry a`    — actor `a`'s registered public key (CBE bytes).
  * `localPolicy a` — actor `a`'s declared local policy.
  * `bridgeConsumed d` — whether L1 deposit `d` has been credited.
  * `bridgePending wd` — pending L2→L1 withdrawal `wd`'s payload.
  * `bridgeNextWdId`  — the next-withdrawal-id counter.
  * `room`, `role`, `proposal`, `vote` — a governed room's records.

This module is **not** part of the trusted computing base.  Bugs
here would only affect the deployment-side fault-proof tooling;
the kernel's invariant proofs are unaffected.  All theorems hold
without any new axioms.
-/

import LegalKernel.Authority.Crypto
import LegalKernel.Authority.Nonce
import LegalKernel.Bridge.State
import LegalKernel.Encoding.Encodable
import LegalKernel.FaultProof.Smt

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Governance (RoomId ProposalId)

/-! ## State commitment type

Declared here rather than beside `commitExtendedState` because the
cell layer has to name it — `commitExtendedStateSmt` is a state
commitment built out of cells, so the type must sit below both the
cell reader and the commitment function that consumes it.  The
`abbrev` is `ByteArray` either way, so no consumer moves. -/

/-- The 32-byte top-level state commitment.  The sequencer
    publishes this value to L1 as the "state root"; the L1
    fault-proof game contract holds it for dispute resolution. -/
abbrev StateCommit : Type := ByteArray

/-! ## `CellTag` (§12.1.4) -/

/-- The tag identifying which sub-state + cell key an opening
    references.  Each variant maps to exactly one of the five
    sub-state SMTs (the kernel's inner `BalanceMap` tree, the
    nonce ledger, the key registry, the local-policies table,
    the bridge consumed-deposit map) or to the standalone
    `bridgeNextWdId` counter (which has no SMT — it's a single
    `Nat`).

    The ordering here is the canonical CBE-encoder order; the
    Solidity-side `CellTag` enum mirrors this byte-for-byte.

    `DecidableEq` is required for cell-bundle bookkeeping (e.g.
    detecting duplicate cells in a bundle); `Repr` is for test-
    suite failure messages. -/
inductive CellTag
  /-- A `(resource, actor)` balance cell.  Frozen tag 0. -/
  | balance        (resource : ResourceId) (actor : ActorId)
  /-- An actor's next-expected nonce.  Frozen tag 1. -/
  | nonce          (actor : ActorId)
  /-- An actor's registry entry (public key).  Frozen tag 2. -/
  | registry       (actor : ActorId)
  /-- An actor's declared local policy.  Frozen tag 3. -/
  | localPolicy    (actor : ActorId)
  /-- A bridge `consumed` map entry indexed by `DepositId`.
      Frozen tag 4. -/
  | bridgeConsumed (depositId : DepositId)
  /-- A bridge `pending` map entry indexed by `WithdrawalId`.
      Frozen tag 5. -/
  | bridgePending  (withdrawalId : WithdrawalId)
  /-- The bridge `nextWdId` counter (no key needed; singleton).
      Frozen tag 6. -/
  | bridgeNextWdId
  -- Kinds 7 (`bridgeAmmReserveEth`) and 8 (`bridgeAmmReserveBold`)
  -- are RETIRED with the excised L1 embedded AMM: the book fields
  -- they opened are gone from `BridgeState`, so the kinds stay
  -- reserved as permanent holes and no cell may ever reuse them.
  /-- GP.11.8 BOLD circuit-breaker flag.  Tag 9. -/
  | bridgeBoldCircuitClosed
  /-- GP.11.8 per-BOLD TVL cap.  Tag 10. -/
  | bridgeBoldTvlCap
  /-- GP.11.8 per-BOLD total locked value.  Tag 11. -/
  | bridgeBoldTotalLockedValue
  /-- GP.11.10 AMM kill-switch flag.  Tag 12. -/
  | bridgeAmmDisabled
  /-- An actor's action budget.  Tag 13. -/
  | budget (actor : ActorId)
  /-- The budget one action costs its signer.  Tag 14. -/
  | actionCost
  /-- A room.  Tag 15. -/
  | room (room : RoomId)
  /-- The turn an account became a member of a room.  Tag 16. -/
  | role (room : RoomId) (actor : ActorId)
  /-- A proposal.  Tag 17. -/
  | proposal (room : RoomId) (number : ProposalId)
  /-- How an account voted on a proposal.  Tag 18. -/
  | vote (room : RoomId) (number : ProposalId) (voter : ActorId)
  deriving Repr, DecidableEq

/-- Project a `CellTag` to its discriminator index, for canonical
    encoding and equality dispatch.  Aligns with the Solidity-side
    enum.  The frozen tag indices are:
    0 = balance, 1 = nonce, 2 = registry, 3 = localPolicy,
    4 = bridgeConsumed, 5 = bridgePending, 6 = bridgeNextWdId,
    7 and 8 = RETIRED (the excised L1-AMM book mirrors; permanent
    holes, never reused),
    9 = bridgeBoldCircuitClosed, 10 = bridgeBoldTvlCap,
    11 = bridgeBoldTotalLockedValue, 12 = bridgeAmmDisabled,
    13 = budget, 14 = actionCost, 15 = room, 16 = role,
    17 = proposal, 18 = vote.

    **0–6 are frozen** (they are mirrored in the Solidity `CellKind`
    enum and pinned by the cross-stack corpus); 7–18 append to them.
    Indices are never reused or reordered. -/
def CellTag.kindIndex : CellTag → Nat
  | .balance _ _                => 0
  | .nonce _                    => 1
  | .registry _                 => 2
  | .localPolicy _              => 3
  | .bridgeConsumed _           => 4
  | .bridgePending _            => 5
  | .bridgeNextWdId             => 6
  -- 7 and 8 are the RETIRED book-mirror kinds — reserved holes.
  | .bridgeBoldCircuitClosed    => 9
  | .bridgeBoldTvlCap           => 10
  | .bridgeBoldTotalLockedValue => 11
  | .bridgeAmmDisabled          => 12
  | .budget _              => 13
  | .actionCost               => 14
  | .room _                   => 15
  | .role _ _                 => 16
  | .proposal _ _             => 17
  | .vote _ _ _               => 18

/-- The two key components of a `CellTag`.  Singleton cells (the
    bridge scalars, the action cost) carry `(0, 0)`; the
    kind index is what distinguishes them. -/
def CellTag.keyParts : CellTag → Nat × Nat
  | .balance r a                => (r.toNat, a.toNat)
  | .nonce a                    => (a.toNat, 0)
  | .registry a                 => (a.toNat, 0)
  | .localPolicy a              => (a.toNat, 0)
  -- `DepositId` / `WithdrawalId` are `Nat` already, so no `.toNat`.
  | .bridgeConsumed d           => (d, 0)
  | .bridgePending w            => (w, 0)
  | .bridgeNextWdId             => (0, 0)
  | .bridgeBoldCircuitClosed    => (0, 0)
  | .bridgeBoldTvlCap           => (0, 0)
  | .bridgeBoldTotalLockedValue => (0, 0)
  | .bridgeAmmDisabled          => (0, 0)
  | .budget a              => (a.toNat, 0)
  | .actionCost               => (0, 0)
  | .room r                   => (r.toNat, 0)
  | .role r a                 => (r.toNat, a.toNat)
  -- A proposal's room and number share a word: two 8-byte halves.
  | .proposal r n             => (r.toNat * 2 ^ 64 + n.toNat, 0)
  | .vote r n a               => (r.toNat * 2 ^ 64 + n.toNat, a.toNat)

/-- `(kindIndex, keyA, keyB)` — the canonical flat projection of a
    cell tag.

    One source of truth for a destructuring that had been written
    out three times (the SMT key derivation, the cell-proof JSON
    formatter, and the cross-stack fixture writer), each an
    exhaustive match that had to be extended in lockstep.  A
    divergence between them is a cross-stack key mismatch — the
    failure mode where a proof for one cell verifies against
    another. -/
def CellTag.flatKey (t : CellTag) : Nat × Nat × Nat :=
  let (a, b) := t.keyParts
  (t.kindIndex, a, b)


end FaultProof
end LegalKernel
