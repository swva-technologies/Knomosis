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
state commitment.  Whoever refutes a claim opens every cell a step
writes against that commitment (`MultiProof.lean`), and a `CellTag`
names each one.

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
import LegalKernel.FaultProof.Records
import LegalKernel.FaultProof.Smt

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Governance (RoomId ProposalId)
open LegalKernel.Swaps (RoundId)
open LegalKernel.Deals (PoolId DealId)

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
  -- Kinds 7 to 12 are RETIRED: they mirrored the L1 bridge's swap pool, its
  -- BOLD limits and its kill switch, which nothing on L2 reads.
  /-- An actor's action budget.  Tag 13. -/
  | budget (actor : ActorId)
  -- Kind 14 (`actionCost`) is RETIRED: what an action is charged comes
  -- from L1's record of its posting, not from the state.
  /-- A room.  Tag 15. -/
  | room (room : RoomId)
  /-- The turn an account became a member of a room.  Tag 16. -/
  | role (room : RoomId) (actor : ActorId)
  /-- A proposal.  Tag 17. -/
  | proposal (room : RoomId) (number : ProposalId)
  /-- How an account voted on a proposal.  Tag 18. -/
  | vote (room : RoomId) (number : ProposalId) (voter : ActorId)
  /-- The swap pool.  Tag 19. -/
  | swapPool
  /-- A swap round with unpaid orders.  Tag 20. -/
  | swapRound (number : RoundId)
  /-- What an account paid into a round of one resource.  Tag 21. -/
  | swapOrder (number : RoundId) (fromResource : ResourceId) (actor : ActorId)
  /-- A record of one of the laws, by its key.  The key says the tag
      (`RecordKey.kind`). -/
  | record (key : RecordKey)
  deriving Repr, DecidableEq

namespace CellTag

@[inherit_doc RecordKey.juryPool, match_pattern]
abbrev juryPool (pool : PoolId) : CellTag := .record (.juryPool pool)
@[inherit_doc RecordKey.juryPlace, match_pattern]
abbrev juryPlace (pool : PoolId) (place : UInt64) : CellTag := .record (.juryPlace pool place)
@[inherit_doc RecordKey.dealCount, match_pattern]
abbrev dealCount (payer : ActorId) : CellTag := .record (.dealCount payer)
@[inherit_doc RecordKey.deal, match_pattern]
abbrev deal (id : DealId) : CellTag := .record (.deal id)
@[inherit_doc RecordKey.ballot, match_pattern]
abbrev ballot (id : DealId) (juror : ActorId) : CellTag := .record (.ballot id juror)

end CellTag

/-- Project a `CellTag` to its discriminator index, for canonical
    encoding and equality dispatch.  Aligns with the Solidity-side
    enum.  The frozen tag indices are:
    0 = balance, 1 = nonce, 2 = registry, 3 = localPolicy,
    4 = bridgeConsumed, 5 = bridgePending, 6 = bridgeNextWdId,
    7 to 12 = RETIRED (mirrors of the L1 bridge; permanent holes,
    never reused),
    13 = budget, 14 = RETIRED, 15 = room, 16 = role,
    17 = proposal, 18 = vote, 19 = swapPool, 20 = swapRound,
    21 = swapOrder, 22 = juryPool, 23 = juryPlace, 24 = dealCount,
    25 = deal, 26 = ballot.

    **0–6 are frozen** (they are mirrored in the Solidity `CellKind`
    enum and pinned by the cross-stack corpus); 7–26 append to them.
    Indices are never reused or reordered. -/
def CellTag.kindIndex : CellTag → Nat
  | .balance _ _                => 0
  | .nonce _                    => 1
  | .registry _                 => 2
  | .localPolicy _              => 3
  | .bridgeConsumed _           => 4
  | .bridgePending _            => 5
  | .bridgeNextWdId             => 6
  -- 7 to 12 are RETIRED mirrors of the L1 bridge, reserved holes.
  | .budget _              => 13
  -- 14 is the RETIRED action cost, a reserved hole.
  | .room _                   => 15
  | .role _ _                 => 16
  | .proposal _ _             => 17
  | .vote _ _ _               => 18
  | .swapPool                 => 19
  | .swapRound _              => 20
  | .swapOrder _ _ _          => 21
  | .record k                 => k.kind

/-- The two key components of a `CellTag`.  Singleton cells (the
    bridge scalars) carry `(0, 0)`; the kind index is what
    distinguishes them. -/
def CellTag.keyParts : CellTag → Nat × Nat
  | .balance r a                => (r.toNat, a.toNat)
  | .nonce a                    => (a.toNat, 0)
  | .registry a                 => (a.toNat, 0)
  | .localPolicy a              => (a.toNat, 0)
  -- `DepositId` / `WithdrawalId` are `Nat` already, so no `.toNat`.
  | .bridgeConsumed d           => (d, 0)
  | .bridgePending w            => (w, 0)
  | .bridgeNextWdId             => (0, 0)
  | .budget a              => (a.toNat, 0)
  | .room r                   => (r.toNat, 0)
  | .role r a                 => (r.toNat, a.toNat)
  -- A proposal's room and number share a word: two 8-byte halves.
  | .proposal r n             => (r.toNat * 2 ^ 64 + n.toNat, 0)
  | .vote r n a               => (r.toNat * 2 ^ 64 + n.toNat, a.toNat)
  | .swapPool                 => (0, 0)
  | .swapRound n              => (n.toNat, 0)
  -- A round and a resource share a word in the same way.
  | .swapOrder n r a          => (n.toNat * 2 ^ 64 + r.toNat, a.toNat)
  | .record k                 => k.parts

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
