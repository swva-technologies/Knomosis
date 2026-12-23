-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Events.Types — the §8.9.2 `Event` inductive.

Phase 5 WU 5.6.  Defines the deployment-facing `Event` type that
indexers, dashboards, and observers consume.  Events are
*observations* derived deterministically from log entries (Genesis
Plan §8.9.1); they are NOT separate from the kernel — every event is
a function of a `LogEntry` (`SignedAction` + pre/post state).

Phase-5 scope.  The Genesis Plan §8.9.2 enumerates seven event
constructors:

  ```
  inductive Event
    | balanceChanged   (r : ResourceId) (a : ActorId) (oldV newV : Amount)
    | nonceAdvanced    (a : ActorId) (oldN newN : Nonce)
    | identityRegistered (a : ActorId) (key : PublicKey)
    | identityRevoked  (a : ActorId)
    | timeRecorded     (t : Nat)
  ```

The gas-pool, bridge and policy events were appended after them.  The
constructor list is **append-only**: an index is never reassigned, and
a deleted constructor leaves a permanent hole.

This module is **not** part of the trusted computing base.  Bugs
here produce wrong observations, but cannot violate any kernel
invariant.
-/

import LegalKernel.Kernel
import LegalKernel.Authority.Crypto
import LegalKernel.Authority.LocalPolicy
import LegalKernel.Bridge.AddressBook
import LegalKernel.Bridge.State

namespace LegalKernel
namespace Events

/-! ## The `Event` inductive (§8.9.2)

Each constructor records *what changed* in domain-friendly
vocabulary.  Indexers consume events without re-deriving them from
`State` diffs; the event vocabulary is designed for query efficiency
without constraining the kernel.

**Constructor-ordering policy (append-only).**  The indices are part
of the canonical event encoding (`Event.tag` below lists them): new
constructors are appended, and a deleted one leaves its index
unused. -/

open LegalKernel.Authority

/-- The set of observable events the runtime extracts from each log
    entry. -/
inductive Event
  /-- A balance changed for `(resource, actor)`.  The `oldV` and
      `newV` fields are the pre / post values from the kernel's
      view; subscribers can compute the delta as `newV - oldV` (or
      detect a debit when `oldV > newV`). -/
  | balanceChanged   (r : ResourceId) (a : ActorId) (oldV newV : Amount)
  /-- An actor's nonce advanced.  The `oldN` and `newN` fields are
      the pre / post values from the nonce ledger.  By the §8.5
      `expectsNonce_strict_mono` lemma, `newN = oldN + 1` always —
      we record both values for indexer convenience (an indexer can
      verify the strict-mono property without reading the kernel
      proofs). -/
  | nonceAdvanced    (a : ActorId) (oldN newN : Nonce)
  /-- An actor's `PublicKey` was registered or rotated.  Emitted by
      the `replaceKey` action (Phase 3 WU 3.10) — the rotation
      semantics make "register" and "rotate" the same observable
      action at the event layer.  Deployments distinguish first-time
      registration from rotation by inspecting the pre-state's
      registry. -/
  | identityRegistered (a : ActorId) (key : PublicKey)
  /-- An actor's `PublicKey` registration was revoked.  Reserved for
      a future `revokeKey` Action constructor; Phase 5's `Action`
      layer does not currently emit this event (no revoke action
      has landed). -/
  | identityRevoked  (a : ActorId)
  /-- A timestamp was recorded into deployment-level state.  Used by
      deployments that track an external time oracle; Phase 5's
      core action set does not currently emit this event. -/
  | timeRecorded     (t : Nat)
  /-- A reward of `amount` units of `resource` was issued to
      `recipient` (Phase-6 incentive-integration amendment).
      Emitted IN ADDITION to `balanceChanged` so indexers can
      distinguish "reward-class transfer" (intended payout from
      a deployment-supplied reward policy) from "regular
      transfer" without re-deriving the action's intent.
      Frozen index 8.

      Unlike `balanceChanged`, this event is NOT delta-filtered:
      a `reward _ _ 0` action emits `rewardIssued _ _ 0` even
      when the recipient's balance does not change.  Indexers
      that want the kernel-level effect should subscribe to
      `balanceChanged`; indexers that want the policy-level
      intent should subscribe to `rewardIssued`. -/
  | rewardIssued     (resource : ResourceId) (recipient : ActorId)
                     (amount : Amount)
  /-- A bridge L2 → L1 withdrawal was scheduled for L1 redemption
      (Workstream C.5 / §7.5).  Carries the L2 sender, amount,
      destination L1 address, and the assigned `WithdrawalId`
      (derived from the post-state `BridgeState.nextWdId`).
      Frozen index 9. -/
  | withdrawalRequested (resource : ResourceId) (sender : ActorId)
                        (amount : Amount)
                        (recipientL1 : Bridge.EthAddress)
                        (withdrawalId : Bridge.WithdrawalId)
  /-- A bridge L1 → L2 deposit was credited on L2 (Workstream C.5 /
      §7.5).  Carries the L1 deposit-receipt id, the L2 recipient,
      the resource, and the credited amount.  Frozen index 10. -/
  | depositCredited     (resource : ResourceId) (recipient : ActorId)
                        (amount : Amount)
                        (depositId : Bridge.DepositId)
  /-- An actor declared a local policy (Workstream LP / LP.10).
      Carries the actor and the declared policy.  Indexers consume
      this event to maintain a per-actor "currently declared
      policy" view.  Frozen index 11.

      Emitted UNCONDITIONALLY on a successful `declareLocalPolicy`
      (mirroring the `rewardIssued` convention): an idempotent
      re-declaration of the same policy still emits the event, so
      indexers see a faithful audit trail of every policy state
      change attempt. -/
  | localPolicyDeclared (actor : ActorId) (policy : Authority.LocalPolicy)
  /-- An actor revoked their local policy (Workstream LP / LP.10).
      Carries the actor.  Frozen index 12. -/
  | localPolicyRevoked  (actor : ActorId)
  /-- A bridge `depositWithFee` was credited on L2 (Workstream GP
      §15E v1.0).  Carries the L1 deposit-receipt id, the L2
      recipient, the resource, the credited user amount, the
      pool amount, and the budget grant amount.  Indexers consume
      this event to maintain a per-actor "deposits received" view
      with the budget-grant breakdown.  Distinct from
      `depositCredited` (index 10) so consumers can distinguish
      legacy deposits from fee-split deposits.  Frozen index 16. -/
  | depositWithFeeCredited (resource : ResourceId) (recipient : ActorId)
                            (poolActor : ActorId)
                            (userAmount poolAmount : Amount)
                            (budgetGrant : Nat)
                            (depositId : Bridge.DepositId)
  /-- An L2 actor topped up their action budget (Workstream GP
      §15E v1.0).  Carries the signer (whose budget is
      incremented), the gas resource debited, the gas amount, the
      budget increment, and the poolActor receiving the gas.
      Indexers consume this event to maintain a per-actor
      "current epoch budget" view + the L2 gas-pool drain
      accounting.  Frozen index 17. -/
  | actionBudgetTopUp     (signer : ActorId) (gasResource : ResourceId)
                            (gasAmount : Amount) (budgetIncrement : Nat)
                            (poolActor : ActorId)
  /-- The gas pool was drained by `amount` units of `resource` to
      `sequencerActor` (Workstream GP §15E v1.0).  `extractEvents`
      emits it, after the two `balanceChanged` events, for every
      `transfer` from `Bridge.gasPoolActor` to `Bridge.sequencerActor`
      that moved a positive amount (the drain `gasPoolPolicy` permits);
      the indexer's pool view drains on it.  Frozen index 18. -/
  | gasPoolClaim          (resource : ResourceId) (sequencer : ActorId)
                            (amount : Amount)
  /-- A delegate topped up *another* actor's action budget
      (Workstream GP / GP.3.4 `topUpActionBudgetFor`).  Carries the
      `recipient` (whose budget is incremented), the `signer`
      (delegate/payer), the gas resource debited from the signer, the
      gas amount, the budget increment credited to the recipient, and
      the poolActor receiving the gas.  Distinct from
      `actionBudgetTopUp` because the budget target (`recipient`)
      differs from the payer (`signer`); indexers maintaining a
      per-actor budget view must credit the recipient, not the
      signer.  Frozen index 19. -/
  | delegatedActionBudgetTopUp (recipient signer : ActorId)
                            (gasResource : ResourceId) (gasAmount : Amount)
                            (budgetIncrement : Nat) (poolActor : ActorId)
  /-- An actor's per-epoch action budget was consumed by `amount`
      units (Workstream GP / GP.6.4).  Emitted by `extractEvents`
      on every successful admission whose signer is NOT exempt
      from consumption (i.e., signer ≠ bridgeActor) and whose
      `BudgetPolicy.bounded.actionCost > 0`.  Indexers consume this
      event to compute "current-epoch budget remaining" =
      `freeTier + grants_this_epoch − consumed_this_epoch`, the
      load-bearing semantics behind the deployment-UI promise
      "you have N actions remaining this epoch."  Distinct from the
      three grant events (`depositWithFeeCredited`,
      `actionBudgetTopUp`, `delegatedActionBudgetTopUp`), which
      track CREDITS to the budget ledger; `budgetConsumed` tracks
      DEBITS.  The bridgeActor exemption from GP.3.2.c means
      bridge-signed actions never emit `budgetConsumed` (the
      bridgeActor's L1-gas-gated authority makes L2 budget
      gating redundant).  Frozen index 20. -/
  | budgetConsumed         (actor : ActorId) (amount : Nat)
  -- Index 21 (`ammSwapExecuted`) is RETIRED.  It mirrored the L1
  -- embedded AMM's swaps; the L1 AMM was excised under the one-AMM
  -- L2-primary topology (the live swap event is
  -- `reserveSwapExecuted`, index 23).  The index stays reserved —
  -- the decoder refuses tag 21 and nothing may ever reuse it.
  /-- An `Action.reclaimAmmReserves` was applied (Workstream
      GP.11.10): the disabled AMM's frozen L2 reserve balance at
      `resource` was swept — exactly `amount`, the reserve actor's
      ENTIRE balance under the law's exact-sweep precondition — from
      `reserveActor` into `poolActor`.  Indexers consume this event
      to close out their AMM reserve views (the swept leg reads zero
      afterwards) and to attribute the matching gas-pool credit to
      the disaster-recovery flow rather than to ordinary pool inflow.
      Emitted at most once per resource per deployment in practice
      (the exact-sweep precondition rejects a second sweep of an
      already-zero reserve).  Frozen index 22. -/
  | ammReservesReclaimed   (resource : ResourceId) (amount : Amount)
                            (reserveActor poolActor : ActorId)
  /-- An `Action.reserveSwap` was applied (Workstream SB): `user`
      swapped `amountIn` of `fromResource` for `amountOut` of
      `toResource` against `reserveActor`'s live balances, priced
      in-kernel by `Bridge.AmmMath.getAmountOut` at the fixed
      `AmmMath.swapFeeBps`.  `amountOut` is the COMPUTED quote (the
      value actually credited), not the action's `minAmountOut`
      floor.  Indexers consume this event to maintain the L2 AMM
      reserve views and per-user trade history; unlike the
      bridge-attested `ammSwapExecuted` (21), this event has a user
      party and its amounts were derived by the kernel, not attested.
      Frozen index 23. -/
  | reserveSwapExecuted    (fromResource toResource : ResourceId)
                            (user : ActorId)
                            (amountIn amountOut : Amount)
                            (reserveActor : ActorId)
  /-- The AMM reserve was seeded from a deposit's fee split
      (Workstream SB): the `depositWithFee` seed leg credited
      `reserveActor` by `amount` at `resource`, attributable to the
      L1 deposit `depositId`.  Indexers consume this event to
      attribute reserve growth to deposit seeding rather than to
      swap flow.  The emission is wired when the `depositWithFee`
      seed leg lands (the corpus-cutover phase); the constructor is
      declared now so the event vocabulary is additive-stable.
      Frozen index 24. -/
  | reserveSeeded          (resource : ResourceId) (amount : Amount)
                            (reserveActor : ActorId)
                            (depositId : Bridge.DepositId)
  deriving Repr, DecidableEq

/-! ## §8.9.1.bis Event constructor-index projection (AR.6)

`Event.tag : Event → Nat` mirrors `Action.tag` in
`Authority/LocalPolicySemantics.lean`.  AR.6 / m-7: prior to this
function, the `Event` constructor index space was pinned by
docstring annotations only — there was no Lean-level checkable
contract.  Off-chain indexers consume the index as a wire-format
discriminator (see `docs/abi.md`).

Frozen indices (matching the per-constructor docstring annotations
above):

  0  — `balanceChanged`
  1  — `nonceAdvanced`
  2  — `identityRegistered`
  3  — `identityRevoked`         (reserved for future revoke action)
  4  — `timeRecorded`            (reserved for deployment time-oracle)
  5  — RETIRED (`disputeFiled`; never reuse)
  6  — RETIRED (`disputeWithdrawn`; never reuse)
  7  — RETIRED (`verdictApplied`; never reuse)
  8  — `rewardIssued`
  9  — `withdrawalRequested`
  10 — `depositCredited`
  11 — `localPolicyDeclared`
  12 — `localPolicyRevoked`
  13 — RETIRED (`faultProofGameOpened`; never reuse)
  14 — RETIRED (`faultProofBisectionStep`; never reuse)
  15 — RETIRED (`faultProofGameSettled`; never reuse)
  16 — `depositWithFeeCredited`  (Workstream GP §15E v1.0)
  17 — `actionBudgetTopUp`       (Workstream GP §15E v1.0)
  18 — `gasPoolClaim`            (Workstream GP §15E v1.0)
  19 — `delegatedActionBudgetTopUp` (Workstream GP / GP.3.4)
  20 — `budgetConsumed`          (Workstream GP / GP.6.4)
  21 — RETIRED (`ammSwapExecuted`; the excised L1-AMM mirror — never reuse)
  22 — `ammReservesReclaimed`    (Workstream GP / GP.11.10)
  23 — `reserveSwapExecuted`     (Workstream SB)
  24 — `reserveSeeded`           (Workstream SB)

The regression-tier pins live in `LegalKernel/Test/Events/Types.lean`. -/

/-- The constructor index of an `Event`, as a `Nat`.  Mirrors
    `Action.tag`; pinned by elaboration-time examples in
    `LegalKernel/Test/Events/Types.lean`. -/
def Event.tag : Event → Nat
  | .balanceChanged       _ _ _ _     =>  0
  | .nonceAdvanced        _ _ _       =>  1
  | .identityRegistered   _ _         =>  2
  | .identityRevoked      _           =>  3
  | .timeRecorded         _           =>  4
  | .rewardIssued         _ _ _       =>  8
  | .withdrawalRequested  _ _ _ _ _   =>  9
  | .depositCredited      _ _ _ _     => 10
  | .localPolicyDeclared  _ _         => 11
  | .localPolicyRevoked   _           => 12
  | .depositWithFeeCredited _ _ _ _ _ _ _ => 16
  | .actionBudgetTopUp    _ _ _ _ _   => 17
  | .gasPoolClaim         _ _ _       => 18
  | .delegatedActionBudgetTopUp _ _ _ _ _ _ => 19
  | .budgetConsumed       _ _         => 20
  -- 21 is the RETIRED `ammSwapExecuted` index — reserved, never reused.
  | .ammReservesReclaimed _ _ _ _    => 22
  | .reserveSwapExecuted  _ _ _ _ _ _ => 23
  | .reserveSeeded        _ _ _ _    => 24

/-! ## Convenience predicates -/

/-- True iff `e` records a balance change.  Used by indexers that
    want to subscribe only to balance updates. -/
def Event.isBalanceChange : Event → Bool
  | .balanceChanged _ _ _ _ => true
  | _                       => false

/-- True iff `e` records a registry mutation (registration or
    revocation). -/
def Event.isRegistryChange : Event → Bool
  | .identityRegistered _ _ => true
  | .identityRevoked _      => true
  | _                       => false

/-- The actor that this event affects, if any.  Used by indexers
    that maintain a per-actor view. -/
def Event.actor : Event → Option ActorId
  | .balanceChanged _ a _ _       => some a
  | .nonceAdvanced a _ _          => some a
  | .identityRegistered a _       => some a
  | .identityRevoked a            => some a
  | .timeRecorded _               => none
  | .rewardIssued _ a _           => some a
  | .withdrawalRequested _ a _ _ _ => some a
  | .depositCredited _ a _ _      => some a
  | .localPolicyDeclared a _      => some a
  | .localPolicyRevoked a         => some a
  | .depositWithFeeCredited _ a _ _ _ _ _ => some a
  | .actionBudgetTopUp a _ _ _ _      => some a
  | .gasPoolClaim _ s _               => some s
  -- GP.3.4: the budget target is the recipient (the actor whose
  -- per-actor budget view an indexer must credit).
  | .delegatedActionBudgetTopUp recipient _ _ _ _ _ => some recipient
  -- GP.6.4: the actor whose budget was debited.
  | .budgetConsumed a _                             => some a
  -- GP.11.10: the reserve actor whose balance was swept (indexers
  -- close out the reserve view keyed on this actor; the pool credit
  -- surfaces via the accompanying `balanceChanged`).
  | .ammReservesReclaimed _ _ ra _                  => some ra
  -- Workstream SB: the swapping USER (indexers key trade history on
  -- the user; the reserve legs surface via `balanceChanged`).
  | .reserveSwapExecuted _ _ user _ _ _             => some user
  -- Workstream SB: the reserve actor credited by the seed leg.
  | .reserveSeeded _ _ ra _                         => some ra

/-- The resource that this event affects, if any. -/
def Event.resource : Event → Option ResourceId
  | .balanceChanged r _ _ _        => some r
  | .rewardIssued r _ _            => some r
  | .withdrawalRequested r _ _ _ _ => some r
  | .depositCredited r _ _ _       => some r
  | .depositWithFeeCredited r _ _ _ _ _ _ => some r
  | .actionBudgetTopUp _ r _ _ _   => some r
  | .gasPoolClaim r _ _            => some r
  | .delegatedActionBudgetTopUp _ _ r _ _ _ => some r
  | .ammReservesReclaimed r _ _ _  => some r
  | .reserveSeeded r _ _ _         => some r
  | _                              => none

/-- True iff `e` is a `rewardIssued` event.  Used by indexers that
    subscribe specifically to deployment-level reward semantics
    (e.g. for bug-bounty leaderboards).  `balanceChanged` events
    on reward actions are still emitted; this projection
    distinguishes the SEMANTIC observable from the kernel-level
    balance delta. -/
def Event.isRewardIssued : Event → Bool
  | .rewardIssued _ _ _ => true
  | _                   => false

/-- True iff `e` is a bridge-pipeline event (`withdrawalRequested`
    or `depositCredited`).  Used by indexers that maintain a
    bridge-flow view separate from regular balance flow. -/
def Event.isBridgeEvent : Event → Bool
  | .withdrawalRequested _ _ _ _ _ => true
  | .depositCredited _ _ _ _       => true
  | _                              => false

/-- True iff `e` is a local-policy management event
    (`localPolicyDeclared` or `localPolicyRevoked`).  Used by
    indexers that maintain a per-actor "currently declared
    policy" view.  Workstream LP / LP.10. -/
def Event.isLocalPolicyEvent : Event → Bool
  | .localPolicyDeclared _ _ => true
  | .localPolicyRevoked _    => true
  | _                        => false

end Events
end LegalKernel
