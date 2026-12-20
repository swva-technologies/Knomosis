-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Authority.Action — the §4.13 Action layer.

Phase 3 WU 3.1.  Defines the deployment's `Action` inductive (a
first-order data form: one constructor per law, each carrying only
scalars and identifiers) and its one transition function,
`Action.toTransition action signer`, which maps each action to the
kernel `Transition` it runs.

**One transition function (remediation plan KR.2).**  There used to be
two: a signer-free `compileTransition`, which sent the three
signer-aware value movers (`topUpActionBudget`, `topUpActionBudgetFor`,
`claimBudgetRefund`) to the no-op `Laws.freezeResource 0`, and the
signer-aware `toTransition`, which ran their real laws.  Admission
checked the first and execution ran the second, so for those three
actions admission conjunct 5 (the law's precondition) was `True` and
the kernel step could no-op while the budget grant still ran (audit 22,
A22-41 and A22-44).  `toTransition` is now the only function, so the
precondition admission checks is the precondition of the law that
runs.

`toTransition` is not injective, by design: `Laws.freezeResource`
ignores its resource, and every authority-level action (`replaceKey`,
the dispute actions, identity and local-policy actions) runs the
kernel no-op.  Distinct actions are told apart where it matters, by
the injective canonical encoding the signature covers
(`Encoding.action_encode_injective`).

The `Action` type is the boundary between the kernel's *operational*
representation (functions in `Transition`, which cannot be
canonically serialised) and the deployment's *external*
representation (CBOR bytes that can be signed, logged, and replayed).
Everything that crosses a network, a disk, or a signature lives in
`Action`-space; everything that crosses the kernel's executable path
lives in `Transition`-space (Genesis Plan §4.13).

This module is **not** part of the trusted computing base.  It is
deployment-facing infrastructure: a bug here can produce a wrong
`Transition` from an `Action`, but cannot violate any kernel
invariant (the kernel's proofs all bottom out at `Transition` and
its `decPre` field, regardless of how the `Transition` was built).

Coverage map:

  * WU 3.1 — `Action` inductive enumerating the deployed laws;
              `Action.toTransition` mapping each constructor and signer
              to its kernel `Transition`.

The `Action` constructors mirror the four Phase-2 laws verbatim, plus
a Phase-3 `replaceKey` constructor for WU 3.10 (registered under the
`replaceKey` action, applied via the authority layer).  Adding a new
law to a deployment requires:

  1. A new `Action` constructor here (with fields matching the law's
     scalar parameters).
  2. A new branch in `Action.toTransition`.
  3. A new `IsConservative` instance (or an explicit non-conservation
     witness, like `mint_not_conservative`).
-/

import LegalKernel.Kernel
import LegalKernel.Conservation
import LegalKernel.Laws.Transfer
import LegalKernel.Laws.Mint
import LegalKernel.Laws.Burn
import LegalKernel.Laws.Freeze
import LegalKernel.Laws.Reward
import LegalKernel.Laws.DistributeOthers
import LegalKernel.Laws.ProportionalDilute
import LegalKernel.Laws.Deposit
import LegalKernel.Laws.Withdraw
import LegalKernel.Laws.DepositWithFee
import LegalKernel.Laws.TopUpActionBudget
import LegalKernel.Laws.TopUpActionBudgetFor
import LegalKernel.Laws.ClaimBudgetRefund
import LegalKernel.Laws.ReclaimAmmReserves
import LegalKernel.Laws.ReserveSwap
import LegalKernel.Authority.Crypto
import LegalKernel.Authority.LocalPolicy
import LegalKernel.Bridge.AddressBook
import LegalKernel.Bridge.State
import LegalKernel.Disputes.Types

namespace LegalKernel
namespace Authority

open LegalKernel.Disputes

/-! ## The `Action` inductive (§4.13 / WU 3.1) -/

/-- The set of actions a deployment recognises.  One constructor per
    law, each carrying only first-order data (scalars and IDs).

    Phase 3 ships five constructors mirroring the four Phase-2 laws
    (`transfer`, `mint`, `burn`, `freezeResource`) plus the Phase-3
    `replaceKey` action (WU 3.10) that re-points an `ActorId` to a new
    `PublicKey`.  The Phase-4-prelude positive-incentive WU adds three
    more (`reward`, `distributeOthers`, `proportionalDilute`).  Adding
    a constructor here is a deployment-level decision: the kernel
    never refers to `Action`; only the authority module does.

    **Constructor-ordering policy (append-only).**  Constructors are
    listed in the historical order in which they were introduced:

    * Phase 0 / Phase 2 (balance-mutating, kernel `State.balances`):
      `transfer`, `mint`, `burn`, `freezeResource`.
    * Phase 3 (registry-mutating, authority-level `KeyRegistry`,
      applied via `applyActionToRegistry` in `apply_admissible`):
      `replaceKey`.
    * Phase-4 prelude (positive-incentive balance-mutating, all
      classified `IsMonotonic`): `reward`, `distributeOthers`,
      `proportionalDilute`.

    **Indices are stable: every new constructor is appended at the
    end.**  This is the contract that Phase 4's CBOR encoder will
    rely on (constructors are encoded by their inductive index).
    Re-grouping constructors by what they touch — even when it would
    yield a tidier listing — is forbidden once a constructor has
    landed, because re-grouping would silently reassign indices and
    break any deployed serialised data.  Future additions must
    likewise append at the end.

    `DecidableEq` is needed so that `Action` can be hashed, signed, and
    compared at the runtime layer (Phase 5).  `Repr` is needed for the
    test suite's failure messages. -/
inductive Action
  /-- Move `amount` units of `r` from `sender` to `receiver`. -/
  | transfer (r : ResourceId) (sender receiver : ActorId) (amount : Amount)
  /-- Mint `amount` units of `r` into `to`'s balance. -/
  | mint (r : ResourceId) (to : ActorId) (amount : Amount)
  /-- Burn `amount` units of `r` from `fromActor`'s balance. -/
  | burn (r : ResourceId) (fromActor : ActorId) (amount : Amount)
  /-- Mark `r` as frozen (no-op at the kernel level; deployment commitment). -/
  | freezeResource (r : ResourceId)
  /-- Re-point `actor`'s identity to `newKey`, signed by the *old* key.
      Kernel-level effect is identity on `State`; the authority-level
      effect (registry update) happens in `apply_admissible`. -/
  | replaceKey (actor : ActorId) (newKey : PublicKey)
  /-- Reward `to` with `amount` units of `r` (positive-incentive
      analogue of `mint`; classified as `IsMonotonic`).  Distinct from
      `mint` at the Action layer so that authority policies can grant
      "may reward" permission independently from "may mint". -/
  | reward (r : ResourceId) (to : ActorId) (amount : Amount)
  /-- Distribute `amount` to every actor in `r`'s `BalanceMap` except
      `excluded`.  Empty/excluded-only resources are no-ops.
      Substitute for "fining `excluded` by the equivalent of `amount *
      k`" without removing tokens from `excluded`. -/
  | distributeOthers (r : ResourceId) (excluded : ActorId) (amount : Amount)
  /-- Proportionally dilute `excluded` by minting `totalReward * v_k /
      sumOthers` (Nat floor; dust discarded) to each non-excluded
      actor `k`.  The strongest analogue of "burning `excluded`'s
      balance share" available without removing tokens. -/
  | proportionalDilute (r : ResourceId) (excluded : ActorId) (totalReward : Amount)
  /-- File a dispute against a prior log entry (Phase 6 §8.4).  The
      dispute carries the challenger's claim plus the standard nonce
      + signature replay-protection envelope.  Kernel-level effect is
      the identity on `State`; the dispute pipeline (`fileDispute`,
      `checkEvidence`) reads the dispute's data from the log without
      mutating state. -/
  | dispute (d : Dispute)
  /-- Withdraw a previously-filed dispute by referencing its log
      index (Phase 6 §8.4 / WU 6.11).  Idempotent: filing
      `disputeWithdraw idx` against an already-decided or already-
      withdrawn dispute is a no-op at the kernel level (the
      withdrawal is recorded in the log but takes no effect on the
      already-closed dispute). -/
  | disputeWithdraw (idx : Disputes.LogIndex)
  /-- Apply a quorum-signed verdict (Phase 6 §8.4 / WU 6.9).  The
      verdict references the dispute log entry's index; if upheld,
      the runtime layer's `applyVerdict` function performs the
      rollback computation by replaying `log[0..idx-1]`.  Kernel-
      level effect is identity on `State`; the rollback semantics
      live in the runtime layer. -/
  | verdict (v : Verdict)
  /-- A rollback marker recording that the runtime restored state
      to the replay-target of `log[0..targetIdx-1]` after an upheld
      verdict (Phase 6 §8.4 / WU 6.10).  Appended to the log AFTER
      the runtime layer's `applyVerdict` performs the actual state
      replacement.  Kernel-level effect on `State` is identity; the
      runtime layer maintains a separate `rolledBackTo : Option
      LogIndex` field so subsequent replay produces the correct
      state.  The action exists primarily for audit-trail
      readability (a log scanner can detect rollback points without
      replaying the whole log). -/
  | rollback (targetIdx : Disputes.LogIndex)
  /-- Register a new identity (Workstream B §6.3 / Ethereum
      integration).  Authoritative analogue of `replaceKey` for
      *first-time* identity registrations: `replaceKey` is signed
      by the *old* key (so requires an existing registration);
      `registerIdentity` is signed by the deployment's bridge
      actor and inserts the new `(actor, pk)` mapping into the
      `KeyRegistry`.

      The kernel-level effect is identity on `State` (compiled to
      `Laws.freezeResource 0`); the authority-level effect is
      registry insertion via `applyActionToRegistry`.  The "first-
      time only" invariant (registry-empty-for-actor precondition)
      is enforced by the bridge runtime (Workstream B.2: the
      `AddressBook` only generates `registerIdentity` for fresh
      Ethereum addresses) and by deployment-configured
      `AuthorityPolicy` predicates that reject `registerIdentity`
      for already-registered actors.  The full type-level
      first-time-only theorem is reserved for Workstream C.4. -/
  | registerIdentity (actor : ActorId) (pk : PublicKey)
  /-- Bridge deposit (Workstream C.4 / §7.4) at frozen index 13.
      Credits `amount` units of resource `r` to `recipient` on L2,
      marking the L1 `depositId` as consumed.

      Kernel-level effect: `Laws.deposit`-shaped balance increment.
      Bridge-level effect: `BridgeState.consumed` is updated via
      `applyActionToBridgeState` (Workstream C.0).  The `depositId`
      uniqueness check lives at the bridge-admissibility layer
      (`BridgeAdmissibleWith`); the kernel-level precondition is
      trivial. -/
  | deposit (r : ResourceId) (recipient : ActorId)
            (amount : Amount) (depositId : Bridge.DepositId)
  /-- Bridge withdrawal (Workstream C.4 / §7.4) at frozen index 14.
      Debits `amount` units of resource `r` from `sender`'s balance
      and schedules an L1 redemption to `recipientL1`.

      Kernel-level effect: `Laws.withdraw`-shaped balance decrement
      (gated by sufficient-balance precondition).  Bridge-level
      effect: `BridgeState.pending` gains a `PendingWithdrawal`
      entry at `BridgeState.nextWdId`, and `nextWdId` is bumped,
      via `applyActionToBridgeState`. -/
  | withdraw (r : ResourceId) (sender : ActorId)
             (amount : Amount) (recipientL1 : Bridge.EthAddress)
  /-- LP.4: declare (or replace) the signer's local policy
      (Workstream LP §5.2) at frozen index 15.  Mutates the
      `ExtendedState.localPolicies` table to map the signer's
      `ActorId` to `policy`.  Idempotent on equal `policy`;
      replaces on differing `policy`.

      Kernel-level effect: `Laws.freezeResource 0` (no `base`-state
      effect).  Authority-level effect: `localPolicies` insertion
      via `applyActionToLocalPolicies` inside `apply_admissible`
      (LP.5).

      Signed by the actor whose policy is being set: the signer's
      `ActorId` (carried by `SignedAction.signer`) is what the
      runtime inserts into `localPolicies`.  A different actor
      signing this action sets *that signer*'s policy, not someone
      else's — there is no "set policy for actor X" capability
      short of revealing X's signing key. -/
  | declareLocalPolicy (policy : LocalPolicy)
  /-- LP.4: revoke the signer's local policy (Workstream LP §5.3)
      at frozen index 16.  Mutates the `ExtendedState.localPolicies`
      table to erase the signer's `ActorId` entry.  Idempotent:
      revoking a non-existent entry is a no-op.  Compiles to
      `Laws.freezeResource 0` at the kernel level.

      No fields: which actor is being revoked is the signer.  The
      meta-action exemption in admissibility (LP.7) ensures an
      actor can always revoke their own policy regardless of the
      policy's contents (the structural lockout-prevention proof). -/
  | revokeLocalPolicy
  /-- Workstream H §12.1 — fault-proof challenge intent (frozen
      index 17).  A user submits this action to record an intent
      to challenge the sequencer's published state root for the
      log range `[disputedStartIdx .. disputedEndIdx]`.

      `bindingHash` is a 32-byte content hash binding
      `(challenger, disputedStateRoot, challengerCommit,
      deploymentId)`.  The L1 contract `KnomosisFaultProofGame`
      assigns the actual `gameId` on `initiateChallenge`; the L2
      runtime's L1-event watcher matches L2 challenge intents to
      L1 games via this hash.

      Kernel-level effect: identity (compiles to
      `Laws.freezeResource 0`).  The L2 action is *advisory* — the
      L1 contract is the authoritative game state.  The
      `Disputes/Rewards.lean`-style policy hooks can still consume
      this action's emission to compose challenger rewards on
      successful resolution.

      Why a binding hash rather than a `gameId : Nat` field:
      the L1 contract assigns gameIds at `initiateChallenge` time,
      so the L2 challenger cannot know the gameId before the L1
      game exists.  The hash binds the L2 intent to an L1 game
      that is later opened with matching parameters. -/
  | faultProofChallenge (bindingHash : ByteArray)
                        (disputedStartIdx : Disputes.LogIndex)
                        (disputedEndIdx : Disputes.LogIndex)
                        (challengerCommit : ByteArray)
  /-- Workstream H §12.1 — fault-proof game settlement mirror
      (frozen index 18).  The L2 runtime's L1-event watcher
      receives a `FaultProofGameSettled` event from L1 and emits
      this action to record the settlement in the canonical L2
      log.  Carries the same `bindingHash` as the corresponding
      `faultProofChallenge`, plus the L1-assigned `gameId`,
      `winner`, and `revertFromIdx`.

      The actual rollback is **not** triggered by this L2 action;
      it is triggered by the L1 contract's
      `revertToPriorRoot` on the bridge.  This L2 action is
      advisory-only: replicas that don't watch L1 directly can
      still observe disputes through the canonical log.

      Kernel-level effect: identity (compiles to
      `Laws.freezeResource 0`).  Authority-level effect: none
      (no registry / nonce-table / bridge-state / local-policy
      mutation beyond the standard signer-nonce advance). -/
  | faultProofResolution (bindingHash : ByteArray) (gameId : Nat)
                          (winner : ActorId)
                          (revertFromIdx : Disputes.LogIndex)
  /-- Workstream GP §15E (v1.0) — bridge deposit with user-chosen
      fee split (frozen index 19).  An L1-event-derived Knomosis
      action emitted by the L1 watcher when a user calls
      `KnomosisBridge.depositETHWithFee` (or `depositBoldWithFee`)
      with a positive `userAmount` + `poolAmount` split.

      Fields:
        * `resource`       — the L2 resource being credited
                              (0 = ETH-mirror, 1 = BOLD-mirror).
        * `recipient`      — the L2 actor receiving the user
                              portion of the deposit + the
                              `budgetGrant` action-budget credit.
        * `poolActor`      — the actor receiving the pool portion
                              of the deposit (canonically the
                              `gasPoolActor`, GP.7.1 / ActorId 1).
        * `userAmount`     — units credited to `recipient`.
        * `poolAmount`     — units credited to `poolActor`.
        * `budgetGrant`    — action-budget units granted to
                              `recipient`'s epoch budget slot.
        * `depositId`      — the L1 deposit-receipt id (frozen by
                              the bridge to defend against replay).
        * `seedAmount`     — the AMM seed leg (Workstream SB;
                              APPENDED, so every pre-SB field offset
                              survives): the portion of `poolAmount`
                              the L1 fee split committed to AMM
                              liquidity (`ammSeedAmount`), credited
                              to the canonical reserve actor.  The
                              pool receives the NET
                              `poolAmount - seedAmount`; the total
                              supply delta stays
                              `userAmount + poolAmount`.

      Kernel-level effect: `Laws.depositWithFee`-shaped THREE-leg
      credit at `resource` — `recipient` (`+userAmount`), `poolActor`
      (`+poolAmount - seedAmount`), and the canonical
      `Bridge.ammReserveActor` (`+seedAmount`; a LAW parameter pinned
      by the compiler, never an action field).  Bridge-level effect:
      `BridgeState.consumed` is updated via
      `applyActionToBridgeState`'s bridge tag (mirroring
      `Action.deposit` semantics in v1.0; GP.4 widens to track the
      pool portion separately).  Budget-level effect:
      `recipient`'s `EpochBudgetState` slot is incremented by
      `budgetGrant` via the admission gate's per-action
      budget-grant arm (GP.3.2.d).

      Why `bridgeActor`-signed: the L1 contract pays the L1 gas and
      emits the on-chain `DepositWithFeeInitiated` event; the L2
      watcher re-encodes this as a `depositWithFee` action and signs
      it as `bridgeActor` (GP.5).  This makes the action L1-gas-gated
      upstream — the GP.3.2.c bridgeActor exemption keeps it
      admissible even when bridgeActor's L2 budget would otherwise
      be empty. -/
  | depositWithFee (resource : ResourceId) (recipient : ActorId)
                    (poolActor : ActorId)
                    (userAmount : Amount) (poolAmount : Amount)
                    (budgetGrant : Nat)
                    (depositId : Bridge.DepositId)
                    (seedAmount : Amount)
  /-- Workstream GP §15E (v1.0) — L2 user self-topup of the
      action-budget (frozen index 20).  A user signs this action
      to convert a gas-resource balance into action-budget units,
      e.g. when their epoch budget is low and they want to
      continue acting without waiting for the next epoch
      boundary.

      Fields:
        * `gasResource`     — the resource used for payment
                               (0 = ETH-mirror, 1 = BOLD-mirror).
        * `gasAmount`       — units of `gasResource` debited from
                               the signer's balance.
        * `budgetIncrement` — action-budget units credited to the
                               signer's epoch budget slot.
        * `poolActor`       — the actor receiving the gas payment
                               (canonically the `gasPoolActor`,
                               GP.7.1 / ActorId 1).

      The signer is the actor whose budget is incremented; the
      signer's `ActorId` is NOT carried as a field — it is captured
      by the enclosing `SignedAction` per the standard Phase-3
      signed-action pattern.

      Kernel-level effect: `Laws.topUpActionBudget`-shaped balance
      transfer from `signer` to `poolActor` at `gasResource`
      (gated by the existing-balance precondition).
      Budget-level effect: the signer's `EpochBudgetState` slot is
      incremented by `budgetIncrement` (after the +1 budget
      consumption for the topup action itself), via the admission
      gate's per-action budget-grant arm (GP.3.2.d).  A signer with
      zero budget cannot top up unless their normalised free-tier
      budget covers the +1 cost. -/
  | topUpActionBudget (gasResource : ResourceId) (gasAmount : Amount)
                       (budgetIncrement : Nat) (poolActor : ActorId)
  /-- Workstream GP §15E (GP.3.4) — pre-authorised *delegated* L2
      action-budget top-up (frozen index 21).  A delegate (the
      signer) converts a gas-resource balance into action-budget
      units credited to a *different* actor's (`recipient`'s) epoch
      budget slot, provided `recipient` has pre-authorised the
      signer via an `allowTopUpFrom` clause in `recipient`'s declared
      `LocalPolicy` (default-deny: no clause ⇒ rejected).

      Fields:
        * `recipient`       — the L2 actor whose epoch budget is
                               credited by `budgetIncrement`.  Must
                               differ from the signer (self-top-up
                               goes through `topUpActionBudget`).
        * `gasResource`     — the resource used for payment
                               (0 = ETH-mirror, 1 = BOLD-mirror).
        * `gasAmount`       — units of `gasResource` debited from the
                               *signer*'s balance (the signer pays;
                               the recipient never loses funds).
        * `budgetIncrement` — action-budget units credited to
                               `recipient`'s epoch budget slot.
        * `poolActor`       — the actor receiving the gas payment
                               (canonically the `gasPoolActor`,
                               GP.7.1 / ActorId 1).

      The signer is the delegate paying the gas; the signer's
      `ActorId` is NOT a field — it is captured by the enclosing
      `SignedAction` per the standard Phase-3 signed-action pattern.

      Kernel-level effect: `Laws.topUpActionBudgetFor`-shaped balance
      transfer from `signer` to `poolActor` at `gasResource` (gated
      by the existing-balance + `recipient ≠ signer` precondition).
      Budget-level effect: the *recipient*'s `EpochBudgetState` slot
      is incremented by `budgetIncrement`, via the admission gate's
      per-action budget-grant arm (GP.3.4).  The recipient-consent
      check (signer ∈ recipient's `allowTopUpFrom` list) is enforced
      at the admission gate alongside the gas-safety checks. -/
  | topUpActionBudgetFor (recipient : ActorId) (gasResource : ResourceId)
                         (gasAmount : Amount) (budgetIncrement : Nat)
                         (poolActor : ActorId)
  /-- Workstream GP §15E (GP.9.1) — refund-on-exit (frozen index 22).
      A user (the signer / claimant) retires `budgetUnits` of their own
      remaining, *purchased* action budget in exchange for a gas-resource
      payout `refundAmount = budgetUnits × weiPerBudgetUnit`, paid out of
      the gas pool (`poolActor`, canonically `gasPoolActor`, GP.7.1).

      Fields:
        * `gasResource`      — the gas leg the refund is paid in
                                (0 = ETH-mirror, 1 = BOLD-mirror).
        * `budgetUnits`      — the amount of remaining action-budget the
                                claimant retires.  Bounded by the admission
                                gate to the claimant's `refundableBudget`
                                (the purchased budget above the free tier),
                                so the per-epoch free-tier subsidy is never
                                refundable.
        * `weiPerBudgetUnit` — the exchange rate.  Pinned by the admission
                                gate to the deployment's trusted per-resource
                                rate (the same rate the GP.5.1 / GP.5.4
                                deposit grant uses), so a refund cannot
                                inflate its own payout — `weiPerBudgetUnit`
                                is carried as a field only so the kernel-leg
                                amount `budgetUnits × weiPerBudgetUnit` is
                                computable from the logged action (replay /
                                fault-proof determinism), NOT so the user
                                may choose it.
        * `poolActor`        — the actor the refund is paid from
                                (pinned to `gasPoolActor` by the gate).

      The signer (claimant) is the enclosing `SignedAction.signer`, per
      the standard Phase-3 signed-action pattern — never a field.

      Kernel-level effect: `Laws.claimBudgetRefund`-shaped balance
      transfer from `poolActor` to the signer at `gasResource`, of
      `budgetUnits × weiPerBudgetUnit` (gated by pool solvency).  This is
      the MIRROR of `topUpActionBudget` (which moves
      `signer → poolActor`); the refund moves `poolActor → signer`.
      Budget-level effect: the signer's `EpochBudgetState` slot is
      DEBITED by `actionCost + budgetUnits` via the admission gate's
      refund consume (the standard per-action cost PLUS the retired
      units), leaving the signer at or above the free tier. -/
  | claimBudgetRefund (gasResource : ResourceId) (budgetUnits : Nat)
                      (weiPerBudgetUnit : Nat) (poolActor : ActorId)
  -- Index 23 (`ammSwap`) is RETIRED.  It was the bridge-attested L2
  -- mirror of the L1 embedded AMM's swaps; the L1 embedded AMM was
  -- excised under the one-AMM L2-primary topology (the user-facing
  -- swap is `reserveSwap`, index 25), so the mirror vocabulary has
  -- nothing left to mirror.  The index stays reserved — the decoder
  -- refuses tag 23 and nothing may ever reuse it.
  /-- Workstream GP (GP.11.10): post-disable AMM reserve reclamation.
      A bridge-attested EXACT SWEEP of the disabled AMM's frozen L2
      reserve balance at one resource into the gas-pool actor: the
      kernel-level effect debits `reserveActor` at `r` by `amount`
      (its entire balance, by the law's exact-sweep precondition) and
      credits `poolActor` the same `amount`.  Admissible only after
      the L1 `emergencyDisableAmm()` kill switch is mirrored on L2
      (`BridgeAdmissibleWith` conjunct 9 requires
      `es.bridge.ammDisabled = true` and pins the threaded actors to
      the canonical `ammReserveActor` / `gasPoolActor`).  Frozen
      action index 24. -/
  | reclaimAmmReserves (r : ResourceId) (amount : Amount)
                       (reserveActor poolActor : ActorId)
  /-- Workstream SB: the USER-facing L2 constant-product swap.  A user
      exchanges `amountIn` of `fromResource` for `toResource` against
      the AMM-reserve actor's live balances, priced IN THE KERNEL by
      `Bridge.AmmMath.getAmountOut` at the fixed `AmmMath.swapFeeBps`
      (see `Laws.reserveSwap` — the action has a user party, computes
      its own price, and conserves BOTH resources).

      Fields:
        * `fromResource` / `toResource` — the swap pair.
        * `user`         — the swapping actor.  The deployment
                            `AuthorityPolicy` binds `user = signer`
                            (`Bridge.reserveSwapUserBinding`), so a
                            third party cannot name someone else.
        * `amountIn`     — the user's input, debited at `fromResource`.
        * `minAmountOut` — the user's slippage floor; the law refuses
                            a quote below `max 1 minAmountOut`.
        * `reserveActor` — the counterparty reserve.  Carried as a
                            field (the `reclaimAmmReserves` pattern)
                            and pinned to the canonical
                            `Bridge.ammReserveActor` by the same
                            `reserveSwapUserBinding` policy — an
                            unpinned field would let a signer name an
                            arbitrary VICTIM as the swap counterparty.

      Frozen action index 25. -/
  | reserveSwap (fromResource toResource : ResourceId) (user : ActorId)
                (amountIn minAmountOut : Amount) (reserveActor : ActorId)
  -- Workstream-LX (LX.17): codegen-managed Lex constructors land
  -- between the fence markers below.  M1's example law (frozen
  -- index 17) deliberately does not extend `Action` — it lives
  -- in the JSON sidecar registry only — so the fence is empty in
  -- M1.  M2 (LX.22 – LX.30) populates this fence as the kernel-
  -- built-in laws are re-expressed in Lex.
  -- Workstream H reserves indices 17 and 18; Workstream GP reserves
  -- indices 19 (`depositWithFee`), 20 (`topUpActionBudget`),
  -- 21 (`topUpActionBudgetFor`), 22 (`claimBudgetRefund`),
  -- 23 (RETIRED — the excised `ammSwap` L1-mirror; never reuse), and
  -- 24 (`reclaimAmmReserves`); Workstream SB reserves index 25
  -- (`reserveSwap`).
  -- Future Lex-generated ctors (M2+) will append at index 26+.
  -- BEGIN LEX-GENERATED (do not edit by hand)
  -- END LEX-GENERATED
  deriving Repr, DecidableEq

/-! ## The transition function (§4.13 / WU 3.1, KR.2) -/

/-- The kernel `Transition` an action runs when signed by `signer`.
    Cases:

    * `transfer`, `mint`, `burn`, `reward`, `distributeOthers`,
      `proportionalDilute`, `deposit`, `withdraw`, `depositWithFee`,
      `reclaimAmmReserves`, `reserveSwap` → the law of that name;
    * `topUpActionBudget`, `topUpActionBudgetFor`, `claimBudgetRefund`
      → the law of that name with `signer` as the payer or claimant;
    * `freezeResource r` → `Laws.freezeResource r`;
    * the authority-level actions (`replaceKey`, `registerIdentity`,
      the dispute and fault-proof actions, the local-policy actions)
      → the kernel no-op `Laws.freezeResource 0`; their effect is
      applied outside the kernel step by the admission layer. -/
def Action.toTransition (a : Action) (signer : ActorId) : Transition :=
  match a with
  | .transfer r s r' a            => Laws.transfer r s r' a
  | .mint r to a                  => Laws.mint r to a
  | .burn r fr a                  => Laws.burn r fr a
  | .freezeResource r             => Laws.freezeResource r
  | .replaceKey _ _               => Laws.freezeResource 0
  | .reward r to a                => Laws.reward r to a
  | .distributeOthers r e a       => Laws.distributeOthers r e a
  | .proportionalDilute r e tr    => Laws.proportionalDilute r e tr
  -- Phase-6 dispute-pipeline actions: kernel-level no-ops.  The
  -- authority-level / runtime-level effects (recording the dispute,
  -- closing the dispute, applying the verdict, performing the
  -- rollback) all happen outside `apply_admissible`, in the dispute
  -- pipeline modules under `LegalKernel/Disputes/`.
  | .dispute _                    => Laws.freezeResource 0
  | .disputeWithdraw _             => Laws.freezeResource 0
  | .verdict _                    => Laws.freezeResource 0
  | .rollback _                   => Laws.freezeResource 0
  -- Workstream B: identity registration.  Kernel-level no-op; the
  -- registry mutation happens in `applyActionToRegistry` inside
  -- `apply_admissible`.  Mirrors `replaceKey`'s compile semantics.
  | .registerIdentity _ _         => Laws.freezeResource 0
  -- Workstream C: bridge actions.  Compile to the corresponding
  -- balance-mutating laws.  The bridge-level effects (`consumed`
  -- map insertion, `pending` map insertion + `nextWdId` bump) are
  -- handled separately by `applyActionToBridgeState` inside
  -- `apply_bridge_admissible_with`.
  | .deposit r recipient amount d   => Laws.deposit  r recipient amount d
  | .withdraw r sender amount rcp   => Laws.withdraw r sender amount rcp
  -- Workstream LP: actor-scoped local-policy actions.  Both compile
  -- to the kernel-level no-op (`Laws.freezeResource 0`).  The
  -- authority-level effect (`localPolicies` mutation) lives in
  -- `applyActionToLocalPolicies` inside `apply_admissible` (LP.5).
  | .declareLocalPolicy _           => Laws.freezeResource 0
  | .revokeLocalPolicy              => Laws.freezeResource 0
  -- Workstream H: fault-proof actions.  Both compile to the
  -- kernel-level no-op.  The L1 game contract is authoritative
  -- for fault-proof game outcomes; the L2 actions are advisory.
  | .faultProofChallenge _ _ _ _    => Laws.freezeResource 0
  | .faultProofResolution _ _ _ _   => Laws.freezeResource 0
  -- Workstream GP (v1.0) + SB: bridge deposit with fee split.
  -- Compiles to the signer-independent `Laws.depositWithFee` law,
  -- which directly produces the kernel-level THREE-leg effect
  -- (credit recipient by `userAmount`, poolActor by the NET
  -- `poolAmount - seedAmount`, and the canonical reserve by
  -- `seedAmount`).  The reserve target is pinned HERE, at compile —
  -- `Bridge.ammReserveActor` is a constant, not an action field, so
  -- no admissibility conjunct is needed to stop a forged seed
  -- target.  The budget-level effect (granting `budgetGrant` to
  -- `recipient`) is applied separately by the admission layer's
  -- per-action budget-grant arm (GP.3.2.d in
  -- `apply_admissible_with_budget`).
  | .depositWithFee r recipient poolActor userAmount poolAmount
                     budgetGrant depositId seedAmount =>
      Laws.depositWithFee r recipient poolActor userAmount poolAmount
                            budgetGrant depositId seedAmount
                            Bridge.ammReserveActor
  -- Workstream GP: the three signer-aware value movers.  The signer
  -- is the payer (top-ups) or the claimant (refund), so it is a
  -- parameter of the law; the refund amount is computed from the
  -- action's gate-verified fields, so the step is reproducible from
  -- the logged action alone.
  | .topUpActionBudget gasResource gasAmount budgetIncrement poolActor =>
      Laws.topUpActionBudget signer gasResource gasAmount budgetIncrement poolActor
  | .topUpActionBudgetFor recipient gasResource gasAmount budgetIncrement poolActor =>
      Laws.topUpActionBudgetFor recipient signer gasResource gasAmount
        budgetIncrement poolActor
  | .claimBudgetRefund gasResource budgetUnits weiPerBudgetUnit poolActor =>
      Laws.claimBudgetRefund signer poolActor gasResource
        (budgetUnits * weiPerBudgetUnit)
  -- Workstream GP (GP.11.10): post-disable reserve reclamation.  The
  -- sweep is NOT signer-aware (the amount and both actors are
  -- bridge-attested action fields), so it compiles directly to the
  -- kernel law.
  | .reclaimAmmReserves r amt ra pa => Laws.reclaimAmmReserves r amt ra pa
  -- Workstream SB: the user-facing L2 swap.  The kernel-level effect
  -- (four chained balance writes, priced in-kernel off the pre-state)
  -- is fully determined by the action's fields — the signer enters
  -- only through the AuthorityPolicy's `user = signer` binding
  -- (`Bridge.reserveSwapUserBinding`), never through the law's
  -- parameters — so it compiles directly to the kernel law.
  | .reserveSwap fr tr user ai mao ra => Laws.reserveSwap fr tr user ai mao ra
  -- Workstream-LX (LX.17): codegen-managed Lex transition
  -- arms land between the fence markers below.  Empty in M1;
  -- populated in M2 once the kernel-built-in laws are re-expressed
  -- in Lex.
  -- BEGIN LEX-GENERATED (do not edit by hand)
  -- END LEX-GENERATED


/-- For `topUpActionBudget` specifically, `toTransition` produces
    the signer-bound `Laws.topUpActionBudget` form. -/
theorem Action.toTransition_topUpActionBudget
    (gasResource : ResourceId) (gasAmount : Amount)
    (budgetIncrement : Nat) (poolActor : ActorId) (signer : ActorId) :
    Action.toTransition (.topUpActionBudget gasResource gasAmount
                          budgetIncrement poolActor) signer =
    Laws.topUpActionBudget signer gasResource gasAmount budgetIncrement poolActor := rfl

/-- For `topUpActionBudgetFor` specifically, `toTransition` produces
    the signer-bound `Laws.topUpActionBudgetFor` form (the signer is
    the delegate/payer; the `recipient` field is the budget target). -/
theorem Action.toTransition_topUpActionBudgetFor
    (recipient : ActorId) (gasResource : ResourceId) (gasAmount : Amount)
    (budgetIncrement : Nat) (poolActor : ActorId) (signer : ActorId) :
    Action.toTransition (.topUpActionBudgetFor recipient gasResource gasAmount
                          budgetIncrement poolActor) signer =
    Laws.topUpActionBudgetFor recipient signer gasResource gasAmount
      budgetIncrement poolActor := rfl

/-- For `claimBudgetRefund` specifically, `toTransition` produces the
    signer-bound `Laws.claimBudgetRefund` form, with the kernel-leg
    `refundAmount` computed as `budgetUnits × weiPerBudgetUnit` from the
    action's fields (the signer is the claimant credited from the pool). -/
theorem Action.toTransition_claimBudgetRefund
    (gasResource : ResourceId) (budgetUnits weiPerBudgetUnit : Nat)
    (poolActor : ActorId) (signer : ActorId) :
    Action.toTransition (.claimBudgetRefund gasResource budgetUnits
                          weiPerBudgetUnit poolActor) signer =
    Laws.claimBudgetRefund signer poolActor gasResource
      (budgetUnits * weiPerBudgetUnit) := rfl

end Authority
end LegalKernel
