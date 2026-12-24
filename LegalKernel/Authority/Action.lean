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

**One transition function (remediation plan KR.2).**  `toTransition` is
the only function from an action to a law, so the precondition
admission checks is the precondition of the law that runs.  It takes
the signer because `topUpActionBudget` moves the signer's ETH.

`toTransition` is not injective, by design: `Laws.freezeResource`
ignores its resource, and every authority-level action (`replaceKey`,
identity and local-policy actions) runs the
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
import LegalKernel.Laws.ReclaimAmmReserves
import LegalKernel.Laws.ReserveSwap
import LegalKernel.Authority.Budget
import LegalKernel.Authority.Crypto
import LegalKernel.Authority.LocalPolicy
import LegalKernel.Bridge.AddressBook
import LegalKernel.Bridge.State
import LegalKernel.Governance.Action

namespace LegalKernel
namespace Authority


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
  /-- An ETH deposit that also buys action budget (Genesis Plan §15E,
      frozen index 19), bridge-signed from the L1 deposit event.

      `userAmount` goes to `recipient`, `seedAmount` to the swap pool's
      reserve, and `poolAmount - seedAmount` to the gas pool, whose
      whole gweis become `recipient`'s action budget
      (`budgetCredit`).  `poolAmount` is the gross fee, seed included.
      The receiving accounts are the reserved ones
      (`Bridge.gasPoolActor`, `Bridge.ammReserveActor`), so the action
      cannot name another. -/
  | depositWithFee (recipient : ActorId) (userAmount poolAmount : Amount)
                    (depositId : Bridge.DepositId) (seedAmount : Amount)
  /-- Buy `units` of action budget for `recipient` (Genesis Plan §15E,
      frozen index 20).  The signer pays the gas pool
      `weiPerBudgetUnit * units` wei of L2 ETH.  A recipient other than
      the signer must have allowed the signer by an `allowTopUpFrom`
      clause. -/
  | topUpActionBudget (recipient : ActorId) (units : Nat)
  -- Indices 21 (a second top-up kind) and 22 (budget refunds) are
  -- retired; the decoder refuses both and nothing may reuse them.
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
        * `user`         — the swapping actor.  The binary's
                            policy table binds `user = signer`
                            (`Bridge.signerBinding`), so a
                            third party cannot name someone else.
        * `amountIn`     — the user's input, debited at `fromResource`.
        * `minAmountOut` — the user's slippage floor; the law refuses
                            a quote below `max 1 minAmountOut`.
        * `reserveActor` — the counterparty reserve.  Carried as a
                            field (the `reclaimAmmReserves` pattern)
                            and pinned to the canonical
                            `Bridge.ammReserveActor` by the same
                            `signerBinding` — an
                            unpinned field would let a signer name an
                            arbitrary VICTIM as the swap counterparty.

      Frozen action index 25. -/
  | reserveSwap (fromResource toResource : ResourceId) (user : ActorId)
                (amountIn minAmountOut : Amount) (reserveActor : ActorId)
  /-- An action on a governed room (Genesis Plan §8.11), frozen indices
      26 to 31 (`Governance.RoomAction.tag`).  Its effect on the rooms is
      `Governance.RoomAction.apply`, run by the admission layer. -/
  | room (a : Governance.RoomAction)
  /-- Sell `units` of the signer's action budget (Genesis Plan §15E, frozen
      index 32).  The gas pool pays the signer `weiPerBudgetUnit * units`
      wei of L2 ETH, what buying them put in. -/
  | sellBudget (units : Nat)
  -- Workstream-LX (LX.17): codegen-managed Lex constructors land
  -- between the fence markers below.  M1's example law (frozen
  -- index 17) deliberately does not extend `Action` — it lives
  -- in the JSON sidecar registry only — so the fence is empty in
  -- M1.  M2 (LX.22 – LX.30) populates this fence as the kernel-
  -- built-in laws are re-expressed in Lex.
  -- Indices 8 to 11, 17, 18 and 21 to 23 are retired and never reused.
  -- Future Lex-generated ctors (M2+) will append at index 33+.
  -- BEGIN LEX-GENERATED (do not edit by hand)
  -- END LEX-GENERATED
  deriving Repr, DecidableEq

/-! ## The transition function (§4.13 / WU 3.1, KR.2) -/

/-- The kernel `Transition` an action runs when signed by `signer`.
    Cases:

    * `transfer`, `mint`, `burn`, `reward`, `distributeOthers`,
      `proportionalDilute`, `deposit`, `withdraw`, `depositWithFee`,
      `reclaimAmmReserves`, `reserveSwap` → the law of that name;
    * `topUpActionBudget` → a `Laws.transfer` of ETH from `signer` to
      the gas pool, and `sellBudget` → one back;
    * `freezeResource r` → `Laws.freezeResource r`;
    * the authority-level actions (`replaceKey`, `registerIdentity`,
      the local-policy actions, the room actions) → the kernel no-op
      `Laws.freezeResource 0`; their effect is applied outside the kernel
      step by the admission layer;
    * a room action that pays → `Laws.transfer` out of the treasury. -/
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
  -- The budget an ETH deposit or a top-up buys is credited by the
  -- admission layer (`BudgetState.advance`).
  | .depositWithFee recipient userAmount poolAmount _ seedAmount =>
      Laws.depositWithFee 0 recipient Bridge.gasPoolActor userAmount poolAmount
        seedAmount Bridge.ammReserveActor
  | .topUpActionBudget _ units =>
      -- `units` is the second factor: `Nat.mul` recurses on it, and the
      -- Lean kernel would unfold a literal 10^9 there.
      Laws.transfer 0 signer Bridge.gasPoolActor (weiPerBudgetUnit * units)
  -- Workstream GP (GP.11.10): post-disable reserve reclamation.  The
  -- sweep is NOT signer-aware (the amount and both actors are
  -- bridge-attested action fields), so it compiles directly to the
  -- kernel law.
  | .reclaimAmmReserves r amt ra pa => Laws.reclaimAmmReserves r amt ra pa
  -- Workstream SB: the user-facing L2 swap.  The kernel-level effect
  -- (four chained balance writes, priced in-kernel off the pre-state)
  -- is fully determined by the action's fields — the signer enters
  -- only through the AuthorityPolicy's `user = signer` binding
  -- (`Bridge.signerBinding`), never through the law's
  -- parameters — so it compiles directly to the kernel law.
  | .reserveSwap fr tr user ai mao ra => Laws.reserveSwap fr tr user ai mao ra
  | .room a =>
    match a.payment? with
    | some (r, treasury, recipient, amount) => Laws.transfer r treasury recipient amount
    | none => Laws.freezeResource 0
  | .sellBudget units =>
      Laws.transfer 0 Bridge.gasPoolActor signer (weiPerBudgetUnit * units)
  -- Workstream-LX (LX.17): codegen-managed Lex transition
  -- arms land between the fence markers below.  Empty in M1;
  -- populated in M2 once the kernel-built-in laws are re-expressed
  -- in Lex.
  -- BEGIN LEX-GENERATED (do not edit by hand)
  -- END LEX-GENERATED


end Authority
end LegalKernel
