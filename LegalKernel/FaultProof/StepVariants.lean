-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.StepVariants: the cells each action writes
(Workstream H §12 / WU H.1.4).

  * `Action.writeCells a signer`: the cells named by the action alone.
  * `Action.stateWriteCells es a signer`: the cells whose keys are read
    from the state.
  * `Action.writeCellsAt es a signer`: the complete write set of a step,
    the budget policy included.  This is what a fault proof opens.

This module is **not** part of the trusted computing base.  Bugs
here would be caught by the cross-stack equivalence corpus (WU
H.10.1) since the Solidity step VM mirrors these declarations
line-for-line.
-/

import LegalKernel.Authority.Action
import LegalKernel.FaultProof.Cell

namespace LegalKernel
namespace Authority

open LegalKernel.FaultProof

/-! ## Per-action cell declarations (Appendix D)

These functions live in the `LegalKernel.Authority` namespace
(matching `Action`'s home) so the standard dot-notation
`a.writeCells signer` projects without explicit namespace
qualification.  The Lean compiler looks up
`LegalKernel.Authority.Action.writeCells` when given an
`Action` argument; placing the definitions here aligns the
namespace with the type. -/

/-- The cell tags an action writes.  Per the §4.13 contract,
    every action advances the signer's nonce; the per-action
    additional writes are captured by the per-variant arms below.

    **This list is deliberately incomplete**, for three variants, and
    for one reason: their write sets are functions of the STATE, which
    `(action, signer)` cannot name.  `Action.stateWriteCells` names
    them and `Action.writeCellsAt` is the union — that is what the
    fault proof consumes, and what `WriteSetComplete` is stated
    against.

      * **`withdraw`** — the new pending entry is keyed by the
        deployment's current `nextWdId`.
      * **`distributeOthers` / `proportionalDilute`** — one balance
        cell per non-excluded actor at the resource, i.e.
        `Laws.bulkRecipients`.

    The bulk pair's set is bounded by the law's own precondition
    (`Laws.BulkBounded`), above which the step is a no-op. -/
def Action.writeCells : Action → ActorId → List CellTag
  | .transfer r sender receiver _, signer =>
      [.balance r sender, .balance r receiver, .nonce signer, .epochBudget signer]
  | .mint r to _,                  signer =>
      [.balance r to, .nonce signer, .epochBudget signer]
  | .burn r fromActor _,           signer =>
      [.balance r fromActor, .nonce signer, .epochBudget signer]
  | .freezeResource _,             signer =>
      [.nonce signer, .epochBudget signer]
  | .replaceKey actor _,           signer =>
      [.registry actor, .nonce signer, .epochBudget signer]
  | .reward r to _,                signer =>
      [.balance r to, .nonce signer, .epochBudget signer]
  -- The bulk pair's recipient cells are in `stateWriteCells`.
  | .distributeOthers _ _ _,       signer =>
      [.nonce signer, .epochBudget signer]
  | .proportionalDilute _ _ _,     signer =>
      [.nonce signer, .epochBudget signer]
  | .dispute _,                    signer => [.nonce signer, .epochBudget signer]
  | .disputeWithdraw _,            signer => [.nonce signer, .epochBudget signer]
  | .verdict _,                    signer => [.nonce signer, .epochBudget signer]
  | .rollback _,                   signer => [.nonce signer, .epochBudget signer]
  | .registerIdentity actor _,     signer =>
      [.registry actor, .nonce signer, .epochBudget signer]
  | .deposit r recipient _ d,      signer =>
      [.balance r recipient, .nonce signer, .epochBudget signer, .bridgeConsumed d]
  -- Withdraw: action-level writes are the signer's balance, the
  -- signer's nonce, and the `bridgeNextWdId` counter.  The newly-
  -- allocated `bridgePending <nextWdId>` cell is emitted by the
  -- runtime cell-proof builder at game-play time (the index is
  -- derived from the witnessed `bridgeNextWdId` cell's pre-state
  -- value); it doesn't appear in this STATIC action-level
  -- declaration.
  | .withdraw r sender _ _,        signer =>
      [.balance r sender, .nonce signer, .epochBudget signer, .bridgeNextWdId]
  | .declareLocalPolicy _,         signer =>
      [.localPolicy signer, .nonce signer, .epochBudget signer]
  | .revokeLocalPolicy,            signer =>
      [.localPolicy signer, .nonce signer, .epochBudget signer]
  -- Fault-proof actions: only mutate the signer's nonce (the L1
  -- contract is authoritative for game state).
  | .faultProofChallenge _ _ _ _,  signer => [.nonce signer, .epochBudget signer]
  | .faultProofResolution _ _ _ _, signer => [.nonce signer, .epochBudget signer]
  -- Workstream GP (v1.0) + SB: depositWithFee writes the recipient's
  -- balance, the poolActor's balance, the canonical AMM reserve's
  -- balance (the seed leg — the reserve target is a COMPILE-pinned
  -- law parameter, so the cell is `Bridge.ammReserveActor` by
  -- construction, never an action field), the bridge-consumed cell,
  -- and the signer's nonce.  The three balance cells lead (plan
  -- slots 0..2 on the Solidity mirror).  The recipient's
  -- epoch-budget update (budget grant) is an admission-layer effect;
  -- at the L1 step-VM action-level we only declare kernel-state
  -- writes.
  | .depositWithFee r recipient poolActor _ _ _ d _, signer =>
      [.balance r recipient, .balance r poolActor,
       .balance r Bridge.ammReserveActor, .bridgeConsumed d,
       .nonce signer, .epochBudget signer, .epochBudget recipient]
  -- topUpActionBudget writes the signer's gas balance, the
  -- poolActor's gas balance, and the signer's nonce.  The
  -- signer's epoch-budget increment is an admission-layer effect
  -- (out of scope for the L1 step VM's static cell declaration).
  | .topUpActionBudget gr _ _ pa,  signer =>
      [.balance gr signer, .balance gr pa, .nonce signer, .epochBudget signer]
  -- GP.3.4: delegated top-up writes the signer's (payer's) gas
  -- balance, the poolActor's gas balance, and the signer's nonce.
  -- The recipient's epoch-budget increment is an admission-layer
  -- effect (out of scope for the L1 step VM's static cell
  -- declaration), so it is not a kernel-state cell write.
  | .topUpActionBudgetFor recipient gr _ _ pa, signer =>
      [.balance gr signer, .balance gr pa,
       .nonce signer, .epochBudget signer, .epochBudget recipient]
  -- GP.9.1: refund-on-exit writes the claimant's (signer's) gas
  -- balance (CREDITED from the pool), the poolActor's gas balance
  -- (DEBITED), and the signer's nonce.  The MIRROR of
  -- `topUpActionBudget`'s writes (same two balance cells + nonce; only
  -- the debit/credit direction differs).  The signer's epoch-budget
  -- DEBIT is an admission-layer effect, out of scope for the L1
  -- step-VM's static cell declaration.
  | .claimBudgetRefund gr _ _ pa,  signer =>
      [.balance gr signer, .balance gr pa, .nonce signer, .epochBudget signer]
  -- GP.11.10: post-disable reserve sweep writes BOTH actors' balances
  -- at the single swept resource (debit the reserve actor to zero,
  -- credit the pool actor) plus the signer's nonce.
  | .reclaimAmmReserves r _ ra pa, signer =>
      [.balance r ra, .balance r pa, .nonce signer, .epochBudget signer]
  -- Workstream SB: the user swap writes FOUR balance cells — the user
  -- and the reserve each at both resources, listed in the law's write
  -- order (user debit at `fr`, reserve credit at `fr`, reserve debit
  -- at `tr`, user credit at `tr`) — plus the signer's nonce.  The
  -- openings of these four cells carry exactly the pre-values the L1
  -- verifier needs to re-derive the constant-product quote.
  | .reserveSwap fr tr user _ _ ra, signer =>
      [.balance fr user, .balance fr ra, .balance tr ra, .balance tr user,
       .nonce signer, .epochBudget signer]

/-- The cells an action writes whose KEY is a function of the
    pre-state rather than of the action.

    Exactly one action has any: `withdraw` allocates its pending entry
    at the deployment's current `nextWdId` (`BridgeState.appendWithdrawal`
    inserts at `bs.nextWdId` and then increments it), and no
    `(action, signer)` pair determines that number.

    Splitting it out rather than widening `Action.writeCells` keeps the
    static declaration a pure function of the action — which is what
    the Solidity mirror and the cross-stack corpus pin — while making
    the COMPLETE set (`Action.writeCellsAt`) available to the fault
    proof, which is the consumer that needs completeness.  Before this
    existed, a withdrawal's declared write set omitted the cell the
    withdrawal creates, so a bundle carrying only the declared cells
    could not reproduce the post-root. -/
def Action.stateWriteCells (es : ExtendedState) : Action → ActorId → List CellTag
  | .withdraw _ _ _ _, _ => [.bridgePending es.bridge.nextWdId]
  -- The two bulk variants credit every non-excluded actor at `r`, so
  -- their write set is the recipient list — a function of the state,
  -- which is exactly what this projection is for.  `Laws.bulkRecipients`
  -- is the SAME list both laws fold over, in the same `Std.TreeMap`
  -- order, so the write set is the footprint rather than a
  -- re-derivation of it.
  | .distributeOthers r excluded _, _ =>
      (Laws.bulkRecipients es.base r excluded).map (fun p => .balance r p.1)
  | .proportionalDilute r excluded _, _ =>
      (Laws.bulkRecipients es.base r excluded).map (fun p => .balance r p.1)
  | _,                 _ => []

/-- **The complete cell-write set of a step**: the budget policy, whose
    epoch every step may advance (`BudgetPolicy.advanceEpoch`), then the
    action's static declaration, then its state-keyed cells.  This is
    what a fault proof must open, and what `WriteSetComplete` is stated
    against. -/
def Action.writeCellsAt (es : ExtendedState) (a : Action) (signer : ActorId) :
    List CellTag :=
  .budgetPolicy :: a.writeCells signer ++ a.stateWriteCells es signer

/-! ## Decidability -/

/-- `Action.writeCells` is total and finite. -/
instance Action.decWriteCellsMem (a : Action) (signer : ActorId)
    (tag : CellTag) :
    Decidable (tag ∈ a.writeCells signer) :=
  inferInstance

end Authority
end LegalKernel
