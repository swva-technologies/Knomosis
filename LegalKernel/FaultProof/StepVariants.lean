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
  * `LedgerAction.writeCellsAt es st`: the complete write set of a step,
    with the poster's budget.  This is what a fault proof opens.

This module is **not** part of the trusted computing base.  Bugs
here would be caught by the cross-stack equivalence corpus (WU
H.10.1) since the Solidity step VM mirrors these declarations
line-for-line.
-/

import LegalKernel.Authority.SignedAction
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

/-- The cells a room action writes.  A payout and a deal also move two
    balances, which lead, and a deal is opened. -/
def RoomAction.writeCells (signer : ActorId) : Governance.RoomAction → List CellTag
  | .openRoom room .. => [.room room]
  | .setRole room actor _ => [.room room, .role room actor]
  | .propose room n _ | .cancelProposal room n => [.proposal room n]
  | .castVote room n _ => [.proposal room n, .vote room n signer]
  | .enact room n (.payout r to _) =>
      [.balance r (Governance.treasuryOf room), .balance r to, .proposal room n]
  | .enact room n (.deal t) =>
      [.balance t.resource (Governance.treasuryOf room), .balance t.resource Bridge.courtActor,
       .proposal room n, .deal (Governance.treasuryOf room, n)]
  | .enact room n _ => [.room room, .proposal room n]

/-- The cells a room action reads and does not write. -/
def RoomAction.readCells (signer : ActorId) : Governance.RoomAction → List CellTag
  | .propose room _ _ => [.role room signer, .room room]
  | .castVote room _ _ => [.role room signer]
  | .cancelProposal room _ => [.room room]
  | .openRoom .. | .setRole .. | .enact .. => []

/-- The cells a swap action writes: both sides of its payment lead. -/
def SwapAction.writeCells (signer : ActorId) : Swaps.SwapAction → List CellTag
  | .order n r _ _ => [.balance r signer, .balance r Bridge.ammReserveActor,
      .swapPool, .swapRound n, .swapOrder n r signer]
  | .settle n r x _ => [.balance (Swaps.paidIn r) Bridge.ammReserveActor,
      .balance (Swaps.paidIn r) x, .swapPool, .swapRound n, .swapOrder n r x]

/-- The cell a swap action reads and does not write: an order that begins
    a round looks at both of the reserve's balances. -/
def SwapAction.readCells : Swaps.SwapAction → List CellTag
  | .order _ r _ _ => [.balance (Swaps.paidIn r) Bridge.ammReserveActor]
  | .settle .. => []

/-- The deal cells a deal action writes. -/
def DealAction.dealCells (signer : ActorId) : Deals.DealAction → List CellTag
  | .openPool pool _ _ => [.juryPool pool]
  | .setPlace pool place _ => [.juryPool pool, .juryPlace pool place]
  | .openDeal n t => [.dealCount signer, .deal (t.payer, n)]
  | .accept d pool | .close d pool _ _ _ _ _ _ => [.deal d, .juryPool pool]
  | .offer d _ _ _ _ _ | .appeal d _ _ _ => [.deal d]
  | .ballot d _ _ _ _ _ _ _ _ _ => [.deal d, .ballot d signer]

/-- The balances a payment to several moves: the payer's, then each
    receiver's. -/
def paymentCells : Option (ResourceId × ActorId × Laws.Credits) → List CellTag
  | none => []
  | some (r, payer, cs) => (payer :: cs.map Prod.fst).map (.balance r)

/-- The cells a deal action writes: the balances of its payment lead. -/
def DealAction.writeCells (signer : ActorId) (a : Deals.DealAction) : List CellTag :=
  paymentCells (a.payment? signer) ++ DealAction.dealCells signer a

/-- The cell a deal action reads and does not write. -/
def DealAction.readCells : Deals.DealAction → List CellTag
  | .offer _ pool _ _ _ _ | .appeal _ pool _ _ => [.juryPool pool]
  | .ballot _ pool _ _ place _ _ _ _ _ => [.juryPlace pool place]
  | _ => []

/-- The cell tags an action writes.  Per the §4.13 contract,
    every action advances the signer's nonce; the per-action
    additional writes are captured by the per-variant arms below.

    **This list is deliberately incomplete**, for three variants, and
    for one reason: their write sets are functions of the STATE, which
    `(action, signer)` cannot name.  `Action.stateWriteCells` names
    them and `LedgerAction.writeCellsAt` is the union — that is what the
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
      [.balance r sender, .balance r receiver, .nonce signer, .budget signer]
  | .mint r to _,                  signer =>
      [.balance r to, .nonce signer, .budget signer]
  | .burn r fromActor _,           signer =>
      [.balance r fromActor, .nonce signer, .budget signer]
  | .freezeResource _,             signer =>
      [.nonce signer, .budget signer]
  | .replaceKey actor _,           signer =>
      [.registry actor, .nonce signer, .budget signer]
  | .reward r to _,                signer =>
      [.balance r to, .nonce signer, .budget signer]
  -- The bulk pair's recipient cells are in `stateWriteCells`.
  | .distributeOthers _ _ _,       signer =>
      [.nonce signer, .budget signer]
  | .proportionalDilute _ _ _,     signer =>
      [.nonce signer, .budget signer]
  | .deposit r recipient _ d,      signer =>
      [.balance r recipient, .nonce signer, .budget signer, .bridgeConsumed d]
  -- Withdraw: action-level writes are the signer's balance, the
  -- signer's nonce, and the `bridgeNextWdId` counter.  The newly-
  -- allocated `bridgePending <nextWdId>` cell is emitted by the
  -- runtime cell-proof builder at game-play time (the index is
  -- derived from the witnessed `bridgeNextWdId` cell's pre-state
  -- value); it doesn't appear in this STATIC action-level
  -- declaration.
  | .withdraw r sender _ _ _,        signer =>
      [.balance r sender, .nonce signer, .budget signer, .bridgeNextWdId]
  | .declareLocalPolicy _,         signer =>
      [.localPolicy signer, .nonce signer, .budget signer]
  | .revokeLocalPolicy,            signer =>
      [.localPolicy signer, .nonce signer, .budget signer]
  -- `depositWithFee` writes three ETH balances (the recipient, the gas
  -- pool, and the swap pool's reserve, which takes the seed), the
  -- consumed deposit, and the recipient's budget.  The three balance
  -- cells lead (plan slots 0..2 on the Solidity mirror).
  | .depositWithFee recipient _ _ d _, signer =>
      [.balance 0 recipient, .balance 0 Bridge.gasPoolActor,
       .balance 0 Bridge.ammReserveActor, .bridgeConsumed d,
       .nonce signer, .budget signer, .budget recipient]
  -- `topUpActionBudget` pays the gas pool ETH from the signer and
  -- credits the recipient's budget.
  | .topUpActionBudget recipient _, signer =>
      [.balance 0 signer, .balance 0 Bridge.gasPoolActor,
       .nonce signer, .budget signer, .budget recipient]
  -- `sellBudget` moves ETH the other way.
  | .sellBudget _, signer =>
      [.balance 0 Bridge.gasPoolActor, .balance 0 signer, .nonce signer, .budget signer]
  | .room a, signer => RoomAction.writeCells signer a ++ [.nonce signer, .budget signer]
  | .swap a, signer => SwapAction.writeCells signer a ++ [.nonce signer, .budget signer]
  | .deal a, signer => DealAction.writeCells signer a ++ [.nonce signer, .budget signer]

/-- The cells admission reads besides those the action writes: the
    signer's key and policy, the policy of an actor whose budget somebody
    else tops up, and what the rules of a room, a swap or a deal look at. -/
def Action.readCells (a : Action) (signer : ActorId) : List CellTag :=
  .registry signer :: .localPolicy signer ::
    (match a with
     | .topUpActionBudget recipient _   => [.localPolicy recipient]
     | .room a                          => RoomAction.readCells signer a
     | .swap a                          => SwapAction.readCells a
     | .deal a                          => DealAction.readCells a
     | _                                => [])

/-- The cells an action writes whose KEY is a function of the
    pre-state rather than of the action.

    Exactly one action has any: `withdraw` allocates its pending entry
    at the deployment's current `nextWdId` (`BridgeState.appendWithdrawal`
    inserts at `bs.nextWdId` and then increments it), and no
    `(action, signer)` pair determines that number.

    Splitting it out rather than widening `Action.writeCells` keeps the
    static declaration a pure function of the action — which is what
    the Solidity mirror and the cross-stack corpus pin — while making
    the COMPLETE set (`LedgerAction.writeCellsAt`) available to the fault
    proof, which is the consumer that needs completeness.  Before this
    existed, a withdrawal's declared write set omitted the cell the
    withdrawal creates, so a bundle carrying only the declared cells
    could not reproduce the post-root. -/
def Action.stateWriteCells (es : ExtendedState) : Action → ActorId → List CellTag
  | .withdraw _ _ _ _ _, _ => [.bridgePending es.bridge.nextWdId]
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

/-- **The complete cell set of a step**: the budget of whoever posted the
    action, then the action's static declaration, then its state-keyed
    cells.  This is what a fault proof must open, and what
    `WriteSetComplete` is stated against. -/
def LedgerAction.writeCellsAt (es : ExtendedState) (st : LedgerAction) : List CellTag :=
  .budget st.terms.poster :: st.action.writeCells st.signer ++ st.action.stateWriteCells es st.signer

/-! ## Decidability -/

/-- `Action.writeCells` is total and finite. -/
instance Action.decWriteCellsMem (a : Action) (signer : ActorId)
    (tag : CellTag) :
    Decidable (tag ∈ a.writeCells signer) :=
  inferInstance

end Authority
end LegalKernel
