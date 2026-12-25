// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {CBEDecode} from "./CBEDecode.sol";
import {LedgerAction} from "./LedgerAction.sol";
import {RoomFields} from "./RoomFields.sol";
import {RoomSteps} from "./RoomSteps.sol";
import {StepWrites} from "./StepWrites.sol";

/// @title StepPlan
/// @notice The per-variant scalars a step's cell derivations need,
///         read off the action fields.
///
/// @dev    **Why the balances cannot be derived cell-by-cell.**  Some
///         variants write two balance cells that are CHAINED: the
///         second read sees the first write.  A dispatch that derived
///         each cell independently from its own pre-value would
///         double-count whenever the two actors coincide — and that
///         case is reachable in every one of them (a self-transfer, a
///         signer who IS the pool actor), cheaply, by anyone.  So the
///         pair is planned once, up front, from BOTH pre-values.
///
///         The balance cells always come right after the poster's
///         budget, which leads the write set: every balance-writing
///         variant puts them before its other cells.  That is what lets
///         the plan be a handful of scalars rather than a map.
///
///         **Field offsets are the silent-failure surface.**  Every
///         layout is big-endian with mixed widths (`uint64BE`
///         identifiers, `uint256BE` amounts), so a one-field slip
///         still decodes to a plausible actor id and a plausible
///         amount.  They are pinned cross-stack by the corpus's
///         `writeSetGoldens` (the cell identities) and
///         `multiProofGoldens` (the roots) over the ACTUAL field bytes.
library StepPlan {
    /// @notice The scalars one step's derivations need beyond its
    ///         proven cells.
    ///
    /// @dev    A struct rather than a return tuple because the fold
    ///         threads it through every write, and Solidity's stack
    ///         does not survive passing five loose values plus the
    ///         openings under `via_ir`.
    struct Plan {
        /// @dev Post-value of the first balance cell, if any.
        uint256 newBal0;
        /// @dev ...and of the second.
        uint256 newBal1;
        /// @dev ...and of the third and fourth — used only by `reserveSwap`
        ///      (kind 25), the first FOUR-balance-cell variant (the
        ///      user and the reserve each move at both swap
        ///      resources).  Every other variant leaves them at their
        ///      pre-values via `planBalances4`'s pass-through.
        uint256 newBal2;
        /// @dev See `newBal2`.
        uint256 newBal3;
        /// @dev What the action does to budgets.
        StepWrites.BudgetMoves budget;
        /// @dev The room cells after a room action, in the order of
        ///      their kinds; empty for every other action.
        bytes[4] rooms;
        /// @dev Whether every field the action writes fits; where one
        ///      does not, the whole step is a no-op, nonce and budget
        ///      included, and nothing else here is set.
        bool fits;
        /// @dev Whether the action's law applies to these cells.
        bool applies;
    }

    /// @notice The size of a compressed secp256k1 key, the one length of a
    ///         key that can sign.  Mirrors `compressedKeySize`.
    uint256 internal constant COMPRESSED_KEY_SIZE = 33;

    /// @dev The most bytes a declared policy may encode to.  Lean's
    ///      `Authority.LocalPolicy.MAX_POLICY_ENCODE_BYTES`.
    uint256 internal constant MAX_POLICY_ENCODE_BYTES = 1024;

    /// @notice Everything one step's cells are derived from, read off the
    ///         action and the cells it opens.
    /// @param  action     the action, of a kind the fault proof adjudicates.
    /// @param  logIndex   the step's position in the log.
    /// @param  cells      the step's write set; more may follow it.
    /// @param  opened     the cells with their proven values.
    /// @return plan       the plan.
    function planStep(
        LedgerAction calldata action,
        uint256 logIndex,
        StepWrites.Cell[] memory cells,
        StepWrites.OpenedCell[] calldata opened
    ) internal pure returns (Plan memory plan) {
        (uint8 kind, bytes calldata fields) = (action.kind, action.fields);
        (uint64 recipient, uint256 units) = planCredit(kind, fields);
        plan.budget = StepWrites.BudgetMoves({
            recipient: recipient,
            units: units,
            signer: action.signer,
            charge: action.charge + soldUnits(kind, fields),
            poster: action.poster,
            pay: action.pay
        });
        plan.fits = _writesFit(kind, fields, opened)
            && _creditsFit(plan.budget, recipient, units, opened)
            && _creditsFit(plan.budget, action.poster, action.pay, opened);
        if (!plan.fits) return plan;
        (plan.applies, plan.newBal0, plan.newBal1, plan.newBal2, plan.newBal3) =
            planBalances4(
                kind, fields, action.signer,
                _balancePreAt(cells, opened, 0), _balancePreAt(cells, opened, 1),
                _balancePreAt(cells, opened, 2), _balancePreAt(cells, opened, 3));
        if (StepWrites.isRoomAction(kind)
            && !_planRooms(plan.rooms, kind, fields, action.signer, logIndex, opened)) {
            plan.applies = false;
        }
    }

    /// @notice The units an action sells back to the gas pool.  Mirrors
    ///         `Authority.budgetSold`.
    function soldUnits(uint8 actionKind, bytes calldata fields) internal pure returns (uint256) {
        return actionKind == 32 ? StepWrites.readFieldUint(fields, 0, 8) : 0;
    }

    /// @notice The actor and the units an action buys budget for.
    /// @dev    Mirrors `Authority.budgetCredit`: a deposit's fee buys
    ///         one unit for each whole gwei the gas pool keeps, so the
    ///         swap pool's share buys none.  A share above the fee
    ///         buys none either, as Lean's truncated subtraction reads
    ///         it.
    ///
    /// @param  actionKind the frozen dispatcher index.
    /// @param  fields     the action's L1 field bytes.
    function planCredit(uint8 actionKind, bytes calldata fields)
        internal
        pure
        returns (uint64 recipient, uint256 units)
    {
        if (actionKind == 19) {
            uint256 pool = StepWrites.readFieldUint(fields, 40, 32);
            uint256 seed = StepWrites.readFieldUint(fields, 80, 32);
            if (seed < pool) units = (pool - seed) / StepWrites.WEI_PER_BUDGET_UNIT;
        } else if (actionKind == 20) {
            units = StepWrites.readFieldUint(fields, 8, 8);
        } else {
            return (0, 0);
        }
        recipient = uint64(StepWrites.readFieldUint(fields, 0, 8));
    }

    /// @notice The post-values of a step's balance cells, and first
    ///         whether the law that moves them applies.
    ///
    /// @dev    Every branch EVALUATES the law's precondition rather
    ///         than asserting it: `step_impl` is
    ///         `if pre then apply_impl else id`, so an action whose
    ///         precondition fails advances no balance and its cells
    ///         keep their pre-values.  A revert would be no
    ///         answer: a false root over such a step could not be
    ///         refuted.
    ///
    /// @param  pre0 the PRE-STATE value of the first balance cell.
    /// @param  pre1 the PRE-STATE value of the second (zero when
    ///         the variant writes only one balance).
    function planBalances(
        uint8 actionKind,
        bytes calldata fields,
        uint64 signer,
        uint256 pre0,
        uint256 pre1
    ) internal pure returns (bool applies, uint256 new0, uint256 new1) {
        if (actionKind == 0) {
            // transfer: r @0, sender @8, receiver @16, amount @24 (32).
            return StepWrites.deriveTransferBalances(
                pre0, pre1,
                uint64(StepWrites.readFieldUint(fields, 8, 8)),
                uint64(StepWrites.readFieldUint(fields, 16, 8)),
                StepWrites.readFieldUint(fields, 24, 32)
            );
        }
        if (actionKind == 1 || actionKind == 5) {
            // mint / reward: one credit under a positivity check
            // and the C-3 ceiling.  amount @16 (32).
            (applies, new0) = StepWrites.deriveCreditBalance(
                pre0, StepWrites.readFieldUint(fields, 16, 32));
            return (applies, new0, pre1);
        }
        if (actionKind == 2 || actionKind == 14) {
            // burn / withdraw: one debit under a sufficiency check.
            // A debit needs no ceiling conjunct — subtraction only
            // shrinks.  amount @16 (32).
            (applies, new0) = StepWrites.deriveDebitBalance(
                pre0, StepWrites.readFieldUint(fields, 16, 32));
            return (applies, new0, pre1);
        }
        if (actionKind == 13) {
            // deposit: an unconditional credit apart from the C-3
            // ceiling — `Laws.deposit.pre` carries no positivity
            // clause, so a legitimate ZERO deposit must not no-op.
            // (It WAS literally `True` until the ceiling landed.)
            // amount @16 (32).
            (applies, new0) = StepWrites.deriveDepositBalance(
                pre0, StepWrites.readFieldUint(fields, 16, 32));
            return (applies, new0, pre1);
        }
        // Kind 19 (depositWithFee) is a THREE-cell plan since the
        // Workstream SB seed leg and lives in `planBalances4`.
        if (actionKind == 20) {
            // topUpActionBudget: recipient @0, units @8.  A transfer of
            // ETH from the signer to the gas pool.
            return StepWrites.deriveTransferBalances(
                pre0, pre1, signer, StepWrites.GAS_POOL_ACTOR,
                StepWrites.WEI_PER_BUDGET_UNIT * StepWrites.readFieldUint(fields, 8, 8)
            );
        }
        if (actionKind == 32) {
            // sellBudget: units @0.  The same, back.
            return StepWrites.deriveTransferBalances(
                pre0, pre1, StepWrites.GAS_POOL_ACTOR, signer,
                StepWrites.WEI_PER_BUDGET_UNIT * StepWrites.readFieldUint(fields, 0, 8)
            );
        }
        if (actionKind == 24) {
            // reclaimAmmReserves: amount @8 (32), reserveActor @40,
            // poolActor @48.  The precondition is an EQUALITY, not a
            // sufficiency, so a partial reclaim is a no-op.
            return StepWrites.deriveReclaimBalances(
                pre0, pre1,
                uint64(StepWrites.readFieldUint(fields, 40, 8)),
                uint64(StepWrites.readFieldUint(fields, 48, 8)),
                StepWrites.readFieldUint(fields, 8, 32)
            );
        }
        if (StepWrites.isPayout(actionKind, fields)) {
            // enact, of a payout: a transfer out of the room's treasury.
            (, uint64 recipient, uint256 amount) = StepWrites.payout(fields);
            (uint64 room,) = CBEDecode.readUint(fields, 0);
            return StepWrites.deriveTransferBalances(
                pre0, pre1, RoomFields.treasuryOf(room), recipient, amount);
        }
        // The variants that write no balance cell at all: no law of a
        // balance stands in their way.
        return (true, pre0, pre1);
    }

    /// @notice The four-cell plan (Workstream SB): `reserveSwap` is
    ///         the first variant whose balance write set is a QUAD —
    ///         the user and the reserve each at both swap resources,
    ///         in the law's write order (user debit at `from`, reserve
    ///         credit at `from`, reserve debit at `to`, user credit at
    ///         `to`) — and `depositWithFee`'s three-leg split fills
    ///         slots 0..2 (recipient, pool net, reserve seed).
    ///
    /// @dev    Every other kind delegates to the two-slot
    ///         `planBalances` and passes cells 2 and 3 through at
    ///         their pre-values, so a caller can hold ONE plan shape
    ///         for every variant.
    function planBalances4(
        uint8 actionKind,
        bytes calldata fields,
        uint64 signer,
        uint256 pre0,
        uint256 pre1,
        uint256 pre2,
        uint256 pre3
    )
        internal
        pure
        returns (bool applies, uint256 new0, uint256 new1, uint256 new2, uint256 new3)
    {
        if (actionKind == 25) {
            // reserveSwap: fromResource @0, toResource @8, user @16,
            // amountIn @24 (32), minAmountOut @56 (32),
            // reserveActor @88.  The quote is re-derived inside from
            // the two proven reserve pre-values (cells 1 and 2).
            (applies, new0, new1, new2, new3) = StepWrites.deriveReserveSwapBalances(
                pre0, pre1, pre2, pre3,
                uint64(StepWrites.readFieldUint(fields, 0, 8)),
                uint64(StepWrites.readFieldUint(fields, 8, 8)),
                uint64(StepWrites.readFieldUint(fields, 16, 8)),
                uint64(StepWrites.readFieldUint(fields, 88, 8)),
                StepWrites.readFieldUint(fields, 24, 32),
                StepWrites.readFieldUint(fields, 56, 32)
            );
            return (applies, new0, new1, new2, new3);
        }
        if (actionKind == 19) {
            // depositWithFee: recipient @0, userAmount @8 (32),
            // poolAmount @40 (32), seedAmount @80 (32).
            (applies, new0, new1, new2) = StepWrites.deriveDepositWithFeeBalances(
                pre0, pre1, pre2,
                uint64(StepWrites.readFieldUint(fields, 0, 8)),
                StepWrites.readFieldUint(fields, 8, 32),
                StepWrites.readFieldUint(fields, 40, 32),
                StepWrites.readFieldUint(fields, 80, 32)
            );
            return (applies, new0, new1, new2, pre3);
        }
        (applies, new0, new1) = planBalances(actionKind, fields, signer, pre0, pre1);
        return (applies, new0, new1, pre2, pre3);
    }

    /// @dev Whether every field the action writes stays under the
    ///      fixed-width head it is encoded with, and a declared policy
    ///      under its size limit.  Where one does not, the
    ///      whole step is a no-op, nonce and budget included: the runtime
    ///      refuses the action, so no honest log holds it.
    ///
    ///      Mirrors `Authority.widthGateAt`.  Of `Action.fieldsBounded`
    ///      only the policy size and the sum a fee deposit records need a
    ///      check here: `fields` reads every other field at its
    ///      head's own width.
    function _writesFit(
        uint8 actionKind,
        bytes calldata fields,
        StepWrites.OpenedCell[] calldata opened
    ) private pure returns (bool) {
        // replaceKey, registerIdentity: an actor id, then the key.  An
        // empty one in a replaceKey switches the actor's signing off.
        if (actionKind == 4 || actionKind == 12) {
            return fields.length == 8 + COMPRESSED_KEY_SIZE
                || (actionKind == 4 && fields.length == 8);
        }
        // declareLocalPolicy: the fields are the encoded policy.
        if (actionKind == 15) {
            return fields.length <= MAX_POLICY_ENCODE_BYTES;
        }
        if (actionKind == 14) {
            return StepWrites.openedNextWdId(opened) < type(uint64).max;
        }
        // Bytes that encode no room action are refused, whatever fits.
        if (StepWrites.isRoomAction(actionKind)) RoomFields.actionWords(actionKind, fields);
        return actionKind != 19 || StepWrites.creditFits(
            StepWrites.readFieldUint(fields, 8, 32), StepWrites.readFieldUint(fields, 40, 32));
    }

    /// @dev Whether an actor's budget still fits its cell with `units` more,
    ///      and with whatever else the step gives it.  Mirrors
    ///      `Authority.budgetCreditFits`.
    function _creditsFit(
        StepWrites.BudgetMoves memory m,
        uint64 actor,
        uint256 units,
        StepWrites.OpenedCell[] calldata opened
    ) private pure returns (bool) {
        if (units == 0) return true;
        // What fits no cell is refused before the cell is read.
        if (m.units > type(uint64).max || m.pay > type(uint64).max) return false;
        return StepWrites.decodeCounter(
            StepWrites.openedValue(opened, StepWrites.CELL_BUDGET, actor, 0)
        ) + (actor == m.recipient ? m.units : 0) + (actor == m.poster ? m.pay : 0)
            <= type(uint64).max;
    }

    /// @dev The room cells after a room action.  Every room cell has to be
    ///      an encoding, whatever the law decides.  Returns whether the law
    ///      applies.
    function _planRooms(
        bytes[4] memory rooms,
        uint8 actionKind,
        bytes calldata fields,
        uint64 signer,
        uint256 logIndex,
        StepWrites.OpenedCell[] calldata opened
    ) private pure returns (bool) {
        for (uint256 i = 0; i < opened.length; i++) {
            uint8 kind = opened[i].cellKind;
            if (kind < StepWrites.CELL_ROOM) continue;
            RoomFields.requireCell(kind, opened[i].preValue);
            // A step opens at most one cell of each kind.
            rooms[kind - StepWrites.CELL_ROOM] = opened[i].preValue;
        }
        return RoomSteps.run(rooms, actionKind, fields, signer, logIndex);
    }

    /// @dev The proven pre-value of the plan's balance `i`, or zero where the
    ///      step has none.  The balances follow the poster's budget, which
    ///      leads the write set.
    function _balancePreAt(
        StepWrites.Cell[] memory cells,
        StepWrites.OpenedCell[] calldata opened,
        uint256 i
    ) private pure returns (uint256) {
        ++i;
        return cells.length > i && cells[i].kind == StepWrites.CELL_BALANCE
            ? StepWrites.decodeAmount(StepWrites.openedValue(
                opened, StepWrites.CELL_BALANCE, cells[i].keyA, cells[i].keyB))
            : 0;
    }
}
