// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {ClaimClock} from "../lib/ClaimClock.sol";
import {DealSteps} from "../lib/DealSteps.sol";
import {LedgerAction} from "../lib/LedgerAction.sol";
import {RoomFields} from "../lib/RoomFields.sol";
import {RoomSteps} from "../lib/RoomSteps.sol";
import {StepWrites} from "../lib/StepWrites.sol";
import {SwapSteps} from "../lib/SwapSteps.sol";

/// @title KnomosisStepLaws
/// @notice The laws of the actions that change a room, a swap round or a
///         deal.
///
/// @dev    A contract of its own because the step verifier has no room for
///         them (EIP-170).  It holds no state and has no owner.
contract KnomosisStepLaws {
    /// @notice Apply the law of a room action, a swap action or a deal action.
    /// @dev    Every room, swap and deal cell has to be an encoding, whatever the
    ///         law decides.  So do the fields.
    /// @param  action   the action, of kind 26 to 31 or 33 to 42.
    /// @param  position the step's position in the log.
    /// @param  opened   the cells the step opens, with their values before it.
    /// @param  budgetsFit whether the budgets that the step credits fit.
    /// @return fits     whether the ledger can hold every amount the action
    ///         names as well; where it cannot, nothing else here is set.
    /// @return applies  whether the law applies.
    /// @return cells    the room, swap and deal cells after the step, in the order of
    ///         their kinds; empty where one is absent or not opened.
    function run(
        LedgerAction calldata action,
        uint256 position,
        StepWrites.OpenedCell[] calldata opened,
        bool budgetsFit
    ) external pure returns (bool fits, bool applies, bytes[12] memory cells) {
        fits = budgetsFit;
        if (!StepWrites.isSwapAction(action.kind)) {
            // Bytes that encode no such action are refused, whatever fits.
            RoomFields.actionWords(action.kind, action.fields);
            fits = fits && _fits(action.kind, action.fields);
        }
        // A cell that holds no record is refused only where it is read.
        if (!fits) return (false, false, cells);
        for (uint256 i = 0; i < opened.length; i++) {
            uint8 kind = opened[i].cellKind;
            if (kind < StepWrites.CELL_ROOM) continue;
            // `SwapSteps` and `DealSteps` read their own cells.
            if (kind < StepWrites.CELL_SWAP) RoomFields.requireCell(kind, opened[i].preValue);
            // A step opens at most one cell of each kind.
            cells[kind - StepWrites.CELL_ROOM] = opened[i].preValue;
        }
        if (StepWrites.isSwapAction(action.kind)) {
            applies = SwapSteps.run(
                cells, action.kind, action.fields, action.signer, position, opened);
        } else {
            // Lean's `UInt64` turn wraps too.
            // forge-lint: disable-next-line(unsafe-typecast)
            uint64 turn = uint64(position / ClaimClock.TURN_SLOTS);
            applies = StepWrites.isDealAction(action.kind)
                ? DealSteps.run(cells, action.kind, action.fields, action.signer, turn, opened)
                : RoomSteps.run(cells, action.kind, action.fields, action.signer, turn, opened);
        }
    }

    /// @dev Whether a pool or a deal can hold the amounts of an action.  Lean's
    ///      `DealAction.fieldsBounded` and `Effect.fieldsBounded`.
    function _fits(uint8 kind, bytes calldata fields) private pure returns (bool) {
        if (kind == 35) return DealSteps.limitsFit(fields);
        if (kind == 37) return DealSteps.termsFit(fields[9:]);
        return !RoomFields.hasEffect(kind) || !RoomFields.isDeal(fields)
            || DealSteps.termsFit(fields[RoomFields.TERMS_AT:]);
    }
}
