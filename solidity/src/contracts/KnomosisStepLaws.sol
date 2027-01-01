// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {IStepLaws} from "../interfaces/IStepLaws.sol";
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
contract KnomosisStepLaws is IStepLaws {
    /// @inheritdoc IStepLaws
    /// @dev The action is of kind 26 to 31 or 33 to 42, or a trade of kind
    ///      44, whose order is an order like any other.
    function run(
        LedgerAction calldata action,
        uint256 position,
        StepWrites.OpenedCell[] calldata opened,
        bool budgetsFit
    ) external pure returns (bool fits, bool applies, bytes[16] memory cells) {
        fits = budgetsFit;
        bytes32[] memory fields;
        if (!StepWrites.isSwapAction(action.kind)) {
            // Bytes that encode no such action are refused, whatever fits.
            fields = RoomFields.actionWords(action.kind, action.fields);
            fits = fits && _fits(action.kind, action.fields);
        }
        // A cell that holds no record is refused only where it is read.
        if (!fits) return (false, false, cells);
        for (uint256 i = 0; i < opened.length; i++) {
            uint8 kind = opened[i].cellKind;
            if (kind < StepWrites.CELL_ROOM) continue;
            // `SwapSteps`, `DealSteps` and `KnomosisLawGate` read their own
            // cells.
            if (kind < StepWrites.CELL_SWAP) RoomFields.cellWords(kind, opened[i].preValue);
            // A step opens at most one cell of each kind.
            cells[kind - StepWrites.CELL_ROOM] = opened[i].preValue;
        }
        // Lean's `UInt64` turn wraps too.
        // forge-lint: disable-next-line(unsafe-typecast)
        uint64 turn = uint64(position / ClaimClock.TURN_SLOTS);
        if (StepWrites.isDealAction(action.kind)) {
            applies = DealSteps.run(cells, action.kind, action.fields, action.signer, turn, opened);
        } else if (StepWrites.isRoomAction(action.kind)) {
            applies = RoomSteps.run(cells, action.kind, action.fields, action.signer, turn, opened);
        } else {
            applies = SwapSteps.run(
                cells, action.kind != 34,
                SwapSteps.request(action.kind, action.fields, fields, action.signer), turn, opened);
        }
    }

    /// @dev Whether a pool or a deal can hold the amounts of an action.  Lean's
    ///      `DealAction.fieldsBounded` and `Effect.fieldsBounded`.
    function _fits(uint8 kind, bytes calldata fields) private pure returns (bool) {
        if (kind == 35) return DealSteps.limitFits(fields);
        if (kind == 37) return DealSteps.termsFit(fields[9:]);
        return !RoomFields.hasEffect(kind) || !RoomFields.isDeal(fields)
            || DealSteps.termsFit(fields[RoomFields.TERMS_AT:]);
    }
}
