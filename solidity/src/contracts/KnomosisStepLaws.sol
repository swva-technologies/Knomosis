// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {LedgerAction} from "../lib/LedgerAction.sol";
import {RoomFields} from "../lib/RoomFields.sol";
import {RoomSteps} from "../lib/RoomSteps.sol";
import {StepWrites} from "../lib/StepWrites.sol";
import {SwapSteps} from "../lib/SwapSteps.sol";

/// @title KnomosisStepLaws
/// @notice The laws of the actions that change a room or a swap round.
///
/// @dev    A contract of its own because the step verifier has no room for
///         them (EIP-170).  It holds no state and has no owner.
contract KnomosisStepLaws {
    /// @notice Apply the law of a room action or a swap action.
    /// @dev    Every room and swap cell has to be an encoding, whatever the
    ///         law decides.  The caller has checked the fields.
    /// @param  action   the action, of kind 26 to 31, 33 or 34.
    /// @param  position the step's position in the log.
    /// @param  opened   the cells the step opens, with their values before it.
    /// @return applies  whether the law applies.
    /// @return cells    the room and swap cells after the step, in the order of
    ///         their kinds; empty where one is absent or not opened.
    function run(
        LedgerAction calldata action,
        uint256 position,
        StepWrites.OpenedCell[] calldata opened
    ) external pure returns (bool applies, bytes[7] memory cells) {
        bool isSwap = StepWrites.isSwapAction(action.kind);
        for (uint256 i = 0; i < opened.length; i++) {
            uint8 kind = opened[i].cellKind;
            if (kind < StepWrites.CELL_ROOM) continue;
            if (!isSwap) RoomFields.requireCell(kind, opened[i].preValue);
            // A step opens at most one cell of each kind.
            cells[kind - StepWrites.CELL_ROOM] = opened[i].preValue;
        }
        applies = isSwap
            ? SwapSteps.run(cells, action.kind, action.fields, action.signer, position, opened)
            : RoomSteps.run(cells, action.kind, action.fields, action.signer, position);
    }
}
