// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {IStepLaws} from "../interfaces/IStepLaws.sol";
import {AgentSteps} from "../lib/AgentSteps.sol";
import {ClaimClock} from "../lib/ClaimClock.sol";
import {LedgerAction} from "../lib/LedgerAction.sol";
import {RoomFields} from "../lib/RoomFields.sol";
import {StepWrites} from "../lib/StepWrites.sol";

/// @title KnomosisLawGate
/// @notice The laws that read and write the records of cell kinds from 27 on:
///         Lean's `Authority.nextLaws`.
///
/// @dev    `KnomosisStepLaws` has the older laws and no room for these
///         (EIP-170).  This contract holds no state and has no owner.
contract KnomosisLawGate is IStepLaws {
    /// @inheritdoc IStepLaws
    /// @dev The action is of kind 43 to 47, or of kind 31 with one of the
    ///      last three effects.
    function run(
        LedgerAction calldata action,
        uint256 position,
        StepWrites.OpenedCell[] calldata opened,
        bool budgetsFit
    ) external pure returns (bool fits, bool applies, bytes[16] memory cells) {
        // Bytes that encode no such action are refused, whatever fits.
        bytes32[] memory fields = RoomFields.actionWords(action.kind, action.fields);
        // A cell that holds no record is refused only where it is read.
        if (!budgetsFit) return (false, false, cells);
        bytes32[][16] memory words;
        for (uint256 i = 0; i < opened.length; i++) {
            uint8 kind = opened[i].cellKind;
            if (kind < StepWrites.CELL_ROOM
                || (kind >= StepWrites.CELL_SWAP && kind < StepWrites.CELL_LAW)) continue;
            // A step opens at most one cell of each kind.
            cells[kind - StepWrites.CELL_ROOM] = opened[i].preValue;
            words[kind - StepWrites.CELL_ROOM] = RoomFields.cellWords(kind, opened[i].preValue);
        }
        // Lean's `UInt64` turn wraps too.
        // forge-lint: disable-next-line(unsafe-typecast)
        uint64 turn = uint64(position / ClaimClock.TURN_SLOTS);
        fits = true;
        applies = action.kind == 31
            ? AgentSteps.enact(cells, words, action.fields, turn)
            : AgentSteps.run(cells, words, action.kind, fields, action.signer, turn, opened);
    }
}
