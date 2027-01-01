// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {LedgerAction} from "../lib/LedgerAction.sol";
import {StepWrites} from "../lib/StepWrites.sol";

/// @title IStepLaws
/// @notice Laws over the records that a step opens, in a contract that the
///         step verifier calls.  An action applies when every contract asked
///         says so, as in Lean's `Records.accepts`.
interface IStepLaws {
    /// @notice Apply the law of an action.
    /// @dev    Each cell that the law reads has to be an encoding, whatever
    ///         it decides, and so do the action's fields.
    /// @param  action   the action.
    /// @param  position the step's position in the log.
    /// @param  opened   the cells the step opens, with their values before it.
    /// @param  budgetsFit whether the budgets that the step credits fit.
    /// @return fits     whether the ledger can hold every amount the action
    ///         names as well; where it cannot, nothing else here is set.
    /// @return applies  whether the law applies.
    /// @return cells    the records after the step, in the order of their
    ///         kinds from 15 on; empty where one is absent or not opened.
    function run(
        LedgerAction calldata action,
        uint256 position,
        StepWrites.OpenedCell[] calldata opened,
        bool budgetsFit
    ) external pure returns (bool fits, bool applies, bytes[16] memory cells);
}
