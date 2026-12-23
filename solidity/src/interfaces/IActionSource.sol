// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

/// @title IActionSource
/// @notice Reads slots that a batch recorded on L1.  The refuter asks for
///         the slots it re-runs and does not know how they were posted.
interface IActionSource {
    /// @notice The opening does not show those slots of that content.
    error BadOpening();

    /// @notice The elements of `count` slots from slot `first` on.
    /// @dev    Reverts with `BadOpening` unless `opening` proves them.  What
    ///         the elements hold is never a reason to revert.
    /// @param  content what the batch recorded: the hash of its data.
    /// @param  first   the first slot, counted from the start of the data.
    /// @param  count   how many slots.
    /// @param  opening the proof, in the source's own layout.
    /// @return elements four field elements for each slot.
    function slots(bytes32 content, uint256 first, uint256 count, bytes calldata opening)
        external
        view
        returns (bytes32[] memory elements);
}
