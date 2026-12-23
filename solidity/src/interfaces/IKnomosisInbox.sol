// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

/// @title IKnomosisInbox
/// @notice What the claim chain reads of the batches L1 recorded.
/// @dev    Each view reverts if a later period has taken the place of the one
///         asked for, so that an old record never passes for an empty one.
interface IKnomosisInbox {
    /// @notice The slots used in a turn, counted from the first of all.
    function slots(uint256 turn) external view returns (uint256);

    /// @notice Whether a batch was recorded in a period.
    function hasBatch(uint256 period) external view returns (bool);

    /// @notice The block, from the chain's first, in which the blobs of a
    ///         period were last posted again; 0 if never.
    function reposted(uint256 period) external view returns (uint256);
}
