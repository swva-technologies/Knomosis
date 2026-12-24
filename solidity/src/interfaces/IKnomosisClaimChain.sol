// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

/// @title IKnomosisClaimChain
/// @notice What the inbox asks of settlement.
interface IKnomosisClaimChain {
    /// @notice The first period that is not settled.
    function marker() external view returns (uint256);

    /// @notice 0 for as long as the chain is not closed for good.
    function closed() external view returns (uint256);

    /// @notice Whether a turn takes no blobs, because the oldest unsettled
    ///         period was more than nine days old when it opened.
    function paused(uint256 turn) external view returns (bool);
}
