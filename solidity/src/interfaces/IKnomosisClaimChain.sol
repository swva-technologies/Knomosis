// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

/// @title IKnomosisClaimChain
/// @notice What the inbox and the bridge ask of settlement.
interface IKnomosisClaimChain {
    /// @notice The first period that is not settled.
    function marker() external view returns (uint256);

    /// @notice When the chain was closed for good, in L1's time; 0 while it is
    ///         open.
    function closed() external view returns (uint256);

    /// @notice Whether a turn takes no blobs, because the oldest unsettled
    ///         period was more than nine days old when it opened and nothing
    ///         had settled for two.  What settles later opens it again.
    function paused(uint256 turn) external view returns (bool);

    /// @notice The state root after a settled period.  Once there is one it
    ///         stays, until 176 later periods have settled and this reverts.
    function confirmedStateRoot(uint256 period) external view returns (bytes32);

    /// @notice The state root after the last settled period, or the one the
    ///         ledger starts from if none has settled.  Once the chain is
    ///         closed it stays.
    function lastStateRoot() external view returns (bytes32);
}
