// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {IKnomosisClaimChain} from "src/interfaces/IKnomosisClaimChain.sol";
import {ISequencerSeats} from "src/interfaces/ISequencerSeats.sol";

/// @notice A chain in its first hours with nobody in its seats: all the inbox
///         asks of either.  It confirms the roots that a test settles, and is
///         closed when a test says so.
contract OpenChain is IKnomosisClaimChain, ISequencerSeats {
    bytes32[] public confirmedStateRoot;
    uint256 public closed;
    uint256 public marker;

    function settle(bytes32 root) external returns (uint256 period) {
        period = confirmedStateRoot.length;
        confirmedStateRoot.push(root);
    }

    function setMarker(uint256 period) external {
        marker = period;
    }

    function close() external {
        closed = block.number;
    }

    function lastStateRoot() external view returns (bytes32) {
        return confirmedStateRoot[confirmedStateRoot.length - 1];
    }

    function paused(uint256) external pure returns (bool) {
        return false;
    }

    function holder(uint256, uint256) external pure returns (address) {
        return address(0);
    }
}
