// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {IKnomosisClaimChain} from "src/interfaces/IKnomosisClaimChain.sol";
import {ISequencerSeats} from "src/interfaces/ISequencerSeats.sol";

/// @notice A chain in its first hours with nobody in its seats: all the inbox
///         asks of either.
contract OpenChain is IKnomosisClaimChain, ISequencerSeats {
    function marker() external pure returns (uint256) {
        return 0;
    }

    function closed() external pure returns (uint256) {
        return 0;
    }

    function paused(uint256) external pure returns (bool) {
        return false;
    }

    function holder(uint256, uint256) external pure returns (address) {
        return address(0);
    }
}
