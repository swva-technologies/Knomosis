// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {Test} from "forge-std/Test.sol";

/// @title L1Clock
/// @notice An L1 with a block every twelve seconds.
abstract contract L1Clock is Test {
    uint256 internal constant FIRST_BLOCK = 5_000_000;
    uint256 internal constant FIRST_TIME = 1_800_000_000;

    /// Go to a block, and to its time.
    function _toBlock(uint256 number) internal {
        vm.roll(number);
        vm.warp(_timeOf(number));
    }

    function _timeOf(uint256 number) internal pure returns (uint256) {
        return FIRST_TIME + 12 * (number - FIRST_BLOCK);
    }
}
