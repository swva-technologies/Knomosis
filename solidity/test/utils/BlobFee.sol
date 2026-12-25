// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Test} from "forge-std/Test.sol";

/// @title BlobFee
/// @notice Sets the blob base fee of a block.
abstract contract BlobFee is Test {
    /// @dev Behind a call, so that nobody takes it for a constant.
    function blobBaseFee() external view returns (uint256) {
        return block.blobbasefee;
    }

    /// The cheatcode takes the excess blob gas that the fee follows from.
    function _setBlobBaseFee(uint256 fee) internal {
        uint256 excess = 0;
        for (uint256 step = 1 << 27; step != 0; step >>= 1) {
            vm.blobBaseFee(excess + step);
            if (this.blobBaseFee() <= fee) excess += step;
        }
        vm.blobBaseFee(excess);
        assertEq(this.blobBaseFee(), fee);
    }
}
