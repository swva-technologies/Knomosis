// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {Test} from "forge-std/Test.sol";

/// @notice What a refund has to be (`src/lib/Refund.sol`).
abstract contract RefundAssert is Test {
    /// @dev The refund pays all of the last transaction, and not much more: a
    ///      transaction's own gas is less than what is paid for it since
    ///      Glamsterdam (EIP-2780).  The test has to run with `isolate`, so that
    ///      the call is a transaction.  Foundry's figure leaves out what L1
    ///      charges for new storage (EIP-8037).
    function assertRefunded(uint256 refund, uint256 baseFee, uint256 newSlots) internal view {
        uint256 paid = vm.lastFrameGas().gasTotalUsed + 97_920 * newSlots;
        uint256 price = baseFee + 2 gwei;
        assertGe(refund, paid * price, "the refuter is whole");
        assertLe(refund, (paid + 15_000 + 30_000 * newSlots) * price, "and gains little");
    }
}
