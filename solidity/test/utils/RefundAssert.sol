// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Test} from "forge-std/Test.sol";

/// @notice What a refund has to be (`src/lib/Refund.sol`).
abstract contract RefundAssert is Test {
    /// @dev The refund pays all of a transaction, and not much more.
    /// @param used   the gas of the call itself.
    /// @param length the bytes of its data.
    function assertRefunded(uint256 refund, uint256 used, uint256 length, uint256 baseFee)
        internal
        pure
    {
        uint256 call = used + 16 * length;
        uint256 least = 64 * length;
        uint256 paid = 21_000 + (call < least ? least : call);
        uint256 price = baseFee + 2 gwei;
        assertGe(refund, paid * price, "the refuter is whole");
        assertLe(refund, (paid + 5_000) * price, "and gains nothing");
    }
}
