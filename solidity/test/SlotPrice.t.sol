// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {Test} from "forge-std/Test.sol";
import {L1Root} from "src/lib/L1Root.sol";
import {SlotPrice} from "src/lib/SlotPrice.sol";

/// @title SlotPriceTest
/// @notice Lean's theorems about a slot's price and a root on L1, on random
///         inputs.  `RefutedSegments.t.sol` compares the prices with Lean's.
contract SlotPriceTest is Test {
    uint256 private constant SLOTS = 3272;

    function test_a_quiet_day_and_a_busy_one() public pure {
        // One blob and one slot: 80,000 gas and 131,072 of blob gas.
        (uint256 price, uint256 pay) = SlotPrice.rates(1, 80_000, 1 gwei, 1 gwei, 0);
        assertEq(price, 232_180, "1.1 times 211,072, rounded up");
        assertEq(pay, 232_179, "and rounded down");
        // The 1,025th slot takes a second blob.
        (price, pay) = SlotPrice.rates(1024, 80_000, 0, 1 gwei, 0);
        assertEq(price, 141);
        assertEq(pay, 140);
        (price, pay) = SlotPrice.rates(1025, 80_000, 0, 1 gwei, 0);
        assertEq(price, 282);
        assertEq(pay, 281);
        // For a relayed batch the fee for the place is on top.
        (price, pay) = SlotPrice.rates(10, 110_000, 1 gwei, 0, 8000 gwei);
        assertEq(price, 12_980);
        assertEq(pay, 12_980);
    }

    function test_a_slot_always_costs_something() public pure {
        (uint256 price, uint256 pay) = SlotPrice.rates(SLOTS, 0, 0, 0, 0);
        assertEq(price, 1);
        assertEq(pay, 0);
    }

    /// `pay_le_price`, `pay_le_cost_plus_margin` and `cost_le_price`.
    function testFuzz_prices_cover_the_cost(
        uint256 slots,
        uint256 gasUsed,
        uint256 baseFee,
        uint256 blobBaseFee,
        uint256 placeFee
    ) public pure {
        slots = bound(slots, 1, SLOTS);
        gasUsed = bound(gasUsed, 0, 2 ** 24);
        baseFee = bound(baseFee, 0, type(uint64).max);
        blobBaseFee = bound(blobBaseFee, 0, type(uint64).max);
        placeFee = bound(placeFee, 0, type(uint128).max);
        (uint256 price, uint256 pay) =
            SlotPrice.rates(slots, gasUsed, baseFee, blobBaseFee, placeFee);
        uint256 cost = gasUsed * baseFee + (slots + 1023) / 1024 * 131_072 * blobBaseFee
            + placeFee;
        assertGt(price, 0);
        assertLe(pay, price);
        assertLe(10 * slots * pay * 1 gwei, 11 * cost);
        assertGe(10 * slots * price * 1 gwei, 11 * cost);
    }

    /// `wholeRoot_l1Root`, and a root on L1 is a field element.
    function testFuzz_l1_loses_nothing_of_a_root(bytes32 root, uint8 last) public pure {
        root = (root >> 8 << 8) | bytes32(uint256(last % 3));
        bytes32 packed = L1Root.pack(root);
        assertEq(L1Root.whole(packed), root);
        assertTrue(L1Root.isPacked(packed));
        assertLt(
            uint256(packed), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
        );
        assertFalse(L1Root.isPacked(L1Root.pack(root | bytes32(uint256(3)))));
    }
}
