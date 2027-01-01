// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {SlotReader} from "./SlotReader.sol";

/// @title SlotPrice
/// @notice What a slot of a batch costs its signer and pays whoever posted
///         it, in budget units of one gwei.  Lean's `PostingFees.rates`
///         (`LegalKernel/Runtime/SlotPrice.lean`;
///         `docs/planning/slot_price_design.md`).
library SlotPrice {
    /// @dev The blob gas of one blob (EIP-4844).
    uint256 private constant BLOB_GAS = 131_072;

    /// @param  slots       how many slots the batch has; not zero.
    /// @param  gasUsed     the gas that recording it took.
    /// @param  baseFee     the base fee of its block, in wei.
    /// @param  blobBaseFee the same, for blobs.
    /// @param  placeFee    what the inbox took for the place of a relayed
    ///                     batch, in wei; 0 for a posting.
    /// @return price 1.1 times a slot's share of the cost, rounded up, and at
    ///         least 1.
    /// @return pay   the same, rounded down.
    function rates(
        uint256 slots,
        uint256 gasUsed,
        uint256 baseFee,
        uint256 blobBaseFee,
        uint256 placeFee
    ) internal pure returns (uint256 price, uint256 pay) {
        uint256 blobs = (slots + SlotReader.BLOB_SLOTS - 1) / SlotReader.BLOB_SLOTS;
        uint256 cost = gasUsed * baseFee
            // A blob is paid whole.
            // forge-lint: disable-next-line(divide-before-multiply)
            + blobs * BLOB_GAS * blobBaseFee + placeFee;
        uint256 tenths = 10 * slots * 1 gwei;
        price = (11 * cost + tenths - 1) / tenths;
        if (price == 0) price = 1;
        pay = 11 * cost / tenths;
    }
}
