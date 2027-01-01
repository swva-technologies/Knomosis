// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

/// @title Refund
/// @notice Gives whoever burned a bond the gas of its transaction back, out of
///         that bond (`docs/planning/refutation_protocol_design.md` §6).
/// @dev    A cheat can burn its own bond, so the refund must not be worth
///         having.  It is not at the price that was paid, because a huge tip
///         would bring the bond back.  And it counts no more transaction data
///         than an honest call has, because a contract can make its call
///         longer for almost nothing.
library Refund {
    /// @dev What is paid for a unit of gas above the block's base fee.
    uint256 private constant TIP = 2 gwei;

    /// @dev The gas of any transaction.
    uint256 private constant TRANSACTION_GAS = 21_000;

    /// @dev The gas of reading the arguments and of the payment, which nothing
    ///      here can measure.
    uint256 private constant UNMEASURED_GAS = 12_000;

    /// @dev The gas of a byte of data, and the least a transaction pays for one
    ///      (EIP-7976).
    uint256 private constant BYTE_GAS = 16;
    uint256 private constant LEAST_BYTE_GAS = 64;

    /// @notice Pay the caller for the gas used since `before`.  The bond is
    ///         burned whether it takes the money or not.
    /// @param  before what `gasleft()` was.
    /// @param  apart  the part of that gas that took new storage.  The least
    ///                for the data does not cover it (EIP-8037).
    /// @param  bond   the bond that burned, the most that is paid.
    /// @param  data   the most bytes an honest call has.
    function pay(uint256 before, uint256 apart, uint256 bond, uint256 data) internal {
        if (msg.data.length < data) data = msg.data.length;
        uint256 used = before - gasleft() - apart + UNMEASURED_GAS + BYTE_GAS * data;
        uint256 least = LEAST_BYTE_GAS * data;
        uint256 refund = (TRANSACTION_GAS + apart + (used < least ? least : used)) * (block.basefee + TIP);
        // forge-lint: disable-next-line(unchecked-call)
        msg.sender.call{value: refund < bond ? refund : bond}("");
    }
}
