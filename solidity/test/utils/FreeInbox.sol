// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity ^0.8.36;

import {Vm} from "forge-std/Vm.sol";

import {IKnomosisDepositInbox} from "src/interfaces/IKnomosisDepositInbox.sol";

/// @notice An inbox that takes every deposit for nothing, for the tests of the
///         bridge alone.  `KnomosisInboxDeposits.t.sol` has the two together.
contract FreeInbox is IKnomosisDepositInbox {
    function depositFee() external pure returns (uint256) {
        return 0;
    }

    function deposit(address, uint64, uint256, uint256, uint256) external payable {}
}

/// @notice A `FreeInbox` at an address of its own.  It is put there without a
///         transaction, so a test can ask for one where it predicts an address
///         or expects a revert.
function freeInbox() returns (IKnomosisDepositInbox) {
    address where = address(uint160(uint256(keccak256("free inbox"))));
    Vm(address(uint160(uint256(keccak256("hevm cheat code"))))).etch(
        where, type(FreeInbox).runtimeCode
    );
    return IKnomosisDepositInbox(where);
}
