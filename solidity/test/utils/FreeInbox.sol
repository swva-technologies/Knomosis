// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity ^0.8.36;

import {Vm} from "forge-std/Vm.sol";

import {IKnomosisClaimChain} from "src/interfaces/IKnomosisClaimChain.sol";
import {IKnomosisDepositInbox} from "src/interfaces/IKnomosisDepositInbox.sol";

import {OpenChain} from "./OpenChain.sol";

/// @notice An inbox that takes every deposit for nothing, and its own claim
///         chain, for the tests of the bridge alone.
///         `KnomosisInboxDeposits.t.sol` has it with the real inbox.
contract FreeInbox is OpenChain, IKnomosisDepositInbox {
    uint256 public constant START = 0;
    mapping(address owner => uint64) public accountOf;
    mapping(bytes32 record => bool) private _recorded;

    function register(address owner, uint64 account) external {
        accountOf[owner] = account;
    }

    function record(uint256 turn, uint256 first, Deposit calldata d) external {
        _recorded[_recordOf(turn, first, d)] = true;
    }

    function hasDeposit(uint256 turn, uint256 first, Deposit calldata d)
        external
        view
        returns (bool)
    {
        return _recorded[_recordOf(turn, first, d)];
    }

    function CHAIN() external view returns (IKnomosisClaimChain) {
        return this;
    }

    function depositFee(uint256) external pure returns (uint256) {
        return 0;
    }

    function deposit(address, uint64, uint256, uint256, uint256) external payable {}

    /// @dev The real one keeps the action, which does not have everything.
    function _recordOf(uint256 turn, uint256 first, Deposit calldata d)
        private
        pure
        returns (bytes32)
    {
        return keccak256(
            d.forPool == 0
                ? abi.encode(turn, first, d.id, d.account, d.forOwner, d.resource)
                : abi.encode(turn, first, d.id, d.account, d.forOwner, d.forPool, d.seed)
        );
    }
}

/// @notice A `FreeInbox` at an address of its own.  It is put there without a
///         transaction, so a test can ask for one where it predicts an address
///         or expects a revert.
function freeInbox() returns (IKnomosisDepositInbox) {
    address where = address(uint160(uint256(keccak256("free inbox"))));
    Vm(address(uint160(uint256(keccak256("hevm cheat code")))))
        .etch(where, type(FreeInbox).runtimeCode);
    return IKnomosisDepositInbox(where);
}
