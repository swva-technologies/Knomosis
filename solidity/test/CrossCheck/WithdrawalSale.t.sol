// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {BoldTestSupport} from "../utils/BoldTestSupport.sol";
import {boldArgs} from "../utils/BridgeArgs.sol";
import {FreeInbox} from "../utils/FreeInbox.sol";
import {CrossCheckFramework} from "./Framework.t.sol";

/// @title WithdrawalSaleCrossCheck
/// @notice `KnomosisBridge` takes and refuses the purchases and payments that
///         Lean's `PayoutBook.act` does, and the same people get the same, on
///         the run that `LegalKernel.Test.Bridge.CrossCheck.WithdrawalSale`
///         writes.
contract WithdrawalSaleCrossCheck is CrossCheckFramework, BoldTestSupport {
    struct Case {
        uint256 number;
        address sender;
        uint256 value;
        uint256 seen;
        bytes32 seenHash;
        bytes data;
        bool taken;
        uint64 resource;
        address to;
        uint256 got;
    }

    uint256 private constant HELD = 1 ether;

    function test_sales_match_lean() public {
        string memory json = readFixture("withdrawal_sale.json");
        assertEq(vm.parseJsonString(json, ".identifier"), "knomosis-bridge/withdrawal-sale/v1");
        Case[] memory cases = abi.decode(vm.parseJsonBytes(json, ".casesHex"), (Case[]));

        _etchBold();
        KnomosisBridge bridge = new KnomosisBridge(boldArgs(BOLD));
        vm.deal(address(this), HELD);
        bridge.depositETH{value: HELD}(HELD);
        _mintApprove(bridge, address(this), HELD);
        bridge.depositERC20(1, IERC20(BOLD), HELD, 0);
        FreeInbox(address(bridge.inbox())).settle(vm.parseJsonBytes32(json, ".rootHex"));

        uint256 taken = 0;
        for (uint256 i = 0; i < cases.length; ++i) {
            Case memory c = cases[i];
            vm.roll(c.number);
            if (c.seen + 256 >= c.number) vm.setBlockhash(c.seen, c.seenHash);
            vm.deal(c.sender, c.value);
            _mintApprove(bridge, c.sender, HELD);
            uint256 had = _balance(c);
            vm.prank(c.sender);
            (bool ok,) = address(bridge).call{value: c.value}(c.data);
            assertEq(ok, c.taken, vm.toString(i));
            if (ok) {
                assertEq(_balance(c), had + c.got, vm.toString(i));
                ++taken;
            }
        }
        assertGt(taken, 60, "calls that are taken");
        assertGt(cases.length - taken, 60, "calls that are not");
    }

    /// @dev What whoever gets something by a call has of it.
    function _balance(Case memory c) private view returns (uint256) {
        return c.resource == 0 ? c.to.balance : IERC20(BOLD).balanceOf(c.to);
    }
}
