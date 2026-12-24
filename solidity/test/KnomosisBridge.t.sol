// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity ^0.8.36;

import {Test} from "forge-std/Test.sol";

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {bridgeArgs} from "./utils/BridgeArgs.sol";
import {FeeOnTransferMockERC20, MockERC20} from "./utils/MockERC20.sol";

/// @notice What the constructor pins and the plain deposits.  Other suites
///         have the fee (`BridgeFeeSplit`), BOLD (`BoldDeposit`,
///         `BoldCircuitBreaker`), the inbox (`KnomosisInboxDeposits`),
///         withdrawals (`BridgeWithdrawals`) and their sale
///         (`WithdrawalSale`).
contract KnomosisBridgeTest is Test {
    uint256 private constant TVL_CAP = 1000 ether;
    uint64 private constant TOKEN_ID = 1;

    KnomosisBridge private bridge;
    MockERC20 private token = new MockERC20("Test Token", "TT");
    address private alice = makeAddr("alice");

    function setUp() public {
        bridge = _deploy(TOKEN_ID, address(token));
        vm.deal(alice, TVL_CAP + 1);
        token.mint(alice, TVL_CAP);
        vm.prank(alice);
        token.approve(address(bridge), type(uint256).max);
    }

    function _deploy(uint64 id, address token_) private returns (KnomosisBridge) {
        KnomosisBridge.ConstructorArgs memory args = bridgeArgs();
        args.tvlCap = TVL_CAP;
        args.erc20ResourceIds = new uint64[](1);
        args.erc20ResourceIds[0] = id;
        args.erc20TokenAddrs = new address[](1);
        args.erc20TokenAddrs[0] = token_;
        return new KnomosisBridge(args);
    }

    function test_the_constructor_pins_what_it_is_given() public view {
        assertEq(bridge.tvlCap(), TVL_CAP);
        assertEq(bridge.resourceToken(TOKEN_ID), address(token));
        assertEq(
            bridge.deploymentId(),
            keccak256(abi.encode(block.chainid, address(bridge), keccak256("knomosis-test-v1")))
        );
    }

    /// @notice A token under two ids would be counted as two assets.
    function test_a_token_has_one_id() public {
        KnomosisBridge.ConstructorArgs memory args = bridgeArgs();
        args.erc20ResourceIds = new uint64[](2);
        (args.erc20ResourceIds[0], args.erc20ResourceIds[1]) = (1, 2);
        args.erc20TokenAddrs = new address[](2);
        (args.erc20TokenAddrs[0], args.erc20TokenAddrs[1]) = (address(token), address(token));
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.DuplicateResourceToken.selector, address(token))
        );
        new KnomosisBridge(args);
    }

    function test_a_deposit_of_eth() public {
        for (uint64 nonce = 0; nonce < 3; ++nonce) {
            bytes32 receipt = keccak256(
                abi.encode(
                    bridge.deploymentId(), alice, uint64(0), address(0), uint256(1 ether), nonce
                )
            );
            vm.expectEmit(address(bridge));
            emit KnomosisBridge.DepositInitiated(alice, 0, address(0), 1 ether, nonce, receipt);
            vm.prank(alice);
            bridge.depositETH{value: 1 ether}(1 ether);
        }
        assertEq(bridge.totalLockedValue(), 3 ether);
        assertEq(bridge.depositNonce(alice), 3);
        assertEq(address(bridge).balance, 3 ether);
    }

    function test_no_deposit_past_the_cap() public {
        vm.startPrank(alice);
        bridge.depositETH{value: TVL_CAP}(TVL_CAP);
        vm.expectRevert(KnomosisBridge.TvlCapReached.selector);
        bridge.depositETH{value: 1}(1);
    }

    function test_a_deposit_of_a_token() public {
        vm.prank(alice);
        bridge.depositERC20(TOKEN_ID, token, 100 ether, 0);
        assertEq(token.balanceOf(address(bridge)), 100 ether);
        assertEq(bridge.totalLockedValue(), 100 ether);
        assertEq(bridge.depositNonce(alice), 1);
    }

    /// @notice Neither an unknown id, nor another token under a known one, nor
    ///         ETH's own id.
    function test_a_token_goes_by_its_own_id() public {
        MockERC20 other = new MockERC20("Other", "OT");
        vm.startPrank(alice);
        vm.expectRevert(KnomosisBridge.UnsupportedResource.selector);
        bridge.depositERC20(999, token, 1, 0);
        vm.expectRevert(KnomosisBridge.UnsupportedResource.selector);
        bridge.depositERC20(TOKEN_ID, other, 1, 0);
        vm.expectRevert(KnomosisBridge.UnsupportedResource.selector);
        bridge.depositERC20(0, token, 1, 0);
    }

    function test_a_token_that_takes_a_fee_is_refused() public {
        FeeOnTransferMockERC20 skimmed = new FeeOnTransferMockERC20();
        bridge = _deploy(7, address(skimmed));
        skimmed.mint(alice, 100);
        vm.startPrank(alice);
        skimmed.approve(address(bridge), 100);
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.TransferAmountMismatch.selector, 100, 99)
        );
        bridge.depositERC20(7, skimmed, 100, 0);
    }

    function test_plain_eth_is_refused() public {
        vm.prank(alice);
        (bool ok,) = address(bridge).call{value: 1 ether}("");
        assertFalse(ok);
    }
}
