// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity ^0.8.36;

import {Test} from "forge-std/Test.sol";

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {deploymentIdOf} from "src/lib/DeploymentId.sol";
import {bridgeArgs, fixedLimit} from "./utils/BridgeArgs.sol";
import {expectDeposit} from "./utils/ExpectDeposit.sol";
import {FeeOnTransferMockERC20, MockERC20} from "./utils/MockERC20.sol";

/// @notice What the constructor pins and the plain deposits.  Other suites
///         have the fee (`BridgeFeeSplit`), BOLD (`BoldDeposit`,
///         `BoldCircuitBreaker`), the inbox (`KnomosisInboxDeposits`),
///         withdrawals (`BridgeWithdrawals`) and their sale
///         (`WithdrawalSale`).
contract KnomosisBridgeTest is Test {
    uint128 private constant LIMIT = 1000 ether;
    uint64 private constant TOKEN_ID = 1;

    KnomosisBridge private bridge;
    MockERC20 private token = new MockERC20("Test Token", "TT");
    address private alice = makeAddr("alice");

    function setUp() public {
        bridge = _deploy(TOKEN_ID, address(token));
        vm.deal(alice, LIMIT + 1);
        token.mint(alice, LIMIT);
        vm.prank(alice);
        token.approve(address(bridge), type(uint256).max);
    }

    function _deploy(uint64 id, address token_) private returns (KnomosisBridge) {
        KnomosisBridge.ConstructorArgs memory args = bridgeArgs();
        args.ethLimit = fixedLimit(LIMIT);
        args.erc20ResourceIds = new uint64[](1);
        args.erc20ResourceIds[0] = id;
        args.erc20TokenAddrs = new address[](1);
        args.erc20TokenAddrs[0] = token_;
        args.erc20Limits = new KnomosisBridge.Limit[](1);
        args.erc20Limits[0] = args.ethLimit;
        return new KnomosisBridge(args);
    }

    function test_the_constructor_pins_what_it_is_given() public view {
        assertEq(bridge.openedAt(), block.number);
        assertEq(bridge.limitOf(0), LIMIT);
        assertEq(bridge.limitOf(TOKEN_ID), LIMIT);
        assertEq(bridge.resourceToken(TOKEN_ID), address(token));
        assertEq(
            bridge.deploymentId(),
            deploymentIdOf(block.chainid, address(bridge))
        );
    }

    /// @notice A token under two ids would be counted as two assets.
    function test_a_token_has_one_id() public {
        KnomosisBridge.ConstructorArgs memory args = bridgeArgs();
        args.erc20ResourceIds = new uint64[](2);
        (args.erc20ResourceIds[0], args.erc20ResourceIds[1]) = (1, 2);
        args.erc20TokenAddrs = new address[](2);
        (args.erc20TokenAddrs[0], args.erc20TokenAddrs[1]) = (address(token), address(token));
        args.erc20Limits = new KnomosisBridge.Limit[](2);
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.DuplicateResourceToken.selector, address(token))
        );
        new KnomosisBridge(args);
    }

    function test_a_deposit_of_eth() public {
        for (uint256 i = 0; i < 3; ++i) {
            expectDeposit(bridge, alice, 0, 1 ether, 0, 0);
            vm.prank(alice);
            bridge.depositETH{value: 1 ether}(1 ether);
        }
        assertEq(bridge.lockedOf(0), 3 ether);
        assertEq(address(bridge).balance, 3 ether);
    }

    /// @notice Two years after the deployment deposits end, each way in.
    function test_deposits_end() public {
        uint256 end = bridge.depositsEnd();
        assertEq(end, block.timestamp + 730 days);
        vm.warp(end - 1);
        vm.startPrank(alice);
        bridge.depositETH{value: 1}(1);
        vm.warp(end);
        vm.expectRevert(KnomosisBridge.DepositsEnded.selector);
        bridge.depositETH{value: 1}(1);
        vm.expectRevert(KnomosisBridge.DepositsEnded.selector);
        bridge.depositETHWithFee{value: 1}(1, 0);
        vm.expectRevert(KnomosisBridge.DepositsEnded.selector);
        bridge.depositERC20(TOKEN_ID, token, 1, 0);
    }

    /// @notice Each asset has its own limit, and nothing else in it.
    function test_assets_are_counted_apart() public {
        vm.startPrank(alice);
        bridge.depositETH{value: LIMIT}(LIMIT);
        vm.expectRevert(abi.encodeWithSelector(KnomosisBridge.LimitReached.selector, LIMIT));
        bridge.depositETH{value: 1}(1);
        bridge.depositERC20(TOKEN_ID, token, LIMIT, 0);
        assertEq(bridge.lockedOf(0), LIMIT);
        assertEq(bridge.lockedOf(TOKEN_ID), LIMIT);
    }

    /// @notice At every step of the schedule the limit is what the
    ///         constructor said, a deposit up to it is taken, and one wei
    ///         more is not.
    function testFuzz_the_limit_rises_with_each_block(uint64 start, uint64 perBlock, uint32 blocks)
        public
    {
        KnomosisBridge.ConstructorArgs memory args = bridgeArgs();
        args.ethLimit =
            KnomosisBridge.Limit({start: uint128(start) + 1, perBlock: uint128(perBlock) + 1});
        bridge = new KnomosisBridge(args);
        uint256 limit = uint256(start) + 1;
        assertEq(bridge.limitOf(0), limit);
        _fill(limit);
        vm.roll(vm.getBlockNumber() + blocks);
        assertEq(bridge.limitOf(0), limit + uint256(blocks) * (uint256(perBlock) + 1));
        limit = bridge.limitOf(0);
        if (blocks != 0) _fill(limit);
        vm.roll(block.number + 1);
        assertEq(bridge.limitOf(0), limit + perBlock + 1);
        _fill(limit + perBlock + 1);
    }

    /// @notice Deposit what is left up to `limit`, and find no room after it.
    function _fill(uint256 limit) private {
        uint256 amount = limit - bridge.lockedOf(0);
        vm.deal(alice, amount + 1);
        vm.startPrank(alice);
        vm.expectRevert(abi.encodeWithSelector(KnomosisBridge.LimitReached.selector, limit));
        bridge.depositETH{value: amount + 1}(amount + 1);
        bridge.depositETH{value: amount}(amount);
        vm.expectRevert(abi.encodeWithSelector(KnomosisBridge.LimitReached.selector, limit));
        bridge.depositETH{value: 1}(1);
        vm.stopPrank();
    }

    /// @notice The steepest schedule stays below 2^192 for as long as block
    ///         numbers fit in 63 bits.
    function test_no_schedule_overflows() public {
        KnomosisBridge.ConstructorArgs memory args = bridgeArgs();
        args.ethLimit =
            KnomosisBridge.Limit({start: type(uint128).max, perBlock: type(uint128).max});
        bridge = new KnomosisBridge(args);
        vm.roll(2 ** 63 - 1);
        assertLt(bridge.limitOf(0), 2 ** 192);
    }

    function test_every_token_has_a_limit() public {
        KnomosisBridge.ConstructorArgs memory args = bridgeArgs();
        args.erc20ResourceIds = new uint64[](1);
        args.erc20ResourceIds[0] = TOKEN_ID;
        args.erc20TokenAddrs = new address[](1);
        args.erc20TokenAddrs[0] = address(token);
        vm.expectRevert(KnomosisBridge.UnsupportedResource.selector);
        new KnomosisBridge(args);
    }

    function test_a_deposit_of_a_token() public {
        vm.prank(alice);
        bridge.depositERC20(TOKEN_ID, token, 100 ether, 0);
        assertEq(token.balanceOf(address(bridge)), 100 ether);
        assertEq(bridge.lockedOf(TOKEN_ID), 100 ether);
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
