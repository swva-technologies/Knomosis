// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity ^0.8.36;

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {BoldTestSupport} from "test/utils/BoldTestSupport.sol";
import {MockBold, ReentrantBold} from "test/utils/MockBold.sol";
import {
    MockLiquityV2TroveManager,
    MutatingLiquityV2,
    OversizedLiquityV2,
    ReentrantLiquityV2,
    WrongSizeLiquityV2
} from "test/utils/MockLiquityV2.sol";
import {SettledWithdrawal} from "test/utils/SettledWithdrawal.sol";
import {boldArgs} from "test/utils/BridgeArgs.sol";

/// @title BoldCircuitBreakerTest
/// @notice The two limits on BOLD: how much may be locked, and that deposits
///         end for good once Liquity V2 has shut a branch down.
contract BoldCircuitBreakerTest is SettledWithdrawal, BoldTestSupport {
    address private constant TM_ETH = 0x7bcb64B2c9206a5B699eD43363f6F98D4776Cf5A;
    address private constant TM_WSTETH = 0xA2895d6A3bf110561Dfe4b71cA539d84e1928B22;
    address private constant TM_RETH = 0xb2B2ABEb5C357a234363FF5D180912D319e3e19e;

    address private alice = address(0xA1);
    address private bob = address(0xB0B);

    event BoldCircuitClosed(
        uint256 timestamp, address indexed shutdownBranch, uint256 branchShutdownTime
    );

    function setUp() public {
        _etchBold();
        bytes memory code = address(new MockLiquityV2TroveManager()).code;
        for (uint256 i = 0; i < 3; ++i) {
            vm.etch(_branch(i), code);
        }
    }

    // ------------------------------------------------------------- Helpers

    function _branch(uint256 i) private pure returns (address) {
        return [TM_ETH, TM_WSTETH, TM_RETH][i];
    }

    function _shutDown(address branch, uint256 time) private {
        MockLiquityV2TroveManager(branch).setShutdownTime(time);
    }

    function _bridge() private returns (KnomosisBridge) {
        return new KnomosisBridge(boldArgs(BOLD));
    }

    function _capped(uint256 cap) private returns (KnomosisBridge) {
        KnomosisBridge.ConstructorArgs memory args = boldArgs(BOLD);
        args.tvlCap = 100 ether;
        args.boldTvlCap = cap;
        return new KnomosisBridge(args);
    }

    function _deposit(KnomosisBridge bridge, address user, uint256 amount) private {
        _mintApprove(bridge, user, amount);
        vm.prank(user);
        bridge.depositERC20(1, MockBold(BOLD), amount, 0);
    }

    function _refuseDeposit(KnomosisBridge bridge, uint256 amount, bytes4 why) private {
        _mintApprove(bridge, bob, amount);
        vm.expectRevert(why);
        vm.prank(bob);
        bridge.depositERC20(1, MockBold(BOLD), amount, 0);
    }

    function _close(KnomosisBridge bridge) private {
        _shutDown(TM_ETH, 1);
        bridge.closeBoldCircuitIfAnyLiquityBranchShutdown();
    }

    // -------------------------------------------------------- Construction

    /// @notice `scripts/audit_compile_time_caps.sh` says the same of the source.
    function test_troveManagerConstants_pinned() public {
        KnomosisBridge bridge = _bridge();
        assertEq(bridge.LIQUITY_V2_TROVE_MANAGER_ETH(), TM_ETH);
        assertEq(bridge.LIQUITY_V2_TROVE_MANAGER_WSTETH(), TM_WSTETH);
        assertEq(bridge.LIQUITY_V2_TROVE_MANAGER_RETH(), TM_RETH);
    }

    function test_liquityOracleReadGas_pinned() public {
        assertEq(_bridge().LIQUITY_ORACLE_READ_GAS(), 100_000);
    }

    function test_theCapIsWithinTheDeployments() public {
        KnomosisBridge.ConstructorArgs memory args = boldArgs(BOLD);
        assertEq(new KnomosisBridge(args).boldTvlCap(), args.tvlCap);
        args.boldTvlCap = args.tvlCap + 1;
        vm.expectRevert(
            abi.encodeWithSelector(
                KnomosisBridge.BoldTvlCapExceedsGlobal.selector, args.boldTvlCap, args.tvlCap
            )
        );
        new KnomosisBridge(args);
    }

    /// @notice On mainnet the bridge needs what tells it that BOLD has failed.
    ///         Elsewhere there is no Liquity V2.
    function test_mainnetNeedsEveryBranch(uint256 which) public {
        address missing = _branch(which % 3);
        KnomosisBridge.ConstructorArgs memory args = boldArgs(BOLD);
        vm.chainId(1);
        assertEq(new KnomosisBridge(args).boldToken(), BOLD);
        vm.etch(missing, "");
        vm.chainId(11_155_111);
        new KnomosisBridge(args);
        vm.chainId(1);
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.LiquityOracleHasNoCode.selector, missing)
        );
        new KnomosisBridge(args);
        args.boldTokenAddress = address(0);
        new KnomosisBridge(args);
    }

    // ------------------------------------------------------------- The cap

    function testFuzz_noMoreBoldThanTheCap(uint256 first, uint256 second) public {
        KnomosisBridge bridge = _capped(10 ether);
        first = bound(first, 1, 10 ether);
        second = bound(second, 1, 20 ether);
        _deposit(bridge, alice, first);
        if (first + second > 10 ether) {
            _refuseDeposit(bridge, second, KnomosisBridge.BoldTvlCapReached.selector);
            second = 0;
        } else {
            _deposit(bridge, bob, second);
        }
        assertEq(bridge.boldTotalLockedValue(), first + second);
        assertEq(bridge.totalLockedValue(), first + second);
    }

    function test_theCapIsNotForEth() public {
        KnomosisBridge bridge = _capped(1 ether);
        vm.deal(alice, 5 ether);
        vm.prank(alice);
        bridge.depositETHWithFee{value: 5 ether}(5 ether, 100);
        assertEq(bridge.totalLockedValue(), 5 ether);
        assertEq(bridge.boldTotalLockedValue(), 0);
    }

    function test_aWithdrawalMakesRoom() public {
        KnomosisBridge bridge = _capped(1 ether);
        _deposit(bridge, alice, 1 ether);
        _refuseDeposit(bridge, 1, KnomosisBridge.BoldTvlCapReached.selector);
        _withdraw(bridge, 1, address(0xBEEF), 0.5 ether);
        assertEq(bridge.boldTotalLockedValue(), 0.5 ether);
        _deposit(bridge, bob, 0.5 ether);
    }

    // --------------------------------------------------------- The circuit

    /// @notice Whoever calls it, the event names the first branch that says it
    ///         was shut down.
    function testFuzz_anyBranchCloses(address caller, uint256[3] calldata times) public {
        KnomosisBridge bridge = _bridge();
        uint256 first = 3;
        for (uint256 i = 3; i > 0;) {
            --i;
            _shutDown(_branch(i), times[i]);
            if (times[i] != 0) first = i;
        }
        if (first == 3) {
            vm.expectRevert(KnomosisBridge.NoLiquityBranchShutdown.selector);
        } else {
            vm.expectEmit(address(bridge));
            emit BoldCircuitClosed(block.timestamp, _branch(first), times[first]);
        }
        vm.prank(caller);
        bridge.closeBoldCircuitIfAnyLiquityBranchShutdown();
        assertEq(bridge.boldCircuitClosed(), first != 3);
    }

    /// @notice A branch that is fine again does not open it.
    function test_closedForGood() public {
        KnomosisBridge bridge = _bridge();
        _deposit(bridge, alice, 1 ether);
        _close(bridge);
        _refuseDeposit(bridge, 1 ether, KnomosisBridge.BoldDepositPaused.selector);
        _shutDown(TM_ETH, 0);
        bridge.closeBoldCircuitIfAnyLiquityBranchShutdown();
        assertTrue(bridge.boldCircuitClosed());
        _refuseDeposit(bridge, 1 ether, KnomosisBridge.BoldDepositPaused.selector);
    }

    function test_nothingElseStops() public {
        KnomosisBridge bridge = _bridge();
        _deposit(bridge, alice, 1 ether);
        _close(bridge);
        vm.deal(alice, 1 ether);
        vm.prank(alice);
        bridge.depositETH{value: 1 ether}(1 ether);
        _withdraw(bridge, 1, address(0xBEEF), 0.4 ether);
        assertEq(MockBold(BOLD).balanceOf(address(0xBEEF)), 0.4 ether);
        assertEq(bridge.boldTotalLockedValue(), 0.6 ether);
        assertEq(bridge.totalLockedValue(), 1.6 ether);
    }

    /// @notice No code, a revert, an answer of another size, a write: whatever
    ///         a branch does instead of answering, the others still count, and
    ///         it costs little more than the gas it is given.
    function test_aBrokenBranchHidesNoOther(uint256 which, uint256 how) public {
        KnomosisBridge bridge = _bridge();
        address broken = _branch(which % 3);
        address other = _branch((which % 3 + 1) % 3);
        how %= 5;
        if (how == 0) vm.etch(broken, "");
        if (how == 1) MockLiquityV2TroveManager(broken).setShouldRevert(true);
        if (how == 2) vm.etch(broken, address(new WrongSizeLiquityV2()).code);
        if (how == 3) vm.etch(broken, address(new OversizedLiquityV2()).code);
        if (how == 4) vm.etch(broken, address(new MutatingLiquityV2()).code);

        uint256 before = gasleft();
        vm.expectRevert(KnomosisBridge.LiquityV2ReadFailed.selector);
        bridge.closeBoldCircuitIfAnyLiquityBranchShutdown();
        assertLt(before - gasleft(), 200_000);

        _shutDown(other, 7);
        vm.expectEmit(address(bridge));
        emit BoldCircuitClosed(block.timestamp, other, 7);
        bridge.closeBoldCircuitIfAnyLiquityBranchShutdown();
        assertTrue(bridge.boldCircuitClosed());
    }

    function test_aBranchMayLookAtTheBridge() public {
        KnomosisBridge bridge = _bridge();
        vm.etch(TM_ETH, address(new ReentrantLiquityV2()).code);
        ReentrantLiquityV2(TM_ETH).setShutdownTime(9);
        ReentrantLiquityV2(TM_ETH).setTargetBridge(address(bridge));
        bridge.closeBoldCircuitIfAnyLiquityBranchShutdown();
        assertTrue(bridge.boldCircuitClosed());
    }

    // --------------------------------------------------------- Reentrancy

    /// @notice A token that deposits again while it is being deposited.
    function test_aTokenCannotDepositAgain() public {
        vm.etch(BOLD, address(new ReentrantBold()).code);
        KnomosisBridge bridge = _bridge();
        ReentrantBold(BOLD).setReentryTarget(address(bridge));
        _mintApprove(bridge, alice, 2 ether);
        vm.prank(alice);
        bridge.depositERC20(1, MockBold(BOLD), 1 ether, 0);
        assertTrue(ReentrantBold(BOLD).didReenter());
        assertTrue(ReentrantBold(BOLD).reentryWasBlocked());
        assertEq(bridge.boldTotalLockedValue(), 1 ether);
        assertEq(MockBold(BOLD).balanceOf(address(bridge)), 1 ether);
    }
}
