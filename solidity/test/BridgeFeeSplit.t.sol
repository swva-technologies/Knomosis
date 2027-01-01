// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.39;

import {Test} from "forge-std/Test.sol";

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {expectDeposit} from "test/utils/ExpectDeposit.sol";
import {FeeSplitMath} from "test/utils/FeeSplitMath.sol";
import {bridgeArgs, fixedLimit} from "./utils/BridgeArgs.sol";

/// @title BridgeFeeSplitTest
/// @notice The user-chosen fee deposit, `depositETHWithFee`: the one
///         deposit that pays the gas pool and buys action budget.
///
/// @dev    Each happy-path case compares what the inbox is told with the
///         `FeeSplitMath` reference, which is anchored to
///         hand-computed values here and to the Lean spec by
///         `test/CrossCheck/DepositFeeSplit.t.sol`.
contract BridgeFeeSplitTest is Test {
    address private alice = address(0xA1);
    address private bob = address(0xB0B);

    function setUp() public {
        vm.deal(alice, type(uint128).max);
        vm.deal(bob, type(uint128).max);
    }

    function _deploy(uint16 minFeeBps, uint16 maxFeeBps, uint128 ethLimit)
        internal
        returns (KnomosisBridge)
    {
        KnomosisBridge.ConstructorArgs memory args = bridgeArgs();
        args.minFeeBps = minFeeBps;
        args.maxFeeBps = maxFeeBps;
        args.ethLimit = fixedLimit(ethLimit);
        return new KnomosisBridge(args);
    }

    /// @notice The full `[0, 5000]` fee range and no limit.
    function _defaultBridge() internal returns (KnomosisBridge) {
        return _deploy(0, 5000, type(uint128).max);
    }

    /// @notice Deposit as `user`.  Includes the `vm.prank`, so a caller
    ///         can arm `vm.expectRevert` immediately before.
    function _deposit(KnomosisBridge bridge, address user, uint256 amount, uint16 feeBps)
        internal
    {
        vm.prank(user);
        bridge.depositETHWithFee{value: amount}(amount, feeBps);
    }

    /// @notice How a deposit is split.
    struct Split {
        uint256 userAmount;
        uint256 poolAmount;
    }

    /// @notice Deposit and check what the inbox is told against the
    ///         reference, then the bridge's own accounting: what is locked
    ///         and the balance grow by the full deposit.
    /// @return want The reference split, for hand-computed comparison.
    function _depositAndCheck(
        KnomosisBridge bridge,
        address user,
        uint256 amount,
        uint16 feeBps
    ) internal returns (Split memory want) {
        (want.userAmount, want.poolAmount) = FeeSplitMath.split(amount, feeBps);
        uint256 lockedBefore = bridge.lockedOf(0);
        uint256 balanceBefore = address(bridge).balance;

        // No swap pool, no seed.
        expectDeposit(bridge, user, 0, want.userAmount, want.poolAmount, 0);
        _deposit(bridge, user, amount, feeBps);

        assertEq(want.userAmount + want.poolAmount, amount, "split must conserve the deposit");
        assertEq(bridge.lockedOf(0), lockedBefore + amount, "the full deposit is locked");
        assertEq(address(bridge).balance, balanceBefore + amount, "bridge received the deposit");
    }

    // ------------------------------------------------------------------
    // Happy-path cases (GP.5.1.f / GP.5.4.b)
    // ------------------------------------------------------------------

    function test_zeroFee_pureDeposit() public {
        KnomosisBridge bridge = _defaultBridge();
        Split memory split = _depositAndCheck(bridge, alice, 1 ether, 0);
        assertEq(split.poolAmount, 0, "no pool credit at zero fee");
        assertEq(split.userAmount, 1 ether, "full amount to user");
    }

    function test_minFee_smallestPool() public {
        // minFeeBps = 50 (0.5%); the smallest admissible pool credit.
        KnomosisBridge bridge = _deploy(50, 5000, type(uint128).max);
        Split memory split = _depositAndCheck(bridge, alice, 1_000_000, 50);
        assertEq(split.poolAmount, 5000, "0.5% of 1e6");
        assertEq(split.userAmount, 995_000, "remainder to user");
    }

    function test_maxFee_largestPool() public {
        KnomosisBridge bridge = _defaultBridge();
        Split memory split = _depositAndCheck(bridge, alice, 100, 5000);
        assertEq(split.poolAmount, 50, "50% of 100");
        assertEq(split.userAmount, 50, "exact half to user");
    }

    function test_tinyAmount_roundsToUser() public {
        // 1 base unit at 1% -> poolAmount floors to 0, all of it to the user.
        KnomosisBridge bridge = _defaultBridge();
        Split memory split = _depositAndCheck(bridge, alice, 1, 100);
        assertEq(split.poolAmount, 0, "pool rounds to zero");
        assertEq(split.userAmount, 1, "the single base unit goes to the user");
    }

    function test_residue_favoursUser() public {
        // amount = 12345, feeBps = 333 -> poolAmount = floor(12345*333/10000)
        // = floor(411.0885) = 411; the residue accrues to the user.
        KnomosisBridge bridge = _defaultBridge();
        Split memory split = _depositAndCheck(bridge, alice, 12_345, 333);
        assertEq(split.poolAmount, 411, "floor(12345 * 333 / 10000)");
        assertEq(split.userAmount, 11_934, "residue to user");
    }

    function test_feeJustBelowMax() public {
        KnomosisBridge bridge = _defaultBridge();
        Split memory split = _depositAndCheck(bridge, alice, 1_000_000, 4999);
        assertEq(split.poolAmount, 499_900, "floor(1e6 * 4999 / 10000)");
    }

    function test_singleAllowedFee_minEqualsMax() public {
        // minFeeBps == maxFeeBps: exactly one admissible fee value.
        KnomosisBridge bridge = _deploy(250, 250, type(uint128).max);
        Split memory split = _depositAndCheck(bridge, alice, 1_000_000, 250);
        assertEq(split.poolAmount, 25_000, "2.5% of 1e6");
    }

    // ------------------------------------------------------------------
    // What is locked
    // ------------------------------------------------------------------

    function test_whatIsLocked_accumulatesAcrossDeposits() public {
        KnomosisBridge bridge = _defaultBridge();
        _depositAndCheck(bridge, alice, 3 ether, 100);
        _depositAndCheck(bridge, bob, 5 ether, 4000);
        assertEq(bridge.lockedOf(0), 8 ether, "the sum of full deposits");
    }

    // ------------------------------------------------------------------
    // Revert cases
    // ------------------------------------------------------------------

    function test_minEqualsMax_zero_forcesZeroFee() public {
        // A deployment that forbids any fee: min == max == 0.  Only
        // chosenFeeBps == 0 is admissible (a pure balance deposit); any
        // positive fee reverts FeeBpsAboveMax.
        KnomosisBridge bridge = _deploy(0, 0, type(uint128).max);
        Split memory split = _depositAndCheck(bridge, alice, 1 ether, 0);
        assertEq(split.poolAmount, 0, "forced zero pool");
        assertEq(split.userAmount, 1 ether, "full amount to user");

        vm.expectRevert(abi.encodeWithSelector(KnomosisBridge.FeeBpsAboveMax.selector, uint16(1)));
        _deposit(bridge, alice, 1 ether, 1);
    }

    function test_revert_zeroDeposit() public {
        KnomosisBridge bridge = _defaultBridge();
        vm.expectRevert(KnomosisBridge.ZeroDeposit.selector);
        _deposit(bridge, alice, 0, 0);
    }

    function test_revert_zeroDeposit_takesPrecedenceOverFeeCheck() public {
        // minFeeBps = 100; a zero-value call still reverts ZeroDeposit
        // (the value guard fires before the fee-range guards).
        KnomosisBridge bridge = _deploy(100, 5000, type(uint128).max);
        vm.expectRevert(KnomosisBridge.ZeroDeposit.selector);
        _deposit(bridge, alice, 0, 200);
    }

    function test_revert_feeBelowMin() public {
        KnomosisBridge bridge = _deploy(100, 5000, type(uint128).max);
        vm.expectRevert(abi.encodeWithSelector(KnomosisBridge.FeeBpsBelowMin.selector, uint16(99)));
        _deposit(bridge, alice, 1 ether, 99);
    }

    function test_revert_feeAboveMax() public {
        KnomosisBridge bridge = _deploy(0, 1000, type(uint128).max);
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.FeeBpsAboveMax.selector, uint16(1001))
        );
        _deposit(bridge, alice, 1 ether, 1001);
    }

    function test_revert_feeAboveMax_outOfBpsRange() public {
        // chosenFeeBps = 10001 (> 100%): the range guard fires before
        // any arithmetic, so it reverts FeeBpsAboveMax, not an
        // arithmetic error.
        KnomosisBridge bridge = _defaultBridge();
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.FeeBpsAboveMax.selector, uint16(10001))
        );
        _deposit(bridge, alice, 1 ether, 10001);
    }

    function test_revert_limitReached() public {
        // Limit 1e18; a 2e18 deposit exceeds it.
        KnomosisBridge bridge = _deploy(0, 5000, 1 ether);
        vm.expectRevert(abi.encodeWithSelector(KnomosisBridge.LimitReached.selector, 1 ether));
        _deposit(bridge, alice, 2 ether, 100);
    }

    function test_revert_limit_countsTheFullValue_notUserAmount() public {
        // Limit 1e18.  A deposit of exactly 1e18 at 50% fee has
        // userAmount = 0.5e18, but the limit counts the FULL
        // 1e18 + 1, proving fee manipulation cannot bypass the limit.
        KnomosisBridge bridge = _deploy(0, 5000, 1 ether);
        // A deposit of the whole limit lands.
        _depositAndCheck(bridge, alice, 1 ether, 5000);
        // A further 1-unit deposit is one too many.
        vm.expectRevert(abi.encodeWithSelector(KnomosisBridge.LimitReached.selector, 1 ether));
        _deposit(bridge, bob, 1, 0);
    }

    function test_gas_depositETHWithFee() public {
        // A generous ceiling that catches gross regressions; the 5%
        // gate is `BenchmarkGasV1_3`.
        KnomosisBridge bridge = _defaultBridge();
        vm.prank(alice);
        uint256 gasBefore = gasleft();
        bridge.depositETHWithFee{value: 1 ether}(1 ether, 100);
        uint256 used = gasBefore - gasleft();
        emit log_named_uint("depositETHWithFee gas (first deposit, cold)", used);
        assertLt(used, 250_000, "depositETHWithFee gas regression");
    }

    // ------------------------------------------------------------------
    // GP.5.1.f — reference anchors (independent ground truth)
    // ------------------------------------------------------------------

    /// @notice Anchor `FeeSplitMath.split` to hand-computed values, so
    ///         the checks above are not circular.
    function test_reference_anchor_split() public pure {
        (uint256 u, uint256 p) = FeeSplitMath.split(10_000, 100);
        assertEq(u, 9900);
        assertEq(p, 100);

        (u, p) = FeeSplitMath.split(1, 100);
        assertEq(u, 1);
        assertEq(p, 0);

        (u, p) = FeeSplitMath.split(12_345, 333);
        assertEq(u, 11_934);
        assertEq(p, 411);
    }

    /// @notice Pin the contract's compile-time fee cap.
    function test_compileTimeCaps_pinned() public {
        assertEq(_defaultBridge().MAX_FEE_BPS_CAP(), 5000, "MAX_FEE_BPS_CAP");
    }

    // ------------------------------------------------------------------
    // GP.5.1.g — revert / error cases
    // ------------------------------------------------------------------

    function test_revert_feeAboveMax_uint16Max() public {
        KnomosisBridge bridge = _defaultBridge();
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.FeeBpsAboveMax.selector, type(uint16).max)
        );
        vm.prank(alice);
        bridge.depositETHWithFee{value: 1 ether}(1 ether, type(uint16).max);
    }

    // ---- Constructor guards ----

    function test_revert_constructor_minExceedsMax() public {
        vm.expectRevert(
            abi.encodeWithSelector(
                KnomosisBridge.MinFeeBpsExceedsMax.selector, uint16(2000), uint16(1000)
            )
        );
        _deploy(2000, 1000, type(uint128).max);
    }

    function test_revert_constructor_minExceedsMax_takesPrecedence() public {
        // minFeeBps = 5001 > maxFeeBps = 5000: the min>max check fires
        // before the cap check (which would also reject 5001 once it
        // were the max, but it is the min here).
        vm.expectRevert(
            abi.encodeWithSelector(
                KnomosisBridge.MinFeeBpsExceedsMax.selector, uint16(5001), uint16(5000)
            )
        );
        _deploy(5001, 5000, type(uint128).max);
    }

    function test_revert_constructor_maxExceedsCap() public {
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.MaxFeeBpsExceedsCap.selector, uint16(5001))
        );
        _deploy(0, 5001, type(uint128).max);
    }

    function test_revert_constructor_maxExceedsCap_minEqualsMax() public {
        // minFeeBps == maxFeeBps == 6000: min>max passes, cap fails.
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.MaxFeeBpsExceedsCap.selector, uint16(6000))
        );
        _deploy(6000, 6000, type(uint128).max);
    }

    function test_constructor_pins_feeSplitImmutables() public {
        KnomosisBridge bridge = _deploy(25, 1234, type(uint128).max);
        assertEq(bridge.minFeeBps(), 25);
        assertEq(bridge.maxFeeBps(), 1234);
    }

    function test_constructor_allowsMaxFeeAtCap() public {
        // maxFeeBps exactly at the cap is allowed.
        KnomosisBridge bridge = _defaultBridge();
        assertEq(bridge.maxFeeBps(), 5000);
    }

    // ------------------------------------------------------------------
    // GP.5.1.h — fuzz: conservation + differential against reference
    // ------------------------------------------------------------------

    /// @notice For any admissible `(v, feeBps)`, the live contract records
    ///         exactly the `FeeSplitMath` reference split, and
    ///         `userAmount + poolAmount == msg.value`.
    function testFuzz_conservation_and_reference(uint256 v, uint16 feeBps) public {
        // v in [1, 1e30] keeps `v * feeBps` far below uint256.max.
        v = (v % 1e30) + 1;
        feeBps = uint16(uint256(feeBps) % 5001);
        vm.deal(alice, v);
        _depositAndCheck(_defaultBridge(), alice, v, feeBps);
    }

    /// @notice A fuzzed out-of-range fee always reverts (never silently
    ///         under/overflows).  Splits the domain at `maxFeeBps`.
    function testFuzz_outOfRangeFee_reverts(uint256 v, uint16 feeBps) public {
        v = (v % 1e30) + 1;
        uint16 maxF = 1000;
        // Map into [maxF + 1, type(uint16).max] = [1001, 65535].
        feeBps = uint16(uint256(maxF) + 1 + (uint256(feeBps) % (uint256(type(uint16).max) - maxF)));
        KnomosisBridge bridge = _deploy(0, maxF, type(uint128).max);
        vm.deal(alice, v);
        vm.expectRevert(abi.encodeWithSelector(KnomosisBridge.FeeBpsAboveMax.selector, feeBps));
        vm.prank(alice);
        bridge.depositETHWithFee{value: v}(v, feeBps);
    }
}
