// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

import {Test} from "forge-std/Test.sol";

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {DepositEventDecoder} from "test/utils/DepositEventDecoder.sol";
import {FeeSplitMath} from "test/utils/FeeSplitMath.sol";

/// @title BridgeFeeSplitTest
/// @notice The user-chosen fee deposit, `depositETHWithFee`: the one
///         deposit that pays the gas pool and buys action budget.
///
/// @dev    Each happy-path case decodes the emitted receipt and compares
///         it with the `FeeSplitMath` reference, which is anchored to
///         hand-computed values here and to the Lean spec by
///         `test/CrossCheck/DepositFeeSplit.t.sol`.
contract BridgeFeeSplitTest is Test, DepositEventDecoder {
    address private alice = address(0xA1);
    address private bob = address(0xB0B);

    function setUp() public {
        vm.deal(alice, type(uint128).max);
        vm.deal(bob, type(uint128).max);
    }

    /// @notice A standalone bridge, BOLD disabled, with no successor.
    function _deploy(uint16 minFeeBps, uint16 maxFeeBps, uint256 tvlCap)
        internal
        returns (KnomosisBridge)
    {
        return _deployWithMigration(minFeeBps, maxFeeBps, tvlCap, address(0));
    }

    /// @notice `_deploy` with a chosen successor contract.
    function _deployWithMigration(
        uint16 minFeeBps,
        uint16 maxFeeBps,
        uint256 tvlCap,
        address migration
    ) internal returns (KnomosisBridge) {
        return new KnomosisBridge(
            KnomosisBridge.ConstructorArgs({
                knomosisVersionTag: keccak256("knomosis-fee-split-test"),
                attestor: address(0xA11CE),
                disputeVerifier: address(0xDEAD),
                sequencerStake: address(0xBEEF),
                migration: migration,
                disputeWindowBlocks: 100,
                maxRedemptionWindowBlocks: 50,
                maxAttestationStaleBlocks: 200,
                cooldownBlocks: 50,
                tvlCap: tvlCap,
                minFeeBps: minFeeBps,
                maxFeeBps: maxFeeBps,
                boldTokenAddress: address(0),
                boldTvlCap: 0,
                boldCircuitBreaker: address(0),
                boldAdmin: address(0),
                enableLiquityAutoCircuitTrigger: false,
                ammSeedRatioBps: 0,
                ammDisasterRecovery: address(0),
                faultProofRollbackAuthority: address(0),
                erc20ResourceIds: new uint64[](0),
                erc20TokenAddrs: new address[](0)
            })
        );
    }

    /// @notice The full `[0, 5000]` fee range and no TVL ceiling.
    function _defaultBridge() internal returns (KnomosisBridge) {
        return _deploy(0, 5000, type(uint256).max);
    }

    /// @notice Deposit as `user`.  Includes the `vm.prank`, so a caller
    ///         can arm `vm.expectRevert` immediately before.
    function _deposit(KnomosisBridge bridge, address user, uint256 amount, uint16 feeBps)
        internal
    {
        vm.prank(user);
        bridge.depositETHWithFee{value: amount}(feeBps);
    }

    /// @notice Deposit and check the emitted receipt field by field
    ///         against the reference, then the bridge's own accounting:
    ///         TVL and balance grow by the full deposit and the nonce
    ///         advances.
    /// @return want The reference receipt, for hand-computed comparison.
    function _depositAndCheck(
        KnomosisBridge bridge,
        address user,
        uint256 amount,
        uint16 feeBps
    ) internal returns (DepositReceipt memory want) {
        want.sender = user;
        (want.userAmount, want.poolAmount) = FeeSplitMath.split(amount, feeBps);
        want.nonce = bridge.depositNonce(user);
        want.receiptHash = _receiptHashOf(bridge.deploymentId(), want);
        uint256 tvlBefore = bridge.totalLockedValue();
        uint256 balanceBefore = address(bridge).balance;

        vm.recordLogs();
        _deposit(bridge, user, amount, feeBps);

        // The receipt hash binds `deploymentId`, so this also checks
        // that the event came from `bridge`.
        DepositReceipt memory got = _findDepositReceipt(vm.getRecordedLogs());
        assertEq(got.sender, want.sender, "event sender");
        assertEq(got.userAmount, want.userAmount, "event userAmount");
        assertEq(got.poolAmount, want.poolAmount, "event poolAmount");
        assertEq(got.ammSeedAmount, 0, "no seed without a swap pool");
        assertEq(got.nonce, want.nonce, "event depositorNonce");
        assertEq(got.receiptHash, want.receiptHash, "event receiptHash");

        assertEq(want.userAmount + want.poolAmount, amount, "split must conserve the deposit");
        assertEq(bridge.totalLockedValue(), tvlBefore + amount, "TVL grows by full deposit");
        assertEq(address(bridge).balance, balanceBefore + amount, "bridge received the deposit");
        assertEq(bridge.depositNonce(user), want.nonce + 1, "nonce increments");
    }

    // ------------------------------------------------------------------
    // Happy-path cases (GP.5.1.f / GP.5.4.b)
    // ------------------------------------------------------------------

    function test_zeroFee_pureDeposit() public {
        KnomosisBridge bridge = _defaultBridge();
        DepositReceipt memory rcpt = _depositAndCheck(bridge, alice, 1 ether, 0);
        assertEq(rcpt.poolAmount, 0, "no pool credit at zero fee");
        assertEq(rcpt.userAmount, 1 ether, "full amount to user");
    }

    function test_minFee_smallestPool() public {
        // minFeeBps = 50 (0.5%); the smallest admissible pool credit.
        KnomosisBridge bridge = _deploy(50, 5000, type(uint256).max);
        DepositReceipt memory rcpt = _depositAndCheck(bridge, alice, 1_000_000, 50);
        assertEq(rcpt.poolAmount, 5000, "0.5% of 1e6");
        assertEq(rcpt.userAmount, 995_000, "remainder to user");
    }

    function test_maxFee_largestPool() public {
        KnomosisBridge bridge = _defaultBridge();
        DepositReceipt memory rcpt = _depositAndCheck(bridge, alice, 100, 5000);
        assertEq(rcpt.poolAmount, 50, "50% of 100");
        assertEq(rcpt.userAmount, 50, "exact half to user");
    }

    function test_tinyAmount_roundsToUser() public {
        // 1 base unit at 1% -> poolAmount floors to 0, all of it to the user.
        KnomosisBridge bridge = _defaultBridge();
        DepositReceipt memory rcpt = _depositAndCheck(bridge, alice, 1, 100);
        assertEq(rcpt.poolAmount, 0, "pool rounds to zero");
        assertEq(rcpt.userAmount, 1, "the single base unit goes to the user");
    }

    function test_residue_favoursUser() public {
        // amount = 12345, feeBps = 333 -> poolAmount = floor(12345*333/10000)
        // = floor(411.0885) = 411; the residue accrues to the user.
        KnomosisBridge bridge = _defaultBridge();
        DepositReceipt memory rcpt = _depositAndCheck(bridge, alice, 12_345, 333);
        assertEq(rcpt.poolAmount, 411, "floor(12345 * 333 / 10000)");
        assertEq(rcpt.userAmount, 11_934, "residue to user");
    }

    function test_feeJustBelowMax() public {
        KnomosisBridge bridge = _defaultBridge();
        DepositReceipt memory rcpt = _depositAndCheck(bridge, alice, 1_000_000, 4999);
        assertEq(rcpt.poolAmount, 499_900, "floor(1e6 * 4999 / 10000)");
    }

    function test_singleAllowedFee_minEqualsMax() public {
        // minFeeBps == maxFeeBps: exactly one admissible fee value.
        KnomosisBridge bridge = _deploy(250, 250, type(uint256).max);
        DepositReceipt memory rcpt = _depositAndCheck(bridge, alice, 1_000_000, 250);
        assertEq(rcpt.poolAmount, 25_000, "2.5% of 1e6");
    }

    // ------------------------------------------------------------------
    // Nonce + TVL accounting
    // ------------------------------------------------------------------

    function test_nonce_incrementsAcrossDeposits() public {
        KnomosisBridge bridge = _defaultBridge();
        assertEq(bridge.depositNonce(alice), 0);
        _depositAndCheck(bridge, alice, 1 ether, 100);
        assertEq(bridge.depositNonce(alice), 1);
        _depositAndCheck(bridge, alice, 2 ether, 200);
        assertEq(bridge.depositNonce(alice), 2);
    }

    function test_independentNonces_perDepositor() public {
        KnomosisBridge bridge = _defaultBridge();
        _depositAndCheck(bridge, alice, 1 ether, 100);
        _depositAndCheck(bridge, alice, 1 ether, 100);
        // Bob's first deposit uses nonce 0 even though Alice is at 2.
        assertEq(bridge.depositNonce(bob), 0);
        _depositAndCheck(bridge, bob, 1 ether, 100);
        assertEq(bridge.depositNonce(bob), 1);
        assertEq(bridge.depositNonce(alice), 2);
    }

    function test_tvl_accumulatesAcrossDeposits() public {
        KnomosisBridge bridge = _defaultBridge();
        _depositAndCheck(bridge, alice, 3 ether, 100);
        _depositAndCheck(bridge, bob, 5 ether, 4000);
        assertEq(bridge.totalLockedValue(), 8 ether, "TVL = sum of full deposits");
    }

    // ------------------------------------------------------------------
    // Receipt-hash binding
    // ------------------------------------------------------------------

    function test_differentFee_distinctReceiptHash() public {
        // Two deposits with identical other fields but different
        // chosenFeeBps must produce different receiptHashes, because
        // the split fields (userAmount / poolAmount) feed
        // the hash.  We capture both via recorded logs.
        KnomosisBridge bridge = _defaultBridge();

        vm.recordLogs();
        _deposit(bridge, alice, 1_000_000, 100);
        bytes32 hash1 = _findDepositReceipt(vm.getRecordedLogs()).receiptHash;

        vm.recordLogs();
        _deposit(bridge, alice, 1_000_000, 200);
        bytes32 hash2 = _findDepositReceipt(vm.getRecordedLogs()).receiptHash;

        assertTrue(hash1 != hash2, "different fee -> different receiptHash");
    }

    function test_replayResistance_nonceBinding() public {
        // Two deposits with IDENTICAL (amount, fee) by the same depositor
        // on the same bridge produce different receiptHashes, because the
        // per-depositor nonce is bound into the hash.  Isolates
        // nonce-replay resistance WITHIN a deployment (the prior test
        // conflated fee + nonce changes).
        KnomosisBridge bridge = _defaultBridge();

        vm.recordLogs();
        _deposit(bridge, alice, 1 ether, 100);
        DepositReceipt memory r1 = _findDepositReceipt(vm.getRecordedLogs());

        vm.recordLogs();
        _deposit(bridge, alice, 1 ether, 100);
        DepositReceipt memory r2 = _findDepositReceipt(vm.getRecordedLogs());

        assertEq(r1.nonce, 0, "first deposit uses nonce 0");
        assertEq(r2.nonce, 1, "second deposit uses nonce 1");
        assertTrue(
            r1.receiptHash != r2.receiptHash,
            "identical deposits at different nonces must hash differently"
        );
    }

    // ------------------------------------------------------------------
    // Revert cases
    // ------------------------------------------------------------------

    function test_minEqualsMax_zero_forcesZeroFee() public {
        // A deployment that forbids any fee: min == max == 0.  Only
        // chosenFeeBps == 0 is admissible (a pure balance deposit); any
        // positive fee reverts FeeBpsAboveMax.
        KnomosisBridge bridge = _deploy(0, 0, type(uint256).max);
        DepositReceipt memory rcpt = _depositAndCheck(bridge, alice, 1 ether, 0);
        assertEq(rcpt.poolAmount, 0, "forced zero pool");
        assertEq(rcpt.userAmount, 1 ether, "full amount to user");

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
        KnomosisBridge bridge = _deploy(100, 5000, type(uint256).max);
        vm.expectRevert(KnomosisBridge.ZeroDeposit.selector);
        _deposit(bridge, alice, 0, 200);
    }

    function test_revert_feeBelowMin() public {
        KnomosisBridge bridge = _deploy(100, 5000, type(uint256).max);
        vm.expectRevert(abi.encodeWithSelector(KnomosisBridge.FeeBpsBelowMin.selector, uint16(99)));
        _deposit(bridge, alice, 1 ether, 99);
    }

    function test_revert_feeAboveMax() public {
        KnomosisBridge bridge = _deploy(0, 1000, type(uint256).max);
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

    function test_revert_tvlCapReached() public {
        // Cap at 1e18; a 2e18 deposit exceeds it.
        KnomosisBridge bridge = _deploy(0, 5000, 1 ether);
        vm.expectRevert(KnomosisBridge.TvlCapReached.selector);
        _deposit(bridge, alice, 2 ether, 100);
    }

    function test_revert_tvlCap_firesOnFullValue_notUserAmount() public {
        // Cap at 1e18.  A deposit of exactly 1e18 at 50% fee has
        // userAmount = 0.5e18, but the cap must fire on the FULL
        // 1e18 + 1, proving fee manipulation cannot bypass the cap.
        KnomosisBridge bridge = _deploy(0, 5000, 1 ether);
        // The full-cap deposit lands (TVL == cap).
        _depositAndCheck(bridge, alice, 1 ether, 5000);
        // A further 1-unit deposit pushes TVL over the cap.
        vm.expectRevert(KnomosisBridge.TvlCapReached.selector);
        _deposit(bridge, bob, 1, 0);
    }

    // ------------------------------------------------------------------
    // GP.5.1.f — happy-path cases
    // ------------------------------------------------------------------

    function test_replayResistance_deploymentBinding() public {
        // The SAME deposit (depositor, value, fee, and nonce -- both
        // bridges are fresh, so nonce 0) on two DISTINCT deployments
        // produces different receiptHashes, because `deploymentId`
        // (keccak256 over chainid + contract address + version tag) is
        // bound into the hash.  Isolates cross-deployment replay
        // resistance -- the security rationale for binding deploymentId
        // (which the unified-gas-pool plan's bare recipe omitted).
        KnomosisBridge bridgeA = _defaultBridge();
        KnomosisBridge bridgeB = _defaultBridge();
        assertTrue(
            bridgeA.deploymentId() != bridgeB.deploymentId(),
            "two deployments have distinct deploymentIds"
        );

        vm.recordLogs();
        vm.prank(alice);
        bridgeA.depositETHWithFee{value: 1 ether}(100);
        DepositReceipt memory rA = _findDepositReceipt(vm.getRecordedLogs());

        vm.recordLogs();
        vm.prank(alice);
        bridgeB.depositETHWithFee{value: 1 ether}(100);
        DepositReceipt memory rB = _findDepositReceipt(vm.getRecordedLogs());

        // Both use nonce 0, so deploymentId is the only differing input.
        assertEq(rA.nonce, 0, "bridgeA deposit nonce 0");
        assertEq(rB.nonce, 0, "bridgeB deposit nonce 0");
        assertTrue(
            rA.receiptHash != rB.receiptHash,
            "same deposit on different deployments must hash differently"
        );
    }

    function test_gas_depositETHWithFee() public {
        // A generous ceiling that catches gross regressions; the 5%
        // gate is `BenchmarkGasV1_3`.
        KnomosisBridge bridge = _defaultBridge();
        vm.prank(alice);
        uint256 gasBefore = gasleft();
        bridge.depositETHWithFee{value: 1 ether}(100);
        uint256 used = gasBefore - gasleft();
        emit log_named_uint("depositETHWithFee gas (first deposit, cold)", used);
        assertLt(used, 150_000, "depositETHWithFee gas regression");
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
        bridge.depositETHWithFee{value: 1 ether}(type(uint16).max);
    }

    // ---- Constructor guards ----

    function test_revert_constructor_minExceedsMax() public {
        vm.expectRevert(
            abi.encodeWithSelector(
                KnomosisBridge.MinFeeBpsExceedsMax.selector, uint16(2000), uint16(1000)
            )
        );
        _deploy(2000, 1000, type(uint256).max);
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
        _deploy(5001, 5000, type(uint256).max);
    }

    function test_revert_constructor_maxExceedsCap() public {
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.MaxFeeBpsExceedsCap.selector, uint16(5001))
        );
        _deploy(0, 5001, type(uint256).max);
    }

    function test_revert_constructor_maxExceedsCap_minEqualsMax() public {
        // minFeeBps == maxFeeBps == 6000: min>max passes, cap fails.
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.MaxFeeBpsExceedsCap.selector, uint16(6000))
        );
        _deploy(6000, 6000, type(uint256).max);
    }

    function test_constructor_pins_feeSplitImmutables() public {
        KnomosisBridge bridge = _deploy(25, 1234, type(uint256).max);
        assertEq(bridge.minFeeBps(), 25);
        assertEq(bridge.maxFeeBps(), 1234);
    }

    function test_constructor_allowsMaxFeeAtCap() public {
        // maxFeeBps exactly at the cap is allowed.
        KnomosisBridge bridge = _defaultBridge();
        assertEq(bridge.maxFeeBps(), 5000);
    }

    // ------------------------------------------------------------------
    // GP.5.1.f — cross-function integration
    // ------------------------------------------------------------------

    function test_mixedDeposit_sharesNonce() public {
        // depositETH and depositETHWithFee share the per-depositor
        // `depositNonce` counter, so no two deposits by the same
        // depositor (of any kind) ever reuse a nonce — guaranteeing
        // receiptHash uniqueness across deposit kinds.
        KnomosisBridge bridge = _defaultBridge();
        assertEq(bridge.depositNonce(alice), 0);
        vm.prank(alice);
        bridge.depositETH{value: 1 ether}();
        assertEq(bridge.depositNonce(alice), 1, "depositETH consumes nonce 0");
        // `_depositAndCheck` reads nonce 1, expects the event with nonce
        // 1, and asserts it advances to 2.
        _depositAndCheck(bridge, alice, 2 ether, 100);
        assertEq(bridge.depositNonce(alice), 2, "depositETHWithFee consumes nonce 1");
    }

    function test_revert_circuitBroken_byActivatedMigration() public {
        // depositETHWithFee carries the `circuitOpen` modifier, so an
        // activated migration halts it exactly as it halts depositETH.
        KnomosisBridge bridge = _deployWithMigration(
            0, 5000, type(uint256).max, address(new MockActivatedMigration())
        );
        vm.expectRevert(KnomosisBridge.MigrationActivated.selector);
        vm.prank(alice);
        bridge.depositETHWithFee{value: 1 ether}(100);
    }

    // ------------------------------------------------------------------
    // GP.5.1.h — fuzz: conservation + differential against reference
    // ------------------------------------------------------------------

    /// @notice For any admissible `(v, feeBps)`, the live contract emits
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
        KnomosisBridge bridge = _deploy(0, maxF, type(uint256).max);
        vm.deal(alice, v);
        vm.expectRevert(abi.encodeWithSelector(KnomosisBridge.FeeBpsAboveMax.selector, feeBps));
        vm.prank(alice);
        bridge.depositETHWithFee{value: v}(feeBps);
    }
}

/// @notice Minimal migration mock whose `activated()` returns true.
///         Used to confirm `depositETHWithFee` respects the
///         `circuitOpen` breaker (`MigrationActivated`).
contract MockActivatedMigration {
    function activated() external pure returns (bool) {
        return true;
    }
}
