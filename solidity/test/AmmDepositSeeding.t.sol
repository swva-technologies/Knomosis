// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

import {DepositEventDecoder} from "test/utils/DepositEventDecoder.sol";
import {BoldTestSupport} from "test/utils/BoldTestSupport.sol";
import {Test} from "forge-std/Test.sol";
import {Vm} from "forge-std/Vm.sol";

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {FeeSplitMath} from "test/utils/FeeSplitMath.sol";
import {freeInbox} from "./utils/FreeInbox.sol";

/// @title AmmDepositSeedingTest
/// @notice Workstream GP.11.2 as re-cut by Workstream SB: a fee
///         deposit's `poolAmount` splits into the swap pool's seed,
///         `floor(poolAmount * ammSeedRatioBps / 10000)`, and the gas
///         pool's remainder.  The seed is credited ON L2, from the
///         event; the L1 keeps no book of it and the wei stays in
///         general escrow.
///
/// @dev    The event carries `ammSeedAmount` and the receipt binds it,
///         so the L2 reads the split from one event and a replay with a
///         tampered split hashes differently.  Only ETH pays a fee, so
///         only ETH seeds.
contract AmmDepositSeedingTest is Test, BoldTestSupport, DepositEventDecoder {
    address private alice = address(0xA1);

    address private constant BOLD_BREAKER = address(0xB12E6B6E);
    address private constant BOLD_ADMIN = address(0xAD814);
    /// @dev The GP.11.3 AMM disaster-recovery (kill-switch) role.
    address private constant AMM_DR = address(0xA33D6);

    function setUp() public {
        vm.deal(alice, type(uint128).max);
        // ETH seeding only accrues on a FUNCTIONAL AMM (BOLD-enabled), so the
        // deploy helpers below are BOLD-enabled; etch a conformant BOLD mock
        // at the pinned address so their constructors' symbol() check passes.
        _etchBold();
    }

    // ------------------------------------------------------------------
    // Deployment helpers
    // ------------------------------------------------------------------

    /// @notice Deploy a standalone, BOLD-ENABLED bridge with a chosen
    ///         `ammSeedRatioBps` and a permissive fee-split config (no TVL
    ///         ceiling) so `depositETHWithFee` works on a fresh deployment.
    ///         BOLD-enabled because ETH seeding only accrues on a functional
    ///         AMM (a BOLD-disabled deployment seeds nothing — see
    ///         `AmmStorage.t.sol::test_boldDisabled_seedsNothing_despitePositiveRatio`).
    function _deploy(uint16 ammSeedRatioBps) internal returns (KnomosisBridge) {
        return _deployWithCap(ammSeedRatioBps, 2 ** 192);
    }

    /// @notice As `_deploy`, but with a caller-chosen global `tvlCap` so
    ///         the cap-revert path can be exercised.  Requires a BOLD mock
    ///         etched first (done in `setUp`).
    function _deployWithCap(uint16 ammSeedRatioBps, uint256 tvlCap)
        internal
        returns (KnomosisBridge)
    {
        uint64[] memory rids = new uint64[](0);
        address[] memory toks = new address[](0);
        return new KnomosisBridge(
            KnomosisBridge.ConstructorArgs({
                knomosisVersionTag: keccak256("knomosis-amm-seeding-test"),
                attestor: address(0xA11CE),
                disputeVerifier: address(0xDEAD),
                sequencerStake: address(0xBEEF),
                migration: address(0),
                disputeWindowBlocks: 100,
                maxRedemptionWindowBlocks: 50,
                maxAttestationStaleBlocks: 200,
                cooldownBlocks: 50,
                tvlCap: tvlCap,
                inbox: freeInbox(),
                minFeeBps: 0,
                maxFeeBps: 5000,
                boldTokenAddress: BOLD,
                boldTvlCap: tvlCap,
                boldCircuitBreaker: BOLD_BREAKER,
                boldAdmin: BOLD_ADMIN,
                enableLiquityAutoCircuitTrigger: false,
                ammSeedRatioBps: ammSeedRatioBps,
                ammDisasterRecovery: AMM_DR,
                erc20ResourceIds: rids,
                erc20TokenAddrs: toks
            })
        );
    }

    /// @notice Deposit `value` as alice at `feeBps` and check that the
    ///         receipt, the reference split and the bridge's accounting
    ///         agree.
    function _depositAndCheck(KnomosisBridge bridge, uint256 value, uint16 feeBps, uint256 ratio)
        internal
        returns (DepositReceipt memory r)
    {
        uint256 tvlBefore = bridge.totalLockedValue();
        uint256 balanceBefore = address(bridge).balance;
        (uint256 userAmount, uint256 poolAmount) = FeeSplitMath.split(value, feeBps);
        (uint256 seed, uint256 freePool) = FeeSplitMath.ammSeedSplit(poolAmount, ratio);

        vm.recordLogs();
        vm.prank(alice);
        bridge.depositETHWithFee{value: value}(value, feeBps);
        r = _findDepositReceipt(vm.getRecordedLogs());

        assertEq(r.userAmount, userAmount, "userAmount");
        assertEq(r.poolAmount, poolAmount, "poolAmount");
        assertEq(r.ammSeedAmount, seed, "seed == reference");
        assertEq(r.ammSeedAmount + freePool, r.poolAmount, "seed + freePool == poolAmount");
        assertEq(r.receiptHash, _receiptHashOf(bridge.deploymentId(), r), "receiptHash");
        assertEq(bridge.totalLockedValue(), tvlBefore + value, "TVL credits the FULL deposit");
        assertEq(address(bridge).balance, balanceBefore + value, "escrow holds the FULL deposit");
    }

    // ------------------------------------------------------------------
    // The seed in the event
    // ------------------------------------------------------------------

    /// @notice Half the pool fee at a 50% seed ratio.
    function test_deposit_eventCarriesSplit() public {
        assertEq(_depositAndCheck(_deploy(5000), 1 ether, 1000, 5000).ammSeedAmount, 0.05 ether);
    }

    /// @notice 80% of the pool fee at the maximum ratio.
    function test_deposit_seedsAtMaxRatio() public {
        assertEq(_depositAndCheck(_deploy(8000), 5 ether, 2500, 8000).ammSeedAmount, 1 ether);
    }

    /// @notice Ratio 0 disables the swap pool.
    function test_deposit_noSeed_whenDisabled() public {
        assertEq(_depositAndCheck(_deploy(0), 2 ether, 1000, 0).ammSeedAmount, 0);
    }

    /// @notice No fee, no seed.
    function test_deposit_noSeed_whenPoolFeeZero() public {
        assertEq(_depositAndCheck(_deploy(8000), 3 ether, 0, 8000).ammSeedAmount, 0);
    }

    /// @notice A dust fee's seed floors to zero: 2 wei at 50% leave a
    ///         1-wei fee, and a tenth of it is nothing.
    function test_deposit_noSeed_whenDustFloors() public {
        DepositReceipt memory r = _depositAndCheck(_deploy(1000), 2, 5000, 1000);
        assertEq(r.poolAmount, 1, "dust pool fee");
        assertEq(r.ammSeedAmount, 0, "dust seed floors to zero");
    }

    /// @notice The receipt binds the seed: changing it alone changes
    ///         the hash.
    function test_receiptHash_bindsAmmSeedAmount() public {
        KnomosisBridge bridge = _deploy(5000);
        DepositReceipt memory r = _depositAndCheck(bridge, 4 ether, 2000, 5000);
        r.ammSeedAmount = 0;
        assertTrue(r.receiptHash != _receiptHashOf(bridge.deploymentId(), r), "seed is bound");
    }

    /// @notice Non-circular anchor for the `FeeSplitMath.ammSeedSplit`
    ///         reference: the behavioural + invariant tests check the live
    ///         contract against this reference, so the reference itself is
    ///         pinned here to HAND-COMPUTED ground truth (independent of any
    ///         contract code) — closing the residual circularity where a
    ///         shared bug between `_seedAmmReserves` and the reference could
    ///         pass.  (The cross-stack corpus is the other anti-circularity
    ///         layer: Lean recomputes the seed independently.)
    function test_ammSeedSplit_knownVectors() public pure {
        // floor(1000 * 8000 / 10000) = 800; free = 200.
        (uint256 s1, uint256 f1) = FeeSplitMath.ammSeedSplit(1000, 8000);
        assertEq(s1, 800, "seed 8000bps of 1000");
        assertEq(f1, 200, "free 8000bps of 1000");
        // floor(50 * 8000 / 10000) = 40; free = 10 (the exact-half corner).
        (uint256 s2, uint256 f2) = FeeSplitMath.ammSeedSplit(50, 8000);
        assertEq(s2, 40, "seed 8000bps of 50");
        assertEq(f2, 10, "free 8000bps of 50");
        // floor(1 * 8000 / 10000) = 0 (dust floors to zero); free = 1.
        (uint256 s3, uint256 f3) = FeeSplitMath.ammSeedSplit(1, 8000);
        assertEq(s3, 0, "dust seed floors to zero");
        assertEq(f3, 1, "dust free == pool");
        // ratio 0 (disabled) -> (0, pool).
        (uint256 s4, uint256 f4) = FeeSplitMath.ammSeedSplit(777, 0);
        assertEq(s4, 0, "disabled seed");
        assertEq(f4, 777, "disabled free == pool");
        // floor(1e18 * 30 / 10000) = 3e15 (the AmmMath.SWAP_FEE_BPS=30 shape);
        // free = 1e18 - 3e15.
        (uint256 s5, uint256 f5) = FeeSplitMath.ammSeedSplit(1e18, 30);
        assertEq(s5, 3e15, "seed 30bps of 1e18");
        assertEq(f5, 1e18 - 3e15, "free 30bps of 1e18");
        // Conservation on every vector (mirrors the Lean `ammSeed_conserves`).
        assertEq(s1 + f1, 1000);
        assertEq(s5 + f5, 1e18);
    }

    // ------------------------------------------------------------------
    // Deposits that seed nothing
    // ------------------------------------------------------------------

    /// @notice A deposit past the TVL cap reverts, so no event carries a
    ///         seed for it.
    function test_cappedDeposit_revertsAndDoesNotSeed() public {
        KnomosisBridge bridge = _deployWithCap(8000, 1 ether);
        _depositAndCheck(bridge, 1 ether, 5000, 8000);

        vm.expectRevert(KnomosisBridge.TvlCapReached.selector);
        vm.prank(alice);
        bridge.depositETHWithFee{value: 1 wei}(1 wei, 5000);
    }

    /// @notice `depositETH` pays no fee, so it emits no fee receipt and
    ///         seeds nothing.
    function test_plainDepositETH_doesNotSeed() public {
        KnomosisBridge bridge = _deploy(8000);
        vm.recordLogs();
        vm.prank(alice);
        bridge.depositETH{value: 5 ether}(5 ether);
        assertEq(vm.getRecordedLogs().length, 1, "only the plain deposit's event");
        assertEq(bridge.totalLockedValue(), 5 ether, "plain deposit credited to TVL");
    }

    // ------------------------------------------------------------------
    // Gas-regression smoke test (the seeding path)
    // ------------------------------------------------------------------

    /// @notice COMPARATIVE gas-regression guard: measure the warm
    ///         `depositETHWithFee` gas on an AMM-DISABLED and an AMM-ENABLED
    ///         bridge under identical inputs, and bound the seeding OVERHEAD
    ///         (the warm reserve SSTORE + the seed arithmetic).  This
    ///         isolates the GP.11.2 cost — far tighter than an absolute
    ///         envelope, which an unrelated change could pass while seeding
    ///         silently doubled in cost.  A real regression (a cold SSTORE
    ///         every deposit, an accidental second store) trips the bound.
    function test_gas_seedingOverhead() public {
        uint256 disabledGas = _warmDepositGas(_deploy(0));
        uint256 seededGas = _warmDepositGas(_deploy(5000));

        assertGe(seededGas, disabledGas, "seeding cannot be cheaper than no-seed");
        // Warm SSTORE ~5k + the seed multiply/divide + (no event delta, the
        // ammSeedAmount field is present in both).  Generous headroom, but
        // far below the ~150k absolute path cost.
        assertLt(seededGas - disabledGas, 15_000, "seeding overhead regression");
    }

    /// @notice Warm-path gas for one `depositETHWithFee` (a first deposit
    ///         pre-warms the reserve slot so the measured call is steady
    ///         state, not the one-time cold SSTORE).
    function _warmDepositGas(KnomosisBridge bridge) internal returns (uint256) {
        vm.prank(alice);
        bridge.depositETHWithFee{value: 1 ether}(1 ether, 1000);
        vm.prank(alice);
        uint256 gasBefore = gasleft();
        bridge.depositETHWithFee{value: 1 ether}(1 ether, 1000);
        return gasBefore - gasleft();
    }

    // ------------------------------------------------------------------
    // Fuzz — conservation (the GP.11.2.c acceptance criterion)
    // ------------------------------------------------------------------

    /// @notice The split holds over the whole admissible range of
    ///         ratios, 0 (disabled) and the cap (8000) included.
    function testFuzz_seed_conservation(uint256 value, uint16 feeBps, uint16 ratio) public {
        ratio = uint16(bound(uint256(ratio), 0, 8000));
        value = bound(value, 1, uint256(type(uint128).max));
        feeBps = uint16(bound(uint256(feeBps), 0, 5000));
        vm.deal(alice, value);
        _depositAndCheck(_deploy(ratio), value, feeBps, ratio);
    }
}
