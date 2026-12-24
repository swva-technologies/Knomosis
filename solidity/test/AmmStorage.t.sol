// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

import {BoldTestSupport} from "test/utils/BoldTestSupport.sol";
import {Test} from "forge-std/Test.sol";

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {FeeSplitMath} from "test/utils/FeeSplitMath.sol";
import {DepositEventDecoder} from "test/utils/DepositEventDecoder.sol";
import {boldArgs, bridgeArgs} from "./utils/BridgeArgs.sol";

/// @title AmmStorageTest
/// @notice Workstream GP.11.1 — the AMM seed configuration surface: the
///         immutable `ammSeedRatioBps`, its constitutional cap, and the
///         deposit-time seed split the ratio drives.
///
/// @dev    GP.11.1 declared the immutable `ammSeedRatioBps`, the
///         constitutional cap `MAX_AMM_SEED_RATIO_BPS`, and the
///         constructor validation that pins the ratio under the cap.
///         Under the one-AMM L2-primary topology the L1 reserve books
///         the ratio used to feed (`ammReserveEth` / `ammReserveBold`,
///         with the swap-side cap pair) are EXCISED: the seed leg is
///         reported in the canonical `DepositWithFeeInitiated` event's
///         `ammSeedAmount` field (bound in the `receiptHash`) and
///         credited to the L2 reserve actor by the kernel, while the
///         wei stays in general escrow.  This suite pins what remains
///         of the STORAGE surface: the cap is pinned, the seed ratio
///         is stored / validated over the whole `uint16` domain, and the
///         constructor guard ordering is fixed.  The acceptance criterion GP.11.1.c —
///         "`ammSeedRatioBps = 0` preserves v1.2 behaviour" — is
///         pinned by `test_deposit_doesNotSeedReserves_whenDisabled`
///         (a disabled deposit seeds nothing and matches the
///         `FeeSplitMath` reference) and
///         `test_coreSplit_ratioInvariant_butAmmSeedScales`
///         (the core `(userAmount, poolAmount)` split is
///         ratio-invariant while the `ammSeedAmount` field — and the
///         receiptHash — scales with the ratio).  The comprehensive
///         seed-split behaviour lives in `AmmDepositSeeding.t.sol`.
contract AmmStorageTest is Test, BoldTestSupport, DepositEventDecoder {
    address private alice = address(0xA1);


    function setUp() public {
        vm.deal(alice, type(uint128).max);
    }

    // ------------------------------------------------------------------
    // Deployment helper
    // ------------------------------------------------------------------

    /// @notice A bridge without BOLD.
    function _deploy(uint16 ammSeedRatioBps) internal returns (KnomosisBridge) {
        KnomosisBridge.ConstructorArgs memory args = bridgeArgs();
        args.ammSeedRatioBps = ammSeedRatioBps;
        return new KnomosisBridge(args);
    }

    /// @notice One with it.  `_etchBold` comes first.
    function _deployBoldEnabled(uint16 ammSeedRatioBps) internal returns (KnomosisBridge) {
        KnomosisBridge.ConstructorArgs memory args = boldArgs(BOLD);
        args.ammSeedRatioBps = ammSeedRatioBps;
        return new KnomosisBridge(args);
    }

    /// @notice Deposit as alice and check the emitted receipt against
    ///         the reference split and the expected `seed`.
    function _depositExpecting(
        KnomosisBridge bridge,
        uint256 value,
        uint16 feeBps,
        uint256 seed
    ) internal {
        uint256 tvlBefore = bridge.totalLockedValue();
        uint64 nonce = bridge.depositNonce(alice);
        vm.recordLogs();
        vm.prank(alice);
        bridge.depositETHWithFee{value: value}(value, feeBps);
        DepositReceipt memory r = _findDepositReceipt(vm.getRecordedLogs());

        (uint256 userAmount, uint256 poolAmount) = FeeSplitMath.split(value, feeBps);
        assertEq(r.userAmount, userAmount, "userAmount");
        assertEq(r.poolAmount, poolAmount, "poolAmount");
        assertEq(r.ammSeedAmount, seed, "ammSeedAmount");
        assertEq(r.nonce, nonce, "nonce");
        assertEq(r.receiptHash, _receiptHashOf(bridge.deploymentId(), r), "receiptHash");
        assertEq(bridge.totalLockedValue(), tvlBefore + value, "TVL grows by the FULL deposit");
        assertEq(bridge.depositNonce(alice), nonce + 1, "nonce advanced");
    }

    // ------------------------------------------------------------------
    // GP.11.1.a / GP.11.1.b — the constitutional cap is pinned
    // ------------------------------------------------------------------

    /// @notice The seed-ratio compile-time cap carries its canonical
    ///         value.  This is the runtime half of the two-layer cap
    ///         protection; the source half is the GP.5.2
    ///         `scripts/audit_compile_time_caps.sh` gate (which also
    ///         pins this constant).  The swap-side pair that used to
    ///         sit beside it lives on as `AmmMath.SWAP_FEE_BPS` /
    ///         `AmmMath.MINIMUM_LIQUIDITY` (pinned by `AmmMath.t.sol`,
    ///         `StepVMRootReserveSwap.t.sol` and the kind-25
    ///         cross-stack corpus); the bridge itself no longer
    ///         carries a swap surface.
    function test_ammCompileTimeCaps_pinned() public {
        KnomosisBridge bridge = _deploy(0);
        assertEq(bridge.MAX_AMM_SEED_RATIO_BPS(), 8000, "MAX_AMM_SEED_RATIO_BPS == 8000 bps (80%)");
    }

    // ------------------------------------------------------------------
    // GP.11.1.b — seed ratio storage + constructor validation
    // ------------------------------------------------------------------

    /// @notice An in-range seed ratio is stored verbatim and surfaced
    ///         through the public immutable getter.
    function test_ammSeedRatioBps_storedExactly() public {
        KnomosisBridge bridge = _deploy(4321);
        assertEq(bridge.ammSeedRatioBps(), 4321, "ammSeedRatioBps stored exactly");
    }

    /// @notice A zero seed ratio is admissible: it disables the AMM at
    ///         construction.  The getter reads 0 and both reserves start
    ///         empty.
    function test_ammSeedRatioBps_zero_disablesAmm() public {
        KnomosisBridge bridge = _deploy(0);
        assertEq(bridge.ammSeedRatioBps(), 0, "ammSeedRatioBps == 0 (AMM disabled)");
    }

    /// @notice The cap boundary itself (8000 bps == MAX) is accepted; the
    ///         constructor guard is `>` (strict), not `>=`.
    function test_ammSeedRatioBps_maxAccepted() public {
        KnomosisBridge bridge = _deploy(8000);
        assertEq(bridge.ammSeedRatioBps(), 8000, "MAX_AMM_SEED_RATIO_BPS accepted at the boundary");
        assertEq(bridge.ammSeedRatioBps(), bridge.MAX_AMM_SEED_RATIO_BPS(), "stored == cap");
    }

    /// @notice One bps above the cap reverts `AmmSeedRatioExceedsMax`,
    ///         carrying the offending value.
    function test_constructor_revertsAboveMax() public {
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.AmmSeedRatioExceedsMax.selector, uint16(8001))
        );
        _deploy(8001);
    }

    /// @notice The `uint16` ceiling (65535) reverts identically — there
    ///         is no wraparound or silent acceptance of large ratios.
    function test_constructor_revertsAtUint16Max() public {
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.AmmSeedRatioExceedsMax.selector, type(uint16).max)
        );
        _deploy(type(uint16).max);
    }

    // ------------------------------------------------------------------
    // GP.11.1.c — `ammSeedRatioBps = 0` preserves v1.2 behaviour
    // ------------------------------------------------------------------

    /// @notice With the AMM disabled, a fee-split deposit behaves exactly
    ///         as in v1.2: the emitted split matches the `FeeSplitMath`
    ///         reference, TVL grows by the full deposit, the per-depositor
    ///         nonce advances, and the emitted `ammSeedAmount` is 0.
    function test_deposit_doesNotSeedReserves_whenDisabled() public {
        _depositExpecting(_deploy(0), 1 ether, 1000, 0);
    }

    /// @notice GP.11.3 review fix (comment 1): a BOLD-DISABLED deployment
    ///         seeds NOTHING even with a positive `ammSeedRatioBps`, because
    ///         an ETH<->BOLD pool can never swap without a BOLD leg, so any
    ///         seeded ETH would be permanently unswappable.  Every ETH fee
    ///         therefore goes to the gas pool: the emitted
    ///         `ammSeedAmount` is 0, while the FULL deposit still credits
    ///         TVL.  Pins the `_ammSeedSplit` `!boldEnabled` guard.
    function test_boldDisabled_seedsNothing_despitePositiveRatio() public {
        // BOLD disabled (boldTokenAddress == 0) BUT a max seed ratio: the
        // constructor allows this combination, and the fix makes seeding inert.
        KnomosisBridge bridge = _deploy(8000);
        assertEq(bridge.ammSeedRatioBps(), 8000, "ratio stored despite BOLD off");
        assertFalse(bridge.boldEnabled(), "BOLD disabled");

        _depositExpecting(bridge, 4 ether, 2500, 0);
    }

    /// @notice The CORE fee split is ratio-invariant, but the GP.11.2
    ///         `ammSeedAmount` scales with the ratio.  Two deployments
    ///         differing ONLY in `ammSeedRatioBps` compute the IDENTICAL
    ///         `(userAmount, poolAmount)` split and credit the
    ///         IDENTICAL TVL — the AMM seed is carved OUT of the pool fee,
    ///         never added to it.  The only emitted field that changes is
    ///         `ammSeedAmount` (0 when disabled; `floor(poolAmount * ratio /
    ///         10000)` when enabled), which is bound in the `receiptHash`.
    ///         This pins that the seed ratio RECLASSIFIES value rather than
    ///         minting it, and that the canonical event carries the actual
    ///         split (the GP.11.2 plan-literal wire format).
    function test_coreSplit_ratioInvariant_butAmmSeedScales() public {
        // Both BOLD-enabled so the only difference is the seed RATIO (0 vs
        // 8000): the core split is ratio-invariant while the AMM seed scales.
        // (On a BOLD-disabled bridge the max-seed leg would seed nothing,
        // which would conflate "ratio 0" with "BOLD off".)
        _etchBold();
        KnomosisBridge disabled = _deployBoldEnabled(0);
        KnomosisBridge maxSeed = _deployBoldEnabled(8000);

        uint256 value = 2 ether;
        uint16 feeBps = 1500;

        (, uint256 poolAmount) = FeeSplitMath.split(value, feeBps);
        (uint256 maxSeedAmount,) = FeeSplitMath.ammSeedSplit(poolAmount, 8000);
        assertGt(maxSeedAmount, 0, "non-trivial seed at the max ratio");

        _depositExpecting(disabled, value, feeBps, 0);
        _depositExpecting(maxSeed, value, feeBps, maxSeedAmount);
    }

    // ------------------------------------------------------------------
    // Immutability of the seed RATIO across deposits (the `immutable`
    // keyword guarantees it at compile time).
    // ------------------------------------------------------------------

    /// @notice `ammSeedRatioBps` is `immutable` (no setter can exist) and
    ///         stays fixed across deposits, so the per-deposit seed leg
    ///         is deterministic in the (fixed) ratio.
    function test_ammSeedRatio_immutable_acrossDeposits() public {
        // BOLD-enabled so ETH seeding actually accrues (a BOLD-disabled
        // deployment seeds nothing).
        _etchBold();
        KnomosisBridge bridge = _deployBoldEnabled(5000);
        assertEq(bridge.ammSeedRatioBps(), 5000, "seed ratio set");

        // Three identical deposits: each seeds the same amount.
        (, uint256 poolAmount) = FeeSplitMath.split(1 ether, 500);
        (uint256 seedPerDeposit,) = FeeSplitMath.ammSeedSplit(poolAmount, 5000);
        assertGt(seedPerDeposit, 0, "non-trivial per-deposit seed");

        for (uint256 i = 0; i < 3; ++i) {
            vm.prank(alice);
            bridge.depositETHWithFee{value: 1 ether}(1 ether, 500);
        }

        assertEq(bridge.ammSeedRatioBps(), 5000, "seed ratio immutable across deposits");
        assertEq(bridge.totalLockedValue(), 3 ether, "three deposits all credited to TVL");
    }

    // ------------------------------------------------------------------
    // Fuzz: the constructor validation is total over the whole `uint16`
    // domain — accept iff `<= MAX_AMM_SEED_RATIO_BPS`, revert otherwise.
    // ------------------------------------------------------------------

    /// @notice Any ratio within `[0, MAX_AMM_SEED_RATIO_BPS]` deploys and
    ///         stores the exact value.
    function testFuzz_constructor_withinCap_accepted(uint16 ratio) public {
        ratio = uint16(bound(uint256(ratio), 0, 8000));
        KnomosisBridge bridge = _deploy(ratio);
        assertEq(bridge.ammSeedRatioBps(), ratio, "in-range ratio stored exactly");
    }

    /// @notice Any ratio strictly above the cap reverts
    ///         `AmmSeedRatioExceedsMax` carrying the offending value —
    ///         across the entire `(MAX, uint16Max]` range.
    function testFuzz_constructor_aboveCap_reverts(uint16 ratio) public {
        ratio = uint16(bound(uint256(ratio), 8001, type(uint16).max));
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.AmmSeedRatioExceedsMax.selector, ratio)
        );
        _deploy(ratio);
    }

    // ------------------------------------------------------------------
    // Constructor-guard ordering pin.
    // ------------------------------------------------------------------

    /// @notice The fee-split validation runs BEFORE the AMM seed-ratio
    ///         validation in the constructor, so a deployment that violates
    ///         BOTH the fee cap and the AMM cap reverts with the FEE error
    ///         (`MaxFeeBpsExceedsCap`), not `AmmSeedRatioExceedsMax`.  Pins
    ///         the order so an accidental reordering that surfaces the wrong
    ///         diagnostic is caught (mirrors the GP.5.5 revert-ordering pins).
    function test_constructor_guardOrdering_feeBeforeAmm() public {
        // maxFeeBps = 6000 (> MAX_FEE_BPS_CAP = 5000) AND ammSeedRatioBps =
        // 9000 (> MAX_AMM_SEED_RATIO_BPS = 8000): both guards would trip; the
        // fee guard fires first.
        KnomosisBridge.ConstructorArgs memory args = bridgeArgs();
        args.maxFeeBps = 6000;
        args.ammSeedRatioBps = 9000;
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.MaxFeeBpsExceedsCap.selector, uint16(6000))
        );
        new KnomosisBridge(args);
    }
}
