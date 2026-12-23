// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

import {BoldTestSupport} from "test/utils/BoldTestSupport.sol";
import {Test} from "forge-std/Test.sol";

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {FeeSplitMath} from "test/utils/FeeSplitMath.sol";
import {DepositEventDecoder} from "test/utils/DepositEventDecoder.sol";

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
///         is stored / validated over the whole `uint16` domain, the
///         AMM state has no admin setter, and the constructor guard
///         ordering is fixed.  The acceptance criterion GP.11.1.c —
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

    /// @dev GP.5.5 BOLD safety roles.  A BOLD-enabled deployment requires
    ///      both non-zero and distinct; the AMM-storage tests do not
    ///      exercise the circuit breaker, so any fixed addresses suffice.
    address private constant BOLD_BREAKER = address(0xB12E6B6E);
    address private constant BOLD_ADMIN = address(0xAD814);
    /// @dev The GP.11.3 AMM disaster-recovery (kill-switch) role.
    address private constant AMM_DR = address(0xA33D6);

    function setUp() public {
        vm.deal(alice, type(uint128).max);
    }

    // ------------------------------------------------------------------
    // Deployment helper
    // ------------------------------------------------------------------

    /// @notice Deploy a standalone, BOLD-disabled bridge with a chosen
    ///         `ammSeedRatioBps`.  The fee-split parameters are permissive
    ///         (full `[0, MAX_FEE_BPS_CAP]` range, a realistic 1e9 wei/unit
    ///         rate, no TVL ceiling) so `depositETHWithFee` works on a
    ///         fresh deployment, and `migration == address(0)` keeps the
    ///         `circuitOpen` breaker open.
    function _deploy(uint16 ammSeedRatioBps) internal returns (KnomosisBridge) {
        return _deployFull(5000, ammSeedRatioBps);
    }

    /// @notice As `_deploy`, but with a caller-chosen `maxFeeBps`, so the
    ///         constructor-guard ordering test can violate the fee-cap and
    ///         the AMM-cap guards in the same deployment and observe which
    ///         one fires first.
    function _deployFull(uint16 maxFeeBps, uint16 ammSeedRatioBps)
        internal
        returns (KnomosisBridge)
    {
        uint64[] memory rids = new uint64[](0);
        address[] memory toks = new address[](0);
        return new KnomosisBridge(
            KnomosisBridge.ConstructorArgs({
                knomosisVersionTag: keccak256("knomosis-amm-storage-test"),
                attestor: address(0xA11CE),
                disputeVerifier: address(0xDEAD),
                sequencerStake: address(0xBEEF),
                migration: address(0),
                disputeWindowBlocks: 100,
                maxRedemptionWindowBlocks: 50,
                maxAttestationStaleBlocks: 200,
                cooldownBlocks: 50,
                tvlCap: type(uint256).max,
                minFeeBps: 0,
                maxFeeBps: maxFeeBps,
                boldTokenAddress: address(0),
                boldTvlCap: 0,
                boldCircuitBreaker: address(0),
                boldAdmin: address(0),
                enableLiquityAutoCircuitTrigger: false,
                ammSeedRatioBps: ammSeedRatioBps,
                ammDisasterRecovery: AMM_DR,
                faultProofRollbackAuthority: address(0),
                erc20ResourceIds: rids,
                erc20TokenAddrs: toks
            })
        );
    }

    /// @notice Place a fresh conformant `MockBold`'s runtime code at the
    ///         pinned BOLD address (resets its storage).  `vm.etch` copies
    ///         runtime code only, so the mock's `pure` `symbol()` survives
    ///         while balances are seeded after the etch via `mint`.
    /// @notice Deploy a BOLD-ENABLED bridge with a chosen `ammSeedRatioBps`.
    ///         Requires a BOLD mock etched at the pinned address first
    ///         (`_etchBold`).  Used by the seed-leg tests that need a
    ///         functional (BOLD-enabled) AMM configuration.
    function _deployBoldEnabled(uint16 ammSeedRatioBps) internal returns (KnomosisBridge) {
        uint64[] memory rids = new uint64[](0);
        address[] memory toks = new address[](0);
        return new KnomosisBridge(
            KnomosisBridge.ConstructorArgs({
                knomosisVersionTag: keccak256("knomosis-amm-storage-bold-test"),
                attestor: address(0xA11CE),
                disputeVerifier: address(0xDEAD),
                sequencerStake: address(0xBEEF),
                migration: address(0),
                disputeWindowBlocks: 100,
                maxRedemptionWindowBlocks: 50,
                maxAttestationStaleBlocks: 200,
                cooldownBlocks: 50,
                tvlCap: type(uint256).max,
                minFeeBps: 0,
                maxFeeBps: 5000,
                boldTokenAddress: BOLD,
                boldTvlCap: type(uint256).max,
                boldCircuitBreaker: BOLD_BREAKER,
                boldAdmin: BOLD_ADMIN,
                enableLiquityAutoCircuitTrigger: false,
                ammSeedRatioBps: ammSeedRatioBps,
                ammDisasterRecovery: AMM_DR,
                faultProofRollbackAuthority: address(0),
                erc20ResourceIds: rids,
                erc20TokenAddrs: toks
            })
        );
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
        bridge.depositETHWithFee{value: value}(feeBps);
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
    ///         therefore stays sequencer-claimable free pool: the emitted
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
            bridge.depositETHWithFee{value: 1 ether}(500);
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
    // Immutability via the external surface — "cannot mutate post-deploy
    // even via admin functions" (the plan's GP.11.1 test criterion).
    // ------------------------------------------------------------------

    /// @notice The bridge exposes NO arbitrary mutator for the AMM
    ///         configuration: `ammSeedRatioBps` is `immutable` and the
    ///         excised reserve books left no setter behind.  This probes
    ///         a battery of plausible AMM setter selectors via low-level
    ///         `call` and asserts every one is unroutable — the bridge
    ///         has a `receive()` but no `fallback()`, so a 4-byte
    ///         (non-empty) selector that matches no function reverts.
    ///         The ONE intentional AMM-state mutator, the GP.11.3
    ///         `emergencyDisableAmm` kill switch, is verified ROLE-GATED
    ///         (not open) below.  Mirrors
    ///         `KnomosisBridge.t.sol::test_no_admin_surface` for the AMM
    ///         surface specifically.
    function test_ammState_hasNoSetterSurface() public {
        KnomosisBridge bridge = _deploy(5000);

        bytes4[] memory forbidden = new bytes4[](8);
        forbidden[0] = bytes4(keccak256("setAmmReserveEth(uint256)"));
        forbidden[1] = bytes4(keccak256("setAmmReserveBold(uint256)"));
        forbidden[2] = bytes4(keccak256("setAmmSeedRatioBps(uint16)"));
        forbidden[3] = bytes4(keccak256("setAmmReserves(uint256,uint256)"));
        forbidden[4] = bytes4(keccak256("seedAmm(uint256,uint256)"));
        forbidden[5] = bytes4(keccak256("setAmmReserve(uint64,uint256)"));
        forbidden[6] = bytes4(keccak256("syncAmmReserves()"));
        forbidden[7] = bytes4(keccak256("setReserves(uint256,uint256)"));

        for (uint256 i = 0; i < forbidden.length; ++i) {
            (bool ok,) = address(bridge).call(abi.encodePacked(forbidden[i]));
            assertFalse(ok, "AMM mutator selector unexpectedly callable");
        }

        // The GP.11.3 `emergencyDisableAmm` kill switch IS a real AMM-state
        // mutator, but it is role-gated: an arbitrary caller (here the test
        // contract, not the `ammDisasterRecovery` role) cannot trigger it.
        (bool killOk,) = address(bridge).call(abi.encodeWithSignature("emergencyDisableAmm()"));
        assertFalse(killOk, "emergencyDisableAmm is role-gated, not open");
        assertFalse(bridge.ammDisabled(), "AMM not disabled by the rejected call");

        // The getters remain the only read surface and read unchanged.
        assertEq(bridge.ammSeedRatioBps(), 5000, "seed ratio unchanged");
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
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.MaxFeeBpsExceedsCap.selector, uint16(6000))
        );
        _deployFull(6000, 9000);
    }
}
