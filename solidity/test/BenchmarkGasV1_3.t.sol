// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

import {L1Blocks} from "./utils/L1Blocks.sol";
import {BoldTestSupport} from "test/utils/BoldTestSupport.sol";
import {stdStorage, StdStorage, Test} from "forge-std/Test.sol";
import {Vm} from "forge-std/Vm.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {IKnomosisClaimChain} from "src/interfaces/IKnomosisClaimChain.sol";
import {ISequencerSeats} from "src/interfaces/ISequencerSeats.sol";
import {KnomosisLawGate} from "src/contracts/KnomosisLawGate.sol";
import {KnomosisStepLaws} from "src/contracts/KnomosisStepLaws.sol";
import {KnomosisStepVMRoot} from "src/contracts/KnomosisStepVMRoot.sol";
import {StepWrites} from "src/lib/StepWrites.sol";
import {StepVMRootProbeHarness} from "test/utils/StepVMRootProbeHarness.sol";
import {SmtMultiVerifier} from "src/lib/SmtMultiVerifier.sol";
import {SettledWithdrawal} from "test/utils/SettledWithdrawal.sol";
import {boldArgs} from "test/utils/BridgeArgs.sol";
import {MockBoldOz} from "test/utils/MockBoldOz.sol";
import {MockLiquityV2TroveManager} from "test/utils/MockLiquityV2.sol";
import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {InboxTestBase} from "./utils/InboxTestBase.sol";
import {OpenChain} from "./utils/OpenChain.sol";
import {RefutationMeter} from "./utils/RefutationMeter.sol";

/// @title BenchmarkGasV1_3Base
/// @notice Workstream GP.11.9 — gas-cost benchmarks for the v1.3 L1
///         operations (`depositETHWithFee`, a BOLD `depositERC20`, the BOLD
///         `approve` prerequisite, the Liquity shutdown trigger's paths, and the
///         `withdrawWithProof` exit legs) plus the fault proof's
///         terminal step (`KnomosisStepVMRoot.executeStepToRootMulti`, in
///         both its distinct-cell and duplicate-cell shapes), so
///         deployments can budget L1-gas costs and review can spot
///         performance regressions.
///
///         The committed baseline lives in
///         `test/BenchmarkGasV1_3.gas-baseline.json`; regenerate it (and
///         the runbook table derived from it) with `make snapshot-gas`,
///         and verify it with `make snapshot-gas-check` — the CI gate,
///         which fails on any per-benchmark gas INCREASE beyond 5%
///         (the GP.11.9 regression rule), fails on benchmark-set drift
///         (added / removed benchmarks without a regenerated baseline),
///         warns on improvements beyond 5% (ratchet them into the
///         baseline), and verifies the runbook table is in sync.
///         Operator-facing numbers + the $-cost methodology live in
///         `docs/gas_pool_runbook.md` §4.
///
/// @dev    Measurement discipline:
///
///         1. The suite is RUN UNDER FORGE'S ISOLATED MODE (`--isolate`,
///            enforced by the `make snapshot-gas{,-check}` targets):
///            every benchmarked call executes as its own EVM
///            transaction, which is foundry's documented-accurate mode
///            for the `snapshotGas*` cheatcodes.  The value
///            `vm.snapshotGasLastCall` records is therefore the FULL
///            TRANSACTION GAS the user pays on L1 — 21 000 intrinsic +
///            EIP-2028 calldata + execution, with EIP-3529 refunds
///            netted and the transaction target pre-warmed (EIP-2929).
///            Test-harness overhead (pranks, asserts, calldata
///            abi-encoding) is excluded by construction.  Empirically
///            verified: isolated-vs-unisolated deltas decode to the gas
///            as `21 000 + calldata − refunds` on every GP.11.9
///            benchmark (e.g. `depositERC20` = 21 000 + calldata − 2 800
///            reentrancy-guard reset − 4 800 allowance-clear refund).
///         2. Alongside every gas entry the helper records
///            `<name>.calldata_gas` — the exact EIP-2028 intrinsic
///            calldata cost (16/non-zero byte, 4/zero byte) of the
///            canonical calldata it sent — as a breakdown of the total.
///            This matters: a `withdrawWithProof` carries a proof of
///            about 1.3 kB, and the small calls next to nothing.
///         3. NO fuzz / invariant tests — every benchmark is a fixed
///            scenario, so the recorded values are byte-stable for the
///            pinned (forge 1.11.0, solc 0.8.20, foundry.toml) toolchain.
///         4. Scenario state is staged entirely in `setUp`; scenarios
///            needing different pre-staged state (a Liquity branch in
///            shutdown, a settled withdrawal) live in separate contracts below.
///            Companion `test_sanity_*` tests pin every scenario
///            assumption AND every benchmarked operation's effects, so a
///            `setUp` refactor cannot silently change what is measured.
///         5. BOLD is modelled by `MockBoldOz` — the real vendored
///            OpenZeppelin v5 ERC-20 (matching production BOLD's OZ
///            base), so allowance semantics (including the
///            infinite-approval storage-write skip) carry real gas
///            costs; under isolated mode this surfaces the true
///            refund-netted trade-off between the exact- and
///            infinite-approval flows.
///
///         Known residual model gap (kept honest in the runbook):
///         production BOLD / TroveManager bytecode may differ marginally
///         from the mocks (larger dispatch tables, recipient checks) —
///         a few hundred gas, not thousands.
abstract contract BenchmarkGasV1_3Base is Test, BoldTestSupport {
    using stdStorage for StdStorage;

    /// @dev The snapshot group: all benchmarks across all scenario
    ///      contracts aggregate into `snapshots/BenchmarkGasV1_3.json`
    ///      (forge scratch output; the committed copy is the baseline).
    string internal constant SNAP_GROUP = "BenchmarkGasV1_3";

    /// @dev Mirrors of the three constitutional Liquity V2 TroveManager pins.
    address internal constant LIQUITY_TM_ETH = 0x7bcb64B2c9206a5B699eD43363f6F98D4776Cf5A;
    address internal constant LIQUITY_TM_WSTETH = 0xA2895d6A3bf110561Dfe4b71cA539d84e1928B22;
    address internal constant LIQUITY_TM_RETH = 0xb2B2ABEb5C357a234363FF5D180912D319e3e19e;

    /// @dev Mirrors of `RESOURCE_ID_NATIVE_ETH` / `RESOURCE_ID_BOLD`.
    uint64 internal constant NATIVE_ETH = 0;
    uint64 internal constant BOLD_RID = 1;

    /// @dev Benchmark deployment parameters.  `SEED_RATIO_BPS = 3000`
    ///      is the production-recommended starting AMM seed ratio
    ///      (`docs/gas_pool_runbook.md`); the gas cost of the seeding
    ///      branch is ratio-independent for any non-zero ratio.
    uint16 internal constant SEED_RATIO_BPS = 3000;
    /// @dev The user-chosen fee benchmarked for deposits: 100 bps = 1%,
    ///      a typical voluntary gas-pool contribution.
    uint16 internal constant BENCH_FEE_BPS = 100;

    /// @dev Liquidity-provider staging deposits (seed the AMM + pre-warm
    ///      the pool accumulators to their steady-state non-zero shape).
    uint256 internal constant LP_ETH_DEPOSIT = 100 ether;
    uint256 internal constant LP_BOLD_DEPOSIT = 300_000 ether;
    uint16 internal constant LP_FEE_BPS = 5000;

    /// @dev Benchmarked user amounts: ~equal-value legs at the seeded
    ///      1 : 3000 spot price.
    uint256 internal constant BENCH_ETH_AMOUNT = 1 ether;
    uint256 internal constant BENCH_BOLD_AMOUNT = 3000 ether;

    /// @dev Seeds the pool and the AMM reserves.
    address internal lp = address(0x11D);

    KnomosisBridge internal bridge;

    // ------------------------------------------------------------------
    // The measurement core
    // ------------------------------------------------------------------

    /// @notice Execute exactly one benchmarked call and record (a) its
    ///         gas via `vm.snapshotGasLastCall` — under the make
    ///         targets' isolated mode this is the call's FULL
    ///         transaction gas (intrinsic + calldata + execution,
    ///         refunds netted) — and (b) the exact EIP-2028 calldata
    ///         cost of `data` (`vm.snapshotValue`, entry
    ///         `<name>.calldata_gas`) as a breakdown.  The call is made
    ///         low-level so a designed-to-revert benchmark (the keeper
    ///         probe) records its true consumed gas with no
    ///         `vm.expectRevert` harness interference; `expectOk` then
    ///         asserts the intended outcome AFTER the measurement.
    function _bench(
        string memory name,
        address sender,
        address target,
        uint256 value,
        bytes memory data,
        bool expectOk
    ) internal {
        vm.prank(sender);
        (bool ok,) = target.call{value: value}(data);
        vm.snapshotGasLastCall(SNAP_GROUP, name);
        vm.snapshotValue(SNAP_GROUP, string.concat(name, ".calldata_gas"), _calldataGas(data));
        assertEq(ok, expectOk, string.concat(name, ": unexpected call outcome"));
    }

    /// @notice EIP-2028 intrinsic calldata gas of `data`: 16 per
    ///         non-zero byte, 4 per zero byte.
    function _calldataGas(bytes memory data) internal pure returns (uint256 g) {
        for (uint256 i = 0; i < data.length; ++i) {
            g += data[i] == 0 ? 4 : 16;
        }
    }

    // ------------------------------------------------------------------
    // Deployment + staging helpers
    // ------------------------------------------------------------------

    /// @notice Place a fresh `MockBoldOz` (the OZ-faithful BOLD mock) at
    ///         the pinned BOLD address and conformant
    ///         `MockLiquityV2TroveManager`s (healthy: `shutdownTime == 0`)
    ///         at the three TroveManager pins.  MUST run before
    ///         `_deployBridge` (the constructor cross-checks `symbol()`
    ///         and the TroveManager code presence).
    function _etchMocks() internal {
        MockBoldOz boldImpl = new MockBoldOz();
        vm.etch(BOLD, address(boldImpl).code);
        MockLiquityV2TroveManager tmImpl = new MockLiquityV2TroveManager();
        bytes memory tmCode = address(tmImpl).code;
        vm.etch(LIQUITY_TM_ETH, tmCode);
        vm.etch(LIQUITY_TM_WSTETH, tmCode);
        vm.etch(LIQUITY_TM_RETH, tmCode);
    }

    /// @notice The canonical benchmark deployment: BOLD, the
    ///         production-recommended 30% seed ratio, and an inbox to record
    ///         its deposits in, which comes right before it.
    function _deployBridge() internal returns (KnomosisBridge) {
        OpenChain chain = new OpenChain();
        KnomosisBridge.ConstructorArgs memory args = boldArgs(BOLD);
        args.inbox = new KnomosisInbox(
            chain, chain, vm.computeCreateAddress(address(this), vm.getNonce(address(this)) + 1)
        );
        args.ammSeedRatioBps = SEED_RATIO_BPS;
        return new KnomosisBridge(args);
    }

    /// @notice Mint `amount` BOLD to `user` and approve `b` for exactly
    ///         that amount.
    function _mintApprove(KnomosisBridge b, address user, uint256 amount)
        internal
        override
    {
        MockBoldOz(BOLD).mint(user, amount);
        vm.prank(user);
        MockBoldOz(BOLD).approve(address(b), amount);
    }

    /// @notice Pre-warm `b` to its steady-state shape: the LP's two
    ///         deposits lock some ETH and
    ///         some BOLD, so every benchmarked
    ///         call runs against warm (non-zero) accounting slots.
    ///         (The excised L1 AMM's book staging is gone with the
    ///         books; the LIVE pool is L2 state no L1 benchmark
    ///         touches.)
    function _seedPool(KnomosisBridge b) internal {
        vm.deal(lp, LP_ETH_DEPOSIT);
        vm.prank(lp);
        b.depositETHWithFee{value: LP_ETH_DEPOSIT}(LP_ETH_DEPOSIT, LP_FEE_BPS);
        _mintApprove(b, lp, LP_BOLD_DEPOSIT);
        vm.prank(lp);
        b.depositERC20(BOLD_RID, IERC20(BOLD), LP_BOLD_DEPOSIT, 0);
    }
}

/// @title BenchmarkGasV1_3DepositsTest
/// @notice GP.11.9 deposit benchmarks: the plain v1.0 `depositETH`
///         reference point, `depositETHWithFee` and a BOLD `depositERC20`
///         each in the two recurring shapes — a user's FIRST deposit (the
///         per-depositor `depositNonce` slot is written 0 → 1, the
///         expensive fresh-SSTORE shape) and a REPEAT deposit (nonce
///         non-zero → non-zero, the steady-state shape) — plus the BOLD
///         `approve` prerequisite transaction (fresh allowance slot).
contract BenchmarkGasV1_3DepositsTest is BenchmarkGasV1_3Base {
    /// @dev First-time depositor: has never touched the bridge.
    address internal alice = address(0xA11);
    /// @dev Repeat depositor: two staging deposits in `setUp` leave
    ///      `depositNonce[bob] == 2`.
    address internal bob = address(0xB0B);
    /// @dev Approves the bridge in the `boldApprove_fresh` benchmark;
    ///      holds BOLD but has never granted an allowance.
    address internal carol = address(0xCA201);

    function setUp() public {
        _etchMocks();
        bridge = _deployBridge();
        _seedPool(bridge);

        vm.deal(alice, 1000 ether);
        vm.deal(bob, 1000 ether);
        vm.deal(carol, 1000 ether);

        // Bob's staging deposits (one per leg) make him a repeat
        // depositor; the follow-up approval stages his benchmarked BOLD
        // deposit.  10 000 BOLD minted up front covers both 3 000-BOLD
        // deposits with a non-zero residual, so his BOLD balance write
        // stays in the typical non-zero -> non-zero shape.
        MockBoldOz(BOLD).mint(bob, 10_000 ether);
        vm.prank(bob);
        MockBoldOz(BOLD).approve(address(bridge), BENCH_BOLD_AMOUNT);
        vm.prank(bob);
        bridge.depositETHWithFee{value: BENCH_ETH_AMOUNT}(BENCH_ETH_AMOUNT, BENCH_FEE_BPS);
        vm.prank(bob);
        bridge.depositERC20(BOLD_RID, IERC20(BOLD), BENCH_BOLD_AMOUNT, 0);
        vm.prank(bob);
        MockBoldOz(BOLD).approve(address(bridge), BENCH_BOLD_AMOUNT);

        // Alice's staged BOLD funds + exact approval (the approval is a
        // separate prerequisite transaction in production — benchmarked
        // on its own as `boldApprove_fresh`, NOT folded into the deposit
        // rows).
        MockBoldOz(BOLD).mint(alice, 10_000 ether);
        vm.prank(alice);
        MockBoldOz(BOLD).approve(address(bridge), BENCH_BOLD_AMOUNT);

        // Carol holds BOLD but grants her allowance inside the
        // benchmark itself.
        MockBoldOz(BOLD).mint(carol, 10_000 ether);
    }

    /// @notice v1.0 reference point: a plain `depositETH` (no fee,
    ///         so no action budget and no AMM seeding) by a first-time depositor.
    ///         The delta against `depositETHWithFee_firstDeposit` is the
    ///         all-in cost of the GP.5.1 fee-split machinery.
    function test_gas_depositETH_reference() public {
        _bench(
            "depositETH_reference",
            alice,
            address(bridge),
            BENCH_ETH_AMOUNT,
            abi.encodeCall(bridge.depositETH, (BENCH_ETH_AMOUNT)),
            true
        );
    }

    /// @notice `depositETHWithFee`, first-ever deposit by this depositor.
    function test_gas_depositETHWithFee_firstDeposit() public {
        _bench(
            "depositETHWithFee_firstDeposit",
            alice,
            address(bridge),
            BENCH_ETH_AMOUNT,
            abi.encodeCall(bridge.depositETHWithFee, (BENCH_ETH_AMOUNT, BENCH_FEE_BPS)),
            true
        );
    }

    /// @notice `depositETHWithFee`, repeat deposit (steady-state shape).
    function test_gas_depositETHWithFee_repeatDeposit() public {
        _bench(
            "depositETHWithFee_repeatDeposit",
            bob,
            address(bridge),
            BENCH_ETH_AMOUNT,
            abi.encodeCall(bridge.depositETHWithFee, (BENCH_ETH_AMOUNT, BENCH_FEE_BPS)),
            true
        );
    }

    /// @notice A BOLD deposit, first-ever deposit by this depositor
    ///         (exact approval staged in `setUp`).
    function test_gas_depositBold_firstDeposit() public {
        _bench(
            "depositBold_firstDeposit",
            alice,
            address(bridge),
            0,
            abi.encodeCall(
                bridge.depositERC20, (BOLD_RID, IERC20(BOLD), BENCH_BOLD_AMOUNT, 0)
            ),
            true
        );
    }

    /// @notice A BOLD deposit, repeat deposit (steady-state shape).
    function test_gas_depositBold_repeatDeposit() public {
        _bench(
            "depositBold_repeatDeposit",
            bob,
            address(bridge),
            0,
            abi.encodeCall(
                bridge.depositERC20, (BOLD_RID, IERC20(BOLD), BENCH_BOLD_AMOUNT, 0)
            ),
            true
        );
    }

    /// @notice A repeat BOLD deposit with ETH alongside, the shape that
    ///         arrives on L2 with action budget.
    function test_gas_depositBold_withBudget() public {
        _bench(
            "depositBold_withBudget",
            bob,
            address(bridge),
            0.001 ether,
            abi.encodeCall(
                bridge.depositERC20, (BOLD_RID, IERC20(BOLD), BENCH_BOLD_AMOUNT, 0.0005 ether)
            ),
            true
        );
    }

    /// @notice The BOLD `approve` prerequisite transaction (fresh
    ///         allowance slot, 0 → non-zero): every BOLD deposit
    ///         flow pays this once beforehand.
    function test_gas_boldApprove_fresh() public {
        _bench(
            "boldApprove_fresh",
            carol,
            BOLD,
            0,
            abi.encodeCall(IERC20.approve, (address(bridge), BENCH_BOLD_AMOUNT)),
            true
        );
    }

    /// @notice Pins every scenario assumption the deposit benchmarks
    ///         depend on, so a `setUp` refactor cannot silently change
    ///         what they measure.
    function test_sanity_depositScenarioAssumptions() public view {
        assertEq(bridge.depositNonce(alice), 0, "alice is a first-time depositor");
        assertEq(bridge.depositNonce(bob), 2, "bob has deposited twice");
        assertGt(bridge.lockedOf(0), 0, "pool pre-warmed");
        assertGt(bridge.lockedOf(1), 0, "BOLD pool pre-warmed");
        assertEq(
            MockBoldOz(BOLD).allowance(alice, address(bridge)),
            BENCH_BOLD_AMOUNT,
            "alice's exact approval staged"
        );
        assertEq(
            MockBoldOz(BOLD).allowance(bob, address(bridge)),
            BENCH_BOLD_AMOUNT,
            "bob's exact approval staged"
        );
        assertGt(
            MockBoldOz(BOLD).balanceOf(alice),
            BENCH_BOLD_AMOUNT,
            "alice keeps a residual BOLD balance"
        );
        assertGt(
            MockBoldOz(BOLD).balanceOf(bob), BENCH_BOLD_AMOUNT, "bob keeps a residual BOLD balance"
        );
        assertEq(
            MockBoldOz(BOLD).allowance(carol, address(bridge)), 0, "carol has no allowance yet"
        );
        assertGt(MockBoldOz(BOLD).balanceOf(carol), 0, "carol holds BOLD");
    }

    /// @notice The benchmarked operations actually do what their labels
    ///         say (effects checked once, outside the measured calls).
    function test_sanity_depositEffects() public {
        uint256 ethBefore = bridge.lockedOf(0);
        uint256 aliceEthBefore = alice.balance;
        vm.prank(alice);
        bridge.depositETHWithFee{value: BENCH_ETH_AMOUNT}(BENCH_ETH_AMOUNT, BENCH_FEE_BPS);
        assertEq(bridge.depositNonce(alice), 1, "nonce bumped");
        assertEq(bridge.lockedOf(0), ethBefore + BENCH_ETH_AMOUNT, "the ETH is locked");
        assertEq(
            alice.balance, aliceEthBefore - BENCH_ETH_AMOUNT, "deposit value paid by the depositor"
        );

        uint256 boldBefore = bridge.lockedOf(1);
        vm.prank(bob);
        bridge.depositERC20(BOLD_RID, IERC20(BOLD), BENCH_BOLD_AMOUNT, 0);
        assertEq(
            bridge.lockedOf(1),
            boldBefore + BENCH_BOLD_AMOUNT,
            "the BOLD is locked"
        );
        assertEq(
            MockBoldOz(BOLD).allowance(bob, address(bridge)),
            0,
            "exact approval consumed to zero (OZ writes the decrement)"
        );

        vm.prank(carol);
        MockBoldOz(BOLD).approve(address(bridge), BENCH_BOLD_AMOUNT);
        assertEq(
            MockBoldOz(BOLD).allowance(carol, address(bridge)),
            BENCH_BOLD_AMOUNT,
            "carol's approve granted"
        );
    }
}

/// @title BenchmarkGasV1_3AutoTriggerFirstBranchTest
/// @notice GP.11.9 — the permissionless Liquity auto-trigger's FAST close
///         path: the first-checked branch (ETH) is in shutdown, so the
///         close costs one TroveManager staticcall plus the circuit write.
contract BenchmarkGasV1_3AutoTriggerFirstBranchTest is BenchmarkGasV1_3Base {
    /// @dev The keeper bot calling the permissionless trigger.
    address internal keeper = address(0x6EE6);

    function setUp() public {
        _etchMocks();
        bridge = _deployBridge();
        vm.deal(keeper, 1 ether);
        MockLiquityV2TroveManager(LIQUITY_TM_ETH).setShutdownTime(12_345);
    }

    /// @notice Auto-trigger close, first-branch (ETH) fast path.
    function test_gas_autoTriggerClose_firstBranch() public {
        _bench(
            "autoTriggerClose_firstBranch",
            keeper,
            address(bridge),
            0,
            abi.encodeCall(bridge.closeBoldCircuitIfAnyLiquityBranchShutdown, ()),
            true
        );
    }

    /// @notice Pins the staged branch states + the close effect.
    function test_sanity_firstBranchEffects() public {
        assertEq(MockLiquityV2TroveManager(LIQUITY_TM_ETH).shutdownTime(), 12_345, "ETH shutdown");
        assertEq(MockLiquityV2TroveManager(LIQUITY_TM_WSTETH).shutdownTime(), 0, "wstETH healthy");
        assertEq(MockLiquityV2TroveManager(LIQUITY_TM_RETH).shutdownTime(), 0, "rETH healthy");
        bridge.closeBoldCircuitIfAnyLiquityBranchShutdown();
        assertTrue(bridge.boldCircuitClosed(), "circuit closed by auto-trigger");
    }
}

/// @title BenchmarkGasV1_3AutoTriggerLastBranchTest
/// @notice GP.11.9 — the auto-trigger's WORST close path: only the
///         last-checked branch (rETH) is in shutdown, so the close reads
///         all three TroveManagers before writing the circuit.
contract BenchmarkGasV1_3AutoTriggerLastBranchTest is BenchmarkGasV1_3Base {
    /// @dev The keeper bot calling the permissionless trigger.
    address internal keeper = address(0x6EE6);

    function setUp() public {
        _etchMocks();
        bridge = _deployBridge();
        vm.deal(keeper, 1 ether);
        MockLiquityV2TroveManager(LIQUITY_TM_RETH).setShutdownTime(12_345);
    }

    /// @notice Auto-trigger close, last-branch (rETH) worst path.
    function test_gas_autoTriggerClose_lastBranch() public {
        _bench(
            "autoTriggerClose_lastBranch",
            keeper,
            address(bridge),
            0,
            abi.encodeCall(bridge.closeBoldCircuitIfAnyLiquityBranchShutdown, ()),
            true
        );
    }

    /// @notice Pins the staged branch states + the close effect.
    function test_sanity_lastBranchEffects() public {
        assertEq(MockLiquityV2TroveManager(LIQUITY_TM_ETH).shutdownTime(), 0, "ETH healthy");
        assertEq(MockLiquityV2TroveManager(LIQUITY_TM_WSTETH).shutdownTime(), 0, "wstETH healthy");
        assertEq(MockLiquityV2TroveManager(LIQUITY_TM_RETH).shutdownTime(), 12_345, "rETH shutdown");
        bridge.closeBoldCircuitIfAnyLiquityBranchShutdown();
        assertTrue(bridge.boldCircuitClosed(), "circuit closed by auto-trigger");
    }
}

/// @title BenchmarkGasV1_3AutoTriggerNoShutdownTest
/// @notice GP.11.9 — the auto-trigger's NO-SHUTDOWN path: all three
///         branches healthy, so the call reads all three TroveManagers and
///         reverts `NoLiquityBranchShutdown`.  This is the keeper bot's
///         recurring probe cost.  The benchmark's low-level call (via
///         `_bench` with `expectOk = false`) records the gas actually
///         consumed up to the revert with NO `vm.expectRevert` harness
///         interference.
contract BenchmarkGasV1_3AutoTriggerNoShutdownTest is BenchmarkGasV1_3Base {
    /// @dev The keeper bot calling the permissionless trigger.
    address internal keeper = address(0x6EE6);

    function setUp() public {
        _etchMocks();
        bridge = _deployBridge();
        vm.deal(keeper, 1 ether);
    }

    /// @notice Auto-trigger probe with all branches healthy (reverts).
    function test_gas_autoTriggerProbe_noShutdown() public {
        _bench(
            "autoTriggerProbe_noShutdown",
            keeper,
            address(bridge),
            0,
            abi.encodeCall(bridge.closeBoldCircuitIfAnyLiquityBranchShutdown, ()),
            false
        );
    }

    /// @notice Pins the all-healthy staging + the no-state-change effect.
    function test_sanity_noShutdownEffects() public {
        assertEq(MockLiquityV2TroveManager(LIQUITY_TM_ETH).shutdownTime(), 0, "ETH healthy");
        assertEq(MockLiquityV2TroveManager(LIQUITY_TM_WSTETH).shutdownTime(), 0, "wstETH healthy");
        assertEq(MockLiquityV2TroveManager(LIQUITY_TM_RETH).shutdownTime(), 0, "rETH healthy");
        vm.expectRevert(KnomosisBridge.NoLiquityBranchShutdown.selector);
        bridge.closeBoldCircuitIfAnyLiquityBranchShutdown();
        assertFalse(bridge.boldCircuitClosed(), "circuit stays open");
    }
}

/// @title BenchmarkGasV1_3WithdrawalsTest
/// @notice What `buyWithdrawal` costs a buyer, and `withdrawWithProof` whoever
///         has a withdrawal paid, in ETH and in BOLD.  The proof is one from a
///         state of about sixteen million cells: a cell there shares its way to
///         the root with others for 24 levels.  The recipient holds some of each
///         already, and earlier withdrawals of the same 256 are paid.
contract BenchmarkGasV1_3WithdrawalsTest is BenchmarkGasV1_3Base, SettledWithdrawal {
    address internal alice = address(0xA11);
    address internal constant BUYER = address(0xB1);

    uint256 internal constant ETH_AMOUNT = 0.5 ether;
    uint256 internal constant BOLD_AMOUNT = 5 ether;
    uint256 internal constant SIBLINGS = 24;

    uint256 internal ethPeriod;
    KnomosisBridge.PendingWithdrawal internal ethWithdrawal;
    SmtMultiVerifier.Proof internal ethProof;
    uint256 internal boldPeriod;
    KnomosisBridge.PendingWithdrawal internal boldWithdrawal;
    SmtMultiVerifier.Proof internal boldProof;

    function setUp() public {
        _etchMocks();
        bridge = _deployBridge();
        vm.deal(alice, 1000 ether);
        vm.prank(alice);
        bridge.depositETHWithFee{value: 2 ether}(2 ether, BENCH_FEE_BPS);
        _mintApprove(bridge, alice, 100 ether);
        vm.prank(alice);
        bridge.depositERC20(BOLD_RID, IERC20(BOLD), 100 ether, 0);
        MockBoldOz(BOLD).mint(alice, 50 ether);

        _withdraw(bridge, NATIVE_ETH, alice, 1);
        (ethPeriod, ethWithdrawal, ethProof) =
            _settleWithdrawal(bridge, NATIVE_ETH, alice, ETH_AMOUNT, SIBLINGS);
        (boldPeriod, boldWithdrawal, boldProof) =
            _settleWithdrawal(bridge, BOLD_RID, alice, BOLD_AMOUNT, SIBLINGS);
    }

    function test_gas_withdrawWithProof_eth() public {
        _bench("withdrawWithProof_eth", alice, address(bridge), 0, _ethCall(), true);
    }

    function test_gas_withdrawWithProof_bold() public {
        _bench("withdrawWithProof_bold", alice, address(bridge), 0, _boldCall(), true);
    }

    function test_gas_buyWithdrawal_eth() public {
        bytes memory call_ = _buyCall(ethWithdrawal);
        _bench("buyWithdrawal_eth", BUYER, address(bridge), ETH_AMOUNT, call_, true);
    }

    function test_gas_buyWithdrawal_bold() public {
        _mintApprove(bridge, BUYER, 2 * BOLD_AMOUNT);
        bytes memory call_ = _buyCall(boldWithdrawal);
        _bench("buyWithdrawal_bold", BUYER, address(bridge), 0, call_, true);
    }

    /// @dev Buy for nothing, an hour after the turn closed.
    function _buyCall(KnomosisBridge.PendingWithdrawal memory wd) internal returns (bytes memory) {
        vm.deal(BUYER, 1 ether);
        vm.roll(355);
        return abi.encodeCall(bridge.buyWithdrawal, (wd, 0, 354, blockhash(354)));
    }

    function _ethCall() internal view returns (bytes memory) {
        return abi.encodeCall(bridge.withdrawWithProof, (ethPeriod, ethWithdrawal, ethProof));
    }

    function _boldCall() internal view returns (bytes memory) {
        return abi.encodeCall(bridge.withdrawWithProof, (boldPeriod, boldWithdrawal, boldProof));
    }

    /// @notice The measured calls pay.
    function test_sanity_withdrawalEffects() public {
        (uint256 locked, uint256 lockedBold) =
            (bridge.lockedOf(0), bridge.lockedOf(1));
        (uint256 eth, uint256 bold) = (alice.balance, MockBoldOz(BOLD).balanceOf(alice));
        assertGt(eth, 0, "recipient already holds ETH");
        assertGt(bold, 0, "recipient already holds BOLD");

        bridge.withdrawWithProof(ethPeriod, ethWithdrawal, ethProof);
        assertEq(alice.balance, eth + ETH_AMOUNT, "ETH paid out");
        assertEq(bridge.lockedOf(0), locked - ETH_AMOUNT, "ETH locked");
        assertEq(bridge.lockedOf(1), lockedBold, "BOLD still locked");
        assertTrue(bridge.isRedeemed(ethWithdrawal.wdId), "marked");
        assertFalse(bridge.isRedeemed(boldWithdrawal.wdId), "the other is not");

        bridge.withdrawWithProof(boldPeriod, boldWithdrawal, boldProof);
        assertEq(MockBoldOz(BOLD).balanceOf(alice), bold + BOLD_AMOUNT, "BOLD paid out");
        assertEq(bridge.lockedOf(1), lockedBold - BOLD_AMOUNT, "BOLD locked");
    }
}

/// @title BenchmarkGasV1_3StepVMRootTest
/// @notice One re-run step: `KnomosisStepVMRoot.executeStepToRootMulti`,
///         the call `KnomosisRefuter` makes for each admitted action of a
///         disputed segment.
///
/// @dev    Not a v1.3 bridge operation, and here for a reason the rest
///         of the suite makes obvious by contrast: every other L1
///         operation a deployment pays for is measured, and the one
///         whose cost is dominated by calldata and the Merkle walk
///         was not.  That is the operation a challenger and a
///         defender each pay to settle a game, so it is the one whose
///         calldata and hashing budget an operator most needs, and the
///         one any change to the state tree must be measured against.
///
///         Two probes rather than one, because the cost is not a single
///         number: `transfer` opens seven DISTINCT cells, while
///         `selfTransfer` names the same balance cell twice and the
///         frontier dedups it to six — the shape the multiproof helps
///         most and the retired chained fold helped not at all.
///         Measuring only the first would report an average that
///         neither case has.
///
///         The inputs are the committed `multiProofGoldens` corpus,
///         loaded through the SAME harness the cross-check suite uses
///         (`StepVMRootProbeHarness`), so the measured call and the
///         verified call cannot drift apart.  The corpus is a keccak
///         artifact by construction, so the scenario is as fixed as a
///         constant while staying a single source of truth.
contract BenchmarkGasV1_3StepVMRootTest is BenchmarkGasV1_3Base, StepVMRootProbeHarness {
    /// @dev The subject.  Deployed, not linked, so the calldata
    ///      boundary the benchmark measures is the real one.
    KnomosisStepVMRoot internal vmRoot;

    /// @dev The corpus, read once.
    string internal raw;
    /// @dev The seven-distinct-cell probe (`transfer`).
    string internal multiDistinctBase;
    /// @dev The duplicate-cell probe (`transfer` with sender ==
    ///      receiver), whose frontier dedups to six cells.
    string internal multiDuplicateBase;

    function setUp() public {
        vmRoot = new KnomosisStepVMRoot(new KnomosisStepLaws(), new KnomosisLawGate());
        raw = readFixture(STEP_VM_FIXTURE);
        _requireKeccakLinked(raw, ".isKeccak256Linked");
        multiDistinctBase = findMultiProbeBase(raw, "transfer");
        multiDuplicateBase = findMultiProbeBase(raw, "selfTransfer");
    }

    /// @notice `executeStepToRootMulti` over a step that writes distinct
    ///         cells, which is the majority case.
    function test_gas_executeStepToRootMulti_distinctCells() public {
        _bench(
            "executeStepToRootMulti_distinctCells",
            address(this),
            address(vmRoot),
            0,
            encodeMultiProbeCall(loadProbeInput(raw, multiDistinctBase)),
            true
        );
    }

    /// @notice `executeStepToRootMulti` over the duplicate-cell step.
    ///
    /// @dev    The shape the dedup exists for: the cell appears once.
    function test_gas_executeStepToRootMulti_duplicateCell() public {
        _bench(
            "executeStepToRootMulti_duplicateCell",
            address(this),
            address(vmRoot),
            0,
            encodeMultiProbeCall(loadProbeInput(raw, multiDuplicateBase)),
            true
        );
    }

    /// @notice Pins both benchmarked scenarios: each reaches Lean's
    ///         published post-root, that root is not the pre-root, and
    ///         the two probes have the shapes their names claim.
    ///
    /// @dev    Discipline point (4) of this file's header: a benchmark
    ///         whose effects are unpinned measures whatever `setUp`
    ///         happens to stage.
    function test_sanity_stepVMRootMultiScenarioAssumptions() public view {
        StepWrites.OpenedCell[] memory distinct =
            loadOpenedCells(raw, multiDistinctBase);
        StepWrites.OpenedCell[] memory duplicate =
            loadOpenedCells(raw, multiDuplicateBase);

        // The write set is four cells in both probes; the frontier adds
        // the three cells every step reads and removes the alias.
        assertEq(distinct.length, 7, "transfer's frontier is seven cells");
        assertEq(duplicate.length, 6, "selfTransfer's frontier dedups to six");

        assertEq(
            _runMulti(multiDistinctBase, distinct),
            probePostRoot(raw, multiDistinctBase),
            "the distinct-cell multiproof reaches Lean's post-root"
        );
        assertEq(
            _runMulti(multiDuplicateBase, duplicate),
            probePostRoot(raw, multiDuplicateBase),
            "the duplicate-cell multiproof reaches Lean's post-root"
        );
        // The duplicate probe's frontier is strictly smaller than its
        // write set, which is the dedup being exercised rather than
        // assumed: a corpus regeneration that changed `selfTransfer`'s
        // aliasing would silently turn the duplicate benchmark into a
        // second distinct-cell one.
        assertLt(
            duplicate.length,
            distinct.length,
            "the duplicate probe must dedup to a smaller frontier"
        );
        assertTrue(
            probePostRoot(raw, multiDistinctBase) != probePreRoot(raw, multiDistinctBase),
            "the distinct-cell fold moves the root"
        );
        assertTrue(
            probePostRoot(raw, multiDuplicateBase) != probePreRoot(raw, multiDuplicateBase),
            "the duplicate-cell fold moves the root"
        );
    }

    /// @dev Run a multiproof probe and return the root it reaches.
    function _runMulti(
        string memory base,
        StepWrites.OpenedCell[] memory cells
    ) private view returns (bytes32 root) {
        ProbeInput memory input = loadProbeInput(raw, base);
        input.cells = cells;
        (bool ok, bytes memory out) =
            address(vmRoot).staticcall(encodeMultiProbeCall(input));
        assertTrue(ok, "multiproof probe reverted");
        root = abi.decode(out, (bytes32));
    }

}

/// @title BenchmarkGasV1_3InboxTest
/// @notice `KnomosisInbox.post` of one full blob: what a sequencer pays to
///         publish 1,024 slots of actions, beside the blob itself.  The
///         inbox writes one word, over the posting of an earlier lap, so
///         this is the cost of every turn after the first lap.
/// forge-config: default.isolate = false
contract BenchmarkGasV1_3InboxTest is
    BenchmarkGasV1_3Base,
    L1Blocks,
    IKnomosisClaimChain,
    ISequencerSeats
{
    /// @dev Turns the inbox remembers before it writes over the first.
    uint256 internal constant LAP = 176 * 60;
    uint256 internal constant SLOTS = 1024;
    address internal constant SEQUENCER = address(0xACE);

    KnomosisInbox internal inbox;
    uint256 public marker;
    uint256 public constant closed = 0;

    function setUp() public {
        inbox = new KnomosisInbox(this, this, address(0));
        _reach(60);
        _withBlob();
        vm.prank(SEQUENCER);
        inbox.post(60, SLOTS);
        inbox.enqueue(_transfer(), 100);
        inbox.relay(SLOTS, 100);
        marker = 51;
        _reach(60 + LAP);
    }

    function paused(uint256) external pure returns (bool) {
        return false;
    }

    function confirmedStateRoot(uint256) external pure returns (bytes32) {
        return 0;
    }

    function lastStateRoot() external pure returns (bytes32) {
        return 0;
    }

    function holder(uint256, uint256) external pure returns (address) {
        return SEQUENCER;
    }

    /// @dev Draw for the period of `turn`, then enter that turn.
    function _reach(uint256 turn) internal {
        vm.roll(inbox.START() + turn * 30 - 1000);
        _drawNow(inbox, 2);
        vm.roll(inbox.START() + turn * 30 + 1);
    }

    /// @dev Give the next transaction one blob, by a hash L1 would take.
    function _withBlob() internal {
        bytes32[] memory blobs = new bytes32[](1);
        blobs[0] = bytes32((uint256(keccak256("blob")) >> 8) | (1 << 248));
        vm.blobhashes(blobs);
    }

    /// @dev Isolated mode gives a transaction with blobs no blob gas price to
    ///      pay with, so it cannot run one.  Add what a transaction costs by
    ///      itself; the call earns no refund.
    function test_gas_inboxPost_fullBlob() public {
        bytes memory data = abi.encodeCall(KnomosisInbox.post, (60 + LAP, SLOTS));
        _withBlob();
        vm.prank(SEQUENCER);
        (bool ok,) = address(inbox).call(data);
        Vm.Gas memory gas = vm.lastCallGas();
        assertTrue(ok);
        assertEq(gas.gasRefunded, 0, "no refund");
        vm.snapshotValue(
            SNAP_GROUP, "inboxPost_fullBlob", 21_000 + _calldataGas(data) + gas.gasTotalUsed
        );
        vm.snapshotValue(SNAP_GROUP, "inboxPost_fullBlob.calldata_gas", _calldataGas(data));
    }

    /// @dev A transfer in its short form.
    function _transfer() internal pure returns (bytes memory) {
        return hex"0000021027021127080000b2d3595bf006";
    }

    /// @notice One queued transfer by somebody who has an account, over an
    ///         entry of an earlier lap.  The fee comes on top.
    function test_gas_inboxEnqueue_transfer() public {
        vm.roll(inbox.START() + (60 + LAP) * 30 + 1);
        bytes memory data = abi.encodeCall(KnomosisInbox.enqueue, (_transfer(), 100 + LAP));
        (bool ok,) = address(inbox).call(data);
        Vm.Gas memory gas = vm.lastCallGas();
        assertTrue(ok);
        assertEq(gas.gasRefunded, 0, "no refund");
        vm.snapshotValue(
            SNAP_GROUP, "inboxEnqueue_transfer", 21_000 + _calldataGas(data) + gas.gasTotalUsed
        );
        vm.snapshotValue(SNAP_GROUP, "inboxEnqueue_transfer.calldata_gas", _calldataGas(data));
    }

    /// @notice One relayed blob, over a batch of an earlier lap.  The fee for
    ///         its place comes on top.
    function test_gas_inboxRelay_fullBlob() public {
        vm.roll(inbox.START() + (60 + LAP) * 30 + 1);
        bytes memory data = abi.encodeCall(KnomosisInbox.relay, (SLOTS, 100 + LAP));
        _withBlob();
        (bool ok,) = address(inbox).call(data);
        Vm.Gas memory gas = vm.lastCallGas();
        assertTrue(ok);
        assertEq(gas.gasRefunded, 0, "no refund");
        vm.snapshotValue(
            SNAP_GROUP, "inboxRelay_fullBlob", 21_000 + _calldataGas(data) + gas.gasTotalUsed
        );
        vm.snapshotValue(SNAP_GROUP, "inboxRelay_fullBlob.calldata_gas", _calldataGas(data));
    }

    function test_sanity_inboxScenarioAssumptions() public {
        _withBlob();
        vm.prank(SEQUENCER);
        inbox.post(60 + LAP, SLOTS);
        assertEq(inbox.slots(60 + LAP), SLOTS, "a full blob");
    }
}

/// @title BenchmarkGasV1_3ClaimTest
/// @notice What a claimant pays for a period: the claim, or one that joins
///         somebody else's, and settling it a week later.  Both write over
///         the records of an earlier lap.
/// forge-config: default.isolate = false
contract BenchmarkGasV1_3ClaimTest is BenchmarkGasV1_3Base, InboxTestBase {
    uint256 internal constant LAP = 176;
    bytes32 internal constant ROOT = bytes32(uint256(2) << 248 | 77);

    uint256[2] internal bonds;

    function setUp() public override {
        super.setUp();
        vm.deal(even, 10 * BOND);
        vm.startPrank(even);
        bonds = [chain.lockBond{value: BOND}(), chain.lockBond{value: BOND}()];
        vm.stopPrank();
        _drawFor(1);
        _post(60, 1024);
        _settleEmpty(1);
        _goto(_closes(1));
        KnomosisClaimChain.Claim memory k = _claim(1);
        _call(_join(k));
        _goto(k.since + 7 * DAY);
        _call(_settling(k));
        // The next lap.
        _settleAndDraw(1 + LAP);
        _post(60 * (1 + LAP), 1024);
        _settleEmpty(1 + LAP);
        _goto(_closes(1 + LAP));
    }

    function _closes(uint256 period) private pure returns (uint256) {
        return (period + 1) * PERIOD + 25;
    }

    function _claiming(uint256 period) private returns (bytes memory) {
        vm.blobhashes(_blobs(99, 1));
        uint256 seen = block.number - 1;
        return abi.encodeCall(chain.claim, (bonds[0], period, ROOT, seen, blockhash(seen), true));
    }

    function _claim(uint256 period) private returns (KnomosisClaimChain.Claim memory) {
        _call(_claiming(period));
        uint256 made = block.number - start;
        return KnomosisClaimChain.Claim(bonds[0], period, ROOT, _blobs(99, 1), made, made, vm.getBlockTimestamp());
    }

    function _join(KnomosisClaimChain.Claim memory k) private view returns (bytes memory) {
        uint256 seen = block.number - 1;
        return abi.encodeCall(chain.join, (bonds[1], ROOT, k, seen, blockhash(seen)));
    }

    /// With an opening that the precompile accepts.
    function _settling(KnomosisClaimChain.Claim memory k) private returns (bytes memory) {
        vm.mockCall(address(0x0a), bytes(""), abi.encode(uint256(4096), _fieldOrder()));
        bytes memory opening = abi.encodePacked(ROOT, k.blobs[0], new bytes(64));
        return abi.encodeCall(chain.settle, (k, opening, new uint256[](0)));
    }

    function _call(bytes memory data) private {
        vm.prank(even);
        (bool ok,) = address(chain).call(data);
        assertTrue(ok);
    }

    /// @dev As in `BenchmarkGasV1_3InboxTest`.  `more` is what a mock leaves
    ///      out.
    function _measure(string memory name, bytes memory data, uint256 more) private {
        _call(data);
        Vm.Gas memory gas = vm.lastCallGas();
        assertEq(gas.gasRefunded, 0, "no refund");
        uint256 calldataGas = _calldataGas(data);
        vm.snapshotValue(SNAP_GROUP, name, 21_000 + calldataGas + gas.gasTotalUsed + more);
        vm.snapshotValue(SNAP_GROUP, string.concat(name, ".calldata_gas"), calldataGas);
    }

    function test_gas_claim() public {
        _measure("claim_oneBlob", _claiming(1 + LAP), 0);
    }

    function test_gas_claimJoin() public {
        KnomosisClaimChain.Claim memory k = _claim(1 + LAP);
        _measure("claim_join", _join(k), 0);
    }

    function test_gas_claimSettle() public {
        KnomosisClaimChain.Claim memory k = _claim(1 + LAP);
        _goto(k.since + 7 * DAY);
        // The point evaluation precompile costs 50,000 (EIP-4844).
        _measure("claim_settle", _settling(k), 50_000);
    }
}

/// @title BenchmarkGasV1_3RefutationTest
/// @notice The dearest refutations of `DearRefutations.t.sol`: a segment of
///         swap orders, and one order in a state where nothing more can be
///         ground (remediation plan DG.7).
/// forge-config: default.isolate = false
contract BenchmarkGasV1_3RefutationTest is BenchmarkGasV1_3Base, RefutationMeter {
    function setUp() public override {
        super.setUp();
    }

    function _case(string memory name) private view returns (SegmentCase memory) {
        string memory json = vm.readFile("test/CrossCheck/fixtures/dear_segments.json");
        return abi.decode(vm.parseJsonBytes(json, name), (SegmentCase));
    }

    function test_gas_refute_dearest() public {
        (, bytes memory data) = _refute(_case(".dearest"), SNAP_GROUP, "refute_dearest");
        vm.snapshotValue(SNAP_GROUP, "refute_dearest.calldata_gas", _calldataGas(data));
    }

    function test_gas_advance_deepestOrder() public {
        (, bytes memory data) =
            _advance(_case(".deepestOrder"), 1, SNAP_GROUP, "advance_deepestOrder");
        vm.snapshotValue(SNAP_GROUP, "advance_deepestOrder.calldata_gas", _calldataGas(data));
    }
}
