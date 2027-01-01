// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.39;

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {BoldTestSupport} from "test/utils/BoldTestSupport.sol";
import {expectDeposit} from "test/utils/ExpectDeposit.sol";
import {FeeSplitMath} from "test/utils/FeeSplitMath.sol";
import {CrossCheckFramework} from "./Framework.t.sol";
import {boldArgs} from "../utils/BridgeArgs.sol";

/// @title DepositFeeSplitCrossCheck
/// @notice Solidity-side consumer of `deposit_fee_split.json`, which the
///         Lean suite `crosscheck-deposit-fee-split` writes: the split
///         of a fee deposit.
contract DepositFeeSplitCrossCheck is CrossCheckFramework, BoldTestSupport {
    string internal constant FIXTURE_NAME = "deposit_fee_split.json";

    /// @dev A bridge seeds the swap pool only with BOLD enabled, and its
    ///      constructor reads the token's symbol.
    function setUp() public {
        _etchBold();
    }

    /// @notice One corpus entry.
    struct Entry {
        uint256 msgValue;
        uint256 feeBps;
        uint256 seedRatio;
        uint256 userAmount;
        uint256 poolAmount;
        uint256 ammSeedAmount;
    }

    function _load(string memory raw, string memory base) internal pure returns (Entry memory e) {
        e.msgValue = uint256(vm.parseJsonBytes32(raw, string.concat(base, ".msgValue")));
        e.feeBps = vm.parseJsonUint(raw, string.concat(base, ".chosenFeeBps"));
        e.seedRatio = vm.parseJsonUint(raw, string.concat(base, ".ammSeedRatioBps"));
        e.userAmount = uint256(vm.parseJsonBytes32(raw, string.concat(base, ".userAmount")));
        e.poolAmount = uint256(vm.parseJsonBytes32(raw, string.concat(base, ".poolAmount")));
        e.ammSeedAmount =
            uint256(vm.parseJsonBytes32(raw, string.concat(base, ".ammSeedAmount")));
    }

    /// @notice Every entry's split, against the reference.  Most entries
    ///         must seed the swap pool.
    function test_split_matches_lean() public {
        string memory raw = readFixture(FIXTURE_NAME);
        uint256 n = vm.parseJsonUint(raw, ".header.count");
        uint256 seeded;
        for (uint256 i = 0; i < n; i++) {
            string memory base = string.concat(".entries[", vm.toString(i), "]");
            beginEntry(vm.parseJsonString(raw, string.concat(base, ".category")));
            Entry memory e = _load(raw, base);
            checkLe(e.feeBps, 5000, "fee outside the bridge's cap");
            checkLe(e.seedRatio, 8000, "seed ratio outside the bridge's cap");

            (uint256 user, uint256 pool) = FeeSplitMath.split(e.msgValue, e.feeBps);
            (uint256 seed,) = FeeSplitMath.ammSeedSplit(pool, e.seedRatio);
            checkEq(user, e.userAmount, "userAmount");
            checkEq(pool, e.poolAmount, "poolAmount");
            checkEq(seed, e.ammSeedAmount, "ammSeedAmount");
            if (seed > 0) seeded++;
        }
        assertGe(seeded, n / 2, "the seed must be exercised");
    }

    /// @notice The live bridge splits every entry as Lean does, with no
    ///         reference in between.
    function test_live_bridge_matches_lean() public {
        string memory raw = readFixture(FIXTURE_NAME);
        uint256 n = vm.parseJsonUint(raw, ".header.count");
        for (uint256 i = 0; i < n; i++) {
            string memory base = string.concat(".entries[", vm.toString(i), "]");
            beginEntry(vm.parseJsonString(raw, string.concat(base, ".category")));
            Entry memory e = _load(raw, base);
            // A test may not use the gas of that many deployments.
            vm.pauseGasMetering();
            KnomosisBridge bridge = _deployBridge(uint16(e.seedRatio));
            vm.resumeGasMetering();
            vm.deal(address(this), e.msgValue);
            expectDeposit(
                bridge, address(this), 0, e.userAmount, e.poolAmount, e.ammSeedAmount
            );
            // casting to 'uint16' is safe because the test above bounds
            // both corpus columns below 2^16.
            // forge-lint: disable-next-line(unsafe-typecast)
            try bridge.depositETHWithFee{value: e.msgValue}(e.msgValue, uint16(e.feeBps)) {}
            catch (bytes memory err) {
                recordFailure(string.concat("depositETHWithFee reverted ", describeRevert(err)));
            }
        }
    }

    /// @notice A fresh bridge at the full fee range and `ammSeedRatioBps`.
    function _deployBridge(uint16 ammSeedRatioBps) internal returns (KnomosisBridge) {
        KnomosisBridge.ConstructorArgs memory args = boldArgs(BOLD);
        args.ammSeedRatioBps = ammSeedRatioBps;
        return new KnomosisBridge(args);
    }
}
