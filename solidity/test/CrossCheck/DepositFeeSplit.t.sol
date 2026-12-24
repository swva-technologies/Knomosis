// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {BoldTestSupport} from "test/utils/BoldTestSupport.sol";
import {DepositEventDecoder} from "test/utils/DepositEventDecoder.sol";
import {FeeSplitMath} from "test/utils/FeeSplitMath.sol";
import {CrossCheckFramework} from "./Framework.t.sol";
import {freeInbox} from "../utils/FreeInbox.sol";

/// @title DepositFeeSplitCrossCheck
/// @notice Solidity-side consumer of `deposit_fee_split.json`, which the
///         Lean suite `crosscheck-deposit-fee-split` writes: the split
///         of a fee deposit and the receipt that binds it.
///
/// @dev    The split and the receipt's preimage involve no hashing, so
///         they are checked in every binding mode; the receipt hash
///         itself needs a corpus written with keccak256 linked.
contract DepositFeeSplitCrossCheck is CrossCheckFramework, DepositEventDecoder, BoldTestSupport {
    string internal constant FIXTURE_NAME = "deposit_fee_split.json";

    /// @dev A bridge seeds the swap pool only with BOLD enabled, and its
    ///      constructor reads the token's symbol.
    function setUp() public {
        _etchBold();
    }

    /// @notice One corpus entry.
    struct Entry {
        bytes32 deploymentId;
        address sender;
        uint256 msgValue;
        uint256 feeBps;
        uint256 seedRatio;
        uint256 userAmount;
        uint256 poolAmount;
        uint256 ammSeedAmount;
        bytes receiptTail;
        bytes32 expectedHash;
    }

    function _load(string memory raw, string memory base) internal pure returns (Entry memory e) {
        e.deploymentId = vm.parseJsonBytes32(raw, string.concat(base, ".deploymentId"));
        e.sender = vm.parseJsonAddress(raw, string.concat(base, ".sender"));
        e.msgValue = uint256(vm.parseJsonBytes32(raw, string.concat(base, ".msgValue")));
        e.feeBps = vm.parseJsonUint(raw, string.concat(base, ".chosenFeeBps"));
        e.seedRatio = vm.parseJsonUint(raw, string.concat(base, ".ammSeedRatioBps"));
        e.userAmount = uint256(vm.parseJsonBytes32(raw, string.concat(base, ".userAmount")));
        e.poolAmount = uint256(vm.parseJsonBytes32(raw, string.concat(base, ".poolAmount")));
        e.ammSeedAmount =
            uint256(vm.parseJsonBytes32(raw, string.concat(base, ".ammSeedAmount")));
        e.receiptTail = vm.parseJsonBytes(raw, string.concat(base, ".receiptTail"));
        e.expectedHash = vm.parseJsonBytes32(raw, string.concat(base, ".expectedHash"));
    }

    /// @notice Every entry's split and receipt preimage, against the
    ///         reference.  Most entries must seed the swap pool, or the
    ///         seed's place in the receipt would go unchecked.
    function test_split_and_preimage_match_lean() public {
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

            (,,,,, uint256 nonce) = abi.decode(
                e.receiptTail, (address, uint256, uint256, uint256, uint256, uint256));
            checkLt(nonce, 1 << 64, "nonce wider than the bridge's counter");
            checkEq(
                abi.encode(e.sender, uint256(0), user, pool, seed, nonce),
                e.receiptTail,
                "receipt preimage"
            );
        }
        assertGe(seeded, n / 2, "the seed's place in the receipt must be exercised");
    }

    /// @notice Every entry's receipt hash.
    function test_receiptHash_matches_lean() public {
        string memory raw = readFixture(FIXTURE_NAME);
        _requireKeccakLinked(raw, ".header.isKeccak256Linked");
        uint256 n = vm.parseJsonUint(raw, ".header.count");
        for (uint256 i = 0; i < n; i++) {
            string memory base = string.concat(".entries[", vm.toString(i), "]");
            beginEntry(vm.parseJsonString(raw, string.concat(base, ".category")));
            Entry memory e = _load(raw, base);
            (,,,,, uint256 nonce) = abi.decode(
                e.receiptTail, (address, uint256, uint256, uint256, uint256, uint256));
            checkEq(
                FeeSplitMath.receiptHash(
                    e.deploymentId, e.sender, e.userAmount, e.poolAmount, e.ammSeedAmount, nonce),
                e.expectedHash,
                "receiptHash"
            );
        }
    }

    /// @notice The live bridge splits every entry as Lean does, with no
    ///         reference in between, and its receipt follows the recipe
    ///         over its own deployment id and counter.
    function test_live_bridge_matches_lean() public {
        string memory raw = readFixture(FIXTURE_NAME);
        uint256 n = vm.parseJsonUint(raw, ".header.count");
        for (uint256 i = 0; i < n; i++) {
            string memory base = string.concat(".entries[", vm.toString(i), "]");
            beginEntry(vm.parseJsonString(raw, string.concat(base, ".category")));
            Entry memory e = _load(raw, base);
            KnomosisBridge bridge = _deployBridge(uint16(e.seedRatio));
            vm.deal(e.sender, e.msgValue);
            vm.recordLogs();
            vm.prank(e.sender);
            // casting to 'uint16' is safe because the test above bounds
            // both corpus columns below 2^16.
            // forge-lint: disable-next-line(unsafe-typecast)
            try bridge.depositETHWithFee{value: e.msgValue}(e.msgValue, uint16(e.feeBps)) {}
            catch (bytes memory err) {
                recordFailure(string.concat("depositETHWithFee reverted ", describeRevert(err)));
                continue;
            }
            DepositReceipt memory r = _findDepositReceipt(vm.getRecordedLogs());
            checkEq(r.userAmount, e.userAmount, "live userAmount");
            checkEq(r.poolAmount, e.poolAmount, "live poolAmount");
            checkEq(r.ammSeedAmount, e.ammSeedAmount, "live ammSeedAmount");
            checkEq(r.receiptHash, _receiptHashOf(bridge.deploymentId(), r), "live receiptHash");
        }
    }

    /// @notice A fresh bridge at the full fee range and `ammSeedRatioBps`.
    function _deployBridge(uint16 ammSeedRatioBps) internal returns (KnomosisBridge) {
        return new KnomosisBridge(
            KnomosisBridge.ConstructorArgs({
                knomosisVersionTag: keccak256("knomosis-fee-split-crosscheck"),
                attestor: address(0xA11CE),
                disputeVerifier: address(0xDEAD),
                sequencerStake: address(0xBEEF),
                migration: address(0),
                disputeWindowBlocks: 100,
                maxRedemptionWindowBlocks: 50,
                maxAttestationStaleBlocks: 200,
                cooldownBlocks: 50,
                tvlCap: 2 ** 192,
                inbox: freeInbox(),
                minFeeBps: 0,
                maxFeeBps: 5000,
                boldTokenAddress: BOLD,
                boldTvlCap: 2 ** 192,
                boldCircuitBreaker: address(0xB12E6B6E),
                boldAdmin: address(0xAD814),
                enableLiquityAutoCircuitTrigger: false,
                ammSeedRatioBps: ammSeedRatioBps,
                ammDisasterRecovery: address(0xA33D6),
                erc20ResourceIds: new uint64[](0),
                erc20TokenAddrs: new address[](0)
            })
        );
    }
}
