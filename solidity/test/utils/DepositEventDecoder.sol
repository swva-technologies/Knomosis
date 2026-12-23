// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

import {Vm} from "forge-std/Vm.sol";
import {FeeSplitMath} from "test/utils/FeeSplitMath.sol";

/// @title DepositEventDecoder
/// @notice The fee deposit's receipt as one type, and the one reader of
///         `DepositWithFeeInitiated`.
abstract contract DepositEventDecoder {
    /// @notice Every field of `DepositWithFeeInitiated`, in its order.
    struct DepositReceipt {
        address sender;
        uint256 userAmount;
        uint256 poolAmount;
        uint256 ammSeedAmount;
        uint64 nonce;
        bytes32 receiptHash;
    }

    /// @notice The first fee deposit in `logs`.
    ///
    /// @dev    Reverts when there is none, because every caller has just
    ///         made a deposit it expects to have succeeded: a zero struct
    ///         would let a skipped deposit read as an all-zero split.
    ///         The signature is a string because the event is not
    ///         reachable through the contract type; a drifted one matches
    ///         nothing and fails every suite at once.
    function _findDepositReceipt(Vm.Log[] memory logs)
        internal
        pure
        returns (DepositReceipt memory r)
    {
        bytes32 sig = keccak256(
            "DepositWithFeeInitiated(address,uint256,uint256,uint256,uint64,bytes32)"
        );
        for (uint256 i = 0; i < logs.length; i++) {
            if (logs[i].topics.length == 2 && logs[i].topics[0] == sig) {
                r.sender = address(uint160(uint256(logs[i].topics[1])));
                (r.userAmount, r.poolAmount, r.ammSeedAmount, r.nonce, r.receiptHash) =
                    abi.decode(logs[i].data, (uint256, uint256, uint256, uint64, bytes32));
                return r;
            }
        }
        revert("DepositWithFeeInitiated not found");
    }

    /// @notice The hash `r` ought to carry on deployment `deploymentId`.
    function _receiptHashOf(bytes32 deploymentId, DepositReceipt memory r)
        internal
        pure
        returns (bytes32)
    {
        return FeeSplitMath.receiptHash(
            deploymentId, r.sender, r.userAmount, r.poolAmount, r.ammSeedAmount, r.nonce
        );
    }
}
