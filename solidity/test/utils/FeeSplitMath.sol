// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

/// @title FeeSplitMath
/// @notice Reference implementation of the fee deposit's arithmetic and
///         receipt, independent of `KnomosisBridge`'s own.
///
/// @dev    `CrossCheck/DepositFeeSplit.t.sol` pins this reference to the
///         Lean generator's output and `BridgeFeeSplit.t.sol` pins the
///         live contract to this reference, so `contract == reference ==
///         Lean` without any file checking a formula against itself.
library FeeSplitMath {
    /// @notice Split `v` wei at `feeBps` basis points: the pool takes
    ///         `floor(v * feeBps / 10000)` and the user the rest.
    /// @dev    `feeBps` is a `uint256` so callers holding JSON values
    ///         need no narrowing cast.  It must not exceed 10000, which
    ///         the contract's own cap of 5000 guarantees.
    function split(uint256 v, uint256 feeBps)
        internal
        pure
        returns (uint256 userAmount, uint256 poolAmount)
    {
        poolAmount = (v * feeBps) / 10_000;
        userAmount = v - poolAmount;
    }

    /// @notice Split a pool fee at `ammSeedRatioBps`: the swap pool takes
    ///         `floor(poolAmount * ammSeedRatioBps / 10000)` and the gas
    ///         pool keeps the rest.
    function ammSeedSplit(uint256 poolAmount, uint256 ammSeedRatioBps)
        internal
        pure
        returns (uint256 ammSeedAmount, uint256 freePoolAmount)
    {
        // An out-of-range ratio would underflow `freePoolAmount`; fail
        // with a message rather than a bare arithmetic panic.
        require(ammSeedRatioBps <= 10_000, "FeeSplitMath: ammSeedRatioBps > 10000");
        ammSeedAmount = (poolAmount * ammSeedRatioBps) / 10_000;
        freePoolAmount = poolAmount - ammSeedAmount;
    }

    /// @notice Recompute the fee deposit's `receiptHash`, as
    ///         `KnomosisBridge._registerDepositWithFee` does.  The third
    ///         word is the ETH resource id: only ETH pays a fee.
    function receiptHash(
        bytes32 deploymentId,
        address sender,
        uint256 userAmount,
        uint256 poolAmount,
        uint256 ammSeedAmount,
        uint256 nonce
    ) internal pure returns (bytes32) {
        return keccak256(
            abi.encode(
                deploymentId, sender, uint256(0), userAmount, poolAmount, ammSeedAmount, nonce
            )
        );
    }
}
