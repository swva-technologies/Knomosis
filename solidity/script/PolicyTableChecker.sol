// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity 0.8.36;

import {PolicyTableDecode} from "src/lib/PolicyTableDecode.sol";

/// @title PolicyTableChecker
/// @notice Gives `PolicyTableDecode` real calldata for the deploy-time
///         checking (a script may not call itself).  Instantiated in
///         simulation before any broadcast, never deployed on chain.
contract PolicyTableChecker {
    /// @notice Decode a canonical policy table and return its commitment
    ///         (`PolicyTableDecode.decodeAndHash`); reverts on anything
    ///         Lean's decoder refuses.
    function commitment(bytes calldata encoding) external pure returns (bytes32 c) {
        (, c) = PolicyTableDecode.decodeAndHash(encoding);
    }
}
