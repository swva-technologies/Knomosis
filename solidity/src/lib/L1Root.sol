// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

/// @title L1Root
/// @notice A state root as claims have it: its last byte first.  That byte is
///         0, 1 or 2, so the whole is a field element and fits in a blob.
///         Lean's `l1Root` and `wholeRoot`
///         (`LegalKernel/FaultProof/Refutation.lean`).
library L1Root {
    /// @dev The highest last byte of a state root, that of a node.
    uint256 private constant NODE = 2;

    /// @notice A state root as claims have it.
    function pack(bytes32 root) internal pure returns (bytes32) {
        return (root << 248) | (root >> 8);
    }

    /// @notice The state root that a claim has as `packed`.
    function whole(bytes32 packed) internal pure returns (bytes32) {
        return (packed << 8) | (packed >> 248);
    }

    /// @notice Whether `packed` can be one.
    function isPacked(bytes32 packed) internal pure returns (bool) {
        return uint256(packed) >> 248 <= NODE;
    }
}
