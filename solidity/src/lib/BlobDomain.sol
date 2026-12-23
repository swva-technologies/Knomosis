// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

/// @title BlobDomain
/// @notice The points at which the 4,096 elements of an EIP-4844 blob are
///         the values of its polynomial.
library BlobDomain {
    /// @dev Elements in a blob.
    uint256 internal constant ELEMENTS = 4096;

    /// @dev The order of the scalar field, and the 4,096th root of unity
    ///      that EIP-4844 uses.
    uint256 internal constant R =
        0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001;
    uint256 internal constant ROOT =
        0x564c0a11a0f704f4fc3e8acfe0f8245f0ad1347b378fbf96e206da11a5d36306;

    /// @dev The point of element `index`: the exponent is the index with its
    ///      12 bits reversed.
    function point(uint256 index) internal pure returns (uint256) {
        uint256 exponent = 0;
        for (uint256 bit = 0; bit < 12; ++bit) {
            exponent = (exponent << 1) | ((index >> bit) & 1);
        }
        return pow(ROOT, exponent);
    }

    function pow(uint256 base, uint256 exponent) internal pure returns (uint256 out) {
        out = 1;
        for (; exponent != 0; exponent >>= 1) {
            if (exponent & 1 == 1) out = mulmod(out, base, R);
            base = mulmod(base, base, R);
        }
    }
}
