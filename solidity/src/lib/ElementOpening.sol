// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {BlobDomain} from "./BlobDomain.sol";

/// @title ElementOpening
/// @notice Proves one element of an EIP-4844 blob against the versioned hash
///         L1 recorded for the blob, with EIP-4844's precompile.
/// @dev    An opening is the element, the blob's commitment and the proof:
///         32, 48 and 48 bytes.  It costs about 50,000 gas, so this is for
///         claimed roots; `CellOpening` reads the slots.
library ElementOpening {
    /// @notice The opening does not show that element of that blob.
    error BadElementOpening();

    address private constant POINT_EVALUATION = address(0x0a);

    /// @notice The element at `index`, below 4,096, of the blob behind
    ///         `versionedHash`.
    function read(bytes32 versionedHash, uint256 index, bytes calldata opening)
        internal
        view
        returns (bytes32)
    {
        if (opening.length != 128) revert BadElementOpening();
        (bool ok, bytes memory out) = POINT_EVALUATION.staticcall(
            abi.encodePacked(versionedHash, BlobDomain.point(index), opening)
        );
        // A chain without the precompile would answer with nothing.
        if (!ok || out.length != 64) revert BadElementOpening();
        return bytes32(opening[:32]);
    }
}
