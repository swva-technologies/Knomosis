// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {IActionSource} from "../interfaces/IActionSource.sol";
import {CellOpening} from "../lib/CellOpening.sol";
import {KzgSetup} from "../lib/KzgSetup.sol";

/// @title BlobActionSource
/// @notice Reads slots out of an EIP-4844 blob from the versioned hash that
///         L1 recorded, by opening the cells that hold them
///         (`docs/planning/blob_da_design.md` §7.1).
/// @dev    No owner, no storage, no way to change it.
contract BlobActionSource is IActionSource {
    /// @notice Slots in a blob, and in a cell.
    uint256 public constant SLOTS_PER_BLOB = 1024;
    uint256 private constant SLOTS_PER_CELL = 16;

    uint256 private constant ELEMENTS_PER_SLOT = 4;

    /// @notice The contract whose code is the trusted setup's G1 points.
    address public immutable KZG_SETUP;

    constructor() {
        KZG_SETUP = address(new KzgSetup());
    }

    /// @inheritdoc IActionSource
    /// @dev `opening` is that of `CellOpening`, for exactly the cells that
    ///      hold the slots.
    function slots(bytes32 content, uint256 first, uint256 count, bytes calldata opening)
        external
        view
        returns (bytes32[] memory elements)
    {
        if (count == 0 || first >= SLOTS_PER_BLOB || count > SLOTS_PER_BLOB - first) {
            revert BadOpening();
        }
        uint256 firstCell = first / SLOTS_PER_CELL;
        uint256 cells = (first + count - 1) / SLOTS_PER_CELL - firstCell + 1;
        if (!CellOpening.verify(KZG_SETUP, content, firstCell, cells, opening)) {
            revert BadOpening();
        }

        elements = new bytes32[](ELEMENTS_PER_SLOT * count);
        uint256 from =
            CellOpening.elementsOffset(cells) + 32 * ELEMENTS_PER_SLOT * (first % SLOTS_PER_CELL);
        assembly ("memory-safe") {
            calldatacopy(add(elements, 32), add(opening.offset, from), shl(5, mload(elements)))
        }
    }
}
