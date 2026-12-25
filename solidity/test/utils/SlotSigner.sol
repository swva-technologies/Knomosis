// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Test} from "forge-std/Test.sol";
import {SignInput} from "src/lib/SignInput.sol";
import {SlotReader} from "src/lib/SlotReader.sol";

/// @title SlotSigner
/// @notice Signs actions in the slots of a blob where Lean, which cannot,
///         left a mark.
abstract contract SlotSigner is Test {
    /// The field elements of some slots.
    function _elements(bytes memory data) internal pure returns (bytes32[] memory elements) {
        elements = new bytes32[](data.length / 32);
        for (uint256 i = 0; i < elements.length; ++i) {
            assembly ("memory-safe") {
                let word := mload(add(add(data, 32), mul(32, i)))
                mstore(add(add(elements, 32), mul(32, i)), word)
            }
        }
    }

    /// Sign the action that begins at a slot, in place.
    function _signSlot(bytes memory data, uint256 slot, uint256 secret, uint64 nonce, bytes32 id)
        internal
        view
    {
        SlotReader.Posted memory a = SlotReader.read(_elements(data), 4 * slot);
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(secret, this.digest(a, nonce, id));
        bytes memory signature = abi.encodePacked(r, s, v);
        // The signature follows the signer, a number after its length.
        uint256 from = 1 + uint8(data[128 * slot + 2]);
        for (uint256 i = 0; i < 65; ++i) data[128 * slot + _place(from + i)] = signature[i];
    }

    function digest(SlotReader.Posted calldata a, uint64 nonce, bytes32 id)
        external
        pure
        returns (bytes32)
    {
        return SignInput.signingDigest(
            a.kind, a.fields, a.signer, nonce, a.approval.limits, abi.encodePacked(id)
        );
    }

    /// Where a byte of an action stands among the bytes of its slots: a slot
    /// has a byte before its 123, and an element one before its 31.
    function _place(uint256 i) private pure returns (uint256) {
        uint256 inSlot = 1 + i % 123;
        return 128 * (i / 123) + 32 * (inSlot / 31) + 1 + inSlot % 31;
    }
}
