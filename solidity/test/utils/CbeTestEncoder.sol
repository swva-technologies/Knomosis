// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
pragma solidity ^0.8.36;

import {CBEDecode} from "src/lib/CBEDecode.sol";

/// @title  CbeTestEncoder
/// @notice Test-side CBE byte builders, mirroring Lean's canonical
///         encoding.  Shared by every suite that hand-builds a blob the
///         production `CBEDecode` reader has to accept.
///
/// @dev    **Head widths are load-bearing.**  `_cbeUint` is the 9-byte
///         head (tag 0x00 + 8 LE) for identifiers, log indices, lengths
///         and budget-UNIT counts; `_cbeAmount` is the 33-byte head
///         (tag 0x06 + 32 LE) for value-carrying amounts.  Using the
///         wrong one shifts every following field, and the production
///         decoder rejects the tag rather than silently truncating.
abstract contract CbeTestEncoder {
    // Tags come from `CBEDecode`, not from hex literals.  Two dispute
    // suites had grown their own `_cbor*` encoder that did exactly this
    // — a fifth spelling of the CBE writer — and it was RIGHT about the
    // tags where this file was merely correct: a literal cannot follow
    // the decoder it has to agree with.  Consolidating took the better
    // half of each.

    // ------------------------------------------------------------------
    // CBE primitives (mirror Lean's canonical byte encoding)
    // ------------------------------------------------------------------

    /// @notice 8 little-endian bytes of a uint64 (the CBE uint head's
    ///         value form).
    function _leBytes8(uint64 v) internal pure returns (bytes memory out) {
        out = new bytes(8);
        for (uint256 i = 0; i < 8; i++) {
            // forge-lint: disable-next-line(unsafe-typecast)
            out[i] = bytes1(uint8(v >> (8 * i)));
        }
    }

    /// @notice 32 little-endian bytes of a uint256 (the CBE amount
    ///         head's value form).
    function _leBytes32(uint256 v) internal pure returns (bytes memory out) {
        out = new bytes(32);
        for (uint256 i = 0; i < 32; i++) {
            // forge-lint: disable-next-line(unsafe-typecast)
            out[i] = bytes1(uint8(v >> (8 * i)));
        }
    }

    /// @notice CBE uint: tag 0x00 + 8 LE value bytes.
    function _cbeUint(uint64 v) internal pure returns (bytes memory) {
        return bytes.concat(bytes1(CBEDecode.TAG_UINT), _leBytes8(v));
    }

    /// @notice CBE amount: tag 0x06 + 32 LE value bytes.  Value-carrying
    ///         fields only.  The width is the EVM word, so no value a
    ///         test can construct is one the head cannot carry — which
    ///         is the property finding C-3 turned on.
    function _cbeAmount(uint256 v) internal pure returns (bytes memory) {
        return bytes.concat(bytes1(CBEDecode.TAG_AMOUNT), _leBytes32(v));
    }

    /// @notice CBE byte string: tag 0x02 + 8 LE length + payload.
    function _cbeBytes(bytes memory payload) internal pure returns (bytes memory) {
        // Payloads here are tiny (<= 64 bytes); the uint64 cast cannot lose.
        // forge-lint: disable-next-line(unsafe-typecast)
        return bytes.concat(
            bytes1(CBEDecode.TAG_BYTES), _leBytes8(uint64(payload.length)), payload);
    }

    /// @notice CBE byte string wrapping a `bytes32` — the prevHash /
    ///         actionHash slot shape.
    function _cbeBytes32(bytes32 b) internal pure returns (bytes memory) {
        return _cbeBytes(abi.encodePacked(b));
    }

    /// @notice CBE array head: tag 0x04 + 8 LE count.
    function _cbeArrayHead(uint64 count) internal pure returns (bytes memory) {
        return bytes.concat(bytes1(CBEDecode.TAG_ARRAY), _leBytes8(count));
    }
}
