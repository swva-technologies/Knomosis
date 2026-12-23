// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {SlotReader} from "src/lib/SlotReader.sol";
import {CrossCheckFramework} from "./Framework.t.sol";

/// @title SlotReaderCrossCheck
/// @notice Holds `SlotReader` to Lean's `headResult postedCodec` over the
///         windows `LegalKernel.Test.Bridge.CrossCheck.BlobSlots` writes:
///         every live kind, whole and spoiled.
contract SlotReaderCrossCheck is CrossCheckFramework {
    string internal constant FIXTURE = "test/CrossCheck/fixtures/slot_reads.json";

    /// The corpus schema this suite is written against.
    string internal constant IDENTIFIER = "knomosis-blob/slot-reads/v1";

    /// @dev The library behind an external call, so that it reads calldata
    ///      and a revert is seen.
    function read(bytes32[] calldata elements)
        external
        pure
        returns (SlotReader.Posted memory)
    {
        return SlotReader.read(elements);
    }

    /// Two bytes of length, then as many bytes.
    function _next(bytes memory corpus, uint256 pos)
        internal
        pure
        returns (bytes memory out, uint256 next)
    {
        uint256 size = uint256(uint8(corpus[pos])) * 256 + uint8(corpus[pos + 1]);
        out = _slice(corpus, pos + 2, size);
        next = pos + 2 + size;
    }

    function _slice(bytes memory data, uint256 from, uint256 size)
        internal
        pure
        returns (bytes memory out)
    {
        out = new bytes(size);
        for (uint256 i = 0; i < size; ++i) {
            out[i] = data[from + i];
        }
    }

    function _elements(bytes memory window) internal pure returns (bytes32[] memory elements) {
        assertEq(window.length % 32, 0, "whole elements");
        elements = new bytes32[](window.length / 32);
        for (uint256 i = 0; i < elements.length; ++i) {
            bytes32 element;
            assembly ("memory-safe") {
                element := mload(add(add(window, 32), mul(32, i)))
            }
            elements[i] = element;
        }
    }

    /// An action as the corpus writes it: signer, signature, and its CBE.
    function _asWritten(SlotReader.Posted memory p) internal pure returns (bytes memory) {
        if (!p.found) return "";
        return bytes.concat(
            _lowestFirst(p.signer), p.signature, hex"00", _lowestFirst(p.kind), p.fields
        );
    }

    function _lowestFirst(uint64 value) internal pure returns (bytes memory out) {
        out = new bytes(8);
        for (uint256 i = 0; i < 8; ++i) {
            // The low byte is the one wanted.
            // forge-lint: disable-next-line(unsafe-typecast)
            out[i] = bytes1(uint8(value >> (8 * i)));
        }
    }

    /// The library and Lean agree on every window.
    function test_reads_match_lean() public {
        string memory json = vm.readFile(FIXTURE);
        _requireIdentifier(json, ".identifier", IDENTIFIER);
        bytes memory corpus = vm.parseBytes(vm.parseJsonString(json, ".readsHex"));
        uint256 found;
        uint256 nothing;
        for (uint256 pos = 0; pos < corpus.length;) {
            bytes memory window;
            bytes memory expected;
            (window, pos) = _next(corpus, pos);
            (expected, pos) = _next(corpus, pos);
            SlotReader.Posted memory p = this.read(_elements(window));
            assertEq(
                _asWritten(p), expected, string.concat("window ", vm.toString(found + nothing))
            );
            if (p.found) ++found;
            else ++nothing;
        }
        assertGt(found, 0, "no window holds an action");
        assertGt(nothing, 0, "every window holds an action");
    }

    /// Any elements get an answer.
    function testFuzz_every_input_has_an_answer(bytes32[] calldata elements, uint8 slots)
        public
        view
    {
        bytes32[] memory claimed = elements;
        for (uint256 i = 0; i < claimed.length; ++i) {
            // Keep the elements canonical, so the reader goes past them.
            claimed[i] = claimed[i] >> (i % 4 == 0 ? 16 : 8);
        }
        if (claimed.length > 0) claimed[0] |= bytes32(uint256(slots % 12) << 240);
        this.read(claimed);
    }
}
