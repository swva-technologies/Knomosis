// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {ElementOpening} from "src/lib/ElementOpening.sol";
import {CrossCheckFramework} from "./CrossCheck/Framework.t.sol";

/// @notice Openings of single elements that `knomosis-blob` made with a KZG
///         library, on the EVM's own precompile
///         (`runtime/knomosis-blob/tests/cell_openings.rs`).
contract ElementOpeningTest is CrossCheckFramework {
    string internal constant FIXTURE = "test/CrossCheck/fixtures/blob_cells.json";

    struct Case {
        bytes32 hash;
        uint256 index;
        bytes32 element;
        bytes opening;
    }

    Case[] internal cases;

    function setUp() public {
        string memory json = vm.readFile(FIXTURE);
        for (uint256 i = 0; vm.keyExistsJson(json, _key(i, "")); ++i) {
            cases.push(
                Case({
                    hash: vm.parseJsonBytes32(json, _key(i, ".versionedHash")),
                    index: vm.parseJsonUint(json, _key(i, ".index")),
                    element: vm.parseJsonBytes32(json, _key(i, ".element")),
                    opening: vm.parseJsonBytes(json, _key(i, ".opening"))
                })
            );
        }
        assertEq(cases.length, 6, "cases");
    }

    function _key(uint256 i, string memory field) internal pure returns (string memory) {
        return string.concat(".elements[", vm.toString(i), "]", field);
    }

    /// The library reads calldata.  A precompile that refuses takes all the
    /// gas it gets, so it gets no more than it needs.
    function read(bytes32 hash, uint256 index, bytes calldata opening)
        external
        view
        returns (bytes32)
    {
        return ElementOpening.read(hash, index, opening);
    }

    function _refused(bytes32 hash, uint256 index, bytes memory opening) internal {
        vm.expectRevert(ElementOpening.BadElementOpening.selector);
        this.read{gas: 100_000}(hash, index, opening);
    }

    function test_every_opening_shows_its_element() public view {
        for (uint256 i = 0; i < cases.length; ++i) {
            Case memory c = cases[i];
            assertEq(this.read{gas: 100_000}(c.hash, c.index, c.opening), c.element);
        }
    }

    function testFuzz_a_changed_opening_is_refused(uint256 which, uint256 position, uint8 flip)
        public
    {
        Case memory c = cases[bound(which, 0, cases.length - 1)];
        vm.assume(flip != 0);
        position = bound(position, 0, c.opening.length - 1);
        c.opening[position] ^= bytes1(flip);
        _refused(c.hash, c.index, c.opening);
    }

    function test_another_place_or_blob_is_refused() public {
        Case memory c = cases[0];
        _refused(c.hash, c.index + 1, c.opening);
        _refused(cases[5].hash, c.index, c.opening);
        _refused(c.hash, c.index, abi.encodePacked(c.opening, uint8(0)));
        _refused(c.hash, c.index, "");
    }
}
