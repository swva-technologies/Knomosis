// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {IActionSource} from "src/interfaces/IActionSource.sol";
import {BlobActionSource} from "src/contracts/BlobActionSource.sol";
import {CellOpening} from "src/lib/CellOpening.sol";
import {CrossCheckFramework} from "./CrossCheck/Framework.t.sol";

/// @title CalldataActionSource
/// @notice The simplest source: the opening is the whole data.
contract CalldataActionSource is IActionSource {
    function slots(bytes32 content, uint256 first, uint256 count, bytes calldata opening)
        external
        pure
        returns (bytes32[] memory elements)
    {
        uint256 held = opening.length / 128;
        if (
            keccak256(opening) != content || opening.length % 128 != 0 || count == 0
                || first >= held || count > held - first
        ) revert BadOpening();
        elements = new bytes32[](4 * count);
        for (uint256 i = 0; i < elements.length; ++i) {
            uint256 from = 128 * first + 32 * i;
            elements[i] = bytes32(opening[from:from + 32]);
        }
    }
}

/// @title BlobActionSourceTest
/// @notice Openings that `knomosis-blob` made with a KZG library, on the
///         EVM's own precompiles
///         (`runtime/knomosis-blob/tests/cell_openings.rs`).
contract BlobActionSourceTest is CrossCheckFramework {
    string internal constant FIXTURE = "test/CrossCheck/fixtures/blob_cells.json";

    struct Case {
        string name;
        bytes32 hash;
        uint256 firstCell;
        uint256 cells;
        bytes opening;
    }

    BlobActionSource internal source;
    Case[] internal cases;

    function setUp() public {
        string memory json = vm.readFile(FIXTURE);
        assertEq(vm.parseJsonString(json, ".identifier"), "knomosis-blob/cells/v1");
        source = new BlobActionSource();
        for (uint256 i = 0; vm.keyExistsJson(json, _key(i, "")); ++i) {
            cases.push(
                Case({
                    name: vm.parseJsonString(json, _key(i, ".name")),
                    hash: vm.parseJsonBytes32(json, _key(i, ".versionedHash")),
                    firstCell: vm.parseJsonUint(json, _key(i, ".firstCell")),
                    cells: vm.parseJsonUint(json, _key(i, ".cells")),
                    opening: vm.parseJsonBytes(json, _key(i, ".opening"))
                })
            );
        }
        assertGe(cases.length, 12, "cases");
    }

    function _key(uint256 i, string memory field) internal pure returns (string memory) {
        return string.concat(".cases[", vm.toString(i), "]", field);
    }

    /// The element of an opening, counted from its first cell.
    function _element(Case memory c, uint256 i) internal pure returns (bytes32 out) {
        bytes memory opening = c.opening;
        uint256 from = CellOpening.elementsOffset(c.cells) + 32 * i;
        assembly ("memory-safe") {
            out := mload(add(add(opening, 32), from))
        }
    }

    /// Slots `first` to `first + count` of the blob are those of the case.
    function _check(
        Case memory c,
        IActionSource from,
        bytes32 content,
        uint256 base,
        uint256 first,
        uint256 count,
        bytes memory opening
    ) internal view {
        bytes32[] memory got = from.slots(content, base + first, count, opening);
        assertEq(got.length, 4 * count, c.name);
        for (uint256 i = 0; i < got.length; ++i) {
            assertEq(got[i], _element(c, 4 * first + i), c.name);
        }
    }

    /// Every opening shows its whole range, and a run that starts and ends
    /// inside its cells.
    function test_openings_of_a_kzg_library_verify() public view {
        for (uint256 i = 0; i < cases.length; ++i) {
            Case memory c = cases[i];
            uint256 slots = 16 * c.cells;
            _check(c, source, c.hash, 16 * c.firstCell, 0, slots, c.opening);
            _check(c, source, c.hash, 16 * c.firstCell, 3, slots - 5, c.opening);
        }
    }

    /// The two sources agree on the same data.
    function test_sources_agree() public {
        CalldataActionSource plain = new CalldataActionSource();
        Case memory c = cases[1];
        bytes memory data = new bytes(2048 * c.cells);
        for (uint256 i = 0; i < 64 * c.cells; ++i) {
            bytes32 element = _element(c, i);
            assembly ("memory-safe") {
                mstore(add(add(data, 32), mul(32, i)), element)
            }
        }
        assertEq(c.firstCell, 0);
        _check(c, source, c.hash, 0, 7, 17, c.opening);
        _check(c, plain, keccak256(data), 0, 7, 17, data);
        _refused(plain, keccak256(data), 31, 2, data);
        _refused(plain, keccak256(data), 0, 0, data);
        _refused(plain, bytes32(0), 0, 1, data);
    }

    function _refused(
        IActionSource from,
        bytes32 content,
        uint256 first,
        uint256 count,
        bytes memory opening
    ) internal {
        vm.expectRevert(IActionSource.BadOpening.selector);
        from.slots(content, first, count, opening);
    }

    function _refused(Case memory c, uint256 first, uint256 count, bytes memory opening) internal {
        _refused(source, c.hash, first, count, opening);
    }

    /// The same bytes for another place, another blob, or past the end.
    function test_wrong_place_is_refused() public {
        Case memory c = cases[3];
        assertEq(c.firstCell, 62);
        _refused(c, 0, 32, c.opening);
        _refused(c, 16 * 61, 32, c.opening);
        _refused(c, 16 * 62, 16, c.opening);
        _refused(c, 16 * 62, 0, c.opening);
        _refused(c, 16 * 62, 33, c.opening);
        _refused(c, 16 * 63, 17, c.opening);
        _refused(c, 1024, 1, c.opening);
        _refused(c, type(uint256).max, 2, c.opening);
        _refused(c, 1, type(uint256).max, c.opening);
        _refused(source, cases[6].hash, 16 * 62, 32, c.opening);
        // An opening of zeros is right for a blob of zeros anywhere.
        Case memory zero = cases[7];
        _check(zero, source, zero.hash, 0, 0, 32, zero.opening);
    }

    /// A cell past the data, with the length its opening would have.
    function test_extension_cells_are_refused() public {
        Case memory c = cases[7];
        _refused(c, 1024, 32, c.opening);
        _refused(c, 1023, 32, c.opening);
    }

    /// Bytes missing or left over.
    function test_wrong_length_is_refused() public {
        Case memory c = cases[0];
        _refused(c, 0, 1, bytes.concat(c.opening, hex"00"));
        _refused(c, 0, 1, "");
        bytes memory short = c.opening;
        assembly ("memory-safe") {
            mstore(short, sub(mload(short), 1))
        }
        _refused(c, 0, 1, short);
    }

    /// Any one bit of an opening matters: point, sign, proof or element.
    function testFuzz_a_changed_bit_is_refused(uint256 which, uint256 bit) public {
        Case memory c = cases[bound(which, 0, cases.length - 1)];
        bit = bound(bit, 0, 8 * c.opening.length - 1);
        // forge-lint: disable-next-line(incorrect-shift)
        c.opening[bit / 8] ^= bytes1(uint8(1 << (bit % 8)));
        _refused(c, 16 * c.firstCell, 16 * c.cells, c.opening);
    }

    /// The same over the points alone, which a random bit seldom hits.
    function testFuzz_a_changed_point_is_refused(uint256 which, uint256 bit) public {
        Case memory c = cases[bound(which, 0, cases.length - 1)];
        bit = bound(bit, 0, 8 * CellOpening.elementsOffset(c.cells) - 1);
        // forge-lint: disable-next-line(incorrect-shift)
        c.opening[bit / 8] ^= bytes1(uint8(1 << (bit % 8)));
        _refused(c, 16 * c.firstCell, 16 * c.cells, c.opening);
    }

    /// Two cells wrong by amounts that cancel in an unweighted sum.
    function test_errors_do_not_cancel() public {
        Case memory c = cases[8];
        uint256 from = CellOpening.elementsOffset(2);
        assertEq(uint8(c.opening[from + 31]), 9);
        for (uint256 i = 0; i < 64; ++i) {
            c.opening[from + 32 * i + 31] = bytes1(uint8(10));
            c.opening[from + 2048 + 32 * i + 31] = bytes1(uint8(8));
        }
        _refused(c, 0, 32, c.opening);
    }

    /// An element with the scalar order added is the same number, written
    /// in a way no blob holds.
    function test_an_element_above_the_order_is_refused() public {
        Case memory c = cases[8];
        uint256 from = CellOpening.elementsOffset(2);
        bytes32 raised = bytes32(
            uint256(9) + 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
        );
        for (uint256 i = 0; i < 32; ++i) {
            c.opening[from + i] = raised[i];
        }
        _refused(c, 0, 32, c.opening);
    }

    /// The setup's points are the library's.
    function test_setup_is_ethereums() public view {
        string memory json = vm.readFile(FIXTURE);
        bytes memory points = vm.parseJsonBytes(json, ".setup");
        assertEq(points.length, 64 * 128);
        assertEq(source.KZG_SETUP().code, bytes.concat(hex"00", points));
    }

    /// What a dispute opens, and what the plan compares it with.
    function test_gas_of_openings() public {
        for (uint256 i = 0; i < 6; ++i) {
            Case memory c = cases[i];
            uint256 before = gasleft();
            source.slots(c.hash, 16 * c.firstCell, 16 * c.cells, c.opening);
            uint256 used = before - gasleft();
            emit log_named_uint(string.concat("cells ", vm.toString(c.cells)), used);
            assertLt(used, 620_000 + 100_000 * c.cells, "dearer than measured in the design note");
        }
    }
}
