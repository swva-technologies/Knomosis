// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Test} from "forge-std/Test.sol";

import {SmtMultiVerifier} from "src/lib/SmtMultiVerifier.sol";

import {StateTree} from "./utils/StateTree.sol";

/// @title SmtMultiVerifierTest
/// @notice The merged walk against a reference tree, and each refusal.
contract SmtMultiVerifierTest is Test, StateTree {
    /// @notice The walk behind a calldata boundary.
    function walk(
        SmtMultiVerifier.Cell[] calldata cells,
        SmtMultiVerifier.Proof calldata proof
    ) external pure returns (bytes32 preRoot, bytes32 postRoot) {
        return SmtMultiVerifier.roots(cells, proof);
    }

    /* ---------------------------------------------------------- */
    /* Agreement                                                  */
    /* ---------------------------------------------------------- */

    /// @dev Paths that share long prefixes as often as not, so merges,
    ///      node climbs and lone leaves happen at every depth.
    function _path(uint256 seed, uint256 i) private pure returns (uint256) {
        uint256 r = uint256(keccak256(abi.encode(seed, i)));
        if (i == 0 || r & 3 == 0) return uint256(keccak256(abi.encode(r)));
        return _path(seed, (r >> 8) % i) ^ (uint256(1) << ((r >> 16) & 255));
    }

    /// @notice **The walk reaches the reference tree's roots**, before
    ///         and after a write to every opened cell, live or absent.
    function testFuzz_the_walk_reaches_both_roots(uint256 seed) public {
        uint256 total = 1 + seed % 12;
        uint256 m = 1 + (seed >> 8) % (total < 8 ? total : 8);
        // Entry `i` is opened when `i < m`; its value is absent on a
        // side where its digest is zero.
        Entry[] memory opened = new Entry[](m);
        Entry[] memory pre = new Entry[](total);
        Entry[] memory post = new Entry[](total);
        SmtMultiVerifier.Cell[] memory cells = new SmtMultiVerifier.Cell[](m);
        uint256 nPre;
        uint256 nPost;
        for (uint256 i = 0; i < total; i++) {
            uint256 r = uint256(keccak256(abi.encode(seed, "value", i)));
            Entry memory a = Entry(_path(seed, i), r & 1 == 0 ? bytes32(0) : bytes32(r));
            Entry memory b = Entry(a.path, r & 2 == 0 ? bytes32(0) : keccak256(abi.encode(r)));
            for (uint256 j = 0; j < i; j++) vm.assume(_path(seed, j) != a.path);
            if (i < m) {
                opened[i] = a;
                cells[i] = SmtMultiVerifier.Cell(
                    a.path, a.value == 0 ? bytes32(0) : _leaf(a), b.value == 0 ? bytes32(0) : _leaf(b));
            } else {
                b = a;
            }
            if (a.value != 0) pre[nPre++] = a;
            if (b.value != 0) post[nPost++] = b;
        }
        assembly {
            mstore(pre, nPre)
            mstore(post, nPost)
        }
        (bytes32 preRoot, bytes32 postRoot) = this.walk(cells, _proofOf(pre, opened));
        assertEq(preRoot, _root(pre, 256), "pre root");
        assertEq(postRoot, _root(post, 256), "post root");
    }

    /// @notice `pathIndex` puts Lean's `keyBit key d` at bit `d`.
    function testFuzz_pathIndex_bit_is_the_key_bit(bytes32 key, uint8 d) public pure {
        uint256 bit = (uint256(uint8(key[d / 8])) >> (7 - d % 8)) & 1;
        assertEq((SmtMultiVerifier.pathIndex(key) >> d) & 1, bit);
    }

    /// @notice `msb` is the position of the highest set bit.
    function testFuzz_msb(uint256 x, uint8 d) public pure {
        x = (uint256(1) << d) | (x & ((uint256(1) << d) - 1));
        assertEq(SmtMultiVerifier.msb(x), d);
    }

    /* ---------------------------------------------------------- */
    /* Refusals                                                   */
    /* ---------------------------------------------------------- */

    /// @dev Three entries whose paths first part at bits 200 and 3, with
    ///      the first two opened: 258 gaps, one of them a sibling.
    function _case()
        private
        returns (SmtMultiVerifier.Cell[] memory cells, SmtMultiVerifier.Proof memory proof)
    {
        Entry[] memory es = new Entry[](3);
        es[0] = Entry(0, keccak256("a"));
        es[1] = Entry(1 << 3, keccak256("b"));
        es[2] = Entry(1 << 200, keccak256("c"));
        Entry[] memory opened = new Entry[](2);
        cells = new SmtMultiVerifier.Cell[](2);
        for (uint256 i = 0; i < 2; i++) {
            opened[i] = es[i];
            cells[i] = SmtMultiVerifier.Cell(es[i].path, _leaf(es[i]), _leaf(es[i]));
        }
        proof = _proofOf(es, opened);
        (bytes32 root,) = this.walk(cells, proof);
        assertEq(root, _root(es, 256), "the honest case walks");
        assertEq(proof.gapMask.length, 33, "258 gaps");
        assertEq(proof.siblings.length, 1, "one sibling");
    }

    /// @notice One sibling too few, or one too many.
    function test_sibling_count_is_exact() public {
        (SmtMultiVerifier.Cell[] memory cells, SmtMultiVerifier.Proof memory proof) = _case();
        bytes32 s = proof.siblings[0];
        proof.siblings = new bytes32[](0);
        vm.expectRevert(
            abi.encodeWithSelector(SmtMultiVerifier.MultiProofSiblingCount.selector, 1, 0));
        this.walk(cells, proof);
        proof.siblings = new bytes32[](2);
        proof.siblings[0] = s;
        vm.expectRevert(
            abi.encodeWithSelector(SmtMultiVerifier.MultiProofSiblingCount.selector, 1, 2));
        this.walk(cells, proof);
    }

    /// @notice A mask of any other length.
    function test_mask_length_is_exact() public {
        (SmtMultiVerifier.Cell[] memory cells, SmtMultiVerifier.Proof memory proof) = _case();
        proof.gapMask = bytes.concat(proof.gapMask, hex"00");
        vm.expectRevert(
            abi.encodeWithSelector(SmtMultiVerifier.MultiProofMaskLength.selector, 33, 34));
        this.walk(cells, proof);
    }

    /// @notice A bit past the last gap.
    function test_padding_bit_is_refused() public {
        (SmtMultiVerifier.Cell[] memory cells, SmtMultiVerifier.Proof memory proof) = _case();
        proof.gapMask[32] |= 0x04;
        vm.expectRevert(SmtMultiVerifier.MultiProofPadding.selector);
        this.walk(cells, proof);
    }

    /// @notice One cell twice, both opened or one of them a witness.
    function test_duplicate_cell_is_refused() public {
        (SmtMultiVerifier.Cell[] memory cells, SmtMultiVerifier.Proof memory proof) = _case();
        proof.witnesses = new SmtMultiVerifier.Witness[](1);
        proof.witnesses[0] = SmtMultiVerifier.Witness(_key(cells[0].path), keccak256("a"));
        vm.expectRevert(
            abi.encodeWithSelector(SmtMultiVerifier.MultiProofDuplicateCell.selector, cells[0].path));
        this.walk(cells, proof);
        delete proof.witnesses;
        cells[1] = cells[0];
        vm.expectRevert(
            abi.encodeWithSelector(SmtMultiVerifier.MultiProofDuplicateCell.selector, cells[0].path));
        this.walk(cells, proof);
    }

    /// @notice Nothing opened, and more than the walk's bound.
    function test_cell_count_bounds() public {
        SmtMultiVerifier.Proof memory proof;
        vm.expectRevert(SmtMultiVerifier.MultiProofEmpty.selector);
        this.walk(new SmtMultiVerifier.Cell[](0), proof);
        uint256 n = SmtMultiVerifier.MAX_OPENED_CELLS + 1;
        vm.expectRevert(
            abi.encodeWithSelector(SmtMultiVerifier.MultiProofTooManyCells.selector, n));
        this.walk(new SmtMultiVerifier.Cell[](n), proof);
    }

    /// @notice **A live cell opened as absent** with its own leaf as the
    ///         sibling, at any level: the forgery the lone-leaf refusal
    ///         is for.
    function testFuzz_a_live_cell_does_not_open_as_absent(uint8 level) public {
        Entry memory e = Entry(uint256(keccak256("live")), keccak256("v"));
        SmtMultiVerifier.Cell[] memory cells = new SmtMultiVerifier.Cell[](1);
        cells[0].path = e.path;
        SmtMultiVerifier.Proof memory proof;
        proof.gapMask = new bytes(32);
        // A power of two is meant: bit `level % 8` of the byte.
        // forge-lint: disable-next-line(incorrect-shift)
        proof.gapMask[level / 8] = bytes1(uint8(1 << (level % 8)));
        proof.siblings = new bytes32[](1);
        proof.siblings[0] = _leaf(e);
        vm.expectRevert(
            abi.encodeWithSelector(SmtMultiVerifier.MultiProofLoneLeaf.selector, level));
        this.walk(cells, proof);
    }
}
