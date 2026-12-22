// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

/// @title SmtMultiVerifier
/// @notice One merged walk that opens many cells of the compressed state
///         tree against one root, and folds the cells' new values to the
///         new root in the same pass.
///
/// @dev    Mirrors `LegalKernel/FaultProof/{Smt,SmtWalk,SmtProof}.lean`.
///
///         **The tree.**  Depth 256, one level per key bit.  A hash is 31
///         bytes of keccak256 and a kind byte: 1 for a leaf, 2 for a
///         node; a subtree with no entry is the zero word.  Next to an
///         empty sibling a leaf passes up unchanged, so a lone entry
///         costs one hash however deep it sits.  A node next to an empty
///         sibling is hashed, so its level stays part of the commitment.
///
///         **The walk.**  Lean's reference is a recursion that splits the
///         opened set as the tree splits its entries.  Here the leaves
///         are taken left to right in path order with a stack of pending
///         merges, which visits subtrees in the same order.  Where only
///         one half of a level holds an opened cell, the other half's
///         root is read from the proof; those reads are the GAPS.
///
///         **The proof's shape is derived.**  How many gaps there are
///         follows from the keys alone, so the walk checks at its end
///         that the mask and the sibling list are exactly the size it
///         consumed.
///
///         **Lone leaves.**  A leaf that floated up past empty subtrees
///         does not say how far it came.  Beside an empty opened half it
///         could be the leaf of an opened cell claimed absent, so the
///         walk refuses it there and an honest proof opens that
///         neighbour too, as a WITNESS.
library SmtMultiVerifier {
    /// @notice The tree's depth: Lean's `smtDepth`.
    uint256 internal constant SMT_DEPTH = 256;

    /// @notice Maximum cells in one walk, witnesses included.
    uint256 internal constant MAX_OPENED_CELLS = 32;

    /// @dev The kind bytes: Lean's `leafHash` and `nodeHash`.
    uint256 private constant KIND_LEAF = 1;
    uint256 private constant KIND_NODE = 2;

    // Bit-reversal masks.
    uint256 private constant M1 = 0x5555555555555555555555555555555555555555555555555555555555555555;
    uint256 private constant M2 = 0x3333333333333333333333333333333333333333333333333333333333333333;
    uint256 private constant M4 = 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f;
    uint256 private constant M8 = 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff;
    uint256 private constant M16 = 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff;
    uint256 private constant M32 = 0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff;
    uint256 private constant M64 = 0x0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff;

    /// @notice A neighbour opened beside an empty cell.
    struct Witness {
        /// @dev The neighbour's key.
        bytes32 key;
        /// @dev The digest of the value it holds.
        bytes32 valueHash;
    }

    /// @notice One opening's proof: Lean's `SmtMultiProof`.
    struct Proof {
        /// @dev One bit per gap, least significant bit first within each
        ///      byte; set exactly when the gap's sibling is not empty.
        bytes gapMask;
        /// @dev The non-empty siblings, in gap order.
        bytes32[] siblings;
        /// @dev The neighbours opened beside empty cells.
        Witness[] witnesses;
    }

    /// @notice One opened cell: where it sits, and its hash before and
    ///         after.
    struct Cell {
        /// @dev `pathIndex` of the cell's key.
        uint256 path;
        /// @dev Its leaf in the tree the proof is for; zero if absent.
        bytes32 pre;
        /// @dev Its leaf in the tree the walk produces; zero if absent.
        bytes32 post;
    }

    /// @dev The walk's place in the proof.
    struct Cursor {
        /// @dev The next gap.
        uint256 gap;
        /// @dev The next sibling.
        uint256 sibling;
        /// @dev The mask word holding `gap`, bit `gap % 256` for `gap`.
        uint256 maskWord;
    }

    /// @notice The bundle opens nothing.
    error MultiProofEmpty();

    /// @notice The bundle and its witnesses exceed `MAX_OPENED_CELLS`.
    error MultiProofTooManyCells(uint256 count);

    /// @notice Two opened cells have one key.
    error MultiProofDuplicateCell(uint256 path);

    /// @notice A lone leaf beside an empty opened half: the proof has to
    ///         open that neighbour as a witness.
    error MultiProofLoneLeaf(uint256 gap);

    /// @notice The gap mask is not `ceil(gaps / 8)` bytes.
    error MultiProofMaskLength(uint256 expected, uint256 got);

    /// @notice A mask bit past the last gap is set.
    error MultiProofPadding();

    /// @notice There is not exactly one sibling per set mask bit.
    error MultiProofSiblingCount(uint256 expected, uint256 got);

    /* ---------------------------------------------------------- */
    /* Bits                                                       */
    /* ---------------------------------------------------------- */

    /// @notice The key with its bits reversed, so that bit `d` is Lean's
    ///         `keyBit key d` and path order is an unsigned compare.
    function pathIndex(bytes32 key) internal pure returns (uint256 r) {
        unchecked {
            r = uint256(key);
            r = ((r & M1) << 1) | ((r >> 1) & M1);
            r = ((r & M2) << 2) | ((r >> 2) & M2);
            r = ((r & M4) << 4) | ((r >> 4) & M4);
            r = reverseBytes(r);
        }
    }

    /// @dev The word with its bytes reversed.
    function reverseBytes(uint256 r) internal pure returns (uint256) {
        unchecked {
            r = ((r & M8) << 8) | ((r >> 8) & M8);
            r = ((r & M16) << 16) | ((r >> 16) & M16);
            r = ((r & M32) << 32) | ((r >> 32) & M32);
            r = ((r & M64) << 64) | ((r >> 64) & M64);
            return (r << 128) | (r >> 128);
        }
    }

    /// @notice Index of the most significant set bit; `x` is not zero.
    function msb(uint256 x) internal pure returns (uint256 r) {
        /// @solidity memory-safe-assembly
        assembly {
            r := shl(7, gt(x, 0xffffffffffffffffffffffffffffffff))
            r := or(r, shl(6, gt(shr(r, x), 0xffffffffffffffff)))
            r := or(r, shl(5, gt(shr(r, x), 0xffffffff)))
            r := or(r, shl(4, gt(shr(r, x), 0xffff)))
            r := or(r, shl(3, gt(shr(r, x), 0xff)))
            r := or(r, shl(2, gt(shr(r, x), 0xf)))
            r := or(r, shl(1, gt(shr(r, x), 0x3)))
            r := or(r, gt(shr(r, x), 0x1))
        }
    }

    /* ---------------------------------------------------------- */
    /* The hashes                                                 */
    /* ---------------------------------------------------------- */

    /// @dev Lean's `taggedHash` of two words.
    function _taggedHash(uint256 kind, bytes32 a, bytes32 b) private pure returns (bytes32 h) {
        /// @solidity memory-safe-assembly
        assembly {
            mstore(0x00, a)
            mstore(0x20, b)
            h := or(and(keccak256(0x00, 0x40), not(0xff)), kind)
        }
    }

    /// @notice A leaf's hash, from its key and the digest of its value:
    ///         Lean's `leafHash`.
    function leafHash(bytes32 key, bytes32 valueHash) internal pure returns (bytes32) {
        return _taggedHash(KIND_LEAF, key, valueHash);
    }

    /// @dev Whether a hash passes up beside an empty sibling: Lean's
    ///      `floats`.
    function _floats(bytes32 h) private pure returns (bool) {
        return uint8(uint256(h)) != KIND_NODE;
    }

    /// @dev How two children combine: Lean's `joinHash`.
    function _join(bytes32 l, bytes32 r) private pure returns (bytes32) {
        if (l == 0 && _floats(r)) return r;
        if (r == 0 && _floats(l)) return l;
        return _taggedHash(KIND_NODE, l, r);
    }

    /* ---------------------------------------------------------- */
    /* The walk                                                   */
    /* ---------------------------------------------------------- */

    /// @dev The mask word that starts at gap `256 * index`.  It can
    ///      reach past the mask's end; those bits are never read as gaps
    ///      of an accepted proof, whose mask covers every gap.
    function _maskWord(bytes calldata mask, uint256 index) private pure returns (uint256 word) {
        /// @solidity memory-safe-assembly
        assembly {
            word := calldataload(add(mask.offset, shl(5, index)))
        }
        return reverseBytes(word);
    }

    /// @dev Sibling `i`, unchecked: a proof that runs past its siblings
    ///      is refused at the end of the walk.
    function _sibling(bytes32[] calldata siblings, uint256 i) private pure returns (bytes32 s) {
        /// @solidity memory-safe-assembly
        assembly {
            s := calldataload(add(siblings.offset, shl(5, i)))
        }
    }

    /// @dev Raise one subtree's two hashes from level `level` to level
    ///      `to`, reading one gap per level.
    function _climb(
        Cursor memory cursor,
        uint256 path,
        bytes32 pre,
        bytes32 post,
        uint256 level,
        uint256 to,
        Proof calldata proof
    ) private pure returns (bytes32, bytes32) {
        uint256 gap = cursor.gap;
        uint256 maskWord = cursor.maskWord;
        unchecked {
            while (level < to) {
                uint256 rest = maskWord >> (gap & 255);
                uint256 run;
                bytes32 sibling = 0;
                if (rest & 1 == 1) {
                    sibling = _sibling(proof.siblings, cursor.sibling++);
                    if (pre == 0 && sibling != 0 && _floats(sibling)) {
                        revert MultiProofLoneLeaf(gap);
                    }
                    run = 1;
                } else if (_floats(pre) && _floats(post)) {
                    // Every empty sibling up to the next set bit leaves
                    // both hashes as they are.
                    run = rest == 0 ? 256 - (gap & 255) : msb(rest & (0 - rest));
                    if (run > to - level) run = to - level;
                } else {
                    run = 1;
                }
                if (run == 1) {
                    if ((path >> level) & 1 == 1) {
                        pre = _join(sibling, pre);
                        post = _join(sibling, post);
                    } else {
                        pre = _join(pre, sibling);
                        post = _join(post, sibling);
                    }
                }
                level += run;
                uint256 next = gap + run;
                if (next >> 8 != gap >> 8) maskWord = _maskWord(proof.gapMask, next >> 8);
                gap = next;
            }
        }
        cursor.gap = gap;
        cursor.maskWord = maskWord;
        return (pre, post);
    }

    /// @dev The opened cells and the proof's witnesses, in path order.
    ///      An insertion sort: a step opens eight cells at most.
    function _sorted(Cell[] memory opened, Witness[] calldata witnesses)
        private
        pure
        returns (Cell[] memory cells)
    {
        unchecked {
            uint256 m = opened.length + witnesses.length;
            if (opened.length == 0) revert MultiProofEmpty();
            if (m > MAX_OPENED_CELLS) revert MultiProofTooManyCells(m);
            cells = new Cell[](m);
            for (uint256 i = 0; i < m; ++i) {
                Cell memory c;
                if (i < opened.length) {
                    c = opened[i];
                } else {
                    Witness calldata w = witnesses[i - opened.length];
                    bytes32 leaf = leafHash(w.key, w.valueHash);
                    c = Cell(pathIndex(w.key), leaf, leaf);
                }
                uint256 j = i;
                while (j > 0 && cells[j - 1].path > c.path) {
                    cells[j] = cells[j - 1];
                    --j;
                }
                if (j > 0 && cells[j - 1].path == c.path) {
                    revert MultiProofDuplicateCell(c.path);
                }
                cells[j] = c;
            }
        }
    }

    /// @notice **The merged walk.**  The root the opened cells' `pre`
    ///         hashes reach, and the root their `post` hashes reach with
    ///         the same proof.
    ///
    /// @dev    Lean's `SmtMultiProof.root`, strict on the `pre` side.
    ///         The caller compares `preRoot` with the root it holds;
    ///         `root_of_agree` then makes `postRoot` the root of the tree
    ///         that differs only at the opened cells.
    ///
    /// @param  opened   the cells, in any order.
    /// @param  proof    their proof.
    /// @return preRoot  the root before.
    /// @return postRoot the root after.
    function roots(Cell[] memory opened, Proof calldata proof)
        internal
        pure
        returns (bytes32 preRoot, bytes32 postRoot)
    {
        Cell[] memory cells = _sorted(opened, proof.witnesses);
        uint256 m = cells.length;
        // The pending left halves, deepest last, each at the level where
        // it meets its right half (kept in `path`).
        Cell[] memory pending = new Cell[](m);
        uint256 top = 0;
        Cursor memory cursor;
        cursor.maskWord = _maskWord(proof.gapMask, 0);
        unchecked {
            for (uint256 i = 0; i < m; ++i) {
                uint256 path = cells[i].path;
                (bytes32 pre, bytes32 post) = (cells[i].pre, cells[i].post);
                uint256 level = 0;
                uint256 end = i + 1 < m ? msb(path ^ cells[i + 1].path) : SMT_DEPTH;
                while (top > 0 && pending[top - 1].path < end) {
                    Cell memory left = pending[--top];
                    (pre, post) = _climb(cursor, path, pre, post, level, left.path, proof);
                    pre = _join(left.pre, pre);
                    post = _join(left.post, post);
                    level = left.path + 1;
                }
                (pre, post) = _climb(cursor, path, pre, post, level, end, proof);
                pending[top++] = Cell(end, pre, post);
            }
        }
        _requireConsumed(cursor, proof);
        return (pending[0].pre, pending[0].post);
    }

    /// @dev The proof is exactly what the walk read: Lean's
    ///      `isWellFormedFor`.
    function _requireConsumed(Cursor memory cursor, Proof calldata proof) private pure {
        unchecked {
            uint256 want = (cursor.gap + 7) / 8;
            if (proof.gapMask.length != want) {
                revert MultiProofMaskLength(want, proof.gapMask.length);
            }
            uint256 used = cursor.gap & 7;
            if (used != 0 && uint8(proof.gapMask[want - 1]) >> used != 0) {
                revert MultiProofPadding();
            }
            if (proof.siblings.length != cursor.sibling) {
                revert MultiProofSiblingCount(cursor.sibling, proof.siblings.length);
            }
        }
    }

    /// @notice The root one leaf reaches, for an opening that writes
    ///         nothing.
    function rootOf(bytes32 key, bytes32 leaf, Proof calldata proof)
        internal
        pure
        returns (bytes32 root)
    {
        Cell[] memory opened = new Cell[](1);
        opened[0] = Cell(pathIndex(key), leaf, leaf);
        (root,) = roots(opened, proof);
    }
}
