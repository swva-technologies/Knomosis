// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {SmtMultiVerifier} from "src/lib/SmtMultiVerifier.sol";

/// @title StateTree
/// @notice The state tree of a few entries, and proofs in it.
/// @dev    Lean's top-down recursion (`smtRoot`, `multiSiblings`,
///         `gapWitnesses`) written out over `path` words, so it shares no
///         code and no traversal order with the walk that it checks.
abstract contract StateTree {
    struct Entry {
        uint256 path;
        bytes32 value;
    }

    bytes32[] private gaps;
    SmtMultiVerifier.Witness[] private wits;

    /// @dev `pathIndex` is its own inverse.
    function _key(uint256 path) internal pure returns (bytes32) {
        return bytes32(SmtMultiVerifier.pathIndex(bytes32(path)));
    }

    function _tag(bytes32 a, bytes32 b, uint256 kind) internal pure returns (bytes32) {
        return bytes32((uint256(keccak256(abi.encode(a, b))) & ~uint256(0xff)) | kind);
    }

    function _leaf(Entry memory e) internal pure returns (bytes32) {
        return _tag(_key(e.path), e.value, 1);
    }

    /// @dev The half of `es` whose bit `d` is `bit`.
    function _half(Entry[] memory es, uint256 d, uint256 bit)
        internal
        pure
        returns (Entry[] memory out)
    {
        uint256 n;
        for (uint256 i = 0; i < es.length; i++) if ((es[i].path >> d) & 1 == bit) n++;
        out = new Entry[](n);
        n = 0;
        for (uint256 i = 0; i < es.length; i++) {
            if ((es[i].path >> d) & 1 == bit) out[n++] = es[i];
        }
    }

    /// @dev Lean's `smtRoot`.  Levels with one empty half are looped over
    ///      rather than recursed into, for the EVM's stack: the entries
    ///      split at bit `s`, and above it the node climbs beside empty
    ///      siblings.
    function _root(Entry[] memory es, uint256 d) internal pure returns (bytes32 h) {
        if (es.length == 0) return 0;
        if (es.length == 1) return _leaf(es[0]);
        uint256 s = d - 1;
        while (_half(es, s, 0).length == 0 || _half(es, s, 1).length == 0) s--;
        h = _tag(_root(_half(es, s, 0), s), _root(_half(es, s, 1), s), 2);
        for (uint256 l = s + 1; l < d; l++) {
            h = (es[0].path >> l) & 1 == 1 ? _tag(0, h, 2) : _tag(h, 0, 2);
        }
    }

    /// @dev Lean's `gapWitnesses` or, unless `witness`, its
    ///      `multiSiblings`, whose gaps come deepest first.
    function _prove(Entry[] memory es, Entry[] memory opened, uint256 d, bool witness)
        private
    {
        bytes32[] memory own = new bytes32[](d);
        uint256 n;
        while (d > 0) {
            d--;
            Entry[] memory low = _half(opened, d, 0);
            Entry[] memory high = _half(opened, d, 1);
            if (low.length > 0 && high.length > 0) {
                _prove(_half(es, d, 0), low, d, witness);
                _prove(_half(es, d, 1), high, d, witness);
                break;
            }
            uint256 side = high.length > 0 ? 1 : 0;
            Entry[] memory other = _half(es, d, 1 - side);
            es = _half(es, d, side);
            if (!witness) {
                own[n++] = _root(other, d);
            } else if (es.length == 0 && other.length == 1) {
                wits.push(SmtMultiVerifier.Witness(_key(other[0].path), other[0].value));
            }
        }
        while (n > 0) gaps.push(own[--n]);
    }

    /// @dev The honest proof that opens `opened` in `es`.
    function _proofOf(Entry[] memory es, Entry[] memory opened)
        internal
        returns (SmtMultiVerifier.Proof memory proof)
    {
        delete gaps;
        delete wits;
        _prove(es, opened, 256, true);
        Entry[] memory all = new Entry[](opened.length + wits.length);
        for (uint256 i = 0; i < all.length; i++) {
            all[i] = i < opened.length
                ? opened[i]
                : Entry(SmtMultiVerifier.pathIndex(wits[i - opened.length].key), 0);
        }
        _prove(es, all, 256, false);
        proof.witnesses = wits;
        proof.gapMask = new bytes((gaps.length + 7) / 8);
        uint256 n;
        for (uint256 g = 0; g < gaps.length; g++) if (gaps[g] != 0) n++;
        proof.siblings = new bytes32[](n);
        n = 0;
        for (uint256 g = 0; g < gaps.length; g++) {
            if (gaps[g] == 0) continue;
            proof.siblings[n++] = gaps[g];
            // A power of two is meant: bit `g % 8` of the byte.
            // forge-lint: disable-next-line(incorrect-shift)
            proof.gapMask[g / 8] |= bytes1(uint8(1 << (g % 8)));
        }
    }
}
