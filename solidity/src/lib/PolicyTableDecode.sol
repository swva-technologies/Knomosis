// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

import {CBEDecode} from "./CBEDecode.sol";

/// @title PolicyTableDecode
/// @notice Decoder and commitment for a deployment's `PolicyTable`
///         (remediation plan PT.3), the Solidity mirror of Lean's
///         `LegalKernel/Encoding/PolicyTable.lean`.
///
/// @dev    A deployment states its authority as a table: one row per
///         restricted signer (the action kinds it may sign, an optional
///         resource scope and, for a transfer, a sender-is-signer flag,
///         a receiver list and per-resource amount caps) and a default
///         for every other signer.  The table's hash is pinned in the
///         genesis manifest and, from DG.1, as an L1 immutable, and the
///         one-step proof checks admissions against the decoded table
///         (AD.6).  This library accepts exactly the byte strings Lean's
///         `PolicyTable.decode` accepts (the canonical tables): the
///         `policy_table.json` corpus pins that, and the hash, in
///         `test/CrossCheck/PolicyTable.t.sol`.
///
///         Layout (fixed-width CBE heads):
///
///             table := array(rows) ++ bool defaultAllow ++ bool faultProofOnly
///             row   := uint signer ++ array(uint kind)
///                      ++ option(array(uint resource)) ++ bool senderIsSigner
///                      ++ option(array(uint receiver))
///                      ++ array(uint resource ++ amount cap)
///
///         `option` is an array of length 0 or 1; a bool is a uint 0 or
///         1.  Every list count is checked against its cap before any
///         element is read, so a hostile count costs one head.
library PolicyTableDecode {
    /// Most rows a canonical table holds (Lean `MAX_POLICY_ROWS`).
    uint256 internal constant MAX_POLICY_ROWS = 256;
    /// Most kinds one row lists (Lean `MAX_POLICY_KINDS`).
    uint256 internal constant MAX_POLICY_KINDS = 32;
    /// Most entries in a scope or receiver list (Lean `MAX_POLICY_SCOPE`).
    uint256 internal constant MAX_POLICY_SCOPE = 64;
    /// Most amount caps one row carries (Lean `MAX_POLICY_CAPS`).
    uint256 internal constant MAX_POLICY_CAPS = 16;

    /// Domain prefix of the hash pre-image (Lean `policyTableDomain`).
    bytes internal constant DOMAIN = "knomosis/policy-table/v1";

    /// What one signer may sign.
    struct Row {
        uint64 signer;
        uint64[] kinds;
        bool hasResources;
        uint64[] resources;
        bool senderIsSigner;
        bool hasReceivers;
        uint64[] receivers;
        uint64[] capResources;
        uint256[] caps;
    }

    /// A deployment's authority as data.
    struct Table {
        Row[] rows;
        bool defaultAllow;
        bool faultProofOnly;
    }

    /// A boolean head carried a value other than 0 or 1.
    error PolicyTableBadBool(uint64 value);
    /// An option array had a length other than 0 or 1.
    error PolicyTableBadOption(uint64 length);
    /// A list count exceeded its cap.
    error PolicyTableTooLong(uint64 length, uint256 max);
    /// The rows are not strictly ascending by signer.
    error PolicyTableRowsNotAscending();

    /// @notice Decode a complete canonical policy table.
    /// @dev    Reverts on anything Lean's `decodeAll` refuses: a wrong
    ///         tag, a short buffer, a bool or option out of range, a
    ///         list over its cap, rows not strictly ascending, or
    ///         trailing bytes.
    function decode(bytes calldata buf) internal pure returns (Table memory t) {
        (uint256 n, uint256 off) = _count(buf, 0, MAX_POLICY_ROWS);
        t.rows = new Row[](n);
        for (uint256 i = 0; i < n; ++i) {
            (t.rows[i], off) = _row(buf, off);
            if (i > 0 && t.rows[i - 1].signer >= t.rows[i].signer) {
                revert PolicyTableRowsNotAscending();
            }
        }
        (t.defaultAllow, off) = _bool(buf, off);
        (t.faultProofOnly, off) = _bool(buf, off);
        CBEDecode.assertFullyConsumed(buf, off);
    }

    /// @notice The table's commitment: `keccak256(DOMAIN ++ encoding)`,
    ///         Lean's `PolicyTable.hash` under keccak-256.
    /// @dev    Hashes the bytes as given; pair it with `decode` (or
    ///         `decodeAndHash`) so only a canonical table is committed.
    function hash(bytes calldata encoding) internal pure returns (bytes32) {
        return keccak256(bytes.concat(DOMAIN, encoding));
    }

    /// @notice Decode a canonical table and return its commitment.
    function decodeAndHash(bytes calldata buf)
        internal
        pure
        returns (Table memory t, bytes32 commitment)
    {
        t = decode(buf);
        commitment = hash(buf);
    }

    function _row(bytes calldata buf, uint256 off)
        private
        pure
        returns (Row memory row, uint256 next)
    {
        (row.signer, off) = CBEDecode.readUint(buf, off);
        (row.kinds, off) = _uints(buf, off, MAX_POLICY_KINDS);
        (row.hasResources, row.resources, off) = _optionUints(buf, off);
        (row.senderIsSigner, off) = _bool(buf, off);
        (row.hasReceivers, row.receivers, off) = _optionUints(buf, off);
        uint256 n;
        (n, off) = _count(buf, off, MAX_POLICY_CAPS);
        row.capResources = new uint64[](n);
        row.caps = new uint256[](n);
        for (uint256 i = 0; i < n; ++i) {
            (row.capResources[i], off) = CBEDecode.readUint(buf, off);
            (row.caps[i], off) = CBEDecode.readAmount(buf, off);
        }
        next = off;
    }

    function _count(bytes calldata buf, uint256 off, uint256 max)
        private
        pure
        returns (uint256 n, uint256 next)
    {
        uint64 len;
        (len, next) = CBEDecode.readArrayHead(buf, off);
        if (len > max) revert PolicyTableTooLong(len, max);
        n = len;
    }

    function _uints(bytes calldata buf, uint256 off, uint256 max)
        private
        pure
        returns (uint64[] memory xs, uint256 next)
    {
        uint256 n;
        (n, off) = _count(buf, off, max);
        xs = new uint64[](n);
        for (uint256 i = 0; i < n; ++i) {
            (xs[i], off) = CBEDecode.readUint(buf, off);
        }
        next = off;
    }

    function _optionUints(bytes calldata buf, uint256 off)
        private
        pure
        returns (bool present, uint64[] memory xs, uint256 next)
    {
        uint64 len;
        (len, off) = CBEDecode.readArrayHead(buf, off);
        if (len == 0) return (false, new uint64[](0), off);
        if (len != 1) revert PolicyTableBadOption(len);
        (xs, next) = _uints(buf, off, MAX_POLICY_SCOPE);
        present = true;
    }

    function _bool(bytes calldata buf, uint256 off) private pure returns (bool b, uint256 next) {
        uint64 v;
        (v, next) = CBEDecode.readUint(buf, off);
        if (v > 1) revert PolicyTableBadBool(v);
        b = v == 1;
    }
}
