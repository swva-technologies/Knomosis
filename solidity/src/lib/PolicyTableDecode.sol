// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

import {CBEDecode} from "./CBEDecode.sol";

/// @title PolicyTableDecode
/// @notice Decoder and commitment for a deployment's `PolicyTable`
///         (remediation plan PT.3), the Solidity mirror of Lean's
///         `LegalKernel/Encoding/PolicyTable.lean`.
///
/// @dev    A deployment states its authority as a table: one row per
///         restricted signer and a default rule for every other signer.
///         A rule is a list of per-kind grants (an optional resource
///         scope, a self-bound flag requiring the action's principal to
///         be the signer, an optional counterparty list and per-resource
///         amount caps) and whether kinds with no grant are allowed.
///         The table's hash is pinned in the genesis manifest and, from
///         DG.1, as an L1 immutable, and the one-step proof checks
///         admissions against the decoded table (AD.6).  This library
///         accepts exactly the byte strings Lean's `PolicyTable.decode`
///         accepts (the canonical tables): the `policy_table.json`
///         corpus pins that, and the hash, in
///         `test/CrossCheck/PolicyTable.t.sol`.
///
///         Layout (fixed-width CBE heads):
///
///             table := array(rows) ++ rule default ++ bool faultProofOnly
///             row   := uint signer ++ rule
///             rule  := array(grants) ++ bool otherKinds
///             grant := uint kind ++ option(array(uint resource))
///                      ++ bool selfBound ++ option(array(uint counterparty))
///                      ++ array(uint resource ++ amount cap)
///
///         `option` is an array of length 0 or 1; a bool is a uint 0 or
///         1.  The whole encoding is at most `MAX_POLICY_TABLE_BYTES`,
///         and a count above the bytes that remain is refused before
///         memory is allocated for it.  Every list must be strictly
///         ascending by its key (rows by signer, grants by kind, id
///         lists by value, caps by resource).
library PolicyTableDecode {
    /// Most bytes a canonical table encodes to (Lean
    /// `MAX_POLICY_TABLE_BYTES`): a dispute carries the table in its
    /// transaction.
    uint256 internal constant MAX_POLICY_TABLE_BYTES = 2048;

    /// Domain prefix of the hash pre-image (Lean `policyTableDomain`).
    bytes internal constant DOMAIN = "knomosis/policy-table/v1";

    /// What a rule allows for one action kind.
    struct Grant {
        uint64 kind;
        bool hasResources;
        uint64[] resources;
        bool selfBound;
        bool hasCounterparties;
        uint64[] counterparties;
        uint64[] capResources;
        uint256[] caps;
    }

    /// What a signer may sign.
    struct Rule {
        Grant[] grants;
        bool otherKinds;
    }

    /// One restricted signer.
    struct Row {
        uint64 signer;
        Rule rule;
    }

    /// A deployment's authority as data.
    struct Table {
        Row[] rows;
        Rule defaultRule;
        bool faultProofOnly;
    }

    /// A boolean head carried a value other than 0 or 1.
    error PolicyTableBadBool(uint64 value);
    /// An option array had a length other than 0 or 1.
    error PolicyTableBadOption(uint64 length);
    /// The encoding exceeds `MAX_POLICY_TABLE_BYTES`, or a list count the
    /// bytes that remain.
    error PolicyTableTooLong(uint256 length, uint256 max);
    /// A list is not strictly ascending by its key.
    error PolicyTableNotAscending();

    /// @notice Decode a complete canonical policy table.
    /// @dev    Reverts on anything Lean's `decodeAll` refuses: a wrong
    ///         tag, a buffer too long or too short, a bool or option out
    ///         of range, a list not strictly ascending, or trailing
    ///         bytes.
    function decode(bytes calldata buf) internal pure returns (Table memory t) {
        if (buf.length > MAX_POLICY_TABLE_BYTES) {
            revert PolicyTableTooLong(buf.length, MAX_POLICY_TABLE_BYTES);
        }
        (uint256 n, uint256 off) = _count(buf, 0);
        t.rows = new Row[](n);
        for (uint256 i = 0; i < n; ++i) {
            (t.rows[i].signer, off) = CBEDecode.readUint(buf, off);
            if (i > 0 && t.rows[i - 1].signer >= t.rows[i].signer) {
                revert PolicyTableNotAscending();
            }
            (t.rows[i].rule, off) = _rule(buf, off);
        }
        (t.defaultRule, off) = _rule(buf, off);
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

    function _rule(bytes calldata buf, uint256 off)
        private
        pure
        returns (Rule memory rule, uint256 next)
    {
        uint256 n;
        (n, off) = _count(buf, off);
        rule.grants = new Grant[](n);
        for (uint256 i = 0; i < n; ++i) {
            (rule.grants[i], off) = _grant(buf, off);
            if (i > 0 && rule.grants[i - 1].kind >= rule.grants[i].kind) {
                revert PolicyTableNotAscending();
            }
        }
        (rule.otherKinds, next) = _bool(buf, off);
    }

    function _grant(bytes calldata buf, uint256 off)
        private
        pure
        returns (Grant memory g, uint256 next)
    {
        (g.kind, off) = CBEDecode.readUint(buf, off);
        (g.hasResources, g.resources, off) = _optionUints(buf, off);
        (g.selfBound, off) = _bool(buf, off);
        (g.hasCounterparties, g.counterparties, off) = _optionUints(buf, off);
        uint256 n;
        (n, off) = _count(buf, off);
        g.capResources = new uint64[](n);
        g.caps = new uint256[](n);
        for (uint256 i = 0; i < n; ++i) {
            (g.capResources[i], off) = CBEDecode.readUint(buf, off);
            if (i > 0 && g.capResources[i - 1] >= g.capResources[i]) {
                revert PolicyTableNotAscending();
            }
            (g.caps[i], off) = CBEDecode.readAmount(buf, off);
        }
        next = off;
    }

    function _count(bytes calldata buf, uint256 off)
        private
        pure
        returns (uint256 n, uint256 next)
    {
        (n, next) = CBEDecode.readArrayHead(buf, off);
        if (n > buf.length - next) revert PolicyTableTooLong(n, buf.length - next);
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
        uint256 n;
        (n, off) = _count(buf, off);
        xs = new uint64[](n);
        for (uint256 i = 0; i < n; ++i) {
            (xs[i], off) = CBEDecode.readUint(buf, off);
            if (i > 0 && xs[i - 1] >= xs[i]) revert PolicyTableNotAscending();
        }
        (present, next) = (true, off);
    }

    function _bool(bytes calldata buf, uint256 off) private pure returns (bool b, uint256 next) {
        uint64 v;
        (v, next) = CBEDecode.readUint(buf, off);
        if (v > 1) revert PolicyTableBadBool(v);
        b = v == 1;
    }
}
