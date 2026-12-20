// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {PolicyTableDecode} from "src/lib/PolicyTableDecode.sol";
import {CrossCheckFramework} from "./Framework.t.sol";

/// @title PolicyTableProxy
/// @notice External wrapper so the calldata-typed library takes real
///         calldata in the tests.
contract PolicyTableProxy {
    function decode(bytes calldata buf) external pure returns (PolicyTableDecode.Table memory) {
        return PolicyTableDecode.decode(buf);
    }

    function hash(bytes calldata buf) external pure returns (bytes32) {
        return PolicyTableDecode.hash(buf);
    }

    function decodeAndHash(bytes calldata buf)
        external
        pure
        returns (PolicyTableDecode.Table memory t, bytes32 commitment)
    {
        return PolicyTableDecode.decodeAndHash(buf);
    }
}

/// @title PolicyTableCrossCheck
/// @notice Pins `PolicyTableDecode` against the Lean policy-table corpus
///         (`policy_table.json`, emitted by
///         `LegalKernel.Test.Bridge.CrossCheck.PolicyTableCorpus`;
///         remediation plan PT.3).
///
/// @dev    Three properties, each one Lean-side fact:
///
///           * every canonical table decodes, its fields match Lean's,
///             and re-encoding the decoded struct gives Lean's bytes
///             back (so the decoder dropped nothing);
///           * every byte string Lean refuses, the decoder refuses;
///           * the commitment equals Lean's `PolicyTable.hash`, which
///             needs a keccak-linked corpus (`_requireKeccakLinked`).
contract PolicyTableCrossCheck is CrossCheckFramework {
    string internal constant FIXTURE = "test/CrossCheck/fixtures/policy_table.json";
    string internal constant IDENTIFIER = "knomosis/policy-table/v1";

    uint8 internal constant TAG_UINT = 0x00;
    uint8 internal constant TAG_ARRAY = 0x04;
    uint8 internal constant TAG_AMOUNT = 0x06;

    PolicyTableProxy internal proxy;

    function setUp() public {
        proxy = new PolicyTableProxy();
    }

    function _fixture() internal view returns (string memory json) {
        json = vm.readFile(FIXTURE);
        _requireIdentifier(json, ".identifier", IDENTIFIER);
    }

    /// Hex STRING to bytes.  `parseJsonBytes` is avoided for the reason
    /// `CellKey.t.sol` records (it has truncated long values).
    function _bytesAt(string memory json, string memory path) internal pure returns (bytes memory) {
        return vm.parseBytes(vm.parseJsonString(json, path));
    }

    function test_domain_matches_lean() public view {
        string memory json = _fixture();
        assertEq(_bytesAt(json, ".domainHex"), PolicyTableDecode.DOMAIN, "domain prefix");
    }

    function test_canonical_tables_decode_and_round_trip() public {
        string memory json = _fixture();
        uint256 n = vm.parseJsonUint(json, ".tableCount");
        assertGt(n, 0, "empty corpus");
        for (uint256 i = 0; i < n; ++i) {
            string memory base = string.concat(".tables[", vm.toString(i), "]");
            beginEntry(vm.parseJsonString(json, string.concat(base, ".name")));
            bytes memory enc = _bytesAt(json, string.concat(base, ".encodingHex"));
            try proxy.decode(enc) returns (PolicyTableDecode.Table memory t) {
                checkEq(_encode(t), enc, "re-encoding differs from Lean's bytes");
                checkEq(
                    t.defaultRule.otherKinds,
                    vm.parseJsonBool(json, string.concat(base, ".default.otherKinds")),
                    "default otherKinds"
                );
                checkEq(
                    t.faultProofOnly,
                    vm.parseJsonBool(json, string.concat(base, ".faultProofOnly")),
                    "faultProofOnly"
                );
                for (uint256 r = 0; r < t.rows.length; ++r) {
                    string memory rb = string.concat(base, ".rows[", vm.toString(r), "]");
                    checkEq(
                        uint256(t.rows[r].signer),
                        vm.parseUint(vm.parseJsonString(json, string.concat(rb, ".signer"))),
                        "row signer"
                    );
                    _checkRule(json, string.concat(rb, ".rule"), t.rows[r].rule);
                }
                _checkRule(json, string.concat(base, ".default"), t.defaultRule);
            } catch (bytes memory err) {
                recordFailure(string.concat("decode reverted ", describeRevert(err)));
            }
        }
    }

    function test_every_lean_reject_is_refused() public {
        string memory json = _fixture();
        uint256 n = vm.parseJsonUint(json, ".rejectCount");
        assertGt(n, 0, "no rejects");
        for (uint256 i = 0; i < n; ++i) {
            string memory base = string.concat(".rejects[", vm.toString(i), "]");
            beginEntry(vm.parseJsonString(json, string.concat(base, ".reason")));
            bytes memory bad = _bytesAt(json, string.concat(base, ".bytesHex"));
            try proxy.decode(bad) returns (PolicyTableDecode.Table memory) {
                recordFailure("decoder accepted bytes Lean refuses");
            } catch {}
        }
    }

    function test_commitment_matches_lean() public {
        string memory json = _fixture();
        _requireKeccakLinked(json, ".isKeccak256Linked");
        uint256 n = vm.parseJsonUint(json, ".tableCount");
        for (uint256 i = 0; i < n; ++i) {
            string memory base = string.concat(".tables[", vm.toString(i), "]");
            beginEntry(vm.parseJsonString(json, string.concat(base, ".name")));
            bytes memory enc = _bytesAt(json, string.concat(base, ".encodingHex"));
            (, bytes32 commitment) = proxy.decodeAndHash(enc);
            checkEq(
                vm.toString(abi.encodePacked(commitment)),
                vm.parseJsonString(json, string.concat(base, ".hashHex")),
                "commitment diverges from Lean's PolicyTable.hash"
            );
        }
    }

    /// Each grant's kind and flags against Lean's JSON (the lists are
    /// covered by the byte-level re-encoding check).
    function _checkRule(string memory json, string memory path, PolicyTableDecode.Rule memory rule)
        internal
    {
        checkEq(
            rule.otherKinds,
            vm.parseJsonBool(json, string.concat(path, ".otherKinds")),
            "otherKinds"
        );
        for (uint256 g = 0; g < rule.grants.length; ++g) {
            string memory gb = string.concat(path, ".grants[", vm.toString(g), "]");
            checkEq(
                uint256(rule.grants[g].kind),
                vm.parseJsonUint(json, string.concat(gb, ".kind")),
                "grant kind"
            );
            checkEq(
                rule.grants[g].selfBound,
                vm.parseJsonBool(json, string.concat(gb, ".selfBound")),
                "grant selfBound"
            );
        }
    }

    function test_unsorted_grants_revert() public {
        // One row (signer 1) whose rule grants kind 1 then kind 0.
        bytes memory grant1 = bytes.concat(
            _head(TAG_UINT, 1),
            _head(TAG_ARRAY, 0),
            _head(TAG_UINT, 0),
            _head(TAG_ARRAY, 0),
            _head(TAG_ARRAY, 0)
        );
        bytes memory grant0 = bytes.concat(
            _head(TAG_UINT, 0),
            _head(TAG_ARRAY, 0),
            _head(TAG_UINT, 0),
            _head(TAG_ARRAY, 0),
            _head(TAG_ARRAY, 0)
        );
        bytes memory buf = bytes.concat(
            _head(TAG_ARRAY, 1),
            _head(TAG_UINT, 1),
            _head(TAG_ARRAY, 2),
            grant1,
            grant0,
            _head(TAG_UINT, 0),
            _head(TAG_ARRAY, 0),
            _head(TAG_UINT, 1),
            _head(TAG_UINT, 0)
        );
        vm.expectRevert(PolicyTableDecode.PolicyTableNotAscending.selector);
        proxy.decode(buf);
    }

    function test_hostile_row_count_reverts_on_the_cap() public {
        bytes memory buf = _head(TAG_ARRAY, type(uint64).max);
        vm.expectRevert(
            abi.encodeWithSelector(
                PolicyTableDecode.PolicyTableTooLong.selector,
                type(uint64).max,
                PolicyTableDecode.MAX_POLICY_ROWS
            )
        );
        proxy.decode(buf);
    }

    // ---- A test-side re-encoder (the Lean layout, spelled out) ----

    function _head(uint8 tag, uint256 v) internal pure returns (bytes memory out) {
        out = new bytes(9);
        out[0] = bytes1(tag);
        for (uint256 i = 0; i < 8; ++i) {
            // forge-lint: disable-next-line(unsafe-typecast)
            out[1 + i] = bytes1(uint8(v >> (8 * i)));
        }
    }

    function _amount(uint256 v) internal pure returns (bytes memory out) {
        out = new bytes(33);
        out[0] = bytes1(TAG_AMOUNT);
        for (uint256 i = 0; i < 32; ++i) {
            // forge-lint: disable-next-line(unsafe-typecast)
            out[1 + i] = bytes1(uint8(v >> (8 * i)));
        }
    }

    function _uints(uint64[] memory xs) internal pure returns (bytes memory out) {
        out = _head(TAG_ARRAY, xs.length);
        for (uint256 i = 0; i < xs.length; ++i) {
            out = bytes.concat(out, _head(TAG_UINT, xs[i]));
        }
    }

    function _option(bool present, uint64[] memory xs) internal pure returns (bytes memory) {
        if (!present) return _head(TAG_ARRAY, 0);
        return bytes.concat(_head(TAG_ARRAY, 1), _uints(xs));
    }

    function _encodeRule(PolicyTableDecode.Rule memory rule)
        internal
        pure
        returns (bytes memory out)
    {
        out = _head(TAG_ARRAY, rule.grants.length);
        for (uint256 i = 0; i < rule.grants.length; ++i) {
            PolicyTableDecode.Grant memory g = rule.grants[i];
            out = bytes.concat(
                out,
                _head(TAG_UINT, g.kind),
                _option(g.hasResources, g.resources),
                _head(TAG_UINT, g.selfBound ? 1 : 0),
                _option(g.hasCounterparties, g.counterparties),
                _head(TAG_ARRAY, g.caps.length)
            );
            for (uint256 c = 0; c < g.caps.length; ++c) {
                out = bytes.concat(out, _head(TAG_UINT, g.capResources[c]), _amount(g.caps[c]));
            }
        }
        out = bytes.concat(out, _head(TAG_UINT, rule.otherKinds ? 1 : 0));
    }

    function _encode(PolicyTableDecode.Table memory t) internal pure returns (bytes memory out) {
        out = _head(TAG_ARRAY, t.rows.length);
        for (uint256 r = 0; r < t.rows.length; ++r) {
            out = bytes.concat(out, _head(TAG_UINT, t.rows[r].signer), _encodeRule(t.rows[r].rule));
        }
        out = bytes.concat(
            out, _encodeRule(t.defaultRule), _head(TAG_UINT, t.faultProofOnly ? 1 : 0)
        );
    }
}
