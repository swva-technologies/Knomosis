// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {deploymentIdOf} from "src/lib/DeploymentId.sol";
import {Limits} from "src/lib/LedgerAction.sol";
import {SignInput} from "src/lib/SignInput.sol";
import {StepWrites} from "src/lib/StepWrites.sol";
import {CrossCheckFramework} from "./Framework.t.sol";

/// @dev Foundry's own EIP-712, which the vendored `Vm` does not declare.
interface VmTypedData {
    /// @notice Hash an `eth_signTypedData_v4` document.
    /// @param  jsonData the document.
    /// @return the digest a wallet signs.
    function eip712HashTypedData(string calldata jsonData) external pure returns (bytes32);
}

/// @title SigningInputCrossCheck
/// @notice Pins `SignInput.sol` to Lean's `Authority.signingInput` over
///         the corpus `LegalKernel.Test.Bridge.CrossCheck.SigningInput`
///         writes, and both to Foundry's EIP-712.
///
/// @dev    The corpus gives each row's packed fields, EIP-712 type and
///         66-byte message.  The digest is rebuilt from the packed
///         fields alone, so a wrong type string, width or member order
///         differs from Lean on some row.  Foundry then hashes the same
///         row as the document a wallet is given, built here from Lean's
///         type string: that is what makes the message EIP-712 and not
///         merely the same on both sides.
contract SigningInputCrossCheck is CrossCheckFramework {
    string internal constant FIXTURE = "test/CrossCheck/fixtures/signing_input.json";

    /// The corpus schema this suite is written against.
    string internal constant IDENTIFIER = "knomosis-faultproof/signing-input/v5";

    /// Limits for the rows that revert before anyone reads them.
    Limits internal none;

    struct Row {
        uint8 kind;
        bytes fields;
        uint64 signer;
        uint64 nonce;
        Limits limits;
        uint256 chainId;
        address bridge;
        string typeString;
        bytes message;
    }

    function _row(string memory json, string memory base) internal pure returns (Row memory r) {
        r.kind = uint8(vm.parseJsonUint(json, string.concat(base, ".kind")));
        r.fields = _bytes(json, base, ".fieldsHex");
        r.signer = uint64(vm.parseJsonUint(json, string.concat(base, ".signer")));
        r.nonce = uint64(vm.parseJsonUint(json, string.concat(base, ".nonce")));
        r.limits = Limits(
            uint64(vm.parseJsonUint(json, string.concat(base, ".maxCharge"))),
            uint64(vm.parseJsonUint(json, string.concat(base, ".lastTurn"))),
            vm.parseJsonBool(json, string.concat(base, ".relayOnly"))
        );
        r.chainId = vm.parseJsonUint(json, string.concat(base, ".chainId"));
        r.bridge = vm.parseJsonAddress(json, string.concat(base, ".bridge"));
        r.typeString = vm.parseJsonString(json, string.concat(base, ".typeString"));
        r.message = _bytes(json, base, ".signingInputHex");
    }

    function _bytes(string memory json, string memory base, string memory key)
        internal
        pure
        returns (bytes memory)
    {
        return vm.parseBytes(vm.parseJsonString(json, string.concat(base, key)));
    }

    /// Lean, this library and Foundry agree on every row.
    function test_digest_matches_lean_and_foundry() public {
        string memory json = vm.readFile(FIXTURE);
        _requireIdentifier(json, ".header.identifier", IDENTIFIER);
        uint256 count = vm.parseJsonUint(json, ".header.count");
        assertGt(count, 0, "empty corpus");

        for (uint256 i = 0; i < count; ++i) {
            string memory base = string.concat(".entries[", vm.toString(i), "]");
            beginEntry(base);
            Row memory r = _row(json, base);
            bytes32 id = deploymentIdOf(r.chainId, r.bridge);
            assertEq(
                abi.encodePacked(id),
                _bytes(json, base, ".deploymentIdHex"),
                string.concat("Lean has another id at ", base)
            );
            bytes32 digest = this.signingDigest(
                r.kind, r.fields, r.signer, r.nonce, r.limits, id);
            assertEq(digest, keccak256(r.message), string.concat("Lean differs at ", base));
            assertEq(
                digest,
                VmTypedData(address(vm)).eip712HashTypedData(_document(r)),
                string.concat("Foundry differs at ", base)
            );
        }
    }

    /// Retired kinds and the first unassigned one revert.
    function test_unknown_and_retired_kinds_revert() public {
        uint8[12] memory refused = [8, 9, 10, 11, 17, 18, 21, 22, 23, 24, 25, 48];
        for (uint256 i = 0; i < refused.length; i++) {
            vm.expectRevert(
                abi.encodeWithSelector(SignInput.UnknownActionKind.selector, refused[i])
            );
            this.signingDigest(refused[i], "", 0, 0, none, 0);
        }
    }

    /// Fields shorter or longer than a transfer's 56 bytes revert.
    function test_wrong_length_fields_revert() public {
        uint256[4] memory lengths = [uint256(0), 24, 55, 57];
        for (uint256 i = 0; i < lengths.length; i++) {
            vm.expectRevert(
                abi.encodeWithSelector(
                    SignInput.FieldsWrongLength.selector, 0, lengths[i], 56
                )
            );
            this.signingDigest(0, new bytes(lengths[i]), 0, 0, none, 0);
        }
    }

    /// A replaced key's fields must reach past the actor id.
    function test_short_fixed_prefix_reverts() public {
        vm.expectRevert(
            abi.encodeWithSelector(SignInput.FieldsWrongLength.selector, 4, 7, 8)
        );
        this.signingDigest(4, new bytes(7), 0, 0, none, 0);
    }

    /// @dev External because the library reads the fields as calldata.
    function signingDigest(
        uint8 kind,
        bytes calldata fields,
        uint64 signer,
        uint64 nonce,
        Limits calldata limits,
        bytes32 deploymentId
    ) external pure returns (bytes32) {
        return SignInput.signingDigest(kind, fields, signer, nonce, limits, deploymentId);
    }

    /// @dev The `eth_signTypedData_v4` document of a row.  Its members
    ///      are read off the type string, `Name(type name,...)`, and
    ///      their values cut from the fields by the type.
    function _document(Row memory r) internal pure returns (string memory) {
        string[] memory head = vm.split(r.typeString, "(");
        string[] memory members = vm.split(vm.replace(head[1], ")", ""), ",");
        string memory types;
        string memory values;
        uint256 offset = 0;
        bool tagged = StepWrites.isRoomAction(r.kind) || StepWrites.isDealAction(r.kind)
            || StepWrites.isAgentAction(r.kind);
        for (uint256 i = 0; i < members.length; i++) {
            string[] memory m = vm.split(members[i], " ");
            string memory value;
            if (i + 5 >= members.length) {
                value = _signed(r, i + 5 - members.length);
            } else if (tagged) {
                // An effect's tag names no member: the type does.
                if (i == 2 && (r.kind == 28 || r.kind == 31)) offset += 9;
                (value, offset) = r.kind == 40 && _same(m[1], "choice")
                    ? (_side(r.fields, offset), offset + 9)
                    : _taggedField(r.fields, offset, m[0]);
            } else {
                (value, offset) = _field(r.fields, offset, m[0]);
            }
            string memory comma = i == 0 ? "" : ",";
            types =
                string.concat(types, comma, '{"name":"', m[1], '","type":"', m[0], '"}');
            values = string.concat(values, comma, '"', m[1], '":"', value, '"');
        }
        assertEq(offset, r.fields.length, "the type string does not cover the fields");
        return string.concat(
            '{"types":{"EIP712Domain":[{"name":"name","type":"string"},',
            '{"name":"version","type":"string"},{"name":"chainId","type":"uint256"},',
            '{"name":"verifyingContract","type":"address"}],"',
            string.concat(head[0], '":[', types, ']},"primaryType":"', head[0]),
            string.concat(
                '","domain":{"name":"Knomosis","version":"1","chainId":',
                vm.toString(r.chainId),
                ',"verifyingContract":"',
                vm.toString(r.bridge)
            ),
            string.concat('"},"message":{', values, "}}")
        );
    }

    /// @dev The value of the `i`th of the members every type ends in.
    function _signed(Row memory r, uint256 i) internal pure returns (string memory) {
        if (i == 4) return vm.toString(r.limits.relayOnly);
        return vm.toString(uint256(
            i == 0 ? r.signer : i == 1 ? r.nonce : i == 2 ? r.limits.maxCharge : r.limits.lastTurn));
    }

    /// @dev The value of the field of type `t` at `offset`, and where the
    ///      next field starts.
    function _field(bytes memory fields, uint256 offset, string memory t)
        internal
        pure
        returns (string memory value, uint256 next)
    {
        uint256 width = _width(t, fields.length - offset);
        bytes memory cut = _slice(fields, offset, width);
        value = _isUint(t) ? vm.toString(vm.parseUint(vm.toString(cut))) : vm.toString(cut);
        next = offset + width;
    }

    /// @dev What a juror picks.
    function _side(bytes memory fields, uint256 offset) internal pure returns (string memory) {
        return fields[offset + 1] == 0 ? "payer" : "payee";
    }

    /// @dev The same for an action of a room, a deal or an agent, whose fields are the ledger's own
    ///      encoding: a tag byte, then a number least significant byte
    ///      first, or a length in that form and the bytes.
    function _taggedField(bytes memory fields, uint256 offset, string memory t)
        internal
        pure
        returns (string memory value, uint256 next)
    {
        next = offset + (_same(t, "uint256") ? 33 : 9);
        uint256 number;
        for (uint256 i = next - 1; i > offset; i--) {
            number = number << 8 | uint8(fields[i]);
        }
        if (_isUint(t)) return (vm.toString(number), next);
        if (_same(t, "bool")) return (number == 1 ? "true" : "false", next);
        if (_same(t, "string")) {
            return (number == 0 ? "approve" : number == 1 ? "reject" : "abstain", next);
        }
        return (vm.toString(_slice(fields, next, number)), next + number);
    }

    function _isUint(string memory t) internal pure returns (bool) {
        return _same(t, "uint64") || _same(t, "uint256");
    }

    function _width(string memory t, uint256 rest) internal pure returns (uint256) {
        if (_same(t, "uint64")) return 8;
        if (_same(t, "uint256")) return 32;
        if (_same(t, "address")) return 20;
        require(_same(t, "bytes"), "a member type the corpus does not use");
        return rest;
    }

    function _same(string memory a, string memory b) internal pure returns (bool) {
        return keccak256(bytes(a)) == keccak256(bytes(b));
    }

    function _slice(bytes memory b, uint256 offset, uint256 width)
        internal
        pure
        returns (bytes memory cut)
    {
        cut = new bytes(width);
        for (uint256 i = 0; i < width; i++) {
            cut[i] = b[offset + i];
        }
    }
}
