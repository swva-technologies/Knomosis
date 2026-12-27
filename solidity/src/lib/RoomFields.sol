// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {CBEDecode} from "./CBEDecode.sol";
import {DealSteps} from "./DealSteps.sol";

/// @title RoomFields
/// @notice The encodings of the room actions (kinds 26 to 31), of the four
///         room cells (kinds 15 to 18) and of the deal actions (kinds 35 to
///         42): Lean's `LegalKernel/Encoding/Governance.lean` and
///         `Deals.lean`.
///
/// @dev    Each is a fixed list of fields, given here as a string with
///         one byte for each.  A proposal's list depends on its effect.
///         Every other byte string is refused, so an accepted one is the
///         encoding of exactly one value and two values are equal when
///         their bytes are.
library RoomFields {
    /// @notice A value no field of its type has.
    /// @param  value the offending value.
    error RoomFieldOutOfRange(uint64 value);

    /* One byte for each type of field. */

    // An 8-byte number ("u") is what is left.
    /// @dev A 32-byte amount.
    bytes1 internal constant AMOUNT = "m";
    /// @dev An amount that a deal can hold.  Whoever reads the word checks
    ///      its size.
    bytes1 internal constant SMALL = "l";
    /// @dev A 32-byte hash.
    bytes1 internal constant HASH = "h";
    /// @dev An L1 address.
    bytes1 internal constant ADDRESS = "a";
    /// @dev False or true.
    bytes1 internal constant BOOL = "b";
    /// @dev One of three: a choice, or a proposal's outcome.
    bytes1 internal constant THIRD = "c";
    /// @dev A side of a deal.
    bytes1 internal constant SIDE = "s";
    /// @dev The tag of an effect, which `_effect` has checked.
    bytes1 private constant TAG = "t";

    /// @dev A room: registrar, steward, charter hash, exit address,
    ///      members, and the six numbers of each rule.
    bytes private constant ROOM = "uuhauuuuuuuuuuuuu";

    /// @dev What a proposal holds after its effect: its rule, the turn it
    ///      opened in, the electorate, the three counts, the outcome.
    bytes private constant TALLY = "uuuuuuuuuuuc";

    /// @notice What an effect does, in the order of its tag.
    uint64 internal constant CHARTER = 0;
    /// @notice The second effect: new officers.
    uint64 internal constant OFFICERS = 1;
    /// @notice The third effect: a payment.
    uint64 internal constant PAYOUT = 2;
    /// @notice The fourth effect: a deal that the room pays.
    uint64 internal constant DEAL = 3;

    /// @notice Accounts from here up belong to rooms.
    uint64 internal constant FIRST_TREASURY = 0x8000000000000000;

    /// @notice The account that holds a room's money.  Mirrors
    ///         `Governance.treasuryOf`.
    /// @param  room the room's number.
    /// @return the account.
    function treasuryOf(uint64 room) internal pure returns (uint64) {
        return FIRST_TREASURY | room;
    }

    /// @notice Where the effect starts in the fields of kinds 28 and 31.
    uint256 internal constant EFFECT_AT = 18;

    /// @notice Where a deal's terms start in the fields of kinds 28 and 31.
    uint256 internal constant TERMS_AT = 27;

    /// @notice Whether the effect of a room action is a deal.
    /// @param  fields the fields of an action of kind 28 or 31.
    function isDeal(bytes calldata fields) internal pure returns (bool) {
        (uint64 tag,) = CBEDecode.readUint(fields, EFFECT_AT);
        return tag == DEAL;
    }

    /// @dev The fields of the effect that starts at `offset`.
    function _effect(bytes calldata data, uint256 offset) private pure returns (bytes memory list) {
        (uint64 tag,) = CBEDecode.readUint(data, offset);
        list = effectFields(tag);
        if (list.length == 0) revert RoomFieldOutOfRange(tag);
    }

    /// @notice The fields of an effect, its tag first.
    /// @param  tag the effect's tag.
    /// @return one byte for each field; none where no effect has this tag.
    function effectFields(uint64 tag) internal pure returns (bytes memory) {
        if (tag == CHARTER) return "thauuuuuuuuuuuu";
        if (tag == OFFICERS) return "tuu";
        if (tag == PAYOUT) return "tuum";
        if (tag == DEAL) return "thuuuuullul";
        return "";
    }

    /// @notice The fields of a room action, up to the effect of the two
    ///         kinds that hold one, or of a deal action.
    /// @param  kind the action's kind, 26 to 31 or 35 to 42.
    /// @return one byte for each field.
    function actionFields(uint8 kind) internal pure returns (bytes memory) {
        if (kind == 26) return "uuuhauuuuuuuuuuuu";
        if (kind == 27) return "uub";
        if (kind == 29) return "uuc";
        if (kind <= 31) return "uu";
        if (kind == 35) return "ull";
        if (kind == 37) return "uhuuuuullul";
        if (kind == 39) return "uuumhum";
        if (kind == 40) return "uuubuuuusum";
        if (kind == 41) return "uuuum";
        if (kind == 42) return "uuuuuummm";
        // setPlace and accept.
        return "uuu";
    }

    /// @notice Whether a room action of this kind ends in an effect.
    /// @param  kind the action's kind, 26 to 31.
    /// @return true for a proposal and for its enactment.
    function hasEffect(uint8 kind) internal pure returns (bool) {
        return kind == 28 || kind == 31;
    }

    /// @notice The EIP-712 word of each field of a room or deal action.
    /// @param  kind the action's kind, 26 to 31 or 35 to 42.
    /// @param  fields its fields; refused unless they are an encoding.
    /// @return the words.
    function actionWords(uint8 kind, bytes calldata fields)
        internal
        pure
        returns (bytes32[] memory)
    {
        bytes memory list = actionFields(kind);
        if (hasEffect(kind)) list = bytes.concat(list, _effect(fields, EFFECT_AT));
        return _words(fields, list);
    }

    /// @notice Refuse a room cell's value that is not an encoding.
    /// @param  cellKind the cell's kind, 15 to 18.
    /// @param  value its value; empty where the cell is absent.
    function requireCell(uint8 cellKind, bytes calldata value) internal pure {
        if (value.length == 0) return;
        bytes memory list;
        if (cellKind == 15) list = ROOM;
        else if (cellKind == 16) list = "u";
        else if (cellKind == 17) list = bytes.concat(_effect(value, 0), TALLY);
        else list = "c";
        _words(value, list);
        // The terms of a proposed deal follow the effect's tag.
        if (cellKind == 17 && uint8(value[1]) == DEAL && !DealSteps.termsFit(value[9:])) {
            revert RoomFieldOutOfRange(DEAL);
        }
    }

    /// @dev Read `data` as exactly the fields `list` names.
    function _words(bytes calldata data, bytes memory list)
        private
        pure
        returns (bytes32[] memory words)
    {
        words = new bytes32[](list.length);
        uint256 offset;
        uint256 count;
        for (uint256 i = 0; i < list.length; i++) {
            bytes1 field = list[i];
            if (field == AMOUNT || field == SMALL) {
                uint256 amount;
                (amount, offset) = CBEDecode.readAmount(data, offset);
                words[count++] = bytes32(amount);
            } else if (field == HASH) {
                bytes32 hash;
                (hash, offset) = CBEDecode.readBytes32Exact(data, offset);
                words[count++] = keccak256(abi.encode(hash));
            } else if (field == ADDRESS) {
                address account;
                (account, offset) = CBEDecode.readAddressExact(data, offset);
                words[count++] = bytes32(uint256(uint160(account)));
            } else {
                uint64 value;
                (value, offset) = CBEDecode.readUint(data, offset);
                if (field == BOOL || field == SIDE ? value > 1 : field == THIRD && value > 2) {
                    revert RoomFieldOutOfRange(value);
                }
                if (field == THIRD) {
                    // The word a voter reads in the wallet.
                    words[count++] = keccak256(
                        value == 0 ? bytes("approve") : value == 1 ? bytes("reject") : bytes("abstain")
                    );
                } else if (field == SIDE) {
                    words[count++] = keccak256(value == 0 ? bytes("payer") : bytes("payee"));
                } else if (field != TAG) {
                    words[count++] = bytes32(uint256(value));
                }
            }
        }
        CBEDecode.assertFullyConsumed(data, offset);
        // An effect's tag has no word of its own.
        assembly ("memory-safe") {
            mstore(words, count)
        }
    }
}
