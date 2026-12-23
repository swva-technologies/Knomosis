// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {CBEDecode} from "./CBEDecode.sol";

/// @title RoomFields
/// @notice The encodings of the room actions (kinds 26 to 31) and of the
///         four room cells (kinds 15 to 18): Lean's
///         `LegalKernel/Encoding/Governance.lean`.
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
    bytes1 private constant AMOUNT = "m";
    /// @dev A 32-byte hash.
    bytes1 private constant HASH = "h";
    /// @dev An L1 address.
    bytes1 private constant ADDRESS = "a";
    /// @dev False or true.
    bytes1 private constant BOOL = "b";
    /// @dev One of three: a choice, or a proposal's outcome.
    bytes1 private constant THIRD = "c";
    /// @dev The tag of an effect, which `_effect` has checked.
    bytes1 private constant TAG = "t";

    /// @dev A room: registrar, steward, charter hash, exit address,
    ///      members, and the five numbers of each rule.
    bytes private constant ROOM = "uuhauuuuuuuuuuu";

    /// @dev What a proposal holds after its effect: its rule, the turn it
    ///      opened in, the electorate, the three counts, the outcome.
    bytes private constant TALLY = "uuuuuuuuuuc";

    /// @notice What an effect does, in the order of its tag.
    uint64 internal constant CHARTER = 0;
    /// @notice The second effect: new officers.
    uint64 internal constant OFFICERS = 1;
    /// @notice The third effect: a payment.
    uint64 internal constant PAYOUT = 2;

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

    /// @dev The fields of the effect that starts at `offset`.
    function _effect(bytes calldata data, uint256 offset) private pure returns (bytes memory) {
        (uint64 tag,) = CBEDecode.readUint(data, offset);
        if (tag == CHARTER) return "thauuuuuuuuuu";
        if (tag == OFFICERS) return "tuu";
        if (tag == PAYOUT) return "tuum";
        revert RoomFieldOutOfRange(tag);
    }

    /// @notice The EIP-712 word of each field of a room action.
    /// @param  kind the action's kind, 26 to 31.
    /// @param  fields its fields; refused unless they are an encoding.
    /// @return the words.
    function actionWords(uint8 kind, bytes calldata fields)
        internal
        pure
        returns (bytes32[] memory)
    {
        bytes memory list;
        if (kind == 26) list = "uuuhauuuuuuuuuu";
        else if (kind == 27) list = "uub";
        else if (kind == 29) list = "uuc";
        else if (kind == 30) list = "uu";
        else list = bytes.concat("uu", _effect(fields, EFFECT_AT));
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
            if (field == AMOUNT) {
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
                if (field == BOOL ? value > 1 : field == THIRD && value > 2) {
                    revert RoomFieldOutOfRange(value);
                }
                if (field == THIRD) {
                    // The word a voter reads in the wallet.
                    words[count++] = keccak256(
                        value == 0 ? bytes("approve") : value == 1 ? bytes("reject") : bytes("abstain")
                    );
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
