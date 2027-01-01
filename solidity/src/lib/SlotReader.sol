// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {CBEDecode} from "./CBEDecode.sol";
import {DealSteps} from "./DealSteps.sol";
import {Approval, Limits} from "./LedgerAction.sol";
import {RoomFields} from "./RoomFields.sol";
import {StepWrites} from "./StepWrites.sol";

/// @title SlotReader
/// @notice What a slot of a blob holds: an action, or nothing.  Lean's
///         `headResult postedCodec`, in `LegalKernel/Encoding/BlobSlots.lean`
///         and `PostedAction.lean`.
///
/// @dev    Every input has an answer.  Nothing here reverts on what the
///         elements hold, because a dispute over a slot that made the
///         verifier revert could not be decided.
///
///         Lean reads an action and compares the slots it would be written
///         to with the ones it claims.  Here each step refuses what that
///         comparison would: a number with a leading zero byte, a
///         continuation slot that starts something, bytes after the action
///         that are not zero, and a slot more than the action needs.
library SlotReader {
    /// @notice An action as a slot holds it.
    struct Posted {
        /// Whether the slot holds one.  Where it does not, the rest is empty.
        bool found;
        /// How many slots it takes, this one included.
        uint256 slots;
        /// Its kind.
        uint8 kind;
        /// Who signed it.
        uint64 signer;
        /// Its signature, and the limits that is over.
        Approval approval;
        /// Its fields, as the step verifier takes them.
        bytes fields;
    }

    /// @dev Where a reader stands in memory.  Reading past `end`, or
    ///      anything malformed, sets `bad` for good; a reader that is bad
    ///      goes on returning values and never leaves the bytes it has.
    struct Cursor {
        uint256 pos;
        uint256 end;
        bool bad;
    }

    /// @notice The most slots one action takes.
    uint256 internal constant MAX_ACTION_SLOTS = 10;

    /// @notice The most bytes of a policy's encoding.  Mirrors
    ///         `Authority.LocalPolicy.MAX_POLICY_ENCODE_BYTES`.
    uint256 internal constant MAX_POLICY_BYTES = 1024;

    /// @notice The slots a blob holds.
    uint256 internal constant BLOB_SLOTS = 1024;

    /// @dev Field elements in a slot, and the bytes of an action they carry.
    uint256 private constant ELEMENTS = 4;
    uint256 internal constant CONTENT = 123;

    uint256 private constant SIGNATURE = 65;
    uint256 private constant KEY = 33;
    uint256 private constant HASH = 32;
    uint256 private constant ADDRESS = 20;

    /// @notice Read the slot that starts at `elements[from]`.
    /// @param  elements the field elements of slots that follow each other,
    ///         up to the end of their batch or nine slots past this one.
    /// @param  from the slot's first element.
    /// @return posted what the slot holds.
    function read(bytes32[] memory elements, uint256 from)
        internal
        pure
        returns (Posted memory posted)
    {
        (Cursor memory c, uint256 slots) = _claim(elements, from);
        if (slots == 0) return posted;
        uint256 start = c.pos;

        // A number read from eight bytes, or one, fits in as many.
        // forge-lint: disable-next-line(unsafe-typecast)
        uint64 signer = uint64(_short(c, 8));
        bytes memory signature = _copy(c.pos, SIGNATURE);
        _skip(c, SIGNATURE);
        Limits memory limits = _limits(c);
        (uint8 kind, bytes memory fields) = _action(c);

        // The action ends in its last slot, and zeros follow it.
        if (c.bad || c.pos - start <= CONTENT * (slots - 1) || !_zeros(c.pos, c.end)) return posted;
        return Posted(true, slots, kind, signer, Approval(signature, limits), fields);
    }

    /// @notice Read an action in its short form, as the queue records one.
    /// @return found  whether the bytes are one and nothing else.
    /// @return kind   its kind.
    /// @return fields its fields, as the step verifier takes them.
    function readAction(bytes calldata short)
        internal
        pure
        returns (bool found, uint8 kind, bytes memory fields)
    {
        // Room for a word read at the end.
        bytes memory content = bytes.concat(short, bytes32(0));
        Cursor memory c;
        assembly ("memory-safe") {
            mstore(c, add(content, 32))
        }
        c.end = c.pos + short.length;
        (kind, fields) = _action(c);
        found = !c.bad && c.pos == c.end;
    }

    /// @dev Read a signer's limits.  Mirrors `readLimits`.
    function _limits(Cursor memory c) private pure returns (Limits memory limits) {
        uint256 flags = _byte(c);
        if (flags > 1) c.bad = true;
        limits.relayOnly = flags == 1;
        // forge-lint: disable-next-line(unsafe-typecast)
        limits.maxCharge = uint64(_short(c, 8));
        // forge-lint: disable-next-line(unsafe-typecast)
        limits.lastTurn = uint64(_short(c, 8));
    }

    /// @dev Read an action's kind and fields.
    function _action(Cursor memory c) private pure returns (uint8 kind, bytes memory fields) {
        // forge-lint: disable-next-line(unsafe-typecast)
        kind = uint8(_byte(c));
        fields = kind == 15
            ? _policy(c)
            : StepWrites.isRoomAction(kind)
                ? _room(c, kind)
                : StepWrites.isDealAction(kind) || StepWrites.isAgentAction(kind)
                    ? _deal(c, kind) : _plain(c, kind);
    }

    /// @dev The bytes the first slot claims, put side by side.  No slots
    ///      where it claims none, more than there are, or one that is not
    ///      a continuation.
    function _claim(bytes32[] memory elements, uint256 from)
        private
        pure
        returns (Cursor memory c, uint256 slots)
    {
        if (elements.length < from + ELEMENTS) return (c, 0);
        slots = uint8(elements[from][1]);
        if (slots > MAX_ACTION_SLOTS || from + slots * ELEMENTS > elements.length) return (c, 0);

        // Each element's bytes are stored from the left, and the zeros
        // after them are overwritten by the next one's.
        bytes memory content = new bytes(CONTENT * slots + 32);
        uint256 to;
        assembly ("memory-safe") {
            to := add(content, 32)
        }
        c.pos = to;
        c.end = to + CONTENT * slots;
        for (uint256 i = 0; i < slots * ELEMENTS; ++i) {
            uint256 element = uint256(elements[from + i]);
            bool head = i % ELEMENTS == 0;
            // Above an element's own bytes stands a zero, and in the slots
            // after the first a second one.
            if (element >> (head && i != 0 ? 240 : 248) != 0) return (c, 0);
            assembly ("memory-safe") {
                mstore(to, shl(add(8, mul(8, head)), element))
            }
            to += head ? 30 : 31;
        }
    }

    /* ------------------------------ Fields ----------------------------- */

    /// @dev One byte for each field of a kind that is no room's and no
    ///      policy: "u" a number of 8 bytes, "m" an amount, "k" a key, "a"
    ///      an address.  A kind nobody uses sets `bad`.
    function _layout(Cursor memory c, uint8 kind) private pure returns (bytes memory) {
        if (kind == 0) return "uuum";
        if (kind == 4) return "uk";
        if (kind == 13) return "uumu";
        if (kind == 14) return "uumam";
        if (kind == 16) return "";
        if (kind == 19) return "ummum";
        if (kind == 20) return "uu";
        if (kind == 32) return "u";
        if (kind == 33) return "uumm";
        if (kind == 34) return "uuum";
        c.bad = true;
        return "";
    }

    /// @dev A key's length: that of a compressed key, or 0 in a replaceKey,
    ///      which switches the account's signing off.  Any other is `bad`.
    function _keySize(Cursor memory c, uint8 kind) private pure returns (uint256 size) {
        size = _byte(c);
        if (size != KEY && !(size == 0 && kind == 4)) {
            c.bad = true;
            size = 0;
        }
    }

    /// @dev Read the short form of the fields and write each in its full
    ///      width, highest byte first (`actionFieldsForL1`).
    function _plain(Cursor memory c, uint8 kind) private pure returns (bytes memory fields) {
        bytes memory list = _layout(c, kind);
        // No field is wider than a key.
        fields = new bytes(KEY * list.length + 32);
        uint256 start;
        assembly ("memory-safe") {
            start := add(fields, 32)
        }
        uint256 to = start;
        uint256 sum;
        for (uint256 i = 0; i < list.length; ++i) {
            bytes1 field = list[i];
            if (field == "k" || field == "a") {
                // A key's first byte says how long it is.
                uint256 size = field == "k" ? _keySize(c, kind) : ADDRESS;
                uint256 from = c.pos;
                _skip(c, size);
                assembly ("memory-safe") {
                    mstore(to, mload(from))
                    mstore(add(to, 32), mload(add(from, 32)))
                }
                to += size;
            } else {
                uint256 width = field == "m" ? 32 : 8;
                uint256 value = _short(c, width);
                assembly ("memory-safe") {
                    mstore(to, shl(sub(256, shl(3, width)), value))
                }
                to += width;
                // The ledger's record of a deposit holds the sum of the
                // amounts for the user and for the pool.
                if (kind == 19 && (i == 1 || i == 2)) {
                    unchecked {
                        sum += value;
                        if (sum < value) c.bad = true;
                    }
                }
            }
        }
        assembly ("memory-safe") {
            // Bytes past the last field are not part of it.
            mstore(fields, sub(to, start))
        }
    }

    /// @dev Read a policy through: a list of clauses, already in CBE.
    ///      Mirrors `LocalPolicy.decode`.
    function _policy(Cursor memory c) private pure returns (bytes memory) {
        uint256 start = c.pos;
        uint256 clauses = _item(c, CBEDecode.TAG_ARRAY);
        for (uint256 i = 0; i < clauses && !c.bad; ++i) {
            uint256 clause = _item(c, CBEDecode.TAG_UINT);
            if (clause > 3) c.bad = true;
            // Clauses about one resource name it.
            if (clause == 1 || clause == 2) _item(c, CBEDecode.TAG_UINT);
            if (clause == 2) {
                _amount(c);
            } else {
                uint256 count = _item(c, CBEDecode.TAG_ARRAY);
                for (uint256 j = 0; j < count && !c.bad; ++j) {
                    _item(c, CBEDecode.TAG_UINT);
                }
            }
        }
        uint256 size = c.pos - start;
        if (size > MAX_POLICY_BYTES) c.bad = true;
        return _copy(start, size);
    }

    /// @dev Read a room action's fields through; they are in CBE already.
    function _room(Cursor memory c, uint8 kind) private pure returns (bytes memory) {
        uint256 start = c.pos;
        _items(c, RoomFields.actionFields(kind));
        if (RoomFields.hasEffect(kind)) {
            uint256 tag = c.pos;
            // forge-lint: disable-next-line(unsafe-typecast)
            bytes memory effect = RoomFields.effectFields(uint64(_item(c, CBEDecode.TAG_UINT)));
            if (effect.length == 0) c.bad = true;
            if (!c.bad) c.pos = tag;
            _items(c, effect);
        }
        return _copy(start, c.pos - start);
    }

    /// @dev Read the short form of a deal or agent action's fields and write each in
    ///      CBE.  A hash is its 32 bytes, and a yes or no and a side are
    ///      numbers.  An amount that no deal can hold is refused, because
    ///      nobody shows the cells of such an action.  Mirrors those
    ///      kinds of `readShortAction`.
    function _deal(Cursor memory c, uint8 kind) private pure returns (bytes memory fields) {
        bytes memory list = RoomFields.actionFields(kind);
        // No field is wider than a hash and its head.
        fields = new bytes((9 + HASH) * list.length + 32);
        uint256 start;
        assembly ("memory-safe") {
            start := add(fields, 32)
        }
        uint256 to = start;
        for (uint256 i = 0; i < list.length; ++i) {
            bytes1 field = list[i];
            uint8 tag = CBEDecode.TAG_UINT;
            uint256 value;
            uint256 size = 8;
            if (field == RoomFields.HASH) {
                (tag, value) = (CBEDecode.TAG_BYTES, HASH);
            } else if (field == RoomFields.AMOUNT || field == RoomFields.SMALL) {
                (tag, size) = (CBEDecode.TAG_AMOUNT, 32);
                value = _short(c, 32);
                if (field == RoomFields.SMALL && value >= DealSteps.SIZE_LIMIT) c.bad = true;
            } else {
                bool isBit = field == RoomFields.BOOL || field == RoomFields.SIDE;
                value = _short(c, isBit ? 1 : 8);
                if (isBit && value > 1) c.bad = true;
            }
            uint256 word = _reverse(value);
            assembly ("memory-safe") {
                mstore8(to, tag)
                mstore(add(to, 1), word)
            }
            to += 1 + size;
            if (field == RoomFields.HASH) {
                uint256 from = c.pos;
                _skip(c, HASH);
                assembly ("memory-safe") {
                    mstore(to, mload(from))
                }
                to += HASH;
            }
        }
        assembly ("memory-safe") {
            // Bytes past the last field are not part of it.
            mstore(fields, sub(to, start))
        }
    }

    /// @dev Read the items `list` names, in `RoomFields`' letters.
    function _items(Cursor memory c, bytes memory list) private pure {
        for (uint256 i = 0; i < list.length; ++i) {
            bytes1 field = list[i];
            if (field == RoomFields.AMOUNT) {
                _amount(c);
            } else if (field == RoomFields.SMALL) {
                _amount(c);
                if (_reverse(_word(c.pos - 32)) >= DealSteps.SIZE_LIMIT) c.bad = true;
            } else if (field == RoomFields.HASH || field == RoomFields.ADDRESS) {
                uint256 size = field == RoomFields.HASH ? HASH : ADDRESS;
                if (_item(c, CBEDecode.TAG_BYTES) != size) c.bad = true;
                _skip(c, size);
            } else {
                uint256 value = _item(c, CBEDecode.TAG_UINT);
                if (field == RoomFields.BOOL && value > 1) c.bad = true;
                if (field == RoomFields.THIRD && value > 2) c.bad = true;
            }
        }
    }

    /* ------------------------------- Bytes ------------------------------ */

    /// @dev Move past `size` bytes, or set `bad` where there are fewer.
    function _skip(Cursor memory c, uint256 size) private pure {
        if (size > c.end - c.pos) c.bad = true;
        else c.pos += size;
    }

    /// @dev The next byte.
    function _byte(Cursor memory c) private pure returns (uint256 value) {
        value = _word(c.pos) >> 248;
        _skip(c, 1);
    }

    /// @dev A number: how many bytes it has, at most `width`, then those
    ///      bytes, lowest first, the last of them not zero.
    function _short(Cursor memory c, uint256 width) private pure returns (uint256 value) {
        uint256 size = _byte(c);
        if (size == 0) return 0;
        if (size > width) {
            c.bad = true;
            return 0;
        }
        value = _reverse(_word(c.pos) & ~(type(uint256).max >> (8 * size)));
        if (value >> (8 * (size - 1)) == 0) c.bad = true;
        _skip(c, size);
    }

    /// @dev A CBE item with an 8-byte value.
    function _item(Cursor memory c, uint8 tag) private pure returns (uint256 value) {
        if (_byte(c) != tag) c.bad = true;
        value = _reverse(_word(c.pos) & ~(type(uint256).max >> 64));
        _skip(c, 8);
    }

    /// @dev A CBE amount.
    function _amount(Cursor memory c) private pure {
        if (_byte(c) != CBEDecode.TAG_AMOUNT) c.bad = true;
        _skip(c, 32);
    }

    /// @dev The word that starts at `at`.
    function _word(uint256 from) private pure returns (uint256 word) {
        assembly ("memory-safe") {
            word := mload(from)
        }
    }

    /// @dev `size` bytes from `from` on, in memory of their own.
    function _copy(uint256 from, uint256 size) private pure returns (bytes memory out) {
        out = new bytes(size);
        assembly ("memory-safe") {
            for { let i := 0 } lt(i, size) { i := add(i, 32) } {
                mstore(add(add(out, 32), i), mload(add(from, i)))
            }
        }
    }

    /// @dev Whether only zeros stand from `from` to `end`.
    function _zeros(uint256 from, uint256 end) private pure returns (bool) {
        uint256 bits;
        for (; from < end; from += 32) {
            uint256 word = _word(from);
            bits |= end - from < 32 ? word >> (8 * (32 - (end - from))) : word;
        }
        return bits == 0;
    }

    /// @dev The 32 bytes of a word in reverse.
    function _reverse(uint256 x) private pure returns (uint256) {
        x = ((x & 0xFF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00) >> 8)
            | ((x & 0x00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF) << 8);
        x = ((x & 0xFFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000) >> 16)
            | ((x & 0x0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF) << 16);
        x = ((x & 0xFFFFFFFF00000000FFFFFFFF00000000FFFFFFFF00000000FFFFFFFF00000000) >> 32)
            | ((x & 0x00000000FFFFFFFF00000000FFFFFFFF00000000FFFFFFFF00000000FFFFFFFF) << 32);
        x = ((x & 0xFFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF0000000000000000) >> 64)
            | ((x & 0x0000000000000000FFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF) << 64);
        return (x >> 128) | (x << 128);
    }
}
