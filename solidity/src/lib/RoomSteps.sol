// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {CBEDecode} from "./CBEDecode.sol";
import {CBEEncode} from "./CBEEncode.sol";
import {DealSteps} from "./DealSteps.sol";
import {RoomFields} from "./RoomFields.sol";
import {SmtMultiVerifier} from "./SmtMultiVerifier.sol";
import {StepWrites} from "./StepWrites.sol";

/// @title RoomSteps
/// @notice The laws of the room actions (kinds 26 to 31), on the cells a
///         step opens: Lean's `Governance.RoomAction.apply`
///         (`LegalKernel/Governance/Action.lean`, Genesis Plan §8.11).
///
/// @dev    A law that does not apply leaves every cell as it was: that is
///         a no-op, not a refusal of the step.  The records are changed in
///         place, at the offsets their encodings fix.  `RoomFields` has
///         checked them and the action's fields first.
library RoomSteps {
    /* Where `KnomosisStepLaws` puts each cell; empty where a cell is absent
       or the step does not open it. */

    /// @dev The room.
    uint256 private constant ROOM = 0;
    /// @dev One member's role: the signer's, or that of the account the
    ///      registrar admits or removes.
    uint256 private constant ROLE = 1;
    /// @dev The proposal.
    uint256 private constant PROPOSAL = 2;
    /// @dev The signer's vote.
    uint256 private constant VOTE = 3;

    /* Where a room's record holds each field. */
    uint256 private constant ROOM_STEWARD = 9;
    uint256 private constant ROOM_CHARTER_HASH = 18;
    uint256 private constant ROOM_MEMBERS = 88;
    uint256 private constant ROOM_CHARTER_RULE = 97;
    uint256 private constant ROOM_PAYOUT_RULE = 151;

    /* Where a rule holds each field: the quorum is first. */
    uint256 private constant RULE_THRESHOLD = 9;
    uint256 private constant RULE_MIN_APPROVALS = 18;
    uint256 private constant RULE_WINDOW = 27;
    uint256 private constant RULE_DELAY = 36;
    uint256 private constant RULE_GRACE = 45;
    uint256 private constant RULE_LEN = 54;

    /* Where a proposal holds each field, from the end of its effect. */
    uint256 private constant OPENED = 54;
    uint256 private constant ELECTORATE = 63;
    uint256 private constant APPROVE = 72;
    uint256 private constant REJECT = 81;
    uint256 private constant ABSTAIN = 90;
    uint256 private constant OUTCOME = 99;
    uint256 private constant TALLY_LEN = 108;

    /* A proposal's outcomes; pending is zero. */
    uint64 private constant ENACTED = 1;
    uint64 private constant CANCELLED = 2;

    /// @notice Apply a room action to the cells it opened, in place.
    /// @param  cells their values before the step.
    /// @param  kind the action's kind, 26 to 31.
    /// @param  fields the action's fields.
    /// @param  signer the action's signer.
    /// @param  turn the step's turn.
    /// @param  opened every cell the step opens.
    /// @return applies whether the law applies.
    function run(
        bytes[16] memory cells,
        uint8 kind,
        bytes calldata fields,
        uint64 signer,
        uint64 turn,
        StepWrites.OpenedCell[] calldata opened
    ) internal pure returns (bool applies) {
        if (kind == 26) return _open(cells, fields);
        if (kind == 27) return _setRole(cells, fields, signer, turn);
        if (kind == 28) return _propose(cells, fields, turn);
        if (kind == 29) return _castVote(cells, fields, turn);
        if (kind == 30) return _cancel(cells, signer);
        return _enact(cells, DealSteps.readPool(opened), fields, turn);
    }

    /* ---------------------------------------------------------- */
    /* The six laws                                               */
    /* ---------------------------------------------------------- */

    /// @dev The fields are the room's number and then the room, without
    ///      its count of members.
    function _open(bytes[16] memory cells, bytes calldata fields) private pure returns (bool applies) {
        if (_field(fields, 0) >= RoomFields.ROOM_LIMIT || cells[ROOM].length != 0
            || !_rulesValid(fields)) return false;
        cells[ROOM] = bytes.concat(
            fields[9:9 + ROOM_MEMBERS], CBEEncode.uintValue(0), fields[9 + ROOM_MEMBERS:]);
        applies = true;
    }

    function _setRole(bytes[16] memory cells, bytes calldata fields, uint64 signer, uint64 turn)
        private
        pure
        returns (bool applies)
    {
        bytes memory room = cells[ROOM];
        if (room.length == 0 || signer != _num(room, 0)) return false;
        uint64 members = _num(room, ROOM_MEMBERS);
        if (_field(fields, 18) == 1) {
            if (cells[ROLE].length != 0 || members == type(uint64).max) return false;
            cells[ROLE] = CBEEncode.uintValue(turn);
            put(room, ROOM_MEMBERS, members + 1);
        } else {
            if (cells[ROLE].length == 0) return false;
            cells[ROLE] = "";
            // The count of a room that has a member is above zero; Lean's
            // `UInt64` wraps where it is not.
            unchecked { put(room, ROOM_MEMBERS, members - 1); }
        }
        applies = true;
    }

    function _propose(bytes[16] memory cells, bytes calldata fields, uint64 turn)
        private
        pure
        returns (bool applies)
    {
        bytes memory room = cells[ROOM];
        if (room.length == 0 || cells[ROLE].length == 0 || cells[PROPOSAL].length != 0) {
            return false;
        }
        uint64 effect = _field(fields, RoomFields.EFFECT_AT);
        if (!_effectValid(effect, fields, _num(room, ROOM_MEMBERS))) return false;
        // Nine zero bytes encode zero, so the counts start at zero and the
        // outcome is pending.
        bytes memory proposal =
            bytes.concat(fields[RoomFields.EFFECT_AT:], new bytes(TALLY_LEN));
        uint256 tally = proposal.length - TALLY_LEN;
        uint256 rule =
            effect >= RoomFields.PAYOUT ? ROOM_PAYOUT_RULE : ROOM_CHARTER_RULE;
        for (uint256 i = 0; i < RULE_LEN; i += 9) {
            put(proposal, tally + i, _num(room, rule + i));
        }
        put(proposal, tally + OPENED, turn);
        put(proposal, tally + ELECTORATE, _num(room, ROOM_MEMBERS));
        cells[PROPOSAL] = proposal;
        applies = true;
    }

    /// @dev Mirrors `Effect.valid`: a charter's rules are valid, a budget has
    ///      periods, and a payment to all members is an amount and is for
    ///      all of them.
    function _effectValid(uint64 effect, bytes calldata fields, uint64 members)
        private
        pure
        returns (bool)
    {
        if (effect == RoomFields.CHARTER) return _rulesValid(fields);
        uint256 effectAt = RoomFields.EFFECT_AT;
        if (effect == RoomFields.ALLOWANCE) {
            (uint256 perPeriod,) = CBEDecode.readAmount(fields, effectAt + 69);
            return perPeriod == 0 || _field(fields, effectAt + 102) != 0;
        }
        return effect != RoomFields.SHARES
            || (_field(fields, effectAt + 51) == members && StepWrites.paidAmount(31, fields) != 0);
    }

    function _castVote(bytes[16] memory cells, bytes calldata fields, uint64 turn)
        private
        pure
        returns (bool applies)
    {
        bytes memory proposal = cells[PROPOSAL];
        if (cells[ROLE].length == 0 || proposal.length == 0 || cells[VOTE].length != 0) {
            return false;
        }
        uint256 tally = proposal.length - TALLY_LEN;
        uint64 opened = _num(proposal, tally + OPENED);
        uint256 count = tally + APPROVE + 9 * _field(fields, 18);
        uint64 votes = _num(proposal, count);
        if (_num(cells[ROLE], 0) >= opened || _num(proposal, tally + OUTCOME) != 0
            || turn >= uint256(opened) + _num(proposal, tally + RULE_WINDOW)
            || votes == type(uint64).max) return false;
        put(proposal, count, votes + 1);
        cells[VOTE] = fields[18:];
        applies = true;
    }

    function _cancel(bytes[16] memory cells, uint64 signer) private pure returns (bool applies) {
        bytes memory proposal = cells[PROPOSAL];
        if (cells[ROOM].length == 0 || proposal.length == 0) return false;
        uint256 outcome = proposal.length - TALLY_LEN + OUTCOME;
        // A steward may not keep a proposal for new officers from passing.
        if (signer != _num(cells[ROOM], ROOM_STEWARD) || _num(proposal, outcome) != 0
            || _num(proposal, 0) == RoomFields.OFFICERS) return false;
        put(proposal, outcome, CANCELLED);
        applies = true;
    }

    /// @dev The balances of an effect that pays are planned with the other kinds'
    ///      (`StepPlan`): they move by the law of a transfer.  What the
    ///      effects about the agent and the members write is `AgentSteps`'.
    function _enact(
        bytes[16] memory cells,
        DealSteps.Pool memory pool,
        bytes calldata fields,
        uint64 turn
    ) private pure returns (bool applies) {
        bytes memory proposal = cells[PROPOSAL];
        bytes calldata effect = fields[RoomFields.EFFECT_AT:];
        uint256 tally = effect.length;
        applies = true;
        uint64 tag = _field(effect, 0);
        if (tag == RoomFields.DEAL) {
            // The room pays, and the deal has the proposal's number.  This
            // does not look at the vote, as `nextDeals` does not.
            bytes calldata terms = fields[RoomFields.TERMS_AT:];
            applies = DealSteps.payer(terms) == RoomFields.treasuryOf(_field(fields, 0))
                && DealSteps.open(cells, pool, terms, turn);
        }
        if (proposal.length != tally + TALLY_LEN) return false;
        if (_num(proposal, tally + OUTCOME) != 0 || !_startsWith(proposal, effect)
            || !_passes(proposal, tally) || !_enactable(proposal, tally, turn)) return false;
        if (tag == RoomFields.CHARTER || tag == RoomFields.OFFICERS) {
            if (cells[ROOM].length == 0) return false;
            if (tag == RoomFields.OFFICERS) {
                // The registrar and the steward lead the room.
                _copy(cells[ROOM], 0, effect[9:]);
            } else {
                // The hash and the address, then the two rules: the count
                // of members stands between them.
                uint256 split = 9 + ROOM_MEMBERS - ROOM_CHARTER_HASH;
                _copy(cells[ROOM], ROOM_CHARTER_HASH, effect[9:split]);
                _copy(cells[ROOM], ROOM_CHARTER_RULE, effect[split:]);
            }
        }
        put(proposal, tally + OUTCOME, ENACTED);
    }

    /* ---------------------------------------------------------- */
    /* Rules and tallies                                          */
    /* ---------------------------------------------------------- */

    /// @dev Both rules of a room to open, or of a charter to propose: they
    ///      sit at the same place in the fields of either.
    function _rulesValid(bytes calldata fields) private pure returns (bool) {
        return _ruleValid(fields, ROOM_CHARTER_RULE) && _ruleValid(fields, ROOM_PAYOUT_RULE);
    }

    function _ruleValid(bytes calldata fields, uint256 offset) private pure returns (bool) {
        return _field(fields, offset) <= 10000 && _field(fields, offset + RULE_THRESHOLD) <= 10000
            && _field(fields, offset + RULE_WINDOW) != 0 && _field(fields, offset + RULE_GRACE) != 0;
    }

    /// @dev Mirrors `Governance.Proposal.passes`.  No product of two
    ///      `uint64` values overflows a word.
    function _passes(bytes memory proposal, uint256 tally) private pure returns (bool) {
        uint256 approve = _num(proposal, tally + APPROVE);
        uint256 decided = approve + _num(proposal, tally + REJECT);
        return uint256(_num(proposal, tally)) * _num(proposal, tally + ELECTORATE)
                <= 10000 * (decided + _num(proposal, tally + ABSTAIN))
            && _num(proposal, tally + RULE_THRESHOLD) * decided < 10000 * approve
            && _num(proposal, tally + RULE_MIN_APPROVALS) <= approve;
    }

    /// @dev Mirrors `Governance.Proposal.enactable`.
    function _enactable(bytes memory proposal, uint256 tally, uint64 turn)
        private
        pure
        returns (bool)
    {
        uint256 from = uint256(_num(proposal, tally + OPENED))
            + _num(proposal, tally + RULE_WINDOW) + _num(proposal, tally + RULE_DELAY);
        return from <= turn && turn < from + _num(proposal, tally + RULE_GRACE);
    }

    /* ---------------------------------------------------------- */
    /* Records                                                    */
    /* ---------------------------------------------------------- */

    /// @dev The number at `offset` in an action's fields.
    function _field(bytes calldata fields, uint256 offset) private pure returns (uint64 value) {
        (value,) = CBEDecode.readUint(fields, offset);
    }

    /// @dev The number whose tag byte is at `offset` in a record.
    function _num(bytes memory record, uint256 offset) private pure returns (uint64) {
        uint256 word;
        assembly ("memory-safe") {
            word := mload(add(add(record, 0x21), offset))
        }
        // Its first eight bytes.
        // forge-lint: disable-next-line(unsafe-typecast)
        return uint64(SmtMultiVerifier.reverseBytes(word));
    }

    /// @notice Change the number whose tag byte is at `offset` in a record.
    function put(bytes memory record, uint256 offset, uint64 value) internal pure {
        uint256 word = SmtMultiVerifier.reverseBytes(value);
        assembly ("memory-safe") {
            let slot := add(add(record, 0x21), offset)
            mstore(slot, or(word, shr(64, shl(64, mload(slot)))))
        }
    }

    /// @notice Change the amount whose tag byte is at `offset` in a record.
    function putAmount(bytes memory record, uint256 offset, uint256 value) internal pure {
        uint256 word = SmtMultiVerifier.reverseBytes(value);
        assembly ("memory-safe") {
            mstore(add(add(record, 0x21), offset), word)
        }
    }

    /// @dev Write `data` over a record's bytes from `offset` on.
    function _copy(bytes memory record, uint256 offset, bytes calldata data) private pure {
        assembly ("memory-safe") {
            calldatacopy(add(add(record, 0x20), offset), data.offset, data.length)
        }
    }

    /// @dev Whether a record starts with `data`, which is no longer.
    function _startsWith(bytes memory record, bytes calldata data)
        private
        pure
        returns (bool)
    {
        bytes32 head;
        uint256 length = data.length;
        assembly ("memory-safe") {
            head := keccak256(add(record, 0x20), length)
        }
        return head == keccak256(data);
    }
}
