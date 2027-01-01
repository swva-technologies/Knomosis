// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {CBEDecode} from "./CBEDecode.sol";
import {CBEEncode} from "./CBEEncode.sol";
import {RoomFields} from "./RoomFields.sol";
import {RoomSteps} from "./RoomSteps.sol";
import {StepWrites} from "./StepWrites.sol";

/// @title AgentSteps
/// @notice The laws of what is done under a room's votes (kinds 43 to 47),
///         and what the enactment of three effects writes, on the cells a
///         step opens: Lean's `Authority.AgentAction.apply` and `enactLaw`
///         (`LegalKernel/Authority/LawGate.lean`, Genesis Plan §8.14).  The
///         payment is `StepPlan`'s, a trade's order `SwapSteps`', and the
///         vote `RoomSteps`'.
///
/// @dev    A law that does not apply leaves every cell as it was: that is
///         a no-op, not a refusal of the step.  The laws read the words of
///         the action's fields and of the cells, in the order of
///         `RoomFields`, and change the records in place.
library AgentSteps {
    /* Where `KnomosisLawGate` puts each cell and its words. */

    /// @dev The room.
    uint256 private constant ROOM = 0;
    /// @dev The member's role.
    uint256 private constant ROLE = 1;
    /// @dev The proposal that is enacted.
    uint256 private constant PROPOSAL = 2;
    /// @dev The room's agent.
    uint256 private constant AGENT = 12;
    /// @dev The budget it pays from.
    uint256 private constant ALLOWANCE = 13;
    /// @dev The open payment to all members.
    uint256 private constant SHARES = 14;
    /// @dev The last payment whose share the member got.
    uint256 private constant LAST_SHARE = 15;

    /* Where an agent's record holds two of its fields. */
    uint256 private constant AGENT_PAUSED = 9;
    uint256 private constant AGENT_TRADED = 159;

    /// @dev Where a proposal's words hold the turn it opened in, from the end.
    uint256 private constant TALLY_OPENED = 6;

    /// @notice Apply the law of an action to the cells it opened.
    /// @param  cells  their values before the step, and after it where the
    ///         law applies.
    /// @param  words  the words of each cell's fields; none where it is absent.
    /// @param  kind   the action's kind, 43 to 47.
    /// @param  fields the words of its fields.
    /// @param  signer its signer.
    /// @param  turn   the step's turn.
    /// @param  opened every cell the step opens.
    /// @return applies whether the law applies.
    function run(
        bytes[16] memory cells,
        bytes32[][16] memory words,
        uint8 kind,
        bytes32[] memory fields,
        uint64 signer,
        uint64 turn,
        StepWrites.OpenedCell[] calldata opened
    ) internal pure returns (bool applies) {
        if (kind >= 46) {
            return words[SHARES].length != 0 && (kind == 46
                ? _payShare(cells, words, fields, turn)
                : _returnShares(cells, words[SHARES], fields, turn));
        }
        bytes32[] memory agent = words[AGENT];
        if (agent.length == 0) return false;
        if (kind == 45) {
            // pauseAgent: room, paused.  The steward's own.
            if (words[ROOM].length == 0 || signer != uint256(words[ROOM][1])
                || agent[1] == fields[1]) return false;
            RoomSteps.put(cells[AGENT], AGENT_PAUSED, uint64(uint256(fields[1])));
            return true;
        }
        if (signer != uint256(agent[0]) || agent[1] != 0) return false;
        return kind == 43
            ? _spend(cells, words[ALLOWANCE], fields, turn)
            : _trade(cells, agent, fields, turn, opened);
    }

    /// @dev spend: room, number, resource, recipient, amount.
    function _spend(
        bytes[16] memory cells,
        bytes32[] memory budget,
        bytes32[] memory fields,
        uint64 turn
    ) private pure returns (bool) {
        if (budget.length == 0) return false;
        uint256 amount = uint256(fields[4]);
        uint64 number = _periodOf(uint64(uint256(budget[6])), uint64(uint256(budget[4])), turn);
        uint256 spent = number == uint256(budget[7]) ? uint256(budget[8]) : 0;
        uint256 perPeriod = uint256(budget[3]);
        if (turn > uint256(budget[5]) || fields[2] != budget[0]
            || (budget[1] != 0 && fields[3] != budget[1]) || amount > uint256(budget[2])
            || spent > perPeriod || amount > perPeriod - spent) return false;
        RoomSteps.put(cells[ALLOWANCE], 111, number);
        RoomSteps.putAmount(cells[ALLOWANCE], 120, spent + amount);
        return true;
    }

    /// @dev The period of a turn.  Lean's `UInt64` wraps below the first and
    ///      divides by zero to zero.
    function _periodOf(uint64 since, uint64 period, uint64 turn) private pure returns (uint64) {
        unchecked { return period == 0 ? 0 : (turn - since) / period; }
    }

    /// @dev trade: room, round, resource sold, amount, least it accepts.
    function _trade(
        bytes[16] memory cells,
        bytes32[] memory agent,
        bytes32[] memory fields,
        uint64 turn,
        StepWrites.OpenedCell[] calldata opened
    ) private pure returns (bool) {
        uint256 sells = fields[2] == 0 ? 2 : 3;
        uint256 amount = uint256(fields[3]);
        uint256 keep = uint256(agent[sells + 2]);
        uint256 held = StepWrites.decodeAmount(StepWrites.openedValue(
            opened, StepWrites.CELL_BALANCE, uint256(fields[2]),
            // A room's number has eight bytes, as have a turn and a count.
            // forge-lint: disable-next-line(unsafe-typecast)
            RoomFields.treasuryOf(uint64(uint256(fields[0])))));
        if (amount > uint256(agent[sells]) || keep > held || amount > held - keep
            || uint256(agent[7]) + uint256(agent[6]) > turn) return false;
        RoomSteps.put(cells[AGENT], AGENT_TRADED, turn);
        return true;
    }

    /// @dev payShare: room, member, resource, amount.
    function _payShare(
        bytes[16] memory cells,
        bytes32[][16] memory words,
        bytes32[] memory fields,
        uint64 turn
    ) private pure returns (bool) {
        bytes32[] memory p = words[SHARES];
        if (words[ROLE].length == 0 || uint256(words[ROLE][0]) >= uint256(p[3])
            || (words[LAST_SHARE].length != 0 && words[LAST_SHARE][0] == p[0])
            || turn > uint256(p[5]) || fields[2] != p[1] || fields[3] != p[2]) return false;
        cells[LAST_SHARE] = CBEEncode.uintValue(uint256(p[0]));
        if (uint256(p[4]) == 1) {
            cells[SHARES] = "";
        } else {
            // Lean's `UInt64` wraps for a payment without shares.
            unchecked { RoomSteps.put(cells[SHARES], 60, uint64(uint256(p[4])) - 1); }
        }
        return true;
    }

    /// @dev returnShares: room, resource, amount.
    function _returnShares(
        bytes[16] memory cells,
        bytes32[] memory p,
        bytes32[] memory fields,
        uint64 turn
    ) private pure returns (bool) {
        if (uint256(p[5]) >= turn || fields[1] != p[1]) return false;
        uint256 left = uint256(p[4]);
        unchecked {
            // A product that fits no word is no amount.
            uint256 total = uint256(p[2]) * left;
            if (uint256(fields[2]) != total || (left != 0 && total / left != uint256(p[2]))) return false;
        }
        cells[SHARES] = "";
        return true;
    }

    /// @notice Write what an enacted effect about the agent or the members
    ///         writes.  Mirrors `Authority.enactLaw`.
    /// @param  cells  the cells' values before the step, and after it.
    /// @param  words  the words of each cell's fields.
    /// @param  fields the action's fields, of kind 31.
    /// @param  turn   the step's turn.
    /// @return whether the effect can be written.
    function enact(
        bytes[16] memory cells,
        bytes32[][16] memory words,
        bytes calldata fields,
        uint64 turn
    ) internal pure returns (bool) {
        bytes calldata effect = fields[RoomFields.EFFECT_AT:];
        (uint64 tag,) = CBEDecode.readUint(effect, 0);
        if (tag == RoomFields.AGENT) {
            // A new agent stays paused if the one before was, and waits as
            // long for its next trade.  Nine zero bytes encode zero.
            bytes memory agent = bytes.concat(effect[9:18], new bytes(9), effect[18:], new bytes(9));
            bytes32[] memory before = words[AGENT];
            if (before.length != 0) {
                RoomSteps.put(agent, AGENT_PAUSED, uint64(uint256(before[1])));
                RoomSteps.put(agent, AGENT_TRADED, uint64(uint256(before[7])));
            }
            cells[AGENT] = agent;
        } else if (tag == RoomFields.ALLOWANCE) {
            // One of nothing in a period ends the budget.
            (uint256 perPeriod,) = CBEDecode.readAmount(effect, 69);
            cells[ALLOWANCE] = perPeriod == 0
                ? bytes("")
                : bytes.concat(
                    effect[18:], CBEEncode.uintValue(turn), new bytes(9), CBEEncode.amountValue(0));
        } else {
            (uint64 window,) = CBEDecode.readUint(effect, 60);
            uint256 last = uint256(turn) + window;
            bytes32[] memory proposal = words[PROPOSAL];
            if (proposal.length == 0 || words[SHARES].length != 0 || last > type(uint64).max) {
                return false;
            }
            // The proposal's number and the payment, who is paid, the shares
            // left, and the last turn to pay them in.
            cells[SHARES] = bytes.concat(
                fields[9:18], effect[9:51],
                CBEEncode.uintValue(uint256(proposal[proposal.length - TALLY_OPENED])),
                effect[51:60], CBEEncode.uintValue(last));
        }
        return true;
    }
}
