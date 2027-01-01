// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

/// @title ClaimClock
/// @notice The lengths of the claim chain, in L1 blocks from its first, and
///         what follows from them
///         (`LegalKernel/FaultProof/ClaimChain.lean`, "The clock").
/// @dev    A window that protects somebody is over when its blocks have passed
///         and its time has, at `BLOCK_SECONDS` a block: blocks alone would end
///         it early on an L1 with quicker ones, and time alone while L1 stands
///         still.
library ClaimClock {
    /// @dev The seconds a window counts for each of its blocks.
    uint256 internal constant BLOCK_SECONDS = 12;

    /// @dev A turn, and a period: six hours.
    uint256 internal constant TURN_BLOCKS = 30;
    uint256 internal constant PERIOD_TURNS = 60;
    uint256 internal constant PERIOD_BLOCKS = PERIOD_TURNS * TURN_BLOCKS;

    /// @dev A turn is closed this long after its last block.
    uint256 internal constant CLOSING_BLOCKS = 25;

    /// @dev A claim stands this long before it can settle: seven days.
    uint256 internal constant STAND_BLOCKS = 50_400;

    /// @dev Rivals can be shown against a claim for this long: six days, so that
    ///      the last one can be refuted in the seventh.
    uint256 internal constant RIVAL_BLOCKS = 43_200;

    /// @dev Blobs are used while they are younger than this: ten days.
    uint256 internal constant DATA_BLOCKS = 72_000;

    /// @dev A turn takes no blob if it opens later than this after the start
    ///      of the oldest unsettled period, and nothing has settled lately: nine
    ///      days.
    uint256 internal constant PAUSE_BLOCKS = 64_800;

    /// @dev What "lately" means there: two days.
    uint256 internal constant QUIET_BLOCKS = 14_400;

    /// @dev A period can be claimed until this long after its end: twenty-three
    ///      days.  From then on anybody may give notice that the chain is stuck.
    uint256 internal constant EXIT_BLOCKS = 165_600;

    /// @dev The chain can be closed this long after the notice: the time of the
    ///      last claim that could be made, and a day for settling it.
    uint256 internal constant NOTICE_BLOCKS = STAND_BLOCKS + 7200;

    /// @dev A bond is free this long after the last period it was used for
    ///      has settled: a day.
    uint256 internal constant RELEASE_BLOCKS = 7200;

    /// @dev A claim that is complete this soon after its period closed is paid:
    ///      two hours (`docs/planning/watcher_pay_design.md`).
    uint256 internal constant PAID_BLOCKS = 600;

    /// @dev Periods from the first unsettled one on that can take records.
    uint256 internal constant OPEN_PERIODS = 128;

    /// @dev The oldest draw a ballot may name, in periods before its own.
    ///      Mirrors Lean's `Bridge.drawPeriods`.
    uint256 internal constant DRAW_PERIODS = 48;

    /// @dev The block of a period whose randomness draws for the next one: an
    ///      hour after the last turn before it closed, so that nobody who still
    ///      had a say in that turn knew the number.
    uint256 internal constant DRAW_BLOCK = 300;

    /// @dev Periods L1 keeps records for.  A dispute about a ballot in any
    ///      open period finds the draw that the ballot names.
    uint256 internal constant RING_PERIODS = OPEN_PERIODS + DRAW_PERIODS;

    /// @dev Slots in a segment, after each of which a claim has a root.
    uint256 internal constant SEGMENT_SLOTS = 4;

    /// @dev Slots in a turn.  The log keeps as many positions for it, used or
    ///      not (Lean's `Governance.slotsPerTurn`).
    uint256 internal constant TURN_SLOTS = 3272;

    /// @dev The first block of a turn, and of a period.
    function turnOpens(uint256 turn) internal pure returns (uint256) {
        return turn * TURN_BLOCKS;
    }

    function periodOpens(uint256 period) internal pure returns (uint256) {
        return period * PERIOD_BLOCKS;
    }

    /// @dev The block in a period that draws for the next.
    function drawBlock(uint256 period) internal pure returns (uint256) {
        return periodOpens(period) + DRAW_BLOCK;
    }

    /// @dev The block from which nothing enters a turn any more.
    function turnCloses(uint256 turn) internal pure returns (uint256) {
        return turnOpens(turn + 1) + CLOSING_BLOCKS;
    }

    /// @dev The block from which every turn of a period is closed.
    function periodCloses(uint256 period) internal pure returns (uint256) {
        return periodOpens(period + 1) + CLOSING_BLOCKS;
    }

    /// @dev The block from which a period takes no claim, and notice may be given
    ///      if it has not settled.
    function exitOpens(uint256 period) internal pure returns (uint256) {
        return periodOpens(period + 1) + EXIT_BLOCKS;
    }

    /// @dev The segments of a turn with `slots` slots.  An empty turn has
    ///      one, which changes nothing.
    function segments(uint256 slots) internal pure returns (uint256) {
        return slots == 0 ? 1 : (slots + SEGMENT_SLOTS - 1) / SEGMENT_SLOTS;
    }
}
