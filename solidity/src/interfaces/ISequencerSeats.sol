// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

/// @title ISequencerSeats
/// @notice Who may post in a turn.
interface ISequencerSeats {
    /// @notice The address that holds a turn, or 0 if nobody does.
    /// @param  turn the turn, counted from the first of all.
    /// @param  draw the randomness L1 gave the turn's period, never 0.
    function holder(uint256 turn, uint256 draw) external view returns (address);
}
