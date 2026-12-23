// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

/// @title IKnomosisRefuter
/// @notice Runs a segment from a claimed root
///         (`LegalKernel/FaultProof/Refutation.lean`).
interface IKnomosisRefuter {
    /// @notice Whether the ledger, run from `pre` over the segment, reaches
    ///         something else than `post`.
    /// @dev    Reverts if the witness does not show what the segment does.
    ///         Both roots are the first 31 bytes of a state root below a zero
    ///         byte.
    /// @param  turn    the turn, counted from the first of all.
    /// @param  segment the segment's number in it.
    /// @param  witness the records, slots and cells the segment needs.
    function refuted(
        uint256 turn,
        uint256 segment,
        bytes32 pre,
        bytes32 post,
        bytes calldata witness
    ) external view returns (bool);
}
