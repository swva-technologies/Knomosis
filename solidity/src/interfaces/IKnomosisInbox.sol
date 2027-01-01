// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

/// @title IKnomosisInbox
/// @notice What a dispute reads of the batches L1 recorded.
/// @dev    Each view reverts if a later period has taken the place of the one
///         asked for, so that an old record never passes for an empty one.
interface IKnomosisInbox {
    /// @notice Slots of a turn that were recorded together: those of one blob,
    ///         an action from the queue or a deposit, or slots nobody used.
    /// @param  posted  whether they are a blob's, and `content` its versioned
    ///         hash.  Otherwise `content` is the hash of one action in its
    ///         short form, or 0 for slots nobody used.
    /// @param  account whom that action acts for: whoever queued it, or the
    ///         bridge for a deposit.  For a blob, whoever posted it; 0 if that
    ///         address has no account.
    /// @param  first   the first of the slots.  That is where a queued action
    ///         runs; its other slots do nothing.
    /// @param  end     the slot after the last.
    /// @param  sharing how many slots share the cost: those of all blobs of
    ///         the turn's posting, or those of the relayed batch; 0 if the
    ///         slots are not a blob's.
    /// @param  gasUsed     the gas that recording them took.
    /// @param  baseFee     L1's prices in the block that recorded them.
    /// @param  blobBaseFee the same, for blobs.
    /// @param  placeFee    what the inbox took for the place of a relayed
    ///         batch.
    /// @param  relayed whether the blob was relayed, and not posted by the
    ///         turn's holder.
    struct Batch {
        bool posted;
        bytes32 content;
        uint64 account;
        uint256 first;
        uint256 end;
        uint256 sharing;
        uint256 gasUsed;
        uint256 baseFee;
        uint256 blobBaseFee;
        uint256 placeFee;
        bool relayed;
    }

    /// @notice The block from which the clock of the inbox and of settlement
    ///         runs.
    function START() external view returns (uint256);

    /// @notice What holds a slot of a turn that has closed.
    /// @dev    Reverts if the turn is still open, or if `record` is not the
    ///         record of that batch.  Slots nobody used need no record.
    /// @param  turn   the turn, counted from the first of all.
    /// @param  record the batch's record, as the inbox logged it.
    function batch(uint256 turn, uint256 slot, bytes calldata record)
        external
        view
        returns (Batch memory);

    /// @notice The slots used in a turn, counted from the first of all.
    function slots(uint256 turn) external view returns (uint256);

    /// @notice The randomness L1 gave a period, or 0 if none was recorded in
    ///         the one before it.  Then nobody holds its turns, and nobody can
    ///         vote on a jury that it draws.
    function drawOf(uint256 period) external view returns (uint256);

    /// @notice Whether a batch was recorded in a period.
    function hasBatch(uint256 period) external view returns (bool);

    /// @notice The block, from the chain's first, in which the blobs of a
    ///         period were last posted again; 0 if never.
    function reposted(uint256 period) external view returns (uint256);

    /// @notice What there is for those who claim state roots, in gwei.
    function pot() external view returns (uint256);

    /// @notice Pay a claimant from the pot, as much as is in it at the most.
    ///         Only the claim chain can.
    function payFromPot(address to, uint256 amount) external;
}
