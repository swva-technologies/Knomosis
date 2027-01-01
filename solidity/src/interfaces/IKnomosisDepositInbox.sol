// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {IKnomosisClaimChain} from "src/interfaces/IKnomosisClaimChain.sol";

/// @title IKnomosisDepositInbox
/// @notice Where the bridge records the deposits it takes, so that the ledger
///         credits them at a place nobody chooses.
interface IKnomosisDepositInbox {
    /// @notice A deposit as the ledger is told of it: Lean's `L1Deposit`.
    /// @param  id       its number on the ledger.
    /// @param  account  whose it is.
    /// @param  resource what was deposited.
    /// @param  forOwner what the account is credited.
    /// @param  forPool  what buys action budget, in ETH; 0 if nothing does.
    /// @param  seed     the part of `forPool` that goes to the swap pool.
    struct Deposit {
        uint64 id;
        uint64 account;
        uint64 resource;
        uint256 forOwner;
        uint256 forPool;
        uint256 seed;
    }

    /// @notice The chain that settles the state roots, against which the bridge
    ///         pays withdrawals.
    function CHAIN() external view returns (IKnomosisClaimChain);

    /// @notice The block from which L1 counts the turns.
    function START() external view returns (uint256);

    /// @notice The account of an address, or 0 if it has none.
    function accountOf(address owner) external view returns (uint64);

    /// @notice Whether the inbox recorded a deposit in a slot of the deposits'
    ///         range of a turn, and still has the record.  It has those of
    ///         every period that has not settled.
    function hasDeposit(uint256 turn, uint256 first, Deposit calldata d)
        external
        view
        returns (bool);

    /// @notice The fee of a deposit in a block with the base fee `baseFee`.
    ///         Reverts if there is no place for one.
    function depositFee(uint256 baseFee) external view returns (uint256 fee);

    /// @notice Record a deposit that the bridge took.  The bridge has checked
    ///         that the ledger will accept it (Lean's `BridgeAccepts`), and it
    ///         brings the fee.
    /// @param  owner    whose account gets it.
    /// @param  resource what was deposited.
    /// @param  forOwner what the account is credited.
    /// @param  forPool  what buys action budget, in ETH; 0 if nothing does.
    /// @param  seed     the part of `forPool` that goes to the swap pool.
    function deposit(
        address owner,
        uint64 resource,
        uint256 forOwner,
        uint256 forPool,
        uint256 seed
    ) external payable;
}
