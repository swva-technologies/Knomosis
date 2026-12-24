// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

/// @notice An action as the ledger runs it.  Lean's
///         `LegalKernel.Authority.LedgerAction`, but for what its
///         signer approved, which only admission asks for.
/// @param  kind   the action's kind.
/// @param  fields its fields.
/// @param  signer the account it acts for.
/// @param  queued whether L1 recorded it for that account.  Such an action
///         has no signature and uses no nonce, and its charge and pay are 0.
/// @param  charge what its slots cost the signer, in budget units.
/// @param  poster the account of whoever posted or relayed it.
/// @param  pay    what the poster gets for its slots, in budget units.
/// @param  relayed whether it stands in a relayed batch.
struct LedgerAction {
    uint8 kind;
    bytes fields;
    uint64 signer;
    bool queued;
    uint256 charge;
    uint64 poster;
    uint256 pay;
    bool relayed;
}

/// @notice What a signer agrees to beside the action itself.  Lean's
///         `LegalKernel.Authority.Limits`.
/// @param  maxCharge the most budget units it may cost.
/// @param  lastTurn  the last turn it may run in.
/// @param  relayOnly whether it may only run through a relay of L1's inbox.
struct Limits {
    uint64 maxCharge;
    uint64 lastTurn;
    bool relayOnly;
}

/// @notice A signer's approval of an action.  A queued one has none.
/// @param  signature the 65 bytes of the signature.
/// @param  limits    what it holds the action to.
struct Approval {
    bytes signature;
    Limits limits;
}
