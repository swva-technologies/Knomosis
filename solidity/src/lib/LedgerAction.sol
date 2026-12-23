// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

/// @notice An action as the ledger runs it.  Lean's
///         `LegalKernel.Authority.LedgerAction`, but for its signature, which
///         only admission asks for.
/// @param  kind   the action's kind.
/// @param  fields its fields.
/// @param  signer the account it acts for.
/// @param  queued whether L1 recorded it for that account.  Such an action
///         has no signature, uses no nonce and costs no budget.
struct LedgerAction {
    uint8 kind;
    bytes fields;
    uint64 signer;
    bool queued;
}
