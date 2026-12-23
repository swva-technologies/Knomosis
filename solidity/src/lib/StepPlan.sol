// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {CBEDecode} from "./CBEDecode.sol";
import {RoomFields} from "./RoomFields.sol";
import {StepWrites} from "./StepWrites.sol";

/// @title StepPlan
/// @notice The per-variant scalars a step's cell derivations need,
///         read off the action fields.
///
/// @dev    **Why the balances cannot be derived cell-by-cell.**  Some
///         variants write two balance cells that are CHAINED: the
///         second read sees the first write.  A dispatch that derived
///         each cell independently from its own pre-value would
///         double-count whenever the two actors coincide — and that
///         case is reachable in every one of them (a self-transfer, a
///         signer who IS the pool actor), cheaply, by anyone.  So the
///         pair is planned once, up front, from BOTH pre-values.
///
///         The balance cells are always write-set positions 0 and 1:
///         `StepWrites.deriveWriteSet` emits a variant's own cells
///         before the uniform nonce/budget pair, and every
///         balance-writing variant leads with them.  That is what lets
///         the plan be a handful of scalars rather than a map.
///
///         **Field offsets are the silent-failure surface.**  Every
///         layout is big-endian with mixed widths (`uint64BE`
///         identifiers, `uint256BE` amounts), so a one-field slip
///         still decodes to a plausible actor id and a plausible
///         amount.  They are pinned cross-stack by the corpus's
///         `writeSetGoldens` (the cell identities) and
///         `multiProofGoldens` (the roots) over the ACTUAL field bytes.
library StepPlan {
    /// @notice The scalars one step's derivations need beyond its
    ///         proven cells.
    ///
    /// @dev    A struct rather than a return tuple because the fold
    ///         threads it through every write, and Solidity's stack
    ///         does not survive passing five loose values plus the
    ///         openings under `via_ir`.
    struct Plan {
        /// @dev Post-value of write-set cell 0 when it is a balance.
        uint256 newBal0;
        /// @dev ...and of cell 1.
        uint256 newBal1;
        /// @dev ...and of cells 2 and 3 — used only by `reserveSwap`
        ///      (kind 25), the first FOUR-balance-cell variant (the
        ///      user and the reserve each move at both swap
        ///      resources).  Every other variant leaves them at their
        ///      pre-values via `planBalances4`'s pass-through.
        uint256 newBal2;
        /// @dev See `newBal2`.
        uint256 newBal3;
        /// @dev The actor the action buys budget for, if it buys any.
        uint64 creditRecipient;
        /// @dev The units it buys; zero where it buys none.
        uint256 creditUnits;
        /// @dev The room cells after a room action, in the order of
        ///      their kinds; empty for every other action.
        bytes[4] rooms;
    }

    /// @notice The actor and the units an action buys budget for.
    /// @dev    Mirrors `Authority.budgetCredit`: a deposit's fee buys
    ///         one unit for each whole gwei the gas pool keeps, so the
    ///         swap pool's share buys none.  A share above the fee
    ///         buys none either, as Lean's truncated subtraction reads
    ///         it.
    ///
    /// @param  actionKind the frozen dispatcher index.
    /// @param  fields     the action's L1 field bytes.
    function planCredit(uint8 actionKind, bytes calldata fields)
        internal
        pure
        returns (uint64 recipient, uint256 units)
    {
        if (actionKind == 19) {
            uint256 pool = StepWrites.readFieldUint(fields, 40, 32);
            uint256 seed = StepWrites.readFieldUint(fields, 80, 32);
            if (seed < pool) units = (pool - seed) / StepWrites.WEI_PER_BUDGET_UNIT;
        } else if (actionKind == 20) {
            units = StepWrites.readFieldUint(fields, 8, 8);
        } else {
            return (0, 0);
        }
        recipient = uint64(StepWrites.readFieldUint(fields, 0, 8));
    }

    /// @notice The post-values of a step's balance cells.
    ///
    /// @dev    Every branch EVALUATES the law's precondition rather
    ///         than asserting it: `step_impl` is
    ///         `if pre then apply_impl else id`, so an action whose
    ///         precondition fails advances no balance and its cells
    ///         keep their pre-values.  Reverting instead would not be a
    ///         verdict — the terminal step is callable only by whoever's
    ///         turn it is, so any reverting input costs the responsible
    ///         party the game by timeout, and the turn can land on the
    ///         challenger.
    ///
    /// @param  pre0 the PRE-STATE value of write-set cell 0.
    /// @param  pre1 the PRE-STATE value of write-set cell 1 (zero when
    ///         the variant writes only one balance).
    function planBalances(
        uint8 actionKind,
        bytes calldata fields,
        uint64 signer,
        uint256 pre0,
        uint256 pre1
    ) internal pure returns (uint256 new0, uint256 new1) {
        if (actionKind == 0) {
            // transfer: r @0, sender @8, receiver @16, amount @24 (32).
            return StepWrites.deriveTransferBalances(
                pre0, pre1,
                uint64(StepWrites.readFieldUint(fields, 8, 8)),
                uint64(StepWrites.readFieldUint(fields, 16, 8)),
                StepWrites.readFieldUint(fields, 24, 32)
            );
        }
        if (actionKind == 1 || actionKind == 5) {
            // mint / reward: one credit under a positivity check
            // and the C-3 ceiling.  amount @16 (32).
            return (
                StepWrites.deriveCreditBalance(
                    pre0, StepWrites.readFieldUint(fields, 16, 32)),
                pre1
            );
        }
        if (actionKind == 2 || actionKind == 14) {
            // burn / withdraw: one debit under a sufficiency check.
            // A debit needs no ceiling conjunct — subtraction only
            // shrinks.  amount @16 (32).
            return (
                StepWrites.deriveDebitBalance(
                    pre0, StepWrites.readFieldUint(fields, 16, 32)),
                pre1
            );
        }
        if (actionKind == 13) {
            // deposit: an unconditional credit apart from the C-3
            // ceiling — `Laws.deposit.pre` carries no positivity
            // clause, so a legitimate ZERO deposit must not no-op.
            // (It WAS literally `True` until the ceiling landed.)
            // amount @16 (32).
            return (
                StepWrites.deriveDepositBalance(
                    pre0, StepWrites.readFieldUint(fields, 16, 32)),
                pre1
            );
        }
        // Kind 19 (depositWithFee) is a THREE-cell plan since the
        // Workstream SB seed leg and lives in `planBalances4`.
        if (actionKind == 20) {
            // topUpActionBudget: recipient @0, units @8.  A transfer of
            // ETH from the signer to the gas pool.
            return StepWrites.deriveTransferBalances(
                pre0, pre1, signer, StepWrites.GAS_POOL_ACTOR,
                StepWrites.WEI_PER_BUDGET_UNIT * StepWrites.readFieldUint(fields, 8, 8)
            );
        }
        if (actionKind == 24) {
            // reclaimAmmReserves: amount @8 (32), reserveActor @40,
            // poolActor @48.  The precondition is an EQUALITY, not a
            // sufficiency, so a partial reclaim is a no-op.
            return StepWrites.deriveReclaimBalances(
                pre0, pre1,
                uint64(StepWrites.readFieldUint(fields, 40, 8)),
                uint64(StepWrites.readFieldUint(fields, 48, 8)),
                StepWrites.readFieldUint(fields, 8, 32)
            );
        }
        if (StepWrites.isPayout(actionKind, fields)) {
            // enact, of a payout: a transfer out of the room's treasury.
            (, uint64 recipient, uint256 amount) = StepWrites.payout(fields);
            (uint64 room,) = CBEDecode.readUint(fields, 0);
            return StepWrites.deriveTransferBalances(
                pre0, pre1, RoomFields.treasuryOf(room), recipient, amount);
        }
        // The variants that write no balance cell at all.
        return (pre0, pre1);
    }

    /// @notice The four-cell plan (Workstream SB): `reserveSwap` is
    ///         the first variant whose balance write set is a QUAD —
    ///         the user and the reserve each at both swap resources,
    ///         in the law's write order (user debit at `from`, reserve
    ///         credit at `from`, reserve debit at `to`, user credit at
    ///         `to`) — and `depositWithFee`'s three-leg split fills
    ///         slots 0..2 (recipient, pool net, reserve seed).
    ///
    /// @dev    Every other kind delegates to the two-slot
    ///         `planBalances` and passes cells 2 and 3 through at
    ///         their pre-values, so a caller can hold ONE plan shape
    ///         for every variant.
    function planBalances4(
        uint8 actionKind,
        bytes calldata fields,
        uint64 signer,
        uint256 pre0,
        uint256 pre1,
        uint256 pre2,
        uint256 pre3
    )
        internal
        pure
        returns (uint256 new0, uint256 new1, uint256 new2, uint256 new3)
    {
        if (actionKind == 25) {
            // reserveSwap: fromResource @0, toResource @8, user @16,
            // amountIn @24 (32), minAmountOut @56 (32),
            // reserveActor @88.  The quote is re-derived inside from
            // the two proven reserve pre-values (cells 1 and 2).
            (new0, new1, new2, new3) = StepWrites.deriveReserveSwapBalances(
                pre0, pre1, pre2, pre3,
                uint64(StepWrites.readFieldUint(fields, 0, 8)),
                uint64(StepWrites.readFieldUint(fields, 8, 8)),
                uint64(StepWrites.readFieldUint(fields, 16, 8)),
                uint64(StepWrites.readFieldUint(fields, 88, 8)),
                StepWrites.readFieldUint(fields, 24, 32),
                StepWrites.readFieldUint(fields, 56, 32)
            );
            return (new0, new1, new2, new3);
        }
        if (actionKind == 19) {
            // depositWithFee: recipient @0, userAmount @8 (32),
            // poolAmount @40 (32), seedAmount @80 (32).
            (new0, new1, new2) = StepWrites.deriveDepositWithFeeBalances(
                pre0, pre1, pre2,
                uint64(StepWrites.readFieldUint(fields, 0, 8)),
                StepWrites.readFieldUint(fields, 8, 32),
                StepWrites.readFieldUint(fields, 40, 32),
                StepWrites.readFieldUint(fields, 80, 32)
            );
            return (new0, new1, new2, pre3);
        }
        (new0, new1) = planBalances(actionKind, fields, signer, pre0, pre1);
        return (new0, new1, pre2, pre3);
    }
}
