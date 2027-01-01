// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {IStepLaws} from "../interfaces/IStepLaws.sol";
import {CBEDecode} from "./CBEDecode.sol";
import {DealSteps} from "./DealSteps.sol";
import {LedgerAction} from "./LedgerAction.sol";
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
///         A deal's end pays up to three accounts, any two of which may be
///         one; `_payOut` runs that payment cell by cell.
///
///         The balance cells always come right after the poster's
///         budget, which leads the write set: every balance-writing
///         variant puts them before its other cells.  That is what lets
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
        /// @dev Post-values of the balance cells, as many as there are.
        uint256[4] balances;
        /// @dev What the action does to budgets.
        StepWrites.BudgetMoves budget;
        /// @dev The room, swap, deal and agent cells after the action, in the order
        ///      of their kinds; empty where it opens none.
        bytes[16] records;
        /// @dev Whether every field the action writes fits; where one
        ///      does not, the whole step is a no-op, nonce and budget
        ///      included, and nothing else here is set.
        bool fits;
        /// @dev Whether the action's law applies to these cells, and the
        ///      signer can pay for it.
        bool applies;
    }

    /// @notice The size of a compressed secp256k1 key, the one length of a
    ///         key that can sign.  Mirrors `compressedKeySize`.
    uint256 internal constant COMPRESSED_KEY_SIZE = 33;

    /// @dev The most bytes a declared policy may encode to.  Lean's
    ///      `Authority.LocalPolicy.MAX_POLICY_ENCODE_BYTES`.
    uint256 internal constant MAX_POLICY_ENCODE_BYTES = 1024;

    /// @notice Everything one step's cells are derived from, read off the
    ///         action and the cells it opens.
    /// @param  laws       the laws of rooms, swap rounds and deals.
    /// @param  gate       the laws of the newer records.
    /// @param  action     the action.
    /// @param  logIndex   the step's position in the log.
    /// @param  cells      the step's write set; more may follow it.
    /// @param  opened     the cells with their proven values.
    /// @return plan       the plan.
    function planStep(
        IStepLaws laws,
        IStepLaws gate,
        LedgerAction calldata action,
        uint256 logIndex,
        StepWrites.Cell[] memory cells,
        StepWrites.OpenedCell[] calldata opened
    ) internal pure returns (Plan memory plan) {
        (uint8 kind, bytes calldata fields) = (action.kind, action.fields);
        (uint64 recipient, uint256 units) = planCredit(kind, fields);
        plan.budget = StepWrites.BudgetMoves({
            recipient: recipient,
            units: units,
            signer: action.signer,
            charge: action.charge + soldUnits(kind, fields),
            poster: action.poster,
            pay: action.pay
        });
        plan.fits = _writesFit(kind, fields, opened)
            && _creditsFit(plan.budget, recipient, units, opened)
            && _creditsFit(plan.budget, action.poster, action.pay, opened);
        bool lawApplies = true;
        if (kind >= 26 && kind != 32) {
            bool gated = StepWrites.isGated(kind, fields);
            if (!gated || kind == 31 || kind == 44) {
                (plan.fits, lawApplies, plan.records) =
                    laws.run(action, logIndex, opened, plan.fits);
            }
            if (gated) {
                bytes[16] memory records;
                bool gateApplies;
                (plan.fits, gateApplies, records) = gate.run(action, logIndex, opened, plan.fits);
                lawApplies = lawApplies && gateApplies;
                for (uint256 i = StepWrites.CELL_LAW - StepWrites.CELL_ROOM; i < 16; ++i) {
                    plan.records[i] = records[i];
                }
            }
        }
        if (!plan.fits) return plan;
        for (uint256 i = 0; i < 4; ++i) plan.balances[i] = _balancePreAt(cells, opened, i);
        if (StepWrites.isDealAction(kind)) {
            plan.applies = _payOut(kind, fields, cells, plan.balances);
        } else {
            (plan.applies, plan.balances[0], plan.balances[1], plan.balances[2]) = planBalances3(
                kind, fields, action.signer,
                plan.balances[0], plan.balances[1], plan.balances[2]);
        }
        plan.applies = plan.applies && lawApplies && StepWrites.canPay(
            StepWrites.openedValue(opened, StepWrites.CELL_BUDGET, action.signer, 0), plan.budget);
    }

    /// @dev Run a deal action's payment on the balances it opened, and leave
    ///      them where it does not apply.  Mirrors `Laws.payOut`: whoever pays
    ///      is debited the whole, and each receiver is credited in turn, on
    ///      what the ones before left.
    /// @param  cells the write set: the balances from place 1 on, the payer's
    ///         first.
    /// @param  balances their values before the step, and after it.
    /// @return whether the payment applies.
    function _payOut(
        uint8 kind,
        bytes calldata fields,
        StepWrites.Cell[] memory cells,
        uint256[4] memory balances
    ) private pure returns (bool) {
        // openPool, setPlace and accept pay nobody.
        if (kind == 35 || kind == 36 || kind == 38) return true;
        uint256[4] memory credits;
        uint256 receivers = 1;
        if (kind == 37) {
            (, credits[1]) = DealSteps.opening(fields[9:]);
        } else if (kind == 42) {
            receivers = 3;
            for (uint256 i = 0; i < 3; ++i) {
                (credits[i + 1],) = CBEDecode.readAmount(fields, 45 + 33 * i);
            }
        } else {
            (credits[1],) = CBEDecode.readAmount(fields, kind == 39 ? 101 : kind == 40 ? 90 : 27);
        }

        uint256 rest = balances[0];
        for (uint256 i = 1; i <= receivers; ++i) {
            if (credits[i] > rest) return false;
            rest -= credits[i];
        }
        // Where a cell first stands among the balances.
        uint256[4] memory source;
        uint256[4] memory left = [rest, balances[1], balances[2], balances[3]];
        for (uint256 i = 1; i <= receivers; ++i) {
            while (cells[source[i] + 1].keyB != cells[i + 1].keyB) ++source[i];
            uint256 before = left[source[i]];
            if (!StepWrites.creditFits(before, credits[i])) return false;
            left[source[i]] = before + credits[i];
        }
        for (uint256 i = 0; i <= receivers; ++i) balances[i] = left[source[i]];
        return true;
    }

    /// @notice The units an action sells back to the gas pool.  Mirrors
    ///         `Authority.budgetSold`.
    function soldUnits(uint8 actionKind, bytes calldata fields) internal pure returns (uint256) {
        return actionKind == 32 ? StepWrites.readFieldUint(fields, 0, 8) : 0;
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
        // The field has eight bytes, as have the others that become a uint64.
        // forge-lint: disable-next-line(unsafe-typecast)
        recipient = uint64(StepWrites.readFieldUint(fields, 0, 8));
    }

    /// @notice The post-values of a step's balance cells, and first
    ///         whether the law that moves them applies.
    ///
    /// @dev    Every branch EVALUATES the law's precondition rather
    ///         than asserting it: `step_impl` is
    ///         `if pre then apply_impl else id`, so an action whose
    ///         precondition fails advances no balance and its cells
    ///         keep their pre-values.  A revert would be no
    ///         answer: a false root over such a step could not be
    ///         refuted.
    ///
    /// @param  pre0 the PRE-STATE value of the first balance cell.
    /// @param  pre1 the PRE-STATE value of the second (zero when
    ///         the variant writes only one balance).
    function planBalances(
        uint8 actionKind,
        bytes calldata fields,
        uint64 signer,
        uint256 pre0,
        uint256 pre1
    ) internal pure returns (bool applies, uint256 new0, uint256 new1) {
        if (actionKind == 0) {
            // transfer: r @0, sender @8, receiver @16, amount @24 (32).
            return StepWrites.deriveTransferBalances(
                pre0, pre1,
                // forge-lint: disable-next-line(unsafe-typecast)
                uint64(StepWrites.readFieldUint(fields, 8, 8)),
                // forge-lint: disable-next-line(unsafe-typecast)
                uint64(StepWrites.readFieldUint(fields, 16, 8)),
                StepWrites.readFieldUint(fields, 24, 32)
            );
        }
        if (actionKind == 14) {
            // withdraw: one debit under a sufficiency check.
            // A debit needs no ceiling conjunct — subtraction only
            // shrinks.  amount @16 (32).
            (applies, new0) = StepWrites.deriveDebitBalance(
                pre0, StepWrites.readFieldUint(fields, 16, 32));
            return (applies, new0, pre1);
        }
        if (actionKind == 13) {
            // deposit: an unconditional credit apart from the C-3
            // ceiling — `Laws.deposit.pre` carries no positivity
            // clause, so a legitimate ZERO deposit must not no-op.
            // (It WAS literally `True` until the ceiling landed.)
            // amount @16 (32).
            (applies, new0) = StepWrites.deriveDepositBalance(
                pre0, StepWrites.readFieldUint(fields, 16, 32));
            return (applies, new0, pre1);
        }
        // Kind 19 (depositWithFee) has three cells: `planBalances3`.
        if (actionKind == 20) {
            // topUpActionBudget: recipient @0, units @8.  A transfer of
            // ETH from the signer to the gas pool.
            return StepWrites.deriveTransferBalances(
                pre0, pre1, signer, StepWrites.GAS_POOL_ACTOR,
                StepWrites.WEI_PER_BUDGET_UNIT * StepWrites.readFieldUint(fields, 8, 8)
            );
        }
        if (actionKind == 32) {
            // sellBudget: units @0.  The same, back.
            return StepWrites.deriveTransferBalances(
                pre0, pre1, StepWrites.GAS_POOL_ACTOR, signer,
                StepWrites.WEI_PER_BUDGET_UNIT * StepWrites.readFieldUint(fields, 0, 8)
            );
        }
        if (actionKind == 33) {
            // SwapOrder: the signer pays the reserve @8, amount @16 (32).
            return StepWrites.deriveTransferBalances(
                pre0, pre1, signer, StepWrites.AMM_RESERVE_ACTOR,
                StepWrites.readFieldUint(fields, 16, 32)
            );
        }
        if (actionKind == 34) {
            // SwapSettle: the reserve pays the account @16, amount @24 (32).
            return StepWrites.deriveTransferBalances(
                pre0, pre1, StepWrites.AMM_RESERVE_ACTOR,
                // forge-lint: disable-next-line(unsafe-typecast)
                uint64(StepWrites.readFieldUint(fields, 16, 8)),
                StepWrites.readFieldUint(fields, 24, 32)
            );
        }
        if (StepWrites.isPayment(actionKind, fields)) {
            // A transfer out of an account of a room.
            (, uint64 payer, uint64 payee) = StepWrites.parties(actionKind, fields);
            return StepWrites.deriveTransferBalances(
                pre0, pre1, payer, payee, StepWrites.paidAmount(actionKind, fields));
        }
        // The variants that write no balance cell at all: no law of a
        // balance stands in their way.
        return (true, pre0, pre1);
    }

    /// @notice The post-values of a step's balance cells, up to three.
    ///
    /// @dev    Only `depositWithFee` has a third: its split pays the
    ///         recipient, the gas pool and the swap reserve.  Every other
    ///         kind passes `pre2` through, so a caller holds one shape for
    ///         all of them.
    function planBalances3(
        uint8 actionKind,
        bytes calldata fields,
        uint64 signer,
        uint256 pre0,
        uint256 pre1,
        uint256 pre2
    )
        internal
        pure
        returns (bool applies, uint256 new0, uint256 new1, uint256 new2)
    {
        if (actionKind == 19) {
            // depositWithFee: recipient @0, userAmount @8 (32),
            // poolAmount @40 (32), seedAmount @80 (32).
            (applies, new0, new1, new2) = StepWrites.deriveDepositWithFeeBalances(
                pre0, pre1, pre2,
                // forge-lint: disable-next-line(unsafe-typecast)
                uint64(StepWrites.readFieldUint(fields, 0, 8)),
                StepWrites.readFieldUint(fields, 8, 32),
                StepWrites.readFieldUint(fields, 40, 32),
                StepWrites.readFieldUint(fields, 80, 32)
            );
            return (applies, new0, new1, new2);
        }
        (applies, new0, new1) = planBalances(actionKind, fields, signer, pre0, pre1);
        return (applies, new0, new1, pre2);
    }

    /// @dev Whether every field the action writes stays under the
    ///      fixed-width head it is encoded with, and a declared policy
    ///      under its size limit.  Where one does not, the
    ///      whole step is a no-op, nonce and budget included: the runtime
    ///      refuses the action, so no honest log holds it.
    ///
    ///      Mirrors `Authority.widthGateAt`.  Of `Action.fieldsBounded`
    ///      only the policy size and the sum of a fee deposit need a
    ///      check here: `KnomosisStepLaws` checks what a deal can hold, and
    ///      `fields` reads every other field at its head's own width.
    function _writesFit(
        uint8 actionKind,
        bytes calldata fields,
        StepWrites.OpenedCell[] calldata opened
    ) private pure returns (bool) {
        // replaceKey: an actor id, then the key.  An empty one switches
        // the actor's signing off.
        if (actionKind == 4) {
            return fields.length == 8 + COMPRESSED_KEY_SIZE || fields.length == 8;
        }
        // declareLocalPolicy: the fields are the encoded policy.
        if (actionKind == 15) {
            return fields.length <= MAX_POLICY_ENCODE_BYTES;
        }
        // A withdrawal and a deposit each move a counter of the bridge.
        if (actionKind == 13 || actionKind == 14 || actionKind == 19) {
            uint8 counter = actionKind == 14
                ? StepWrites.CELL_BRIDGE_NEXT_WD_ID
                : StepWrites.CELL_BRIDGE_NEXT_DEPOSIT;
            if (StepWrites.openedCounter(opened, counter) == type(uint64).max) return false;
        }
        return actionKind != 19 || StepWrites.creditFits(
                StepWrites.readFieldUint(fields, 8, 32), StepWrites.readFieldUint(fields, 40, 32));
    }

    /// @dev Whether an actor's budget still fits its cell with `units` more,
    ///      and with whatever else the step gives it.  Mirrors
    ///      `Authority.budgetCreditFits`.
    function _creditsFit(
        StepWrites.BudgetMoves memory m,
        uint64 actor,
        uint256 units,
        StepWrites.OpenedCell[] calldata opened
    ) private pure returns (bool) {
        if (units == 0) return true;
        // What fits no cell is refused before the cell is read.
        if (m.units > type(uint64).max || m.pay > type(uint64).max) return false;
        // A value that is no counter counts as zero here, as it does in Lean:
        // the step is refused for it once every credit is known to fit.
        bytes memory value = StepWrites.openedValue(opened, StepWrites.CELL_BUDGET, actor, 0);
        return (StepWrites.isCounter(value) ? StepWrites.decodeCounter(value) : 0)
            + (actor == m.recipient ? m.units : 0) + (actor == m.poster ? m.pay : 0)
            <= type(uint64).max;
    }

    /// @dev The proven pre-value of the plan's balance `i`, or zero where the
    ///      step has none.  The balances follow the poster's budget, which
    ///      leads the write set.
    function _balancePreAt(
        StepWrites.Cell[] memory cells,
        StepWrites.OpenedCell[] calldata opened,
        uint256 i
    ) private pure returns (uint256) {
        ++i;
        return cells.length > i && cells[i].kind == StepWrites.CELL_BALANCE
            ? StepWrites.decodeAmount(StepWrites.openedValue(
                opened, StepWrites.CELL_BALANCE, cells[i].keyA, cells[i].keyB))
            : 0;
    }
}
