// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {CBEDecode} from "./CBEDecode.sol";
import {CBEEncode} from "./CBEEncode.sol";
import {RoomFields} from "./RoomFields.sol";
import {StepWrites} from "./StepWrites.sol";

/// @title SwapSteps
/// @notice The two laws of the swap rounds (kinds 33 and 34), on the cells
///         a step opens: Lean's `Swaps.SwapAction.apply`
///         (`LegalKernel/Swaps/Action.lean`, Genesis Plan §8.12).
///
/// @dev    A law that does not apply leaves every cell as it was: that is
///         a no-op, not a refusal of the step.
///
///         Lean's amounts are unbounded, so a sum that does not fit here is
///         one the law refuses.  Each is checked before it is taken.  A
///         round that takes orders keeps its amounts below 2^112
///         (`sizeLimit`), so no true cell holds more, and every product
///         here stays below 2^256.
library SwapSteps {
    /// @notice An amount no round of the ledger holds.
    /// @param  amount the amount.
    error RoundAmountTooLarge(uint256 amount);

    /* Where `KnomosisStepLaws` puts each cell; empty where a cell is
       absent. */

    /// @dev The pool.
    uint256 private constant POOL = 4;
    /// @dev The action's round.
    uint256 private constant ROUND = 5;
    /// @dev The order it adds to, or pays.
    uint256 private constant ORDER = 6;

    /// @dev Mirrors `Swaps.paidBps`: the fee is 0.30%.
    uint256 private constant PAID_BPS = 9970;
    /// @dev Mirrors `Swaps.bpsDenominator`.
    uint256 private constant BPS = 10000;
    /// @dev Mirrors `Swaps.minimumLiquidity`.
    uint256 private constant MINIMUM_LIQUIDITY = 1000;
    /// @dev Mirrors `Swaps.sizeLimit`.
    uint256 private constant SIZE_LIMIT = 1 << 112;

    /// @dev What a round collected, over the reserves it started from.
    ///      Mirrors `Swaps.Round`.
    struct Round {
        uint256 x;
        uint256 y;
        uint256 tx;
        uint256 ty;
    }

    /// @dev Mirrors `Swaps.Pool`.
    struct Pool {
        uint64 number;
        Round round;
        uint256 owedX;
        uint256 owedY;
    }

    /// @dev An order, or a settlement of one.
    /// @param  round   the round.
    /// @param  from    the resource the order paid in.
    /// @param  account whose order it is.
    /// @param  amount  what the order pays in, or the settlement pays out.
    /// @param  least   the least the order accepts.
    struct Request {
        uint256 round;
        uint256 from;
        uint64 account;
        uint256 amount;
        uint256 least;
    }

    /// @notice What a swap action, or the trade of a room's agent, asks for.
    /// @param  kind the action's kind, 33, 34 or 44.
    /// @param  fields a swap action's packed fields.
    /// @param  words the words of a trade's fields.
    /// @param  signer the action's signer.
    function request(uint8 kind, bytes calldata fields, bytes32[] memory words, uint64 signer)
        internal
        pure
        returns (Request memory q)
    {
        if (kind == 44) {
            // A room's number has eight bytes.
            // forge-lint: disable-next-line(unsafe-typecast)
            return Request(uint256(words[1]), uint256(words[2]),
                RoomFields.treasuryOf(uint64(uint256(words[0]))), uint256(words[3]), uint256(words[4]));
        }
        bool isOrder = kind == 33;
        q.round = StepWrites.readFieldUint(fields, 0, 8);
        q.from = StepWrites.readFieldUint(fields, 8, 8);
        // The field has eight bytes.
        // forge-lint: disable-next-line(unsafe-typecast)
        q.account = isOrder ? signer : uint64(StepWrites.readFieldUint(fields, 16, 8));
        q.amount = StepWrites.readFieldUint(fields, isOrder ? 16 : 24, 32);
        if (isOrder) q.least = StepWrites.readFieldUint(fields, 48, 32);
    }

    /// @notice Apply an order or a settlement to the cells a step opens.
    /// @param  cells the swap cells: their values before the step, and
    ///         after it where the law applies.
    /// @param  isOrder whether it is an order.
    /// @param  q what it asks for.
    /// @param  turn the step's turn.
    /// @param  opened every cell the step opens.
    /// @return applies whether the law applies.
    function run(
        bytes[16] memory cells,
        bool isOrder,
        Request memory q,
        uint64 turn,
        StepWrites.OpenedCell[] calldata opened
    ) internal pure returns (bool applies) {
        Pool memory pool;
        Round memory round;
        uint64 orders;
        uint256 amount;
        // Every cell the law reads has to be an encoding, whatever it decides.
        for (uint256 i = 0; i < opened.length; i++) {
            uint8 cellKind = opened[i].cellKind;
            bytes calldata value = opened[i].preValue;
            if (cellKind == StepWrites.CELL_BALANCE) StepWrites.decodeAmount(value);
            if (cellKind < StepWrites.CELL_SWAP || cellKind >= StepWrites.CELL_DEAL
                || value.length == 0) continue;
            uint256 offset;
            if (cellKind == StepWrites.CELL_SWAP) {
                (pool.number, offset) = CBEDecode.readUint(value, offset);
                offset = _readRound(pool.round, value, offset);
                (pool.owedX, offset) = CBEDecode.readAmount(value, offset);
                (pool.owedY, offset) = CBEDecode.readAmount(value, offset);
            } else if (cellKind == StepWrites.CELL_SWAP + 1) {
                offset = _readRound(round, value, offset);
                (orders, offset) = CBEDecode.readUint(value, offset);
            } else {
                (amount, offset) = _readSmall(value, offset);
            }
            CBEDecode.assertFullyConsumed(value, offset);
        }
        uint64 current = turn / 2;
        return isOrder
            ? _order(cells, pool, orders, amount, q, current, opened)
            : _settle(cells, pool, round, orders, amount, q, current);
    }

    /// @notice What a finished round pays an order: Lean's `Round.out`.
    /// @param  value the round's cell.
    /// @param  order the order's cell.
    /// @param  from  the resource the order paid in.
    function orderPays(bytes calldata value, bytes calldata order, uint256 from)
        internal
        pure
        returns (uint256)
    {
        Round memory round;
        uint256 offset = _readRound(round, value, 0);
        (, offset) = CBEDecode.readUint(value, offset);
        CBEDecode.assertFullyConsumed(value, offset);
        uint256 amount;
        (amount, offset) = _readSmall(order, 0);
        CBEDecode.assertFullyConsumed(order, offset);
        return _out(round, from, amount);
    }

    /* ---------------------------------------------------------- */
    /* The two laws                                               */
    /* ---------------------------------------------------------- */

    /// @dev An order.
    function _order(
        bytes[16] memory cells,
        Pool memory pool,
        uint64 orders,
        uint256 amount,
        Request memory q,
        uint64 current,
        StepWrites.OpenedCell[] calldata opened
    ) private pure returns (bool) {
        uint256 from = q.from;
        if (q.round != current || from > 1 || q.account == StepWrites.AMM_RESERVE_ACTOR) {
            return false;
        }
        if (cells[POOL].length == 0 || pool.number < current) {
            // The first order of a round closes the one before.
            if (!_close(pool)) return false;
            pool.number = current;
            pool.round = Round({
                x: _less(_reserve(opened, 0), pool.owedX),
                y: _less(_reserve(opened, 1), pool.owedY),
                tx: 0,
                ty: 0
            });
        } else if (pool.number != current) {
            return false;
        }

        uint256 paid = q.amount;
        Round memory r = pool.round;
        if (r.x >= SIZE_LIMIT || r.y >= SIZE_LIMIT || paid >= SIZE_LIMIT) return false;
        if (from == 0) r.tx += paid;
        else r.ty += paid;
        if (!_sound(r)) return false;

        uint256 least = _least(r, from, paid);
        if (least == 0 || least < q.least) return false;
        uint256 total = amount + paid;
        if (orders == type(uint64).max || total >= SIZE_LIMIT) return false;

        cells[POOL] = _poolValue(pool);
        cells[ROUND] = _roundValue(r, cells[ORDER].length == 0 ? orders + 1 : orders);
        cells[ORDER] = CBEEncode.amountValue(total);
        return true;
    }

    /// @dev A settlement.
    function _settle(
        bytes[16] memory cells,
        Pool memory pool,
        Round memory round,
        uint64 orders,
        uint256 amount,
        Request memory q,
        uint64 current
    ) private pure returns (bool) {
        uint256 number = q.round;
        if (number >= current || q.account == StepWrites.AMM_RESERVE_ACTOR
            || cells[POOL].length == 0 || cells[ROUND].length == 0
            || cells[ORDER].length == 0) return false;
        if (pool.number == number && !_close(pool)) return false;

        uint256 from = q.from;
        uint256 out = q.amount;
        if (out != _out(round, from, amount)) return false;
        if (from == 0) {
            if (out > pool.owedY) return false;
            pool.owedY -= out;
        } else {
            if (out > pool.owedX) return false;
            pool.owedX -= out;
        }

        cells[POOL] = _poolValue(pool);
        // A round is stored while it has an unpaid order.  Lean's `UInt64`
        // wraps for one that has none.
        unchecked { cells[ROUND] = orders == 1 ? bytes("") : _roundValue(round, orders - 1); }
        cells[ORDER] = "";
        return true;
    }

    /* ---------------------------------------------------------- */
    /* The pool and its rounds                                    */
    /* ---------------------------------------------------------- */

    /// @dev Close the pool's last round: what the round owes is owed.
    ///      Returns whether both debts fit.  Mirrors `Pool.close` and
    ///      `Pool.fits`.
    function _close(Pool memory pool) private pure returns (bool) {
        Round memory r = pool.round;
        uint256 outX = _out(r, 1, r.ty);
        uint256 outY = _out(r, 0, r.tx);
        if (!StepWrites.creditFits(pool.owedX, outX) || !StepWrites.creditFits(pool.owedY, outY)) {
            return false;
        }
        pool.owedX += outX;
        pool.owedY += outY;
        pool.round = Round(0, 0, 0, 0);
        return true;
    }

    /// @dev Whether a round may hold its orders: enough on both sides, small
    ///      enough to compute with, and its price within 2% of the one it
    ///      started at.  Mirrors `Round.sound`.
    function _sound(Round memory r) private pure returns (bool) {
        (uint256 num, uint256 den) = _price(r);
        if (r.x < MINIMUM_LIQUIDITY || r.y < MINIMUM_LIQUIDITY || num >= SIZE_LIMIT
            || den >= SIZE_LIMIT) return false;
        uint256 price = 100 * num * r.x;
        uint256 start = r.y * den;
        return 98 * start <= price && price <= 102 * start;
    }

    /// @dev A round's price is `num / den`, in resource 1 for one of
    ///      resource 0.
    function _price(Round memory r) private pure returns (uint256 num, uint256 den) {
        return (r.y + 2 * r.ty, r.x + 2 * r.tx);
    }

    /// @dev What an order of `amount` is paid.  Mirrors `Round.out`.
    function _out(Round memory r, uint256 from, uint256 amount) private pure returns (uint256) {
        (uint256 num, uint256 den) = _price(r);
        return from == 0 ? _payment(amount, num, den) : _payment(amount, den, num);
    }

    /// @dev The least an order of `amount` can be paid while the price is
    ///      in the band.  Mirrors `Round.least`.
    function _least(Round memory r, uint256 from, uint256 amount) private pure returns (uint256) {
        return from == 0
            ? _payment(amount, 98 * r.y, 100 * r.x)
            : _payment(amount, 100 * r.x, 102 * r.y);
    }

    /// @dev `amount` at the price `num / den`, less the fee, rounded down.
    ///      Nothing is paid at a price of nothing, as in Lean.
    function _payment(uint256 amount, uint256 num, uint256 den) private pure returns (uint256) {
        return den == 0 ? 0 : amount * num * PAID_BPS / (den * BPS);
    }

    /// @dev `a - b`, or 0 where that is negative.
    function _less(uint256 a, uint256 b) private pure returns (uint256) {
        return a > b ? a - b : 0;
    }

    /// @dev What the reserve held of a resource before the step.
    function _reserve(StepWrites.OpenedCell[] calldata opened, uint256 resource)
        private
        pure
        returns (uint256)
    {
        return StepWrites.decodeAmount(StepWrites.openedValue(
            opened, StepWrites.CELL_BALANCE, resource, StepWrites.AMM_RESERVE_ACTOR));
    }

    /* ---------------------------------------------------------- */
    /* Their encodings (Lean's `Encoding/Swaps.lean`)             */
    /* ---------------------------------------------------------- */

    function _readRound(Round memory r, bytes calldata value, uint256 offset)
        private
        pure
        returns (uint256)
    {
        (r.x, offset) = _readSmall(value, offset);
        (r.y, offset) = _readSmall(value, offset);
        (r.tx, offset) = _readSmall(value, offset);
        (r.ty, offset) = _readSmall(value, offset);
        return offset;
    }

    /// @dev An amount a round holds.
    function _readSmall(bytes calldata value, uint256 offset)
        private
        pure
        returns (uint256 amount, uint256 next)
    {
        (amount, next) = CBEDecode.readAmount(value, offset);
        if (amount >= SIZE_LIMIT) revert RoundAmountTooLarge(amount);
    }

    function _amounts(Round memory r) private pure returns (bytes memory) {
        return bytes.concat(
            CBEEncode.amountValue(r.x), CBEEncode.amountValue(r.y),
            CBEEncode.amountValue(r.tx), CBEEncode.amountValue(r.ty));
    }

    function _roundValue(Round memory r, uint64 orders) private pure returns (bytes memory) {
        return bytes.concat(_amounts(r), CBEEncode.uintValue(orders));
    }

    function _poolValue(Pool memory pool) private pure returns (bytes memory) {
        return bytes.concat(
            CBEEncode.uintValue(pool.number), _amounts(pool.round),
            CBEEncode.amountValue(pool.owedX), CBEEncode.amountValue(pool.owedY));
    }
}
