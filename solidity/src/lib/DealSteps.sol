// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {CBEDecode} from "./CBEDecode.sol";
import {CBEEncode} from "./CBEEncode.sol";
import {StepWrites} from "./StepWrites.sol";

/// @title DealSteps
/// @notice The eight laws of deals and juries (kinds 35 to 42), on the cells
///         a step opens: Lean's `Deals.DealAction.apply`
///         (`LegalKernel/Deals/Action.lean`, Genesis Plan §8.13).
///
/// @dev    A law that does not apply leaves every cell as it was: that is
///         a no-op, not a refusal of the step.
///
///         No cell and no terms hold an amount of 2^112 or more
///         (`SIZE_LIMIT`), so no sum or product here overflows.  Lean's
///         subtraction stops at zero, and so does `_less`.
///
///         The fields are the ledger's own encoding, so each stands at a
///         fixed place.  `RoomFields` has checked them.
library DealSteps {
    /// @notice An amount no deal and no pool of the ledger holds.
    /// @param  amount the amount.
    error DealAmountTooLarge(uint256 amount);
    /// @notice A value no field of its type has.
    /// @param  value the value.
    error DealFieldOutOfRange(uint64 value);

    /* Where `KnomosisStepLaws` puts each cell; empty where a cell is
       absent. */

    /// @dev The pool.
    uint256 private constant POOL = 7;
    /// @dev The place that a juror has.
    uint256 private constant PLACE = 8;
    /// @dev How many deals the signer has opened.
    uint256 private constant COUNT = 9;
    /// @dev The deal.
    uint256 private constant DEAL = 10;
    /// @dev The signer's ballot.
    uint256 private constant BALLOT = 11;

    /// @notice No deal holds this much.  Mirrors `Swaps.sizeLimit`.
    uint256 internal constant SIZE_LIMIT = 1 << 112;

    /* Times, in turns, by the names they have in Lean. */
    uint256 private constant DAY_TURNS = 240;
    uint256 private constant DRAW_TURNS = 60;
    uint256 private constant ANSWER_TURNS = 3 * DAY_TURNS;
    uint256 private constant FIRST_SET_TURNS = 7 * DAY_TURNS;
    uint256 private constant SPARE_TURNS = DAY_TURNS / 2;
    uint256 private constant JURY_TURNS = 10 * DAY_TURNS;
    uint256 private constant STANDING_TURNS = 28 * DAY_TURNS;

    /// @notice The bytes of a deal's terms.
    uint256 internal constant TERMS_LEN = 194;
    /* Where the terms hold each field; their hash is first. */
    uint256 private constant TERMS_RESOURCE = 41;
    uint256 private constant TERMS_PAYER = 50;
    uint256 private constant TERMS_AGENT = 59;
    uint256 private constant TERMS_PAYEE = 68;
    uint256 private constant TERMS_POOL = 77;
    uint256 private constant TERMS_AMOUNT = 86;
    uint256 private constant TERMS_FALLBACK = 119;
    uint256 private constant TERMS_LAST = 152;
    uint256 private constant TERMS_MIN_PAY = 161;

    /// @dev Where the terms start in the fields of `openDeal`.
    uint256 private constant OPEN_TERMS_AT = 9;
    /// @dev The jurors of an appeal.
    uint256 private constant APPEAL_SIZE = 15;

    /// @notice A side of a deal, or neither.
    enum Side {
        None,
        Payer,
        Payee
    }

    /// @notice Who is paid when a deal ends, by the number the exit gives it.
    enum Party {
        Payer,
        Payee,
        Appellant
    }

    /// @dev Mirrors `Deals.JuryRound`, or none.
    struct Round {
        bool begun;
        uint64 start;
        uint64 forPayer;
        uint64 forPayee;
        // When one side had enough votes, and which it was.
        uint64 decidedAt;
        Side decided;
    }

    /// @dev Mirrors `Deals.Deal`.  An offer is one more than its amount, and
    ///      zero where there is none, as in the cell.
    struct Deal {
        uint64 resource;
        uint64 payer;
        uint64 agent;
        uint64 payee;
        uint64 pool;
        uint256 amount;
        uint256 fallbackShare;
        uint64 last;
        uint256 minPay;
        // The turn it was opened in, and the places that its pool had then.
        uint64 opened;
        uint64 places;
        bool accepted;
        uint256 byPayer;
        uint256 byPayee;
        uint64 offered;
        Round first;
        Round appeal;
        uint64 appealedBy;
    }

    /// @dev Mirrors `Deals.JuryPool`.
    struct Pool {
        uint64 keeper;
        uint64 places;
        uint64 resource;
        uint256 maxDeal;
    }

    /// @dev Mirrors `Deals.Place`.
    struct Place {
        uint64 actor;
        uint64 since;
        // Whether the juror left, and when.
        bool hasLeft;
        uint64 left;
        // Whether the keeper removed the juror, and when.
        bool isRemoved;
        uint64 removed;
    }

    /// @dev Mirrors `Deals.Deal.Result`.
    struct Result {
        bool done;
        uint256 share;
        Side loser;
    }

    /// @dev Everything a step opens of the deals, read.
    struct Opened {
        Deal deal;
        Pool pool;
        Place place;
        uint64 count;
    }

    /* ---------------------------------------------------------- */
    /* The laws                                                   */
    /* ---------------------------------------------------------- */

    /// @notice Apply a deal action to the cells it opened.
    /// @param  cells the deal cells: their values before the step, and
    ///         after it where the law applies.
    /// @param  kind the action's kind, 35 to 42.
    /// @param  fields the action's fields.
    /// @param  signer the action's signer.
    /// @param  turn the step's turn.
    /// @param  opened every cell the step opens.
    /// @return applies whether the law applies.
    function run(
        bytes[16] memory cells,
        uint8 kind,
        bytes calldata fields,
        uint64 signer,
        uint64 turn,
        StepWrites.OpenedCell[] calldata opened
    ) internal pure returns (bool applies) {
        // Every cell the law reads has to be an encoding, whatever it decides.
        Opened memory o = _read(opened);
        if (kind == 35) return _openPool(cells, fields, signer);
        if (kind == 36) return _setPlace(cells, o, fields, signer, turn);
        if (kind == 37) return _openDeal(cells, o, fields, signer, turn);
        // The rest name a deal.
        if (cells[DEAL].length == 0) return false;
        if (kind == 38) return _accept(cells, o.deal, signer, turn);
        if (kind == 39) return _offer(cells, o.deal, fields, signer, turn);
        if (kind == 40) return _ballot(cells, o, fields, signer, turn);
        if (kind == 41) return _appeal(cells, o.deal, fields, signer, turn);
        return _close(cells, o.deal, fields, signer, turn);
    }

    /// @dev `openPool`: pool at 0, resource at 9, the largest deal at 18.
    function _openPool(bytes[16] memory cells, bytes calldata fields, uint64 signer)
        private
        pure
        returns (bool)
    {
        if (cells[POOL].length != 0) return false;
        cells[POOL] = _poolValue(Pool({
            keeper: signer, places: 0, resource: _num(fields, 9), maxDeal: _amount(fields, 18)
        }));
        return true;
    }

    /// @dev `setPlace`: pool at 0, place at 9, juror at 18.
    function _setPlace(
        bytes[16] memory cells,
        Opened memory o,
        bytes calldata fields,
        uint64 signer,
        uint64 turn
    ) private pure returns (bool) {
        if (cells[POOL].length == 0) return false;
        Place memory place = o.place;
        uint64 juror = _num(fields, 18);
        if (juror == 0) {
            if (cells[PLACE].length == 0) return false;
            if (signer == place.actor && !place.hasLeft) {
                (place.hasLeft, place.left) = (true, turn);
            } else if (signer == o.pool.keeper && !place.isRemoved) {
                (place.isRemoved, place.removed) = (true, turn);
            } else {
                return false;
            }
        } else {
            uint64 number = _num(fields, 9);
            // A place is one juror's for good.
            if (signer != o.pool.keeper || number != o.pool.places || number == type(uint64).max) {
                return false;
            }
            o.pool.places = number + 1;
            cells[POOL] = _poolValue(o.pool);
            place = Place({
                actor: juror, since: turn, hasLeft: false, left: 0, isRemoved: false, removed: 0
            });
        }
        cells[PLACE] = _placeValue(place);
        return true;
    }

    /// @dev `openDeal`: number at 0, the terms at 9.
    function _openDeal(
        bytes[16] memory cells,
        Opened memory o,
        bytes calldata fields,
        uint64 signer,
        uint64 turn
    ) private pure returns (bool) {
        uint64 number = _num(fields, 0);
        if (signer != payer(fields[OPEN_TERMS_AT:]) || number != o.count
            || number == type(uint64).max || !open(cells, o.pool, fields[OPEN_TERMS_AT:], turn)) {
            return false;
        }
        cells[COUNT] = CBEEncode.uintValue(number + 1);
        return true;
    }

    /// @notice Open a deal with these terms, unless it is open already or its
    ///         pool does not take it.  Mirrors `Deals.DealState.openDeal`.
    /// @param  cells the deal cells.
    /// @param  pool the pool that the terms name, read from its cell.
    /// @param  terms the terms' encoding.
    /// @param  turn the step's turn.
    /// @return whether the terms are valid, the pool takes them and the deal's
    ///         name is free.
    function open(bytes[16] memory cells, Pool memory pool, bytes calldata terms, uint64 turn)
        internal
        pure
        returns (bool)
    {
        if (cells[POOL].length == 0) return false;
        Deal memory d;
        _readTerms(d, terms);
        if (cells[DEAL].length != 0 || d.agent == d.payee || d.payer == d.payee
            || d.payer == StepWrites.COURT_ACTOR || d.agent == StepWrites.COURT_ACTOR
            || d.payee == StepWrites.COURT_ACTOR || d.amount == 0 || d.fallbackShare > d.amount
            || d.minPay == 0 || 3 * d.minPay > d.amount || turn >= d.last
            || d.resource != pool.resource || d.amount > pool.maxDeal) return false;
        (d.opened, d.places) = (turn, pool.places);
        cells[DEAL] = _dealValue(d, terms);
        return true;
    }

    function _accept(bytes[16] memory cells, Deal memory d, uint64 signer, uint64 turn)
        private
        pure
        returns (bool)
    {
        if (signer != d.payee || d.accepted || turn >= d.last) return false;
        d.accepted = true;
        cells[DEAL] = _dealValue(d, cells[DEAL]);
        return true;
    }

    /// @dev `offer`: the payee's share at 18, the hash of a file, the resource
    ///      at 92, the deposit at 101.  The second offer begins the case,
    ///      unless the two meet.
    function _offer(
        bytes[16] memory cells,
        Deal memory d,
        bytes calldata fields,
        uint64 signer,
        uint64 turn
    ) private pure returns (bool) {
        Side side = _sideOf(d, signer);
        uint256 share = _amount(fields, 18);
        bool byPayee = side == Side.Payee;
        if (side == Side.None || !d.accepted || _result(d, turn).done
            || (byPayee ? d.byPayee : d.byPayer) != 0 || share > d.amount
            || _num(fields, 92) != d.resource
            || _amount(fields, 101) != (byPayee ? deposit(d.amount, d.minPay) : 0)) return false;
        if (byPayee) d.byPayee = share + 1;
        else d.byPayer = share + 1;
        if ((byPayee ? d.byPayer : d.byPayee) == 0) d.offered = turn;
        else if (_gap(d) > 3 * d.minPay) _begin(d.first, turn);
        cells[DEAL] = _dealValue(d, cells[DEAL]);
        return true;
    }

    /// @dev `ballot`: the pool at 18, whether it is on the appeal at 27, seat at 36, place at
    ///      45, period at 54, what L1 drew at 63, the choice at 72, the
    ///      resource at 81, the pay at 90.  `KnomosisRefuter` has checked the
    ///      draw.
    function _ballot(
        bytes[16] memory cells,
        Opened memory o,
        bytes calldata fields,
        uint64 signer,
        uint64 turn
    ) private pure returns (bool) {
        Deal memory d = o.deal;
        bool onAppeal = _num(fields, 27) == 1;
        Round memory r = onAppeal ? d.appeal : d.first;
        if (!r.begun || (!onAppeal && d.appeal.begun) || cells[PLACE].length == 0
            || cells[BALLOT].length != 0 || _num(fields, 18) != d.pool || _result(d, turn).done
            || _num(fields, 81) != d.resource || _amount(fields, 90) != _jurorPay(d, onAppeal)
            || o.place.actor != signer || !_sits(o.place, d.opened, r.start)
            || _sideOf(d, signer) != Side.None || signer == d.payer) return false;
        uint256 size = onAppeal ? APPEAL_SIZE : 3;
        uint256 period = uint256(r.start) / DRAW_TURNS + 2;
        uint256 drawn = period * DRAW_TURNS;
        if (_num(fields, 54) != period || drawn > turn || d.places == 0
            || _num(fields, 36) >= _seats(onAppeal, turn - drawn) || _cast(r) >= size
            || _pick(fields) % d.places != _num(fields, 45)) return false;

        bool forPayee = _num(fields, 72) == 1;
        uint64 votes;
        // Lean's `UInt64` count of votes wraps too.
        unchecked {
            votes = forPayee ? ++r.forPayee : ++r.forPayer;
        }
        if (r.decided == Side.None && size < 2 * uint256(votes)) {
            (r.decidedAt, r.decided) = (turn, forPayee ? Side.Payee : Side.Payer);
        }
        cells[DEAL] = _dealValue(d, cells[DEAL]);
        cells[BALLOT] = CBEEncode.uintValue(forPayee ? 1 : 0);
        return true;
    }

    /// @dev `appeal`: the resource at 18, the bond at 27.
    function _appeal(
        bytes[16] memory cells,
        Deal memory d,
        bytes calldata fields,
        uint64 signer,
        uint64 turn
    ) private pure returns (bool) {
        Side side = _sideOf(d, signer);
        if (side == Side.None || !d.first.begun || side != _other(d.first.decided)
            || d.appeal.begun || _result(d, turn).done || _num(fields, 18) != d.resource
            || _amount(fields, 27) != _bond(d)) return false;
        _begin(d.appeal, turn);
        d.appealedBy = signer;
        cells[DEAL] = _dealValue(d, cells[DEAL]);
        return true;
    }

    /// @dev `close`: the resource at 18, the payee at 27, the appellant at 36,
    ///      and what each gets at 45, 78 and 111.  A side may end a deal that
    ///      no jury has by giving it up.
    function _close(
        bytes[16] memory cells,
        Deal memory d,
        bytes calldata fields,
        uint64 signer,
        uint64 turn
    ) private pure returns (bool) {
        Result memory res = _result(d, turn);
        if (!res.done) {
            Side side = _sideOf(d, signer);
            if (side == Side.None || d.first.begun) return false;
            if (side == Side.Payee) res.share = _less(d.byPayer, 1);
            else if (d.accepted) res.share = d.byPayee == 0 ? d.amount : d.byPayee - 1;
        }
        if (_num(fields, 18) != d.resource || _num(fields, 27) != d.payee
            || _num(fields, 36) != _account(d, Party.Appellant)) return false;
        for (uint256 i = 0; i < 3; i++) {
            if (_amount(fields, 45 + 33 * i) != _part(d, res, Party(i))) return false;
        }
        cells[DEAL] = "";
        return true;
    }

    /* ---------------------------------------------------------- */
    /* What others ask of a deal                                  */
    /* ---------------------------------------------------------- */

    /// @notice What each side deposits: the most that a jury of three can cost
    ///         it.  Mirrors `Deals.DealTerms.deposit`.
    /// @param  amount the deal's amount.
    /// @param  minPay the least a juror is paid.
    function deposit(uint256 amount, uint256 minPay) internal pure returns (uint256) {
        return 3 * _max(minPay, amount / 30);
    }

    /// @notice Refuse a deal cell's value that is not an encoding.
    /// @param  opened the cells a step opens.
    /// @return the pool among them.
    function readPool(StepWrites.OpenedCell[] calldata opened) internal pure returns (Pool memory) {
        return _read(opened).pool;
    }

    /// @notice Who pays by these terms.
    /// @param  terms the terms' encoding.
    function payer(bytes calldata terms) internal pure returns (uint64) {
        return _num(terms, TERMS_PAYER);
    }

    /// @notice The pool that these terms name.
    /// @param  terms the terms' encoding.
    function poolOf(bytes calldata terms) internal pure returns (uint64) {
        return _num(terms, TERMS_POOL);
    }

    /// @notice What the payer of these terms pays into the court.
    /// @param  terms the terms' encoding.
    /// @return resource what is paid.
    /// @return amount how much: the deal's amount and its deposit.
    function opening(bytes calldata terms)
        internal
        pure
        returns (uint64 resource, uint256 amount)
    {
        amount = _amount(terms, TERMS_AMOUNT);
        return (_num(terms, TERMS_RESOURCE), amount + deposit(amount, _amount(terms, TERMS_MIN_PAY)));
    }

    /// @notice Whether a deal can hold every amount of these terms.
    /// @param  terms the terms' encoding.
    function termsFit(bytes calldata terms) internal pure returns (bool) {
        return _amount(terms, TERMS_AMOUNT) < SIZE_LIMIT
            && _amount(terms, TERMS_FALLBACK) < SIZE_LIMIT
            && _amount(terms, TERMS_MIN_PAY) < SIZE_LIMIT;
    }

    /// @notice Whether a pool can hold its largest deal.
    /// @param  fields the fields of `openPool`.
    function limitFits(bytes calldata fields) internal pure returns (bool) {
        return _amount(fields, 18) < SIZE_LIMIT;
    }

    /// @notice What a party gets from an open deal if no turn comes after
    ///         `turn`.  Mirrors `Deals.Deal.due` of `Deals.Deal.lastResult`.
    /// @param  value the deal's cell.
    /// @param  turn the turn.
    /// @param  party the party.
    /// @return resource what it gets.
    /// @return account the party's account.
    /// @return amount how much.
    function dueAt(bytes calldata value, uint64 turn, Party party)
        internal
        pure
        returns (uint64 resource, uint64 account, uint256 amount)
    {
        Deal memory d;
        _readDeal(d, value);
        Result memory res = _result(d, turn);
        if (!res.done && d.accepted) res.share = d.fallbackShare;
        return (d.resource, _account(d, party), _part(d, res, party));
    }

    /* ---------------------------------------------------------- */
    /* How a deal ends                                            */
    /* ---------------------------------------------------------- */

    /// @dev How a deal ends, once that is final in turn `turn`.  Mirrors
    ///      `Deal.result`.
    function _result(Deal memory d, uint256 turn) private pure returns (Result memory res) {
        Round memory r = d.first;
        if (!r.begun) {
            if (d.byPayer == 0 && d.byPayee == 0) {
                res.done = d.last <= turn;
                if (d.accepted) res.share = d.fallbackShare;
            } else if (d.byPayer == 0 || d.byPayee == 0) {
                res.done = d.offered + ANSWER_TURNS <= turn;
                res.share = d.byPayer + d.byPayee - 1;
            } else {
                res.done = true;
                res.share = (d.byPayer + d.byPayee - 2) / 2;
            }
        } else if (r.decided == Side.None) {
            res.done = r.start + JURY_TURNS <= turn;
            res.share = d.fallbackShare;
        } else {
            Side winner = r.decided;
            if (!d.appeal.begun) {
                res.done = r.decidedAt + DAY_TURNS <= turn;
            } else if (d.appeal.decided == Side.None) {
                res.done = d.appeal.start + JURY_TURNS <= turn;
            } else {
                // The other jurors may still vote for a day, and are paid.
                res.done = d.appeal.decidedAt + DAY_TURNS <= turn || _cast(d.appeal) >= APPEAL_SIZE
                    || d.appeal.start + JURY_TURNS <= turn;
                winner = d.appeal.decided;
            }
            res.share = _less(winner == Side.Payer ? d.byPayer : d.byPayee, 1);
            res.loser = _other(winner);
        }
        if (!res.done) (res.share, res.loser) = (0, Side.None);
    }

    /// @dev The account of a party.
    function _account(Deal memory d, Party party) private pure returns (uint64) {
        if (party == Party.Payer) return d.payer;
        return party == Party.Appellant && d.appeal.begun ? d.appealedBy : d.payee;
    }

    /// @dev What a party gets by a result.  Mirrors `Deal.split`.
    function _part(Deal memory d, Result memory res, Party party) private pure returns (uint256) {
        uint256 pay = _pay(d);
        if (party == Party.Appellant) {
            return d.appeal.begun ? _less(_bond(d), _jurorPay(d, true) * _cast(d.appeal)) : 0;
        }
        // The side that lost pays the first jury, and where nobody lost each
        // pays half.
        uint256 fee = d.first.begun ? pay * _cast(d.first) : 0;
        uint256 held = deposit(d.amount, d.minPay);
        if (party == Party.Payer) {
            uint256 owes = res.loser == Side.Payer
                ? fee
                : res.loser == Side.None ? fee - fee / 2 : 0;
            return _less(_less(d.amount, res.share) + held, owes);
        }
        return _less(
            res.share + (d.byPayee == 0 ? 0 : held),
            res.loser == Side.Payee ? fee : res.loser == Side.None ? fee / 2 : 0
        );
    }

    /// @dev How far the offers are apart.
    function _gap(Deal memory d) private pure returns (uint256) {
        return _less(_less(d.byPayee, 1), _less(d.byPayer, 1));
    }

    /// @dev What a juror of the first jury gets: a thirtieth of the gap, so
    ///      three get a tenth.
    function _pay(Deal memory d) private pure returns (uint256) {
        return _max(d.minPay, _gap(d) / 30);
    }

    /// @dev What an appeal costs at most.
    function _bond(Deal memory d) private pure returns (uint256) {
        return 7 * _pay(d);
    }

    /// @dev What a juror gets.  Those of an appeal share its bond.
    function _jurorPay(Deal memory d, bool onAppeal) private pure returns (uint256) {
        return onAppeal ? _bond(d) / APPEAL_SIZE : _pay(d);
    }

    /// @dev The side an account acts for.
    function _sideOf(Deal memory d, uint64 account) private pure returns (Side) {
        if (account == d.agent) return Side.Payer;
        return account == d.payee ? Side.Payee : Side.None;
    }

    /// @dev The side across; none for neither.
    function _other(Side side) private pure returns (Side) {
        if (side == Side.None) return side;
        return side == Side.Payer ? Side.Payee : Side.Payer;
    }

    /* ---------------------------------------------------------- */
    /* Juries                                                     */
    /* ---------------------------------------------------------- */

    /// @dev Begin a round.  Mirrors `JuryRound.begin`.
    function _begin(Round memory r, uint64 turn) private pure {
        // A round's record may hold votes already: no reached state has one, but Lean
        // begins anew from any.
        (r.begun, r.start) = (true, turn);
        (r.forPayer, r.forPayee, r.decided) = (0, 0, Side.None);
    }

    /// @dev The votes cast.
    function _cast(Round memory r) private pure returns (uint256) {
        return uint256(r.forPayer) + r.forPayee;
    }

    /// @dev The seats open `since` turns after the draw: one for each juror,
    ///      and from the seventh day on a few more each half day.
    function _seats(bool onAppeal, uint256 since) private pure returns (uint256) {
        uint256 opened = _less(since + SPARE_TURNS, FIRST_SET_TURNS) / SPARE_TURNS;
        // Whole half days count.
        // forge-lint: disable-next-line(divide-before-multiply)
        return onAppeal ? APPEAL_SIZE + 3 * opened : 3 + opened;
    }

    /// @dev Whether the juror of a place may sit in a round that began in turn
    ///      `start`, of a deal opened in turn `opened`.  Mirrors `Place.sits`.
    function _sits(Place memory place, uint64 opened, uint64 start) private pure returns (bool) {
        return place.since + STANDING_TURNS <= opened
            && (!place.isRemoved || opened <= place.removed)
            && (!place.hasLeft || start < place.left);
    }

    /// @dev The number that is drawn for a ballot's seat: a hash of what L1
    ///      drew, the deal, whether it is the appeal, and the seat.
    function _pick(bytes calldata fields) private pure returns (uint256) {
        return uint256(keccak256(bytes.concat(fields[63:72], fields[0:18], fields[27:45])));
    }

    /* ---------------------------------------------------------- */
    /* Numbers                                                    */
    /* ---------------------------------------------------------- */

    /// @dev `a - b`, or 0 where that is negative.
    function _less(uint256 a, uint256 b) private pure returns (uint256) {
        return a > b ? a - b : 0;
    }

    function _max(uint256 a, uint256 b) private pure returns (uint256) {
        return a > b ? a : b;
    }

    /* ---------------------------------------------------------- */
    /* Encodings (Lean's `Encoding/Deals.lean`)                   */
    /* ---------------------------------------------------------- */

    /// @dev The number at `offset`.
    function _num(bytes calldata data, uint256 offset) private pure returns (uint64 value) {
        (value,) = CBEDecode.readUint(data, offset);
    }

    /// @dev The amount at `offset`.
    function _amount(bytes calldata data, uint256 offset) private pure returns (uint256 value) {
        (value,) = CBEDecode.readAmount(data, offset);
    }

    /// @dev An amount up to `most`.
    function _bounded(bytes calldata value, uint256 offset, uint256 most)
        private
        pure
        returns (uint256 amount, uint256 next)
    {
        (amount, next) = CBEDecode.readAmount(value, offset);
        if (amount > most) revert DealAmountTooLarge(amount);
    }

    /// @dev Read the deal cells a step opens.
    function _read(StepWrites.OpenedCell[] calldata opened) private pure returns (Opened memory o) {
        for (uint256 i = 0; i < opened.length; i++) {
            uint8 kind = opened[i].cellKind;
            bytes calldata value = opened[i].preValue;
            if (kind < StepWrites.CELL_DEAL || kind >= StepWrites.CELL_LAW || value.length == 0) continue;
            if (kind == StepWrites.CELL_DEAL + 3) {
                _readDeal(o.deal, value);
                continue;
            }
            uint256 offset;
            if (kind == StepWrites.CELL_DEAL) {
                Pool memory p = o.pool;
                (p.keeper, offset) = CBEDecode.readUint(value, 0);
                (p.places, offset) = CBEDecode.readUint(value, offset);
                (p.resource, offset) = CBEDecode.readUint(value, offset);
                (p.maxDeal, offset) = _bounded(value, offset, SIZE_LIMIT - 1);
            } else if (kind == StepWrites.CELL_DEAL + 1) {
                Place memory p = o.place;
                (p.actor, offset) = CBEDecode.readUint(value, 0);
                (p.since, offset) = CBEDecode.readUint(value, offset);
                (p.hasLeft, offset) = _present(value, offset);
                if (p.hasLeft) (p.left, offset) = CBEDecode.readUint(value, offset);
                (p.isRemoved, offset) = _present(value, offset);
                if (p.isRemoved) (p.removed, offset) = CBEDecode.readUint(value, offset);
            } else if (kind == StepWrites.CELL_DEAL + 2) {
                (o.count, offset) = CBEDecode.readUint(value, 0);
            } else {
                (, offset) = _readSide(value, 0);
            }
            CBEDecode.assertFullyConsumed(value, offset);
        }
    }

    /// @dev Whether an option holds something.
    function _present(bytes calldata value, uint256 offset)
        private
        pure
        returns (bool present, uint256 next)
    {
        uint64 length;
        (length, next) = CBEDecode.readArrayHead(value, offset);
        if (length > 1) revert DealFieldOutOfRange(length);
        present = length == 1;
    }

    function _readSide(bytes calldata value, uint256 offset)
        private
        pure
        returns (Side side, uint256 next)
    {
        uint64 number;
        (number, next) = CBEDecode.readUint(value, offset);
        if (number > 1) revert DealFieldOutOfRange(number);
        side = number == 1 ? Side.Payee : Side.Payer;
    }

    function _readTerms(Deal memory d, bytes calldata value) private pure returns (uint256 offset) {
        (, offset) = CBEDecode.readBytes32Exact(value, 0);
        (d.resource, offset) = CBEDecode.readUint(value, offset);
        (d.payer, offset) = CBEDecode.readUint(value, offset);
        (d.agent, offset) = CBEDecode.readUint(value, offset);
        (d.payee, offset) = CBEDecode.readUint(value, offset);
        (d.pool, offset) = CBEDecode.readUint(value, offset);
        (d.amount, offset) = _bounded(value, offset, SIZE_LIMIT - 1);
        (d.fallbackShare, offset) = _bounded(value, offset, SIZE_LIMIT - 1);
        (d.last, offset) = CBEDecode.readUint(value, offset);
        (d.minPay, offset) = _bounded(value, offset, SIZE_LIMIT - 1);
    }

    function _readDeal(Deal memory d, bytes calldata value) private pure {
        uint256 offset = _readTerms(d, value);
        (d.opened, offset) = CBEDecode.readUint(value, offset);
        (d.places, offset) = CBEDecode.readUint(value, offset);
        uint64 accepted;
        (accepted, offset) = CBEDecode.readUint(value, offset);
        if (accepted > 1) revert DealFieldOutOfRange(accepted);
        d.accepted = accepted == 1;
        (d.byPayer, offset) = _bounded(value, offset, SIZE_LIMIT);
        (d.byPayee, offset) = _bounded(value, offset, SIZE_LIMIT);
        (d.offered, offset) = CBEDecode.readUint(value, offset);
        offset = _readRound(d.first, value, offset);
        offset = _readRound(d.appeal, value, offset);
        if (d.appeal.begun) (d.appealedBy, offset) = CBEDecode.readUint(value, offset);
        CBEDecode.assertFullyConsumed(value, offset);
    }

    /// @dev Read a round, or none.
    function _readRound(Round memory r, bytes calldata value, uint256 offset)
        private
        pure
        returns (uint256)
    {
        (r.begun, offset) = _present(value, offset);
        if (!r.begun) return offset;
        (r.start, offset) = CBEDecode.readUint(value, offset);
        (r.forPayer, offset) = CBEDecode.readUint(value, offset);
        (r.forPayee, offset) = CBEDecode.readUint(value, offset);
        bool isDecided;
        (isDecided, offset) = _present(value, offset);
        if (isDecided) {
            (r.decidedAt, offset) = CBEDecode.readUint(value, offset);
            (r.decided, offset) = _readSide(value, offset);
        }
        return offset;
    }

    function _poolValue(Pool memory p) private pure returns (bytes memory) {
        return bytes.concat(
            CBEEncode.uintValue(p.keeper), CBEEncode.uintValue(p.places),
            CBEEncode.uintValue(p.resource), CBEEncode.amountValue(p.maxDeal));
    }

    function _placeValue(Place memory p) private pure returns (bytes memory) {
        return bytes.concat(
            CBEEncode.uintValue(p.actor), CBEEncode.uintValue(p.since),
            _markValue(p.hasLeft, p.left), _markValue(p.isRemoved, p.removed));
    }

    /// @dev A turn, or none.
    function _markValue(bool present, uint64 turn) private pure returns (bytes memory) {
        return present ? bytes.concat(_option(true), CBEEncode.uintValue(turn)) : _option(false);
    }

    /// @dev A deal's cell.  Its terms are the first bytes of `from`: they
    ///      never change.
    function _dealValue(Deal memory d, bytes memory from) private pure returns (bytes memory) {
        bytes memory value = bytes.concat(
            _terms(from), CBEEncode.uintValue(d.opened), CBEEncode.uintValue(d.places),
            CBEEncode.uintValue(d.accepted ? 1 : 0),
            CBEEncode.amountValue(d.byPayer), CBEEncode.amountValue(d.byPayee),
            CBEEncode.uintValue(d.offered), _roundValue(d.first), _roundValue(d.appeal));
        return d.appeal.begun ? bytes.concat(value, CBEEncode.uintValue(d.appealedBy)) : value;
    }

    /// @dev The terms at the start of `from`, which is no longer used.
    function _terms(bytes memory from) private pure returns (bytes memory) {
        assembly ("memory-safe") {
            mstore(from, TERMS_LEN)
        }
        return from;
    }

    function _roundValue(Round memory r) private pure returns (bytes memory) {
        if (!r.begun) return _option(false);
        bool isDecided = r.decided != Side.None;
        bytes memory value = bytes.concat(
            _option(true), CBEEncode.uintValue(r.start),
            CBEEncode.uintValue(r.forPayer), CBEEncode.uintValue(r.forPayee), _option(isDecided));
        return isDecided
            ? bytes.concat(
                value, CBEEncode.uintValue(r.decidedAt),
                CBEEncode.uintValue(r.decided == Side.Payee ? 1 : 0))
            : value;
    }

    /// @dev The head of an option.
    function _option(bool present) private pure returns (bytes memory value) {
        value = CBEEncode.uintValue(present ? 1 : 0);
        value[0] = bytes1(CBEDecode.TAG_ARRAY);
    }
}
