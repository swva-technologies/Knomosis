// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {IKnomosisClaimChain} from "../interfaces/IKnomosisClaimChain.sol";
import {IKnomosisInbox} from "../interfaces/IKnomosisInbox.sol";
import {ISequencerSeats} from "../interfaces/ISequencerSeats.sol";
import {ClaimClock} from "../lib/ClaimClock.sol";

/// @title KnomosisInbox
/// @notice The list of what the ledger runs.  Whoever holds a turn posts its
///         actions in blobs, once, and L1 records which they are.  What they
///         do to the ledger nobody says here: state roots are claimed
///         elsewhere, by anybody (`docs/planning/blob_da_design.md` §5, §6;
///         `open_sequencing_design.md` §3, §4).
/// @dev    A posting takes one storage word: the hash of its record without
///         the last three bytes, which say how many segments it has and which
///         lap round the ring it is from.  The record itself is in an event,
///         and whoever needs it shows it.
///
///         The ring holds 128 periods.  A place is written again only for a
///         period 128 later, and by then the old one has settled: nothing is
///         recorded for a period that far past the marker.  So a view either
///         answers for the period it is asked about or reverts.
///
///         No owner, no proxy.
contract KnomosisInbox is IKnomosisInbox {
    /// @notice What a turn's holder posted.
    /// @param  turn        the turn, counted from the first of all.
    /// @param  segments    how many segments of eight slots it has, from the
    ///                     start of the first blob.
    /// @param  poster      who posted.
    /// @param  blobs       the versioned hashes of its blobs.
    /// @param  baseFee     L1's prices in the block that recorded it.
    /// @param  blobBaseFee the same, for blobs.
    /// @param  opening     the hash of the block that opened the turn.
    struct Posting {
        uint256 turn;
        uint256 segments;
        address poster;
        bytes32[] blobs;
        uint256 baseFee;
        uint256 blobBaseFee;
        bytes32 opening;
    }

    /// @dev What is kept of a period.  An untouched word is that of period 0.
    /// @param  number   the period.
    /// @param  reposted the block since which its blobs are all served again.
    /// @param  hasBatch whether something was recorded in it.
    /// @param  draw     the randomness that says who holds its turns, or 0.
    struct Period {
        uint40 number;
        uint40 reposted;
        bool hasBatch;
        uint168 draw;
    }

    /// @dev How far somebody has got in posting a period's blobs again.
    /// @param  since the block of the first of them, or 0.
    /// @param  turn  the next turn, in the period.
    /// @param  blob  the next blob of that turn.
    struct Round {
        uint64 period;
        uint64 since;
        uint64 turn;
        uint64 blob;
    }

    event Posted(uint256 indexed turn, Posting posting);
    event Drawn(uint256 indexed period, uint256 draw);
    /// @notice All blobs of a period were posted again, the first in block
    ///         `since`.
    event Reposted(uint256 indexed period, uint256 since);

    /// @notice The turn has not opened, or it has closed.
    error NotOpen();
    /// @notice The oldest unsettled period is too old for new blobs.
    error Paused();
    error NotHolder();
    error AlreadyPosted();
    /// @notice The transaction's blobs are not those the call needs.
    error WrongBlobs();
    /// @notice A later period has taken the place of the one asked for.
    error Gone();
    error NotClosed();
    error NoSuchSlot();
    /// @notice That is not the record.
    error WrongRecord();
    /// @notice The period has not closed yet, or has settled.
    error NotNeeded();
    /// @notice The period after this one cannot be drawn, or was.
    error NothingToDraw();

    /// @dev Segments in a blob, and in a turn.
    uint256 private constant BLOB_SEGMENTS = 128;
    uint256 private constant TURN_SEGMENTS = ClaimClock.TURN_SLOTS / ClaimClock.SEGMENT_SLOTS;

    /// @dev The last three bytes of a posting's word: nine bits of segments
    ///      below fifteen of the lap, which last for 2,800 years.
    uint256 private constant SEGMENT_BITS = 9;
    uint256 private constant TAG_BITS = 24;

    /// @inheritdoc IKnomosisInbox
    uint256 public immutable START;

    IKnomosisClaimChain public immutable CHAIN;
    ISequencerSeats public immutable SEATS;

    mapping(uint256 place => uint256 word) private _postings;
    mapping(uint256 place => Period) private _periods;
    mapping(address who => Round) private _rounds;

    constructor(IKnomosisClaimChain chain, ISequencerSeats seats) {
        START = block.number;
        CHAIN = chain;
        SEATS = seats;
    }

    // --------------------------------------------------------------- Posting

    /// @notice Post the blobs of this transaction as a turn's actions.  Only
    ///         its holder may, once, after the turn's opening block and before
    ///         the turn closes.
    /// @param  segments how many segments of eight slots they hold.  Every blob
    ///                  but the last is full.
    function post(uint256 turn, uint256 segments) external {
        if (_now() <= ClaimClock.turnOpens(turn) || _now() >= ClaimClock.turnCloses(turn)) {
            revert NotOpen();
        }
        // If blobs are taken, the marker is at most 38 periods behind, and so
        // the places written below belong to settled periods.
        if (CHAIN.paused(turn)) revert Paused();
        uint256 number = turn / ClaimClock.PERIOD_TURNS;
        Period memory period = _period(number);
        if (period.draw == 0 || msg.sender != SEATS.holder(turn, period.draw)) revert NotHolder();
        if (_word(turn) != 0) revert AlreadyPosted();
        if (segments == 0 || segments > TURN_SEGMENTS) revert WrongBlobs();

        bytes32[] memory blobs = new bytes32[]((segments + BLOB_SEGMENTS - 1) / BLOB_SEGMENTS);
        for (uint256 i = 0; i < blobs.length; ++i) {
            blobs[i] = blobhash(i);
        }
        if (blobs[blobs.length - 1] == 0 || blobhash(blobs.length) != 0) revert WrongBlobs();

        Posting memory posting = Posting(
            turn,
            segments,
            msg.sender,
            blobs,
            block.basefee,
            block.blobbasefee,
            blockhash(START + ClaimClock.turnOpens(turn))
        );
        _postings[turn % (ClaimClock.RING_PERIODS * ClaimClock.PERIOD_TURNS)] =
            _hash(posting) | (_lap(number) << SEGMENT_BITS) | segments;
        if (!period.hasBatch) {
            period.hasBatch = true;
            _keep(period);
        }
        emit Posted(turn, posting);
        _draw();
    }

    /// @notice Record L1's randomness for the next period, if nobody has.
    function draw() external {
        if (_now() / ClaimClock.PERIOD_BLOCKS + 1 >= CHAIN.marker() + ClaimClock.RING_PERIODS) {
            revert NothingToDraw();
        }
        if (!_draw()) revert NothingToDraw();
    }

    /// @notice Post a period's blobs again, in this transaction and others of
    ///         the caller's, in the order they were first posted.  Once all of
    ///         them are there the period can be claimed for ten more days,
    ///         counted from the first.
    /// @param  restart  begin with the first blob, whatever the caller posted
    ///                  before.
    /// @param  postings the records of the turns that this transaction's blobs
    ///                  belong to.
    function repost(uint256 period, bool restart, Posting[] calldata postings) external {
        if (_now() < ClaimClock.periodCloses(period) || period < CHAIN.marker()) {
            revert NotNeeded();
        }
        Round memory r = _rounds[msg.sender];
        if (restart || r.since == 0 || r.period != period) {
            // Both fit for as long as L1 counts its blocks in 64 bits.
            // forge-lint: disable-next-line(unsafe-typecast)
            r = Round(uint64(period), uint64(_now()), 0, 0);
        }
        uint256 used = 0;
        uint256 shown = 0;
        while (r.turn < ClaimClock.PERIOD_TURNS) {
            uint256 word = _word(period * ClaimClock.PERIOD_TURNS + r.turn);
            if (word != 0) {
                if (blobhash(used) == 0) break;
                Posting calldata p = postings[shown++];
                if (_hash(p) != _hashOf(word)) revert WrongRecord();
                while (r.blob < p.blobs.length && blobhash(used) != 0) {
                    if (blobhash(used++) != p.blobs[r.blob++]) revert WrongBlobs();
                }
                if (r.blob < p.blobs.length) break;
                r.blob = 0;
            }
            ++r.turn;
        }
        if (used == 0 || blobhash(used) != 0) revert WrongBlobs();
        if (r.turn < ClaimClock.PERIOD_TURNS) {
            _rounds[msg.sender] = r;
            return;
        }
        delete _rounds[msg.sender];
        Period memory k = _period(period);
        if (r.since > k.reposted) {
            // forge-lint: disable-next-line(unsafe-typecast)
            k.reposted = uint40(r.since);
            _keep(k);
            emit Reposted(period, r.since);
        }
    }

    // ----------------------------------------------------------------- Views

    /// @inheritdoc IKnomosisInbox
    function batch(uint256 turn, uint256 slot, bytes calldata record)
        external
        view
        returns (Batch memory)
    {
        if (_now() < ClaimClock.turnCloses(turn)) revert NotClosed();
        if (slot >= ClaimClock.TURN_SLOTS) revert NoSuchSlot();
        uint256 word = _word(turn);
        uint256 used = _slotsOf(word);
        if (slot >= used) return Batch(false, 0, 0, used, ClaimClock.TURN_SLOTS);
        Posting memory p = abi.decode(record, (Posting));
        if (_hash(p) != _hashOf(word)) revert WrongRecord();
        uint256 size = BLOB_SEGMENTS * ClaimClock.SEGMENT_SLOTS;
        uint256 blob = slot / size;
        uint256 end = (blob + 1) * size;
        return Batch(true, p.blobs[blob], 0, blob * size, end < used ? end : used);
    }

    /// @inheritdoc IKnomosisInbox
    function slots(uint256 turn) external view returns (uint256) {
        return _slotsOf(_word(turn));
    }

    /// @inheritdoc IKnomosisInbox
    function hasBatch(uint256 period) external view returns (bool) {
        return _period(period).hasBatch;
    }

    /// @inheritdoc IKnomosisInbox
    function reposted(uint256 period) external view returns (uint256) {
        return _period(period).reposted;
    }

    /// @notice The randomness L1 gave a period, or 0 if none was recorded in
    ///         the one before it.  Then nobody holds its turns.
    function drawOf(uint256 period) external view returns (uint256) {
        return _period(period).draw;
    }

    // -------------------------------------------------------------- Internals

    function _now() private view returns (uint256) {
        return block.number - START;
    }

    function _lap(uint256 period) private pure returns (uint256) {
        return period / ClaimClock.RING_PERIODS;
    }

    /// @dev The hash of a record, with room for the tag.
    function _hash(Posting memory posting) private pure returns (uint256) {
        return _hashOf(uint256(keccak256(abi.encode(posting))));
    }

    function _hashOf(uint256 word) private pure returns (uint256) {
        return (word >> TAG_BITS) << TAG_BITS;
    }

    function _slotsOf(uint256 word) private pure returns (uint256) {
        return (word - ((word >> SEGMENT_BITS) << SEGMENT_BITS)) * ClaimClock.SEGMENT_SLOTS;
    }

    /// @dev The word of a turn's posting, or 0 if it has none.
    function _word(uint256 turn) private view returns (uint256 word) {
        word = _postings[turn % (ClaimClock.RING_PERIODS * ClaimClock.PERIOD_TURNS)];
        uint256 there = (word - _hashOf(word)) >> SEGMENT_BITS;
        uint256 lap = _lap(turn / ClaimClock.PERIOD_TURNS);
        if (there > lap) revert Gone();
        if (there < lap) return 0;
    }

    /// @dev What is kept of a period; nothing, if that is an older one's.
    function _period(uint256 number) private view returns (Period memory period) {
        period = _periods[number % ClaimClock.RING_PERIODS];
        if (period.number > number) revert Gone();
        // forge-lint: disable-next-line(unsafe-typecast)
        if (period.number < number) return Period(uint40(number), 0, false, 0);
    }

    function _keep(Period memory period) private {
        _periods[period.number % ClaimClock.RING_PERIODS] = period;
    }

    /// @dev Draw for the next period.  An L1 proposer who does not like the
    ///      number can only keep this transaction out of its block.
    function _draw() private returns (bool) {
        Period memory next = _period(_now() / ClaimClock.PERIOD_BLOCKS + 1);
        if (next.draw != 0) return false;
        // The low bits are as random as the rest, and 0 means no draw.
        // forge-lint: disable-next-line(unsafe-typecast)
        uint168 random = uint168(block.prevrandao);
        next.draw = random == 0 ? 1 : random;
        _keep(next);
        emit Drawn(next.number, next.draw);
        return true;
    }
}
