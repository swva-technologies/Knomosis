// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {ECDSA} from "@openzeppelin/contracts/utils/cryptography/ECDSA.sol";
import {EIP712} from "@openzeppelin/contracts/utils/cryptography/EIP712.sol";
import {Checkpoints} from "@openzeppelin/contracts/utils/structs/Checkpoints.sol";

import {IActionSource} from "../interfaces/IActionSource.sol";
import {ISequencerSeats} from "../interfaces/ISequencerSeats.sol";
import {IKnomosisInbox} from "../interfaces/IKnomosisInbox.sol";
import {ClaimClock} from "../lib/ClaimClock.sol";
import {Refund} from "../lib/Refund.sol";
import {SlotReader} from "../lib/SlotReader.sol";
import {KnomosisInbox} from "./KnomosisInbox.sol";

/// @title KnomosisSequencerBond
/// @notice Who may post in a turn.  Whoever locks 4 ETH has a seat, and L1's
///         randomness draws a seat for every turn.  A sequencer that breaks a
///         promise it signed loses the seat and the bond
///         (`docs/planning/open_sequencing_design.md` §2, §3 and §6).
///
///         The list of seats is Lean's (`LegalKernel/Bridge/Seats.lean`).
///         A period's randomness is recorded in the period before it, and a
///         seat is in the draw from the second period after it was taken, so
///         nobody who knows the randomness can change who is drawn.
/// @dev    Periods are the inbox's.  Nobody has to agree to a seat.  No
///         owner, no proxy.
contract KnomosisSequencerBond is ISequencerSeats, EIP712 {
    using Checkpoints for Checkpoints.Trace224;

    /// @notice A place in the list, with the seat that has it.
    /// @param  owner   who has the seat, or 0 if the place is free.
    /// @param  enters  the first period it can be drawn for.
    /// @param  leaves  the first period it cannot be drawn for any more, or 0.
    /// @param  slashed its bond is gone.
    struct Seat {
        address owner;
        uint40 enters;
        uint40 leaves;
        bool slashed;
    }

    /// @notice What a turn's holder promises: that these slots will hold this.
    /// @param  turn    the turn, counted from the first of all.
    /// @param  opening the hash of the L1 block that opened it.  If L1 drops
    ///                 that block, it drops the promise.
    /// @param  first   the first of the slots.
    /// @param  slots   how many there are; one action has at most ten.
    /// @param  content the hash of their field elements.
    struct Promise {
        uint256 turn;
        bytes32 opening;
        uint32 first;
        uint32 slots;
        bytes32 content;
    }

    event Entered(uint256 indexed place, address indexed owner, uint256 enters);
    event Left(uint256 indexed place, uint256 leaves);
    /// @notice The bond is lost.
    event Slashed(uint256 indexed place, address indexed owner);
    /// @notice The place is free, and the bond went back unless it was lost.
    event Released(uint256 indexed place);

    error WrongBond();
    error PlaceTaken();
    error NotYourSeat();
    error BondNotFree();
    error TransferFailed();
    /// @notice The turn has not closed.
    error NotClosed();
    /// @notice The promise names another block than the one that opened the
    ///         turn, or that was more than 8,191 blocks ago.
    error WrongBlock();
    /// @notice Whoever signed the promise did not hold the turn.
    error NotHolder();
    /// @notice The turn holds what was promised.
    error PromiseKept();

    /// @notice What a seat costs, for as long as somebody has it.
    uint256 public constant BOND = 4 ether;

    /// @dev The most bytes of a call that shows a broken promise: the slots of
    ///      one action take three cells of a blob at most.
    uint256 private constant ACCUSATION_BYTES = 16_384;

    /// @notice How often a draw tries to find a seat that is taken.
    uint256 public constant DRAW_TRIES = 32;

    /// @notice A bond is free this many periods after its seat's last one: a
    ///         week.  Whoever was promised something has a day to show it.
    uint256 public constant EXIT_PERIODS = 28;

    bytes32 private constant PROMISE_TYPEHASH = keccak256(
        "Promise(uint256 turn,bytes32 opening,uint32 first,uint32 slots,bytes32 content)"
    );

    /// @dev Where L1 keeps the hashes of its last 8,191 blocks (EIP-2935).
    address private constant BLOCK_HASHES = 0x0000F90827F1C53a10cb7A02335B175320002935;

    KnomosisInbox public immutable INBOX;
    IActionSource public immutable SOURCE;

    /// @dev The inbox's first block.
    uint256 private immutable START;

    Seat[] public seats;

    /// @notice Where the owner of a seat takes actions from other nodes, as it
    ///         says itself: an IP address and a port, `192.0.2.1:7656`.
    mapping(address owner => string) public nodes;

    /// @dev How many places count in a period's draw.
    Checkpoints.Trace224 private _counts;

    constructor(KnomosisInbox inbox, IActionSource source) EIP712("Knomosis sequencer", "1") {
        INBOX = inbox;
        SOURCE = source;
        START = inbox.START();
    }

    // --------------------------------------------------------------- Seats

    /// @notice Take a seat, in a free place, or in a new one if there is no
    ///         such place yet.  One address may have any number of them.
    /// @return where the place it has.
    function enter(uint256 place) external payable returns (uint256 where) {
        if (msg.value != BOND) revert WrongBond();
        uint256 enters = _period() + 2;
        where = place;
        if (place >= seats.length) {
            where = seats.length;
            seats.push();
            // Periods are six hours long.
            // forge-lint: disable-next-line(unsafe-typecast)
            _counts.push(uint32(enters), uint224(where + 1));
        } else if (seats[place].owner != address(0)) {
            revert PlaceTaken();
        }
        // forge-lint: disable-next-line(unsafe-typecast)
        seats[where] = Seat(msg.sender, uint40(enters), 0, false);
        emit Entered(where, msg.sender, enters);
    }

    /// @notice Give up a seat.  It keeps the turns of this period and the next.
    function giveUp(uint256 place) external {
        Seat storage seat = seats[place];
        if (seat.owner != msg.sender || seat.leaves != 0) revert NotYourSeat();
        _end(place, seat);
    }

    /// @notice Free the place of a seat that ended, and give its bond back
    ///         unless it was lost.
    function release(uint256 place) external {
        Seat memory seat = seats[place];
        if (seat.leaves == 0 || _period() < seat.leaves + EXIT_PERIODS) revert BondNotFree();
        delete seats[place];
        emit Released(place);
        if (seat.slashed) return;
        (bool ok,) = seat.owner.call{value: BOND}("");
        if (!ok) revert TransferFailed();
    }

    /// @notice Say where the caller's node is.  Nothing rests on it: whoever
    ///         does not find a turn's holder uses the queue.
    function announce(string calldata node) external {
        nodes[msg.sender] = node;
    }

    // ------------------------------------------------------------ Promises

    /// @notice Show that the holder of a turn broke a promise: the turn has
    ///         closed, and holds something else in those slots, or nothing.
    ///         The bond burns.  The caller gets its gas back and nobody gets
    ///         more, because a sequencer could accuse itself.
    /// @dev    Nothing excuses the holder, neither silence nor a full queue nor
    ///         the posting pause.  All of that is known when the turn opens.
    /// @param  signature the holder's, 65 bytes, over the EIP-712 form.
    /// @param  record    the record of the batch that has the first slot, as
    ///                   the inbox logged it.  Nothing for a slot nobody used.
    /// @param  opening   opens the slots in their blob, if they are in one.
    function slash(
        Promise calldata p,
        bytes calldata signature,
        bytes calldata record,
        bytes calldata opening
    ) external {
        uint256 before = gasleft();
        if (block.number < START + ClaimClock.turnCloses(p.turn)) {
            revert NotClosed();
        }
        if (_blockHash(START + ClaimClock.turnOpens(p.turn)) != p.opening) revert WrongBlock();
        address signer = ECDSA.recover(promiseHash(p), signature);
        (bool found, uint256 place) = _drawn(p.turn, INBOX.drawOf(p.turn / ClaimClock.PERIOD_TURNS));
        if (!found || seats[place].owner != signer || seats[place].slashed) revert NotHolder();
        if (_kept(p, record, opening)) revert PromiseKept();
        _slash(place);
        Refund.pay(before, BOND, ACCUSATION_BYTES);
    }

    /// @notice What the holder of a turn signs.
    function promiseHash(Promise calldata p) public view returns (bytes32) {
        return _hashTypedDataV4(
            keccak256(abi.encode(PROMISE_TYPEHASH, p.turn, p.opening, p.first, p.slots, p.content))
        );
    }

    // --------------------------------------------------------------- Views

    /// @inheritdoc ISequencerSeats
    function holder(uint256 turn, uint256 draw) external view returns (address) {
        (bool found, uint256 place) = _drawn(turn, draw);
        return !found || seats[place].slashed ? address(0) : seats[place].owner;
    }

    /// @notice How many places the list has.
    function places() external view returns (uint256) {
        return seats.length;
    }

    // ------------------------------------------------------------ Internals

    function _period() private view returns (uint256) {
        return (block.number - START) / ClaimClock.PERIOD_BLOCKS;
    }

    /// @dev The place that is drawn for a turn (Lean's `drawnSeat`).
    function _drawn(uint256 turn, uint256 draw) private view returns (bool found, uint256 place) {
        uint256 period = turn / ClaimClock.PERIOD_TURNS;
        // forge-lint: disable-next-line(unsafe-typecast)
        uint256 count = _counts.upperLookupRecent(uint32(period));
        if (draw == 0 || count == 0) return (false, 0);
        for (uint256 i = 0; i < DRAW_TRIES; ++i) {
            place = uint256(keccak256(abi.encode(draw, turn, i))) % count;
            Seat memory seat = seats[place];
            if (
                seat.owner != address(0) && seat.enters <= period
                    && (seat.leaves == 0 || period < seat.leaves)
            ) return (true, place);
        }
        return (false, 0);
    }

    function _end(uint256 place, Seat storage seat) private {
        // forge-lint: disable-next-line(unsafe-typecast)
        seat.leaves = uint40(_period() + 2);
        emit Left(place, seat.leaves);
    }

    /// @dev What the refund leaves stays here, and nobody can take it out.
    function _slash(uint256 place) internal {
        Seat storage seat = seats[place];
        seat.slashed = true;
        emit Slashed(place, seat.owner);
        if (seat.leaves == 0) _end(place, seat);
    }

    /// @dev Whether a closed turn holds what was promised.
    function _kept(Promise calldata p, bytes calldata record, bytes calldata opening)
        private
        view
        returns (bool)
    {
        // What no turn can hold is a broken promise too.
        if (
            p.first >= ClaimClock.TURN_SLOTS || p.slots == 0
                || p.slots > SlotReader.MAX_ACTION_SLOTS
        ) return false;
        IKnomosisInbox.Batch memory b = INBOX.batch(p.turn, p.first, record);
        if (!b.posted || uint256(p.first) + p.slots > b.end) return false;
        bytes32[] memory elements = SOURCE.slots(b.content, p.first - b.first, p.slots, opening);
        return keccak256(abi.encodePacked(elements)) == p.content;
    }

    /// @dev The hash of one of the last 8,191 blocks.
    function _blockHash(uint256 number) private view returns (bytes32) {
        (bool ok, bytes memory out) = BLOCK_HASHES.staticcall(abi.encode(number));
        if (!ok || out.length != 32) revert WrongBlock();
        return abi.decode(out, (bytes32));
    }
}
