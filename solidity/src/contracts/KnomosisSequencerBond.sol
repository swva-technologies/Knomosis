// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {ECDSA} from "@openzeppelin/contracts/utils/cryptography/ECDSA.sol";
import {EIP712} from "@openzeppelin/contracts/utils/cryptography/EIP712.sol";
import {Checkpoints} from "@openzeppelin/contracts/utils/structs/Checkpoints.sol";

import {IActionSource} from "../interfaces/IActionSource.sol";
import {ISequencerSeats} from "../interfaces/ISequencerSeats.sol";
import {IKnomosisInbox} from "../interfaces/IKnomosisInbox.sol";
import {ClaimClock} from "../lib/ClaimClock.sol";
import {L1Header} from "../lib/L1Header.sol";
import {Refund} from "../lib/Refund.sol";
import {SlotReader} from "../lib/SlotReader.sol";
import {KnomosisInbox} from "./KnomosisInbox.sol";

/// @title KnomosisSequencerBond
/// @notice Who may post in a turn.  Whoever locks 4 ETH has a seat, and L1's
///         randomness draws a seat for every turn.  A sequencer that breaks a
///         promise it signed loses the seat and the bond
///         (`docs/planning/open_sequencing_design.md` §2, §3 and §6).
///
///         The seats are Lean's (`LegalKernel/Bridge/Seats.lean`).  Every
///         period has a list of them, and a change counts from the second
///         period after.  A period's randomness is recorded in the period
///         before it, so nobody who knows it can change who is drawn.  When
///         a seat leaves, the last of the list takes its place, so a list
///         has no empty place.
/// @dev    Periods are the inbox's.  Nobody has to agree to a seat.  No
///         owner, no proxy.
contract KnomosisSequencerBond is ISequencerSeats, EIP712 {
    using Checkpoints for Checkpoints.Trace224;

    /// @notice A seat.  Its number is its own for good.
    /// @param  owner  who has it.
    /// @param  leaves the first period in which it cannot be drawn any more,
    ///                or 0.
    /// @param  place  where it stands in the newest list, until it leaves.
    /// @param  gone   its bond is burned or given back.
    struct Seat {
        address owner;
        uint40 leaves;
        uint32 place;
        bool gone;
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

    event Entered(uint256 indexed seat, address indexed owner, uint256 enters);
    event Left(uint256 indexed seat, uint256 leaves);
    /// @notice The bond is lost.
    event Slashed(uint256 indexed seat, address indexed owner);
    /// @notice The bond went back.
    event Released(uint256 indexed seat);

    error WrongBond();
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

    /// @notice A bond is free this many periods after its seat's last one: a
    ///         week.  Whoever was promised something has a day to show it.
    uint256 public constant EXIT_PERIODS = 28;

    bytes32 private constant PROMISE_TYPEHASH = keccak256(
        "Promise(uint256 turn,bytes32 opening,uint32 first,uint32 slots,bytes32 content)"
    );

    KnomosisInbox public immutable INBOX;
    IActionSource public immutable SOURCE;

    /// @dev The inbox's first block.
    uint256 private immutable START;

    /// @notice Every seat there ever was, by its number.
    Seat[] public seats;

    /// @notice Where the owner of a seat takes actions from other nodes, as it
    ///         says itself: an IP address and a port, `192.0.2.1:7656`.
    mapping(address owner => string) public nodes;

    /// @dev How many seats the list of a period has, and which has a place,
    ///      from which period on.
    Checkpoints.Trace224 private _length;
    mapping(uint256 place => Checkpoints.Trace224) private _places;

    constructor(KnomosisInbox inbox, IActionSource source) EIP712("Knomosis sequencer", "1") {
        INBOX = inbox;
        SOURCE = source;
        START = inbox.START();
    }

    // --------------------------------------------------------------- Seats

    /// @notice Take a seat.  One address may have any number of them.
    /// @return id the seat's number.
    function enter() external payable returns (uint256 id) {
        if (msg.value != BOND) revert WrongBond();
        id = seats.length;
        // A list of 2^32 seats would hold more ETH than there is.
        // forge-lint: disable-next-line(unsafe-typecast)
        uint32 place = uint32(_length.latest());
        uint32 enters = _next();
        seats.push(Seat(msg.sender, 0, place, false));
        // forge-lint: disable-next-line(unsafe-typecast)
        _places[place].push(enters, uint224(id));
        _length.push(enters, place + 1);
        emit Entered(id, msg.sender, enters);
    }

    /// @notice Give up a seat.  It keeps the turns of this period and the next.
    /// @param  id the seat's number.
    function giveUp(uint256 id) external {
        Seat storage seat = seats[id];
        if (seat.owner != msg.sender || seat.leaves != 0) revert NotYourSeat();
        _leave(id, seat);
    }

    /// @notice Give the bond of a seat that ended back, unless it was lost.
    /// @param  id the seat's number.
    function release(uint256 id) external {
        Seat storage seat = seats[id];
        if (seat.leaves == 0 || seat.gone || _period() < seat.leaves + EXIT_PERIODS) {
            revert BondNotFree();
        }
        seat.gone = true;
        emit Released(id);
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
        bytes32 opened = L1Header.blockHash(START + ClaimClock.turnOpens(p.turn));
        if (opened == 0 || opened != p.opening) revert WrongBlock();
        address signer = ECDSA.recover(promiseHash(p), signature);
        uint256 draw = INBOX.drawOf(p.turn / ClaimClock.PERIOD_TURNS);
        (uint256 id, address owner) = _drawn(p.turn, draw);
        if (owner == address(0) || owner != signer) revert NotHolder();
        if (_kept(p, record, opening)) revert PromiseKept();
        uint256 apart = gasleft();
        _slash(id);
        apart -= gasleft();
        Refund.pay(before, apart, BOND, ACCUSATION_BYTES);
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
        (, address owner) = _drawn(turn, draw);
        return owner;
    }

    // ------------------------------------------------------------ Internals

    function _period() private view returns (uint256) {
        return (block.number - START) / ClaimClock.PERIOD_BLOCKS;
    }

    /// @dev The first period whose list a change now counts in.
    function _next() private view returns (uint32) {
        // A period is six hours long.
        // forge-lint: disable-next-line(unsafe-typecast)
        return uint32(_period() + 2);
    }

    /// @dev The seat that is drawn for a turn, and its owner, or 0 if there is
    ///      none or its bond is gone (Lean's `SeatList.holder`).
    function _drawn(uint256 turn, uint256 draw) private view returns (uint256 id, address owner) {
        // forge-lint: disable-next-line(unsafe-typecast)
        uint32 period = uint32(turn / ClaimClock.PERIOD_TURNS);
        uint256 length = _length.upperLookupRecent(period);
        if (draw == 0 || length == 0) return (0, address(0));
        uint256 place = uint256(keccak256(abi.encode(draw, turn))) % length;
        id = _places[place].upperLookupRecent(period);
        if (!seats[id].gone) owner = seats[id].owner;
    }

    /// @dev Take a seat out of the lists to come.  The last seat takes its
    ///      place.
    function _leave(uint256 id, Seat storage seat) private {
        uint32 leaves = _next();
        uint256 last = _length.latest() - 1;
        uint32 place = seat.place;
        if (place != last) {
            uint224 moved = _places[last].latest();
            _places[place].push(leaves, moved);
            seats[moved].place = place;
        }
        // forge-lint: disable-next-line(unsafe-typecast)
        _length.push(leaves, uint224(last));
        seat.leaves = leaves;
        emit Left(id, leaves);
    }

    /// @dev What the refund leaves stays here, and nobody can take it out.
    function _slash(uint256 id) internal {
        Seat storage seat = seats[id];
        seat.gone = true;
        emit Slashed(id, seat.owner);
        if (seat.leaves == 0) _leave(id, seat);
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
}
