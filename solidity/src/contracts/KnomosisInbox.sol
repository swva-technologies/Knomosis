// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {IKnomosisClaimChain} from "../interfaces/IKnomosisClaimChain.sol";
import {IKnomosisDepositInbox} from "../interfaces/IKnomosisDepositInbox.sol";
import {IKnomosisInbox} from "../interfaces/IKnomosisInbox.sol";
import {ISequencerSeats} from "../interfaces/ISequencerSeats.sol";
import {ClaimClock} from "../lib/ClaimClock.sol";
import {L1Header} from "../lib/L1Header.sol";
import {SlotReader} from "../lib/SlotReader.sol";

/// @title KnomosisInbox
/// @notice The list of what the ledger runs.  Whoever holds a turn posts its
///         actions in blobs, once, and L1 records which they are.  Anybody
///         puts an action of its own in the queue, the bridge puts every
///         deposit behind it, and anybody relays a blob of users' signed
///         actions; these go first in a turn and ask no sequencer.
///         What the actions do to the ledger nobody says here: state roots
///         are claimed elsewhere, by anybody
///         (`docs/planning/blob_da_design.md` §5 to §7;
///         `open_sequencing_design.md` §3, §4).
///
///         Queue, deposits and relayed batches are three of Lean's
///         `Bridge.Lane`, of 104, 96 and 1,024 slots.  An entry gets its turn
///         and slots when it is recorded and keeps them.  A queued action
///         needs no signature: the caller is who L1 says it is, and what it
///         queues acts for its own account.  A deposit acts for the bridge,
///         and only the bridge records one.
/// @dev    A posting takes one storage word: the hash of its record without
///         the last three bytes, which say how many slots it has and which lap
///         round the ring it is from.  The record itself is in an event,
///         and whoever needs it shows it.
///
///         The ring holds 176 periods.  A place is written again only for a
///         period 176 later, and by then the old one has settled: nothing is
///         recorded for a period that far past the marker.  So a view either
///         answers for the period it is asked about or reverts.
///
///         No owner, no proxy.
contract KnomosisInbox is IKnomosisInbox, IKnomosisDepositInbox {
    /// @notice What a turn's holder posted.
    /// @param  turn        the turn, counted from the first of all.
    /// @param  first       its first slot, the one after the entries.
    /// @param  slots       how many it has, from the start of the first blob.
    ///                     They share the posting's cost.
    /// @param  poster      the account of whoever posted, or 0.  That is the
    ///                     bridge's, which has no use for what it is paid.
    /// @param  blobs       the versioned hashes of its blobs.
    /// @param  gasUsed     the gas of the transaction that recorded it.
    /// @param  baseFee     L1's prices in the block that recorded it.
    /// @param  blobBaseFee the same, for blobs.
    /// @param  opening     the hash of the block that opened the turn.
    struct Posting {
        uint256 turn;
        uint256 first;
        uint256 slots;
        uint64 poster;
        bytes32[] blobs;
        uint256 gasUsed;
        uint256 baseFee;
        uint256 blobBaseFee;
        bytes32 opening;
    }

    /// @notice An action in the queue, or a deposit.
    /// @param  turn    the turn it runs in.
    /// @param  first   its first slot, counted from the start of the queue's
    ///                 or the deposits' range.  That is where it runs.
    /// @param  slots   how many it takes.
    /// @param  account whom it acts for.
    /// @param  content the hash of the action in its short form.
    struct Entry {
        uint256 turn;
        uint256 first;
        uint256 slots;
        uint64 account;
        bytes32 content;
    }

    /// @notice Signed actions that somebody relayed, in one blob.
    /// @param  turn        the turn they run in.
    /// @param  first       their first slot, counted from the start of the
    ///                     relayed batches' range.
    /// @param  slots       how many slots they fill, from the start of the
    ///                     blob, and share the cost.  The batch takes whole
    ///                     segments.
    /// @param  relayer     the account of whoever relayed them, or 0.
    /// @param  blob        the versioned hash of the blob.
    /// @param  gasUsed     the gas of the transaction that recorded it.
    /// @param  baseFee     L1's prices in the block that recorded it.
    /// @param  blobBaseFee the same, for blobs.
    /// @param  placeFee    the fee that the call paid.
    struct Relay {
        uint256 turn;
        uint256 first;
        uint256 slots;
        uint64 relayer;
        bytes32 blob;
        uint256 gasUsed;
        uint256 baseFee;
        uint256 blobBaseFee;
        uint256 placeFee;
    }

    /// @dev The ranges at the head of a turn, in their order.
    enum Lane {
        Queue,
        Deposits,
        Relayed
    }

    /// @dev The slots of a turn that entries have taken.
    struct Taken {
        uint64 turn;
        uint8 queue;
        uint8 deposits;
        uint16 relayed;
    }

    /// @dev The last turn with an entry, for each lane, how many accounts and
    ///      deposits there are, and the pot, in gwei.
    struct Counts {
        uint32 lastQueued;
        uint32 lastDeposit;
        uint32 lastRelayed;
        uint48 accounts;
        uint48 deposits;
        uint64 pot;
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
    /// @param  part  the next batch of that turn: the first slot of a relayed
    ///               one, or how many slots these have plus the number of a
    ///               posted blob.
    struct Round {
        uint64 period;
        uint64 since;
        uint64 turn;
        uint64 part;
    }

    event Posted(uint256 indexed turn, Posting posting);
    event Queued(uint256 indexed turn, uint64 indexed account, Entry entry, bytes action);
    /// @notice The bridge took a deposit.  `id` is its number on the ledger.
    event Deposited(uint256 indexed turn, uint64 indexed id, Entry entry, bytes action);
    event Relayed(uint256 indexed turn, Relay batch);
    /// @notice An address has got its account number, for good.
    event AccountGiven(address indexed owner, uint64 indexed account);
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

    /// @notice The action is empty or longer than an action can be.
    error WrongSize();
    /// @notice The entry would run later than its sender accepts, or too far
    ///         ahead to be recorded.
    error NoPlace();
    /// @notice The call has to bring at least this much.
    error FeeTooLow(uint256 fee);
    error TransferFailed();
    error NotBridge();
    error NotTheChain();
    /// @notice The chain is closed for good, and nothing would run.
    error ChainIsClosed();

    /// @notice The slots at the head of every turn that are the queue's, those
    ///         after them for deposits, and those for relayed batches.
    uint256 public constant QUEUE_SLOTS = 104;
    uint256 public constant DEPOSIT_SLOTS = 96;
    uint256 public constant RELAY_SLOTS = 1024;

    /// @notice L1 blocks an entry waits, at the least, for its turn to open.
    uint256 public constant DELAY_BLOCKS = 64;

    /// @notice How many turns ahead an entry can be placed.
    uint256 public constant HORIZON_TURNS = 60;

    /// @notice What a slot of the first two costs with nobody waiting, in L1
    ///         gas, and one of a relayed batch.  To fill the queue's range costs
    ///         as much as to fill the relayed batches'.
    uint256 public constant SLOT_GAS = 20_000;
    uint256 public constant RELAY_SLOT_GAS = 2000;

    /// @notice What of `SLOT_GAS` goes to the pot
    ///         (`docs/planning/watcher_pay_design.md` §4).
    uint256 public constant POT_SLOT_GAS = 10_000;

    /// @dev The gas of a call that records a batch which the contract can't see
    ///      itself: the transaction and its data, the record's hash and its
    ///      event.  And that of bringing a relayer's ether and of giving back what
    ///      it was too much.
    uint256 private constant UNMEASURED_GAS = 24_000;
    uint256 private constant ETHER_GAS = 3500;
    uint256 private constant GIVE_BACK_GAS = 9000;

    /// @dev What a batch's place holds while its gas is measured.
    uint256 private constant UNDER_WAY = 1;

    /// @dev The first number an account gets; the ledger keeps those below.
    uint64 private constant FIRST_ACCOUNT = 4;

    /// @dev The bridge's account.
    uint64 private constant BRIDGE_ACCOUNT = 0;

    /// @dev The two kinds of a deposit.
    uint8 private constant DEPOSIT = 13;
    uint8 private constant DEPOSIT_WITH_FEE = 19;

    /// @dev The last three bytes of a posting's word: twelve bits of slots
    ///      below twelve of the lap, which last for 350 years.
    uint256 private constant SLOT_BITS = 12;
    uint256 private constant TAG_BITS = 24;

    /// @inheritdoc IKnomosisInbox
    uint256 public immutable override(IKnomosisInbox, IKnomosisDepositInbox) START;

    IKnomosisClaimChain public immutable CHAIN;
    ISequencerSeats public immutable SEATS;

    /// @notice The only one that records deposits.
    address public immutable BRIDGE;

    mapping(uint256 place => uint256 word) private _postings;
    mapping(uint256 place => Period) private _periods;
    mapping(address who => Round) private _rounds;

    /// @dev The hash of the entry that begins at a place in the ring.
    mapping(uint256 place => bytes32) private _entries;
    mapping(uint256 place => Taken) private _taken;
    Counts private _counts;

    /// @dev Account numbers; 0 is nobody's.
    mapping(address owner => uint64) private _accountOf;

    // The deployment reads back that the contracts name each other.
    // forge-lint: disable-next-line(missing-zero-check)
    constructor(IKnomosisClaimChain chain, ISequencerSeats seats, address bridge) {
        START = block.number;
        CHAIN = chain;
        SEATS = seats;
        BRIDGE = bridge;
    }

    // --------------------------------------------------------------- Posting

    /// @notice Post the blobs of this transaction as a turn's actions.  Only
    ///         its holder may, once, after the turn's opening block and before
    ///         the turn closes.
    /// @param  slots_ how many slots they hold.  Every blob but the last is
    ///                full.
    function post(uint256 turn, uint256 slots_) external {
        uint256 before = gasleft();
        if (_now() <= ClaimClock.turnOpens(turn) || _now() >= ClaimClock.turnCloses(turn)) {
            revert NotOpen();
        }
        // If blobs are taken, the marker is at most 38 periods behind, and so
        // the places written below belong to settled periods.
        if (CHAIN.paused(turn)) revert Paused();
        uint256 number = turn / ClaimClock.PERIOD_TURNS;
        Period memory period = _period(number);
        if (_word(turn) != 0) revert AlreadyPosted();
        // The writes that cost most come first, so that the record can say what
        // they cost.  With a call behind them the compiler keeps both writes of
        // the place.
        _postings[_place(turn)] = UNDER_WAY;
        _mark(period);
        if (period.draw == 0 || msg.sender != SEATS.holder(turn, period.draw)) revert NotHolder();
        uint256 first = _entriesEnd(turn);
        if (slots_ == 0 || slots_ > ClaimClock.TURN_SLOTS - first) revert WrongBlobs();

        bytes32[] memory blobs = new bytes32[]((slots_ + SlotReader.BLOB_SLOTS - 1) / SlotReader.BLOB_SLOTS);
        for (uint256 i = 0; i < blobs.length; ++i) {
            blobs[i] = blobhash(i);
        }
        if (blobs[blobs.length - 1] == 0 || blobhash(blobs.length) != 0) revert WrongBlobs();

        Posting memory posting = Posting(
            turn,
            first,
            slots_,
            _accountOf[msg.sender],
            blobs,
            0,
            block.basefee,
            block.blobbasefee,
            blockhash(START + ClaimClock.turnOpens(turn))
        );
        posting.gasUsed = _gasSince(before);
        _postings[_place(turn)] = _hash(posting) | (_lap(number) << SLOT_BITS) | slots_;
        emit Posted(turn, posting);
    }

    // --------------------------------------------- Queue, deposits, relays

    /// @notice Queue an action for the caller's own account.  It runs in the
    ///         first turn that opens 64 blocks from now and has room for it
    ///         behind the entries before it.  Nobody has to agree.
    ///
    ///         What the call brings above the fee goes back.  Half of what
    ///         it costs with nobody waiting is for those who claim state roots;
    ///         the rest stays here for good, so nobody gains by filling the
    ///         queue.
    /// @param  action the action in its short form.  One that is malformed, or
    ///                that the ledger refuses, does nothing in its turn.
    /// @param  latest the last turn the caller accepts.
    function enqueue(bytes calldata action, uint256 latest) external payable {
        uint256 slots_ = (action.length + SlotReader.CONTENT - 1) / SlotReader.CONTENT;
        if (slots_ == 0 || slots_ > SlotReader.MAX_ACTION_SLOTS) revert WrongSize();
        (uint256 turn, uint256 first, uint256 fee) =
            _placeFor(Lane.Queue, slots_, block.basefee);
        if (turn > latest) revert NoPlace();
        if (msg.value < fee) revert FeeTooLow(fee);

        Entry memory entry = Entry(turn, first, slots_, _accountFor(msg.sender), keccak256(action));
        _record(Lane.Queue, turn, first, slots_, keccak256(abi.encode(entry)));
        emit Queued(turn, entry.account, entry, action);
        _giveBack(fee);
    }

    /// @notice Put the blob of this transaction in line: signed actions of
    ///         anybody, as a turn's holder would post them.  They run in the
    ///         first turn that opens 64 blocks from now and has room for them.
    ///         Those that run pay the caller's account the cost of the
    ///         transaction, this fee included, and a tenth.
    ///
    ///         What the call brings above the fee goes back.  The fee stays
    ///         here for good.
    /// @param  slots_ how many slots the blob holds.
    /// @param  latest the last turn the caller accepts.
    function relay(uint256 slots_, uint256 latest) external payable {
        uint256 before = gasleft();
        if (slots_ == 0 || slots_ > RELAY_SLOTS || blobhash(0) == 0 || blobhash(1) != 0) {
            revert WrongBlobs();
        }
        uint256 whole = _roundUp(slots_);
        (uint256 turn, uint256 first, uint256 fee) =
            _placeFor(Lane.Relayed, whole, block.basefee);
        if (turn > latest) revert NoPlace();
        if (msg.value < fee) revert FeeTooLow(fee);
        // As in `post`.
        _record(Lane.Relayed, turn, first, whole, bytes32(UNDER_WAY));
        if (CHAIN.paused(turn)) revert Paused();

        Relay memory r = Relay(
            turn,
            first,
            slots_,
            _accountOf[msg.sender],
            blobhash(0),
            0,
            block.basefee,
            block.blobbasefee,
            fee
        );
        r.gasUsed = _gasSince(before + ETHER_GAS + (msg.value > fee ? GIVE_BACK_GAS : 0));
        _entries[_entryPlace(Lane.Relayed, turn, first)] = keccak256(abi.encode(r));
        emit Relayed(turn, r);
        _giveBack(fee);
    }

    /// @inheritdoc IKnomosisDepositInbox
    function deposit(
        address owner,
        uint64 resource,
        uint256 forOwner,
        uint256 forPool,
        uint256 seed
    ) external payable {
        if (msg.sender != BRIDGE) revert NotBridge();
        (uint256 turn, uint256 first, uint256 fee) =
            _placeFor(Lane.Deposits, 1, block.basefee);
        if (msg.value < fee) revert FeeTooLow(fee);

        uint64 account = _accountFor(owner);
        uint64 id = _counts.deposits++;
        bytes memory action =
            _credit(Deposit(id, account, resource, forOwner, forPool, seed));
        Entry memory entry = Entry(turn, first, 1, BRIDGE_ACCOUNT, keccak256(action));
        _record(Lane.Deposits, turn, first, 1, keccak256(abi.encode(entry)));
        emit Deposited(turn, id, entry, action);
    }

    /// @notice What a queued action of so many slots would get now: its turn,
    ///         its first slot, and its fee in a block with the base fee
    ///         `baseFee`.  The caller names that, because a node runs a call
    ///         without a gas price at a base fee of zero.
    function quote(uint256 slots_, uint256 baseFee)
        external
        view
        returns (uint256 turn, uint256 first, uint256 fee)
    {
        return _placeFor(Lane.Queue, slots_, baseFee);
    }

    /// @notice The same for a relayed batch of so many slots.
    function relayQuote(uint256 slots_, uint256 baseFee)
        external
        view
        returns (uint256 turn, uint256 first, uint256 fee)
    {
        return _placeFor(Lane.Relayed, _roundUp(slots_), baseFee);
    }

    /// @inheritdoc IKnomosisDepositInbox
    function depositFee(uint256 baseFee) external view returns (uint256 fee) {
        (,, fee) = _placeFor(Lane.Deposits, 1, baseFee);
    }

    /// @inheritdoc IKnomosisDepositInbox
    function hasDeposit(uint256 turn, uint256 first, Deposit calldata d)
        external
        view
        returns (bool)
    {
        // The record names its turn, so one of an earlier lap is another.
        Entry memory entry = Entry(turn, first, 1, BRIDGE_ACCOUNT, keccak256(_credit(d)));
        return first < DEPOSIT_SLOTS
            && keccak256(abi.encode(entry)) == _entries[_entryPlace(Lane.Deposits, turn, first)];
    }

    /// @inheritdoc IKnomosisDepositInbox
    function accountOf(address owner) external view returns (uint64) {
        return _accountOf[owner];
    }

    /// @notice Record the randomness of the next period: that of the 300th
    ///         block of this one.  Anybody may show that block, once it is
    ///         there, and whoever does has no say in the number.  Nor has an L1
    ///         proposer, except that whoever makes the blocks just before it
    ///         can leave them out.
    /// @param  header the block's header, in RLP.
    function draw(bytes calldata header) external {
        uint256 period = _now() / ClaimClock.PERIOD_BLOCKS;
        if (period + 1 >= CHAIN.marker() + ClaimClock.OPEN_PERIODS) revert NothingToDraw();
        Period memory next = _period(period + 1);
        if (next.draw != 0) revert NothingToDraw();
        // The low bits are as random as the rest, and 0 means no draw.
        // forge-lint: disable-next-line(unsafe-typecast)
        uint168 random = uint168(L1Header.prevRandao(START + ClaimClock.drawBlock(period), header));
        next.draw = random == 0 ? 1 : random;
        _keep(next);
        emit Drawn(next.number, next.draw);
    }

    /// @notice Post a period's blobs again, in this transaction and others of
    ///         the caller's, in the order they were first posted.  Once all of
    ///         them are there the period can be claimed for ten more days,
    ///         counted from the first.  A period with nothing but queued
    ///         actions needs no blob: L1 logged them.
    /// @param  restart  begin with the first blob, whatever the caller posted
    ///                  before.
    /// @param  relays   the records of the relayed batches among this
    ///                  transaction's blobs.  Those of a turn come before its
    ///                  posting.
    /// @param  postings the records of the postings that the others belong to.
    function repost(
        uint256 period,
        bool restart,
        Relay[] calldata relays,
        Posting[] calldata postings
    ) external {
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
        uint256 shownRelays = 0;
        uint256 shown = 0;
        while (r.turn < ClaimClock.PERIOD_TURNS) {
            uint256 turn = period * ClaimClock.PERIOD_TURNS + r.turn;
            uint64 relayed = _takenIn(turn).relayed;
            while (r.part < relayed && blobhash(used) != 0) {
                Relay calldata b = relays[shownRelays++];
                if (b.first != r.part || !_isRelay(turn, b)) revert WrongRecord();
                if (blobhash(used++) != b.blob) revert WrongBlobs();
                // At most a turn's slots.
                // forge-lint: disable-next-line(unsafe-typecast)
                r.part += uint64(_roundUp(b.slots));
            }
            if (r.part < relayed) break;
            uint256 word = _word(turn);
            if (word != 0) {
                if (blobhash(used) == 0) break;
                Posting calldata p = postings[shown++];
                if (_hash(p) != _hashOf(word)) revert WrongRecord();
                uint256 end = relayed + p.blobs.length;
                while (r.part < end && blobhash(used) != 0) {
                    if (blobhash(used++) != p.blobs[r.part++ - relayed]) revert WrongBlobs();
                }
                if (r.part < end) break;
            }
            r.part = 0;
            ++r.turn;
        }
        if (blobhash(used) != 0) revert WrongBlobs();
        if (r.turn < ClaimClock.PERIOD_TURNS) {
            if (used == 0) revert WrongBlobs();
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
        Taken memory taken = _takenIn(turn);
        uint256 queueEnd = _roundUp(taken.queue);
        uint256 first = queueEnd + _roundUp(taken.deposits);
        if (slot < queueEnd) return _entry(turn, slot, taken.queue, queueEnd, record);
        if (slot < first) return _entry(turn, slot, queueEnd + taken.deposits, first, record);
        if (slot < first + taken.relayed) return _relay(turn, slot, first, record);
        first += taken.relayed;
        uint256 word = _word(turn);
        uint256 used = _slotsOf(word);
        if (slot - first >= used) {
            return _noBlob(0, 0, first + used, ClaimClock.TURN_SLOTS);
        }
        Posting memory p = abi.decode(record, (Posting));
        if (_hash(p) != _hashOf(word)) revert WrongRecord();
        uint256 size = SlotReader.BLOB_SLOTS;
        uint256 blob = (slot - first) / size;
        uint256 end = (blob + 1) * size;
        return Batch(
            true,
            p.blobs[blob],
            p.poster,
            // `size` is a whole number of slots.
            // forge-lint: disable-next-line(divide-before-multiply)
            first + blob * size,
            first + (end < used ? end : used),
            used,
            p.gasUsed,
            p.baseFee,
            p.blobBaseFee,
            0,
            false
        );
    }

    /// @inheritdoc IKnomosisInbox
    function slots(uint256 turn) external view returns (uint256) {
        return _entriesEnd(turn) + _slotsOf(_word(turn));
    }

    /// @inheritdoc IKnomosisInbox
    function hasBatch(uint256 period) external view returns (bool) {
        return _period(period).hasBatch;
    }

    /// @inheritdoc IKnomosisInbox
    function reposted(uint256 period) external view returns (uint256) {
        return _period(period).reposted;
    }

    /// @inheritdoc IKnomosisInbox
    function drawOf(uint256 period) external view returns (uint256) {
        return _period(period).draw;
    }

    /// @inheritdoc IKnomosisInbox
    function pot() external view returns (uint256) {
        return _counts.pot;
    }

    // --------------------------------------------------------------- The pot

    /// @inheritdoc IKnomosisInbox
    // The chain names its claimant or its caller.
    // forge-lint: disable-next-line(missing-zero-check)
    function payFromPot(address to, uint256 amount) external {
        if (msg.sender != address(CHAIN)) revert NotTheChain();
        uint256 left = _counts.pot;
        if (amount > left) amount = left;
        // forge-lint: disable-next-line(unsafe-typecast)
        _counts.pot = uint64(left - amount);
        (bool ok,) = to.call{value: amount * 1 gwei}("");
        if (!ok) revert TransferFailed();
    }

    // -------------------------------------------------------------- Internals

    /// @dev The gas of a batch's transaction, whose call had `before` left at
    ///      its start.  The call runs no code of the caller's, and nothing in it
    ///      takes longer for what the caller gives it, except for more blobs.
    ///      Virtual for the tests that compare the contract with Lean, which
    ///      is told the figure.
    function _gasSince(uint256 before) internal view virtual returns (uint256) {
        return before - gasleft() + UNMEASURED_GAS;
    }

    function _now() private view returns (uint256) {
        return block.number - START;
    }

    function _lap(uint256 period) private pure returns (uint256) {
        return period / ClaimClock.RING_PERIODS;
    }

    /// @dev The place of a turn in the ring.
    function _place(uint256 turn) private pure returns (uint256) {
        return turn % (ClaimClock.RING_PERIODS * ClaimClock.PERIOD_TURNS);
    }

    /// @dev Lean's `Lane.place`, and the fee: a slot costs an eighth more for
    ///      every turn the entry has to wait because of those before it.  The
    ///      first slot is counted from the start of the turn's range.
    function _placeFor(Lane lane, uint256 slots_, uint256 baseFee)
        private
        view
        returns (uint256 turn, uint256 first, uint256 fee)
    {
        if (CHAIN.closed() != 0) revert ChainIsClosed();
        uint256 due = (_now() + DELAY_BLOCKS + ClaimClock.TURN_BLOCKS - 1) / ClaimClock.TURN_BLOCKS;
        turn = lane == Lane.Queue
            ? _counts.lastQueued
            : lane == Lane.Deposits ? _counts.lastDeposit : _counts.lastRelayed;
        if (turn < due) {
            turn = due;
        } else {
            Taken memory taken = _takenIn(turn);
            uint256 room;
            (first, room) = lane == Lane.Queue
                ? (taken.queue, QUEUE_SLOTS)
                : lane == Lane.Deposits
                    ? (taken.deposits, DEPOSIT_SLOTS)
                    : (taken.relayed, RELAY_SLOTS);
            if (first + slots_ > room) {
                (turn, first) = (turn + 1, 0);
            }
        }
        // The second is the ring: the period's place may still hold what has
        // to settle.
        if (
            turn > _now() / ClaimClock.TURN_BLOCKS + HORIZON_TURNS
                || turn / ClaimClock.PERIOD_TURNS >= CHAIN.marker() + ClaimClock.OPEN_PERIODS
        ) revert NoPlace();
        // At most 60 turns, so the powers stay below 2^191.
        fee = slots_ * (lane == Lane.Relayed ? RELAY_SLOT_GAS : SLOT_GAS) * baseFee
            * 9 ** (turn - due) / 8 ** (turn - due);
    }

    /// @dev Keep the hash of an entry's record at the end of its lane.
    function _record(Lane lane, uint256 turn, uint256 first, uint256 slots_, bytes32 hash)
        private
    {
        Taken memory taken = _takenIn(turn);
        // All of them fit: the queue and the deposits have 200 slots of a
        // turn, the relayed batches 1,024, and turns are counted in blocks.
        // The pot is in gwei, and the inbox has it.
        // forge-lint: disable-start(unsafe-typecast)
        taken.turn = uint64(turn);
        if (lane == Lane.Queue) {
            taken.queue = uint8(first + slots_);
            _counts.lastQueued = uint32(turn);
        } else if (lane == Lane.Deposits) {
            taken.deposits = uint8(first + slots_);
            _counts.lastDeposit = uint32(turn);
        } else {
            taken.relayed = uint16(first + slots_);
            _counts.lastRelayed = uint32(turn);
        }
        if (lane != Lane.Relayed) {
            _counts.pot += uint64(slots_ * POT_SLOT_GAS * block.basefee / 1 gwei);
        }
        // forge-lint: disable-end(unsafe-typecast)
        _taken[_place(turn)] = taken;
        _entries[_entryPlace(lane, turn, first)] = hash;
        _mark(_period(turn / ClaimClock.PERIOD_TURNS));
    }

    /// @dev Where the entry is kept that begins at a slot of its range.
    function _entryPlace(Lane lane, uint256 turn, uint256 first) private pure returns (uint256) {
        uint256 range = lane == Lane.Queue
            ? 0
            : lane == Lane.Deposits ? QUEUE_SLOTS : QUEUE_SLOTS + DEPOSIT_SLOTS;
        return _place(turn) * (QUEUE_SLOTS + DEPOSIT_SLOTS + RELAY_SLOTS) + range + first;
    }

    /// @dev Send back what the call brought above the fee.
    function _giveBack(uint256 fee) private {
        if (msg.value > fee) {
            (bool ok,) = msg.sender.call{value: msg.value - fee}("");
            if (!ok) revert TransferFailed();
        }
    }

    /// @dev The account number of an address, a new one if it has none.
    function _accountFor(address owner) private returns (uint64 account) {
        account = _accountOf[owner];
        if (account == 0) {
            account = FIRST_ACCOUNT + _counts.accounts++;
            _accountOf[owner] = account;
            emit AccountGiven(owner, account);
        }
    }

    /// @dev The action that credits a deposit, in its short form: Lean's
    ///      `L1Deposit.action`.
    function _credit(Deposit memory d) private pure returns (bytes memory) {
        return d.forPool == 0
            ? bytes.concat(
                bytes1(DEPOSIT),
                _short(d.resource),
                _short(d.account),
                _short(d.forOwner),
                _short(d.id)
            )
            : bytes.concat(
                bytes1(DEPOSIT_WITH_FEE),
                _short(d.account),
                _short(d.forOwner),
                _short(d.forPool),
                _short(d.id),
                _short(d.seed)
            );
    }

    /// @dev A number in Lean's `encodeShort`: how many bytes it has, then
    ///      those, the lowest first.
    function _short(uint256 value) private pure returns (bytes memory out) {
        out = new bytes(33);
        uint256 size = 0;
        for (; value != 0; value >>= 8) {
            // forge-lint: disable-next-line(unsafe-typecast)
            out[++size] = bytes1(uint8(value));
        }
        // forge-lint: disable-next-line(unsafe-typecast)
        out[0] = bytes1(uint8(size));
        assembly ("memory-safe") {
            mstore(out, add(size, 1))
        }
    }

    /// @dev What entries have taken of a turn.
    function _takenIn(uint256 turn) private view returns (Taken memory taken) {
        taken = _taken[_place(turn)];
        if (taken.turn > turn) revert Gone();
        if (taken.turn < turn) return Taken(0, 0, 0, 0);
    }

    /// @dev A range ends with a segment, and one without entries has no slots.
    function _roundUp(uint256 used) private pure returns (uint256) {
        return used == 0 ? 0 : ClaimClock.segments(used) * ClaimClock.SEGMENT_SLOTS;
    }

    /// @dev The slot after all three ranges.
    function _entriesEnd(uint256 turn) private view returns (uint256) {
        Taken memory taken = _takenIn(turn);
        return _roundUp(taken.queue) + _roundUp(taken.deposits) + taken.relayed;
    }

    /// @dev What holds a slot of a range that is taken up to `used` and ends
    ///      before `end`.
    function _entry(uint256 turn, uint256 slot, uint256 used, uint256 end, bytes calldata record)
        private
        view
        returns (Batch memory)
    {
        if (slot >= used) return _noBlob(0, 0, used, end);
        Entry memory e = abi.decode(record, (Entry));
        bool isDeposit = e.account == BRIDGE_ACCOUNT;
        // Deposits come after the queue, and an entry of an earlier lap names
        // an earlier turn.
        uint256 first = e.first + (isDeposit ? _roundUp(_takenIn(turn).queue) : 0);
        if (
            e.turn != turn || slot < first || slot >= first + e.slots
                || keccak256(abi.encode(e)) != _entries[
                    _entryPlace(isDeposit ? Lane.Deposits : Lane.Queue, turn, e.first)
                ]
        ) revert WrongRecord();
        return _noBlob(e.content, e.account, first, first + e.slots);
    }

    /// @dev What holds a slot of the relayed batches' range, which begins at
    ///      `start`: a batch, or the slots that fill up its last segment.
    function _relay(uint256 turn, uint256 slot, uint256 start, bytes calldata record)
        private
        view
        returns (Batch memory)
    {
        Relay memory r = abi.decode(record, (Relay));
        uint256 first = start + r.first;
        uint256 end = first + r.slots;
        if (slot < first || slot >= first + _roundUp(r.slots) || !_isRelay(turn, r)) {
            revert WrongRecord();
        }
        if (slot >= end) return _noBlob(0, 0, end, first + _roundUp(r.slots));
        return Batch(
            true,
            r.blob,
            r.relayer,
            first,
            end,
            r.slots,
            r.gasUsed,
            r.baseFee,
            r.blobBaseFee,
            r.placeFee,
            true
        );
    }

    /// @dev Whether that is the record of a turn's relayed batch.  One of an
    ///      earlier lap names an earlier turn.
    function _isRelay(uint256 turn, Relay memory r) private view returns (bool) {
        return r.turn == turn
            && keccak256(abi.encode(r)) == _entries[_entryPlace(Lane.Relayed, turn, r.first)];
    }

    /// @dev An entry, or slots nobody used.
    function _noBlob(bytes32 content, uint64 account, uint256 first, uint256 end)
        private
        pure
        returns (Batch memory)
    {
        return Batch(false, content, account, first, end, 0, 0, 0, 0, 0, false);
    }

    /// @dev Something was recorded in the period.
    function _mark(Period memory period) private {
        if (period.hasBatch) return;
        period.hasBatch = true;
        _keep(period);
    }

    /// @dev The hash of a record, with room for the tag.
    function _hash(Posting memory posting) private pure returns (uint256) {
        return _hashOf(uint256(keccak256(abi.encode(posting))));
    }

    function _hashOf(uint256 word) private pure returns (uint256) {
        return (word >> TAG_BITS) << TAG_BITS;
    }

    function _slotsOf(uint256 word) private pure returns (uint256) {
        return word - ((word >> SLOT_BITS) << SLOT_BITS);
    }

    /// @dev The word of a turn's posting, or 0 if it has none.
    function _word(uint256 turn) private view returns (uint256 word) {
        word = _postings[_place(turn)];
        uint256 there = (word - _hashOf(word)) >> SLOT_BITS;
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
}
