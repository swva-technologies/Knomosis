// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {IKnomosisClaimChain} from "../interfaces/IKnomosisClaimChain.sol";
import {IKnomosisInbox} from "../interfaces/IKnomosisInbox.sol";
import {IKnomosisRefuter} from "../interfaces/IKnomosisRefuter.sol";
import {BlobDomain} from "../lib/BlobDomain.sol";
import {ClaimClock} from "../lib/ClaimClock.sol";
import {ElementOpening} from "../lib/ElementOpening.sol";
import {L1Root} from "../lib/L1Root.sol";
import {Refund} from "../lib/Refund.sol";

/// @title KnomosisClaimChain
/// @notice How state roots become final.  Anybody may claim the roots of a
///         period under a bond, and anybody may delete a false claim with one
///         transaction, which burns the bond and every claim under it and
///         gets back its gas and no more.  A period settles by a claim that
///         has stood seven days, starts from the root before it and has no
///         living rival
///         (`docs/planning/refutation_protocol_design.md`).
/// @dev    The state machine is `LegalKernel/FaultProof/ClaimChain.lean`, and
///         `ClaimChainProofs.lean` has what is proved of it.  Every block here
///         is counted from `START`, the inbox's.
///
///         A claim lives in an event and in the calldata of whoever uses it;
///         storage has one word for it.  A claimed root is an element of the
///         claim's blobs, and its place follows from its segment, so nothing
///         else says where it is.
///
///         No owner, no proxy.
contract KnomosisClaimChain is IKnomosisClaimChain {
    /// @notice One period's roots, claimed under a bond.
    /// @param  start  the root before the period.
    /// @param  blobs  the versioned hashes of the blobs that hold the roots.
    /// @param  oldest the block of the first blob.
    /// @param  since  the block of the last one, and `time` its time, from which
    ///                the claim's time runs; 0 while blobs may still be added.
    struct Claim {
        uint256 bond;
        uint256 period;
        bytes32 start;
        bytes32[] blobs;
        uint256 oldest;
        uint256 since;
        uint256 time;
    }

    /// @notice A segment of a claim's period, by its turn in the period and its
    ///         number in the turn.
    struct Segment {
        uint256 turn;
        uint256 index;
    }

    /// @dev `claimed` is one more than the last period claimed under the bond.
    struct Bond {
        address owner;
        uint64 claimed;
    }

    /// @dev `blobs` is the hash of the blob hashes of the claim the period
    ///      settled by, and 0 for an empty period.
    struct Settled {
        bytes32 root;
        bytes32 blobs;
        uint64 inBlock;
        uint64 time;
    }

    /// @dev That the chain is stuck at a period, and when this was said.
    struct Notice {
        uint128 period;
        uint64 inBlock;
        uint64 time;
    }

    /// @dev When the chain was closed.
    struct Closed {
        uint64 inBlock;
        uint64 time;
    }

    /// @dev Who is paid for a period, and how much, in gwei
    ///      (`docs/planning/watcher_pay_design.md` §5).
    /// @param  first  the bond of the first claim that came in time, and
    ///                `cost` what that claim and its settling cost.
    /// @param  claims how many came in time.
    /// @param  share  what each of them gets, once the period has settled.
    struct Pay {
        uint32 period;
        uint32 claims;
        uint64 first;
        uint64 cost;
        uint64 share;
    }

    struct Rivals {
        uint256 count;
        mapping(uint256 bond => bool) shown;
    }

    event BondLocked(uint256 indexed bond, address indexed owner);
    event BondReleased(uint256 indexed bond);
    /// @notice The bond is lost, and every claim under it is gone.
    event BondBurned(uint256 indexed bond);
    /// @notice A claim, or one with more blobs than before.
    event Claimed(uint256 indexed bond, uint256 indexed period, Claim claim);
    event RivalShown(uint256 indexed bond, uint256 indexed period, uint256 rival);
    event PeriodSettled(uint256 indexed period, bytes32 root);
    /// @notice The bond's owner was paid for its claim of the period, in gwei.
    event Collected(uint256 indexed bond, uint256 indexed period, uint256 amount);
    /// @notice Unless the period settles, the chain can be closed eight days from
    ///         now.
    event NoticeGiven(uint256 indexed period);
    event ChainClosed();

    /// @notice The chain is closed for good.
    error IsClosed();
    /// @notice The bond is not locked, or not the caller's.
    error NotYourBond();
    error WrongBond();
    error BondNotFree();
    error TransferFailed();
    /// @notice The period is settled, empty, not over, or too old to claim.
    error NotClaimable();
    /// @notice The named block is not one of this chain after the period.
    error WrongBlock();
    error AlreadyClaimed();
    error NotARoot();
    /// @notice No blob came with the transaction, or the claim would have more
    ///         than twelve.
    error WrongBlobs();
    /// @notice There is no such claim, or it is not in the state this needs.
    error NoSuchClaim();
    error NoSuchSegment();
    /// @notice What was shown does not show what it has to.
    error NothingShown();
    error TooLate();
    error CannotSettle();
    /// @notice The period has not settled, or its record is gone.
    error NoRecord();
    error CannotClose();
    /// @notice The claim came too late to be paid, or its period settled less
    ///         than a day ago.
    error NotPaid();

    /// @dev The most blobs a claim may have.  They hold the 818 segments of each of
    ///      60 full turns, and come in two transactions, as one takes six.
    uint256 private constant CLAIM_BLOBS = 12;

    /// @dev The most bytes of a refutation: what the nodes of L1 pass on.
    uint256 private constant REFUTATION_BYTES = 131_072;

    /// @dev The gas of a claim, and of settling a period by one, that the
    ///      contract can't see itself: the transaction, its data and its events.
    uint256 private constant UNMEASURED_GAS = 27_000;

    /// @dev The blob gas of one blob (EIP-4844).
    uint256 private constant BLOB_GAS = 131_072;

    /// @dev What a claim has where its blobs hold no root.
    bytes32 private constant NONE = bytes32(type(uint256).max);

    IKnomosisInbox public immutable INBOX;
    IKnomosisRefuter public immutable REFUTER;

    /// @notice What a claimant locks.
    uint256 public immutable BOND;

    /// @notice The block from which all others are counted.
    uint256 public immutable START;

    /// @dev The root before period 0, as claims have it.
    bytes32 private immutable GENESIS;

    /// @inheritdoc IKnomosisClaimChain
    uint256 public marker;

    /// @notice The last notice that the chain is stuck.
    Notice public notice;

    Closed private _closed;

    /// @notice The number of the next bond.  No number is used twice, so a
    ///         burned bond stays dead.
    uint256 public nextBond;

    mapping(uint256 bond => Bond) public bonds;
    mapping(uint256 bond => mapping(uint256 place => bytes32)) private _claims;
    mapping(uint256 bond => mapping(uint256 period => Rivals)) private _rivals;
    mapping(uint256 place => Settled) private _settled;
    mapping(uint256 place => Pay) private _pay;

    /// @param genesisRoot the state root the ledger starts from.
    constructor(
        IKnomosisInbox inbox,
        IKnomosisRefuter refuter,
        uint256 bondAmount,
        bytes32 genesisRoot
    ) {
        bytes32 genesis = L1Root.pack(genesisRoot);
        if (!L1Root.isPacked(genesis)) revert NotARoot();
        INBOX = inbox;
        REFUTER = refuter;
        BOND = bondAmount;
        START = inbox.START();
        GENESIS = genesis;
    }

    modifier whileOpen() {
        if (_closed.time != 0) revert IsClosed();
        _;
    }

    /// @dev Burn a bond and pay the caller its gas out of it.
    modifier burns(uint256 bond) {
        uint256 before = gasleft();
        _;
        // What the refund leaves stays here, and nobody can take it out.
        delete bonds[bond];
        emit BondBurned(bond);
        Refund.pay(before, 0, BOND, REFUTATION_BYTES);
    }

    // ---------------------------------------------------------------- Bonds

    /// @notice Lock a bond.  It covers every claim made under it.
    function lockBond() external payable whileOpen returns (uint256 bond) {
        if (msg.value != BOND) revert WrongBond();
        bond = nextBond++;
        bonds[bond].owner = msg.sender;
        emit BondLocked(bond, msg.sender);
    }

    /// @notice Take a bond back, a day after the last period claimed under it
    ///         has settled, or after the chain was closed.
    function release(uint256 bond) external {
        Bond memory b = bonds[bond];
        if (b.owner != msg.sender) revert NotYourBond();
        Closed memory c = _closed;
        if (c.time != 0) {
            if (!_over(c.inBlock, c.time, ClaimClock.RELEASE_BLOCKS)) revert BondNotFree();
        } else if (b.claimed != 0) {
            uint256 period = b.claimed - 1;
            if (period >= marker || !_settledADay(_settled[period % ClaimClock.RING_PERIODS])) {
                revert BondNotFree();
            }
        }
        delete bonds[bond];
        emit BondReleased(bond);
        (bool ok,) = msg.sender.call{value: BOND}("");
        if (!ok) revert TransferFailed();
    }

    // --------------------------------------------------------------- Claims

    /// @notice Claim the roots of a period, in the blobs of this transaction.
    /// @param  start  the root before the period, as claims have roots.
    /// @param  number a block after the period closed, at most 256 blocks ago,
    ///                and `named` its hash.  If L1 drops that block, and the
    ///                period's data with it, it drops the claim too.
    /// @param  last   whether these are all its blobs.
    function claim(
        uint256 bond,
        uint256 period,
        bytes32 start,
        uint256 number,
        bytes32 named,
        bool last
    ) external whileOpen {
        uint256 before = _count(bond, period, last);
        _newClaim(bond, period, start, number, named);
        _put(Claim(bond, period, start, _withBlobs(new bytes32[](0)), _now(), 0, 0), last, before);
    }

    /// @notice Add the blobs of this transaction to a claim that waits for
    ///         them.
    function addBlobs(Claim calldata k, bool last) external whileOpen {
        uint256 before = _count(k.bond, k.period, last);
        _claimable(k.bond, k.period);
        _known(k);
        if (k.since != 0) revert NoSuchClaim();
        _young(k);
        _put(Claim(k.bond, k.period, k.start, _withBlobs(k.blobs), k.oldest, 0, 0), last, before);
    }

    /// @notice Claim a period with the blobs of somebody else's claim.  The new
    ///         claim has its own time.
    function join(uint256 bond, bytes32 start, Claim calldata other, uint256 number, bytes32 named)
        external
        whileOpen
    {
        uint256 before = _count(bond, other.period, true);
        _newClaim(bond, other.period, start, number, named);
        _complete(other);
        _young(other);
        _put(Claim(bond, other.period, start, other.blobs, other.oldest, 0, 0), true, before);
    }

    // -------------------------------------------------------------- Disputes

    /// @notice Burn a claim's bond because the root it has after a segment does
    ///         not follow from the one before.
    /// @param  pre     opens the root before, unless that is the claim's start.
    /// @param  post    opens the root after, unless the claim has no blob for it.
    /// @param  witness what the refuter needs to run the segment.  Nothing, if
    ///                 there is no root after it.
    function refute(
        Claim calldata k,
        Segment calldata s,
        bytes calldata pre,
        bytes calldata post,
        bytes calldata witness
    ) external burns(k.bond) {
        _complete(k);
        if (k.period < marker) revert TooLate();
        bytes32 rootAfter = _rootAfter(k.blobs, _place(k.period, s), post);
        if (rootAfter != NONE) {
            bytes32 rootBefore = _rootBeforeSegment(k, s, pre);
            // Where that is missing the segment before it is the false one.
            if (
                rootBefore == NONE
                    || !REFUTER.refuted(
                        k.period * ClaimClock.PERIOD_TURNS + s.turn,
                        s.index,
                        rootBefore,
                        rootAfter,
                        witness
                    )
            ) revert NothingShown();
        }
    }

    /// @notice Show against a claim another one with the same start and another
    ///         root after some segment.  It cannot settle while that one lives.
    function showRival(
        Claim calldata k,
        Claim calldata rival,
        Segment calldata s,
        bytes calldata opening,
        bytes calldata rivalOpening
    ) external whileOpen {
        _complete(k);
        _complete(rival);
        if (rival.period != k.period || rival.start != k.start) revert NothingShown();
        if (k.period < marker || _over(k.since, k.time, ClaimClock.RIVAL_BLOCKS)) revert TooLate();
        uint256 place = _place(k.period, s);
        if (_rootAfter(k.blobs, place, opening) == _rootAfter(rival.blobs, place, rivalOpening)) {
            revert NothingShown();
        }
        Rivals storage rivals = _rivals[k.bond][k.period];
        if (rivals.shown[rival.bond]) revert NothingShown();
        rivals.shown[rival.bond] = true;
        ++rivals.count;
        emit RivalShown(k.bond, k.period, rival.bond);
    }

    /// @notice Strike rivals whose bond is gone off a claim's list.
    function clearRivals(uint256 bond, uint256 period, uint256[] calldata dead) public {
        Rivals storage rivals = _rivals[bond][period];
        for (uint256 i = 0; i < dead.length; ++i) {
            if (!rivals.shown[dead[i]] || bonds[dead[i]].owner != address(0)) {
                revert NothingShown();
            }
            rivals.shown[dead[i]] = false;
        }
        rivals.count -= dead.length;
    }

    /// @notice Burn the bond of a claim that starts from another root than the
    ///         one that settled before its period.
    function burnStart(Claim calldata k) external burns(k.bond) {
        _known(k);
        if (k.start == _rootBefore(k.period)) revert NothingShown();
    }

    /// @notice Burn the bond of a claim that has another root than the one its
    ///         period settled by.
    /// @param  settledBlobs the blob hashes of that one.
    function burnSettled(
        Claim calldata k,
        Segment calldata s,
        bytes calldata opening,
        bytes32[] calldata settledBlobs,
        bytes calldata settledOpening
    ) external burns(k.bond) {
        _complete(k);
        if (keccak256(abi.encodePacked(settledBlobs)) != _record(k.period).blobs) {
            revert NothingShown();
        }
        uint256 place = _place(k.period, s);
        if (_rootAfter(k.blobs, place, opening) == _rootAfter(settledBlobs, place, settledOpening)) revert NothingShown();
    }

    // ------------------------------------------------------------ Settlement

    /// @notice Settle the period at the marker by a claim.
    /// @param  opening opens the claim's root after its last segment.
    /// @param  dead    rivals of the claim whose bond is gone; with them the
    ///                 whole list must be struck off.
    function settle(Claim calldata k, bytes calldata opening, uint256[] calldata dead)
        external
        whileOpen
    {
        uint256 before = gasleft();
        _complete(k);
        clearRivals(k.bond, k.period, dead);
        if (
            k.period != marker || k.start != _rootBefore(k.period)
                || !_over(k.since, k.time, ClaimClock.STAND_BLOCKS)
                || _rivals[k.bond][k.period].count != 0
        ) revert CannotSettle();
        uint256 turn = ClaimClock.PERIOD_TURNS - 1;
        uint256 place = _place(k.period, Segment(turn, _segments(k.period, turn) - 1));
        bytes32 root = _rootAfter(k.blobs, place, opening);
        if (root == NONE) revert CannotSettle();
        _settle(root, keccak256(abi.encodePacked(k.blobs)));
        Pay storage pay = _pay[k.period % ClaimClock.RING_PERIODS];
        if (pay.period == k.period && pay.claims != 0) {
            // As much for each period that can be open, whatever came in
            // during it.
            uint256 aside = INBOX.pot() / ClaimClock.OPEN_PERIODS;
            uint256 cost = pay.cost + _costSince(before) / 1 gwei;
            if (cost > aside / 2) cost = aside / 2;
            // Neither is more than the pot, which has 64 bits.
            // forge-lint: disable-next-line(unsafe-typecast)
            (pay.cost, pay.share) = (uint64(cost), uint64((aside - cost) / pay.claims));
        }
    }

    /// @notice Settle the period at the marker because nothing is in it.
    function settleEmpty() external whileOpen {
        uint256 period = marker;
        if (_now() < ClaimClock.periodCloses(period) || INBOX.hasBatch(period)) {
            revert CannotSettle();
        }
        _settle(_rootBefore(period), 0);
    }

    /// @notice Take the pay for claims under the caller's bond, a day after
    ///         their periods have settled.  Whoever was wrong has burned by
    ///         then.  A period's record lasts until the one 176 after it is
    ///         claimed, and `release` ends the claims too.
    function collect(Claim[] calldata ks) external whileOpen {
        uint256 total = 0;
        for (uint256 i = 0; i < ks.length; ++i) {
            Claim calldata k = ks[i];
            _complete(k);
            if (bonds[k.bond].owner != msg.sender) revert NotYourBond();
            Pay memory pay = _pay[k.period % ClaimClock.RING_PERIODS];
            if (
                !_inTime(k.period, k.since) || pay.period != k.period || !_settledADay(_record(k.period))
            ) revert NotPaid();
            // Without its word the claim is not paid again.
            delete _claims[k.bond][k.period % ClaimClock.RING_PERIODS];
            uint256 amount = uint256(pay.share) + (k.bond == pay.first ? pay.cost : 0);
            emit Collected(k.bond, k.period, amount);
            total += amount;
        }
        INBOX.payFromPot(msg.sender, total);
    }

    /// @notice Give notice that the chain is stuck: a period with a batch is
    ///         unsettled 23 days after its end, and takes no claim any more.
    function giveNotice() external whileOpen {
        uint256 period = marker;
        if (
            (notice.time != 0 && notice.period == period) || _now() < ClaimClock.exitOpens(period)
                || !INBOX.hasBatch(period)
        ) revert CannotClose();
        // Periods, blocks and seconds are far below 2^64.
        // forge-lint: disable-next-line(unsafe-typecast)
        notice = Notice(uint128(period), uint64(_now()), uint64(block.timestamp));
        emit NoticeGiven(period);
    }

    /// @notice Close the chain for good: the period is still unsettled eight days
    ///         after the notice.  The time of its last claim was over a day
    ///         before that, so whatever could settle it has had that day.
    function close() external whileOpen {
        Notice memory n = notice;
        if (
            n.time == 0 || n.period != marker
                || !_over(n.inBlock, n.time, ClaimClock.NOTICE_BLOCKS)
        ) revert CannotClose();
        // forge-lint: disable-next-line(unsafe-typecast)
        _closed = Closed(uint64(_now()), uint64(block.timestamp));
        emit ChainClosed();
    }

    // ----------------------------------------------------------------- Views

    /// @inheritdoc IKnomosisClaimChain
    function closed() external view returns (uint256) {
        return _closed.time;
    }

    /// @inheritdoc IKnomosisClaimChain
    function confirmedStateRoot(uint256 period) external view returns (bytes32) {
        return L1Root.whole(_record(period).root);
    }

    /// @inheritdoc IKnomosisClaimChain
    function lastStateRoot() external view returns (bytes32) {
        return L1Root.whole(_rootBefore(marker));
    }

    /// @inheritdoc IKnomosisClaimChain
    function paused(uint256 turn) external view returns (bool) {
        uint256 opens = ClaimClock.turnOpens(turn);
        uint256 next = marker;
        if (opens <= ClaimClock.periodOpens(next) + ClaimClock.PAUSE_BLOCKS) return false;
        uint256 last = next == 0 ? 0 : _settled[(next - 1) % ClaimClock.RING_PERIODS].inBlock;
        return last + ClaimClock.QUIET_BLOCKS <= opens;
    }

    /// @notice How many of the rivals shown against a claim are not struck off.
    function rivalCount(uint256 bond, uint256 period) external view returns (uint256) {
        return _rivals[bond][period].count;
    }

    /// @notice Whether this is a claim under a live bond.
    function isClaim(Claim calldata k) public view returns (bool) {
        return bonds[k.bond].owner != address(0)
            && _claims[k.bond][k.period % ClaimClock.RING_PERIODS] == _word(k);
    }

    // -------------------------------------------------------------- Internals

    function _now() private view returns (uint256) {
        return block.number - START;
    }

    /// @dev Is the window of so many blocks from a block and its time over, by
    ///      both clocks?
    function _over(uint256 inBlock, uint256 time, uint256 blocks) private view returns (bool) {
        // Days: some seconds make no difference, and the blocks count as well.
        return inBlock + blocks <= _now()
            // forge-lint: disable-next-line(block-timestamp)
            && time + blocks * ClaimClock.BLOCK_SECONDS <= block.timestamp;
    }

    /// @dev Has a period been settled for a day?
    function _settledADay(Settled storage s) private view returns (bool) {
        return _over(s.inBlock, s.time, ClaimClock.RELEASE_BLOCKS);
    }

    /// @dev The word kept for a claim.  Its last byte is the period's lap round
    ///      the ring, which tells a claim of the period from an older one in
    ///      the same place.  The laps start again at 0 after 22 years.
    function _word(Claim memory k) private pure returns (bytes32) {
        return (keccak256(abi.encode(k)) & ~bytes32(uint256(0xff))) | _lap(k.period);
    }

    function _lap(uint256 period) private pure returns (bytes32) {
        return bytes32((period / ClaimClock.RING_PERIODS) % 256);
    }

    function _known(Claim calldata k) private view {
        if (!isClaim(k)) revert NoSuchClaim();
    }

    /// @dev A claim that has all its blobs.
    function _complete(Claim calldata k) private view {
        _known(k);
        if (k.since == 0) revert NoSuchClaim();
    }

    /// @dev Its blobs can still be read by everybody.
    function _young(Claim calldata k) private view {
        if (_now() >= k.oldest + ClaimClock.DATA_BLOCKS) revert TooLate();
    }

    /// @dev May the caller claim the period under the bond now?
    function _claimable(uint256 bond, uint256 period) private view {
        if (bonds[bond].owner != msg.sender) revert NotYourBond();
        if (period < marker || _now() < ClaimClock.periodCloses(period)) revert NotClaimable();
        uint256 posted = INBOX.reposted(period);
        uint256 opened = ClaimClock.periodOpens(period);
        if (
            !INBOX.hasBatch(period)
                || _now() >= (posted > opened ? posted : opened) + ClaimClock.DATA_BLOCKS
                || _now() >= ClaimClock.exitOpens(period)
        ) revert NotClaimable();
    }

    function _newClaim(uint256 bond, uint256 period, bytes32 start, uint256 number, bytes32 named)
        private
        view
    {
        _claimable(bond, period);
        // The last block that could still record something.
        if (
            number + 1 < START + ClaimClock.periodCloses(period) || named == 0
                || blockhash(number) != named
        ) revert WrongBlock();
        if (!L1Root.isPacked(start)) revert NotARoot();
        bytes32 there = _claims[bond][period % ClaimClock.RING_PERIODS];
        if (there != 0 && uint8(uint256(there)) == uint8(uint256(_lap(period)))) {
            revert AlreadyClaimed();
        }
    }

    /// @dev `blobs` and then those of the transaction.
    function _withBlobs(bytes32[] memory blobs) private view returns (bytes32[] memory out) {
        uint256 count = 0;
        while (blobhash(count) != 0) ++count;
        if (count == 0 || blobs.length + count > CLAIM_BLOBS) revert WrongBlobs();
        out = new bytes32[](blobs.length + count);
        for (uint256 i = 0; i < out.length; ++i) {
            out[i] = i < blobs.length ? blobs[i] : blobhash(i - blobs.length);
        }
    }

    /// @dev `complete`: the claim has all its blobs, and its time runs from now.
    ///      `before`: what `_count` returned.
    function _put(Claim memory k, bool complete, uint256 before) private {
        if (complete) (k.since, k.time) = (_now(), block.timestamp);
        _claims[k.bond][k.period % ClaimClock.RING_PERIODS] = _word(k);
        Bond storage b = bonds[k.bond];
        // Periods are counted in blocks.
        // forge-lint: disable-next-line(unsafe-typecast)
        if (b.claimed <= k.period) b.claimed = uint64(k.period + 1);
        emit Claimed(k.bond, k.period, k);
        if (before == 0) return;
        // Of a claim in two transactions this has the gas of the second, and
        // the blobs of both.
        uint256 cost = _costSince(before) + k.blobs.length * BLOB_GAS * block.blobbasefee;
        // That is in gwei, and far below 2^64 of them.
        // forge-lint: disable-next-line(unsafe-typecast)
        _pay[k.period % ClaimClock.RING_PERIODS].cost = uint64(cost / 1 gwei);
    }

    /// @dev Is a complete claim one that is paid?
    function _inTime(uint256 period, uint256 since) private pure returns (bool) {
        return since < ClaimClock.periodCloses(period) + ClaimClock.PAID_BLOCKS;
    }

    /// @dev Count a claim that is complete now, if it is paid.  Returns the gas
    ///      that was left if it is its period's first, and else 0.  This comes
    ///      first in a claim: with calls behind it the compiler keeps both
    ///      writes of the first one's pay, and the cost has the gas of this one.
    function _count(uint256 bond, uint256 period, bool complete)
        private
        returns (uint256 before)
    {
        before = gasleft();
        if (!complete || !_inTime(period, _now())) return 0;
        Pay storage pay = _pay[period % ClaimClock.RING_PERIODS];
        if (pay.period == period && pay.claims != 0) {
            ++pay.claims;
            return 0;
        }
        // Periods last six hours, and a bond is dear.
        // forge-lint: disable-next-line(unsafe-typecast)
        _pay[period % ClaimClock.RING_PERIODS] = Pay(uint32(period), 1, uint64(bond), 0, 0);
    }

    /// @dev What the gas of a transaction costs whose call had `before` left.
    function _costSince(uint256 before) private view returns (uint256) {
        return (before - gasleft() + UNMEASURED_GAS) * block.basefee;
    }

    function _settle(bytes32 root, bytes32 blobs) private {
        uint256 period = marker++;
        // Neither a block's number nor its time reaches 2^64.
        // forge-lint: disable-next-line(unsafe-typecast)
        _settled[period % ClaimClock.RING_PERIODS] = Settled(root, blobs, uint64(_now()), uint64(block.timestamp));
        emit PeriodSettled(period, root);
    }

    function _record(uint256 period) private view returns (Settled storage) {
        if (period >= marker || marker > period + ClaimClock.RING_PERIODS) revert NoRecord();
        return _settled[period % ClaimClock.RING_PERIODS];
    }

    /// @dev The settled root before a period.
    function _rootBefore(uint256 period) private view returns (bytes32) {
        return period == 0 ? GENESIS : _record(period - 1).root;
    }

    /// @dev The segments of a turn of a period.
    function _segments(uint256 period, uint256 turn) private view returns (uint256) {
        return ClaimClock.segments(INBOX.slots(period * ClaimClock.PERIOD_TURNS + turn));
    }

    /// @dev The place of the root after a segment, if there is that segment.
    function _place(uint256 period, Segment memory s) private view returns (uint256) {
        if (s.turn >= ClaimClock.PERIOD_TURNS || s.index >= _segments(period, s.turn)) {
            revert NoSuchSegment();
        }
        return s.turn + ClaimClock.PERIOD_TURNS * s.index;
    }

    /// @dev The root a claim has before a segment.
    function _rootBeforeSegment(Claim calldata k, Segment calldata s, bytes calldata opening)
        private
        view
        returns (bytes32)
    {
        if (s.index != 0) {
            uint256 place = s.turn + ClaimClock.PERIOD_TURNS * (s.index - 1);
            return _rootAfter(k.blobs, place, opening);
        }
        if (s.turn == 0) return k.start;
        uint256 last = _segments(k.period, s.turn - 1) - 1;
        return _rootAfter(k.blobs, s.turn - 1 + ClaimClock.PERIOD_TURNS * last, opening);
    }

    /// @dev The root at a place of some blobs, or `NONE`.
    function _rootAfter(bytes32[] calldata blobs, uint256 place, bytes calldata opening)
        private
        view
        returns (bytes32)
    {
        uint256 blob = place / BlobDomain.ELEMENTS;
        if (blob >= blobs.length) return NONE;
        return ElementOpening.read(blobs[blob], place % BlobDomain.ELEMENTS, opening);
    }
}
