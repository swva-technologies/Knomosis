// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Test} from "forge-std/Test.sol";
import {Vm} from "forge-std/Vm.sol";

import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {IKnomosisClaimChain} from "src/interfaces/IKnomosisClaimChain.sol";
import {IKnomosisInbox} from "src/interfaces/IKnomosisInbox.sol";
import {IKnomosisRefuter} from "src/interfaces/IKnomosisRefuter.sol";
import {ISequencerSeats} from "src/interfaces/ISequencerSeats.sol";

/// @notice Two seats that take turns.
contract TwoSeats is ISequencerSeats {
    address internal immutable EVEN;
    address internal immutable ODD;

    constructor(address even, address odd) {
        EVEN = even;
        ODD = odd;
    }

    function holder(uint256 turn, uint256 draw) external view returns (address) {
        return (turn + draw) % 2 == 0 ? EVEN : ODD;
    }
}

/// @title KnomosisInboxTest
/// @notice The inbox beside the claim chain it asks, with nobody who refutes.
contract KnomosisInboxTest is Test {
    uint256 internal constant BOND = 1 ether;
    uint256 internal constant GENESIS = (77 << 8) | 2;
    uint256 internal constant PERIOD = 1800;
    uint256 internal constant DAY = 7200;

    KnomosisInbox internal inbox;
    KnomosisClaimChain internal chain;
    uint256 internal start;

    address internal even = makeAddr("even");
    address internal odd = makeAddr("odd");

    /// What the inbox logged for each turn.
    mapping(uint256 turn => KnomosisInbox.Posting) internal records;

    function setUp() public {
        vm.roll(5_000_000);
        start = block.number;
        ISequencerSeats seats = new TwoSeats(even, odd);
        address to = vm.computeCreateAddress(address(this), vm.getNonce(address(this)) + 1);
        inbox = new KnomosisInbox(IKnomosisClaimChain(to), seats);
        // The clock is the inbox's, whenever the chain is deployed.
        vm.roll(start + 3);
        chain = new KnomosisClaimChain(
            inbox, IKnomosisRefuter(address(0)), BOND, bytes32(GENESIS)
        );
        assertEq(address(chain), to);
        assertEq(chain.START(), start);
        vm.prevrandao(uint256(2));
    }

    // --------------------------------------------------------------- Helpers

    function _goto(uint256 blockNumber) internal {
        vm.roll(start + blockNumber);
    }

    /// Draw for a period, in the one before it.
    function _drawFor(uint256 period) internal {
        _goto((period - 1) * PERIOD);
        inbox.draw();
    }

    function _blobs(uint256 seed, uint256 count) internal pure returns (bytes32[] memory out) {
        out = new bytes32[](count);
        for (uint256 i = 0; i < count; ++i) {
            out[i] = keccak256(abi.encode(seed, i));
        }
    }

    /// Post a turn in the block after its opening, by whoever holds it.
    function _post(uint256 turn, uint256 segments) internal {
        _goto(turn * 30 + 1);
        _postNow(turn, segments);
    }

    function _postNow(uint256 turn, uint256 segments) internal {
        vm.blobhashes(_blobs(turn, (segments + 127) / 128));
        vm.recordLogs();
        vm.prank(turn % 2 == 0 ? even : odd);
        inbox.post(turn, segments);
        Vm.Log memory log = vm.getRecordedLogs()[0];
        assertEq(log.topics[0], KnomosisInbox.Posted.selector);
        assertEq(uint256(log.topics[1]), turn);
        records[turn] = abi.decode(log.data, (KnomosisInbox.Posting));
    }

    function _record(uint256 turn) internal view returns (bytes memory) {
        return abi.encode(records[turn]);
    }

    function _assertBatch(
        IKnomosisInbox.Batch memory b,
        bytes32 content,
        uint256 first,
        uint256 end
    ) internal pure {
        assertEq(b.posted, content != 0, "posted");
        assertEq(b.content, content, "content");
        assertEq(b.first, first, "first");
        assertEq(b.end, end, "end");
    }

    /// Settle the periods before `to`, in which nothing was posted.
    function _settleEmpty(uint256 to) internal {
        _goto(to * PERIOD + 25);
        while (chain.marker() < to) chain.settleEmpty();
    }

    /// The most periods after which somebody has to settle.
    function _settleAndDraw(uint256 to) internal {
        for (uint256 p = chain.marker() + 30; p < to; p += 30) {
            _settleEmpty(p);
        }
        _settleEmpty(to - 1);
        _goto((to - 1) * PERIOD + 25);
        inbox.draw();
    }

    // --------------------------------------------------------------- Posting

    function test_a_posting_is_the_turns_content() public {
        _drawFor(1);
        vm.fee(9 gwei);
        vm.blobBaseFee(3 gwei);
        bytes32 opening = keccak256("the turn's opening block");
        _goto(61 * 30 + 7);
        vm.setBlockhash(start + 61 * 30, opening);
        _postNow(61, 130);

        KnomosisInbox.Posting memory p = records[61];
        assertEq(p.turn, 61);
        assertEq(p.segments, 130);
        assertEq(p.poster, odd);
        assertEq(p.blobs.length, 2);
        assertEq(p.baseFee, 9 gwei);
        assertEq(p.blobBaseFee, block.blobbasefee);
        assertGt(p.blobBaseFee, 1 gwei);
        assertEq(p.opening, opening);
        assertEq(inbox.slots(61), 1040);
        assertTrue(inbox.hasBatch(1));
        assertFalse(inbox.hasBatch(0));

        _goto(62 * 30 + 25);
        bytes memory record = _record(61);
        _assertBatch(inbox.batch(61, 0, record), p.blobs[0], 0, 1024);
        _assertBatch(inbox.batch(61, 1023, record), p.blobs[0], 0, 1024);
        _assertBatch(inbox.batch(61, 1024, record), p.blobs[1], 1024, 1040);
        _assertBatch(inbox.batch(61, 1040, ""), 0, 1040, 3272);
        // The turn beside it is empty, and that needs no record.
        _assertBatch(inbox.batch(60, 0, ""), 0, 0, 3272);
        vm.expectRevert(KnomosisInbox.NoSuchSlot.selector);
        inbox.batch(61, 3272, "");
    }

    function test_only_the_true_record_opens_a_batch() public {
        _drawFor(1);
        _post(60, 3);
        _post(61, 3);
        _goto(63 * 30);
        KnomosisInbox.Posting memory p = records[60];
        ++p.baseFee;
        vm.expectRevert(KnomosisInbox.WrongRecord.selector);
        inbox.batch(60, 0, abi.encode(p));
        vm.expectRevert(KnomosisInbox.WrongRecord.selector);
        inbox.batch(60, 0, _record(61));
    }

    /// From the block after the opening one to the 24th after the turn's end,
    /// and the record can be read from the next on.
    function test_when_a_turn_is_open() public {
        _drawFor(1);
        uint256 opens = 60 * 30;
        vm.blobhashes(_blobs(1, 1));
        vm.startPrank(even);
        _goto(opens);
        vm.expectRevert(KnomosisInbox.NotOpen.selector);
        inbox.post(60, 1);
        _goto(opens + 55);
        vm.expectRevert(KnomosisInbox.NotOpen.selector);
        inbox.post(60, 1);
        vm.stopPrank();
        _goto(opens + 54);
        _postNow(60, 1);
        vm.expectRevert(KnomosisInbox.NotClosed.selector);
        inbox.batch(60, 0, "");
        _goto(opens + 55);
        assertTrue(inbox.batch(60, 0, _record(60)).posted);
    }

    function test_only_the_holder_posts_and_once() public {
        _drawFor(1);
        _goto(60 * 30 + 1);
        vm.blobhashes(_blobs(1, 1));
        vm.prank(odd);
        vm.expectRevert(KnomosisInbox.NotHolder.selector);
        inbox.post(60, 1);
        vm.startPrank(even);
        inbox.post(60, 1);
        vm.expectRevert(KnomosisInbox.AlreadyPosted.selector);
        inbox.post(60, 1);
    }

    function test_a_period_without_a_draw_has_no_holders() public {
        vm.blobhashes(_blobs(1, 1));
        _goto(1);
        vm.prank(even);
        vm.expectRevert(KnomosisInbox.NotHolder.selector);
        inbox.post(0, 1);
    }

    function test_blobs_and_segments_agree() public {
        _drawFor(1);
        _goto(60 * 30 + 1);
        vm.startPrank(even);
        uint256[4] memory segments = [uint256(0), 128, 257, 410];
        uint256[4] memory blobs = [uint256(1), 2, 2, 4];
        for (uint256 i = 0; i < 4; ++i) {
            vm.blobhashes(_blobs(1, blobs[i]));
            vm.expectRevert(KnomosisInbox.WrongBlobs.selector);
            inbox.post(60, segments[i]);
        }
        inbox.post(60, 409);
        assertEq(inbox.slots(60), 3272);
    }

    // --------------------------------------------------------------- Drawing

    function test_the_first_transaction_of_a_period_draws_the_next() public {
        _goto(100);
        vm.prevrandao(uint256(6) << 200 | 4);
        inbox.draw();
        assertEq(inbox.drawOf(1), 4, "the low 168 bits");
        assertEq(inbox.drawOf(0), 0);
        vm.prevrandao(uint256(5));
        vm.expectRevert(KnomosisInbox.NothingToDraw.selector);
        inbox.draw();
        _post(60, 1);
        assertEq(inbox.drawOf(1), 4, "a posting leaves its own period's");
        assertEq(inbox.drawOf(2), 5, "and draws for the next");
        vm.prevrandao(uint256(6));
        _post(61, 1);
        assertEq(inbox.drawOf(2), 5, "once");
        // A late posting of the last turn draws for the period after its own.
        _goto(120 * 30 + 3);
        vm.prevrandao(uint256(0));
        _postNow(119, 1);
        assertEq(inbox.drawOf(3), 1, "0 would mean no draw");
    }

    /// Nothing is written for a period 128 after the marker.
    function test_no_draw_into_an_unsettled_periods_place() public {
        _goto(126 * PERIOD);
        inbox.draw();
        _goto(127 * PERIOD);
        vm.expectRevert(KnomosisInbox.NothingToDraw.selector);
        inbox.draw();
        _settleEmpty(1);
        _goto(127 * PERIOD);
        inbox.draw();
        assertEq(inbox.drawOf(128), 2);
        vm.expectRevert(KnomosisInbox.Gone.selector);
        inbox.hasBatch(0);
    }

    // -------------------------------------------------------------- The ring

    function test_an_old_posting_never_passes_for_a_new_one() public {
        _drawFor(1);
        _post(60, 5);
        _claimAndSettle(1, 1);
        _settleAndDraw(129);
        uint256 later = 129 * 60;

        // One lap on nothing was posted yet, and the old one is still there.
        assertEq(inbox.slots(later), 0);
        assertFalse(inbox.hasBatch(129));
        assertEq(inbox.slots(60), 40);
        _goto((later + 1) * 30 + 25);
        _assertBatch(inbox.batch(later, 0, _record(60)), 0, 0, 3272);

        _post(later, 1);
        assertEq(inbox.slots(later), 8);
        vm.expectRevert(KnomosisInbox.Gone.selector);
        inbox.slots(60);
        vm.expectRevert(KnomosisInbox.Gone.selector);
        inbox.batch(60, 0, "");
        vm.expectRevert(KnomosisInbox.Gone.selector);
        inbox.hasBatch(1);
    }

    /// From the second lap on a posting writes no word that was 0.
    function test_the_second_lap_takes_no_new_storage() public {
        _drawFor(1);
        _post(60, 5);
        _claimAndSettle(1, 1);
        _settleAndDraw(129);
        _goto(129 * PERIOD + 1);
        vm.blobhashes(_blobs(2, 1));
        vm.startStateDiffRecording();
        vm.prank(even);
        inbox.post(129 * 60, 1);
        Vm.AccountAccess[] memory seen = vm.stopAndReturnStateDiff();
        uint256 writes = 0;
        for (uint256 i = 0; i < seen.length; ++i) {
            for (uint256 j = 0; j < seen[i].storageAccesses.length; ++j) {
                Vm.StorageAccess memory a = seen[i].storageAccesses[j];
                if (!a.isWrite) continue;
                assertTrue(a.previousValue != 0, "a new word");
                ++writes;
            }
        }
        assertEq(writes, 3, "the posting, its period and the next draw");
    }

    // ------------------------------------------------- With the claim chain

    /// The poster is one claimant among others: it needs a bond and it waits.
    function test_the_poster_claims_like_anybody() public {
        _drawFor(1);
        _post(60, 1);
        _goto(2 * PERIOD + 30);
        vm.blobhashes(_blobs(3, 1));
        bytes32 named = blockhash(block.number - 1);
        vm.prank(even);
        vm.expectRevert(KnomosisClaimChain.NotYourBond.selector);
        chain.claim(0, 1, bytes32(uint256(77)), block.number - 1, named, true);
        _claimAndSettle(1, 1);
        assertEq(chain.marker(), 2);
    }

    function test_no_blobs_while_the_oldest_period_is_too_old() public {
        _drawFor(1);
        _post(60, 1);
        _settleEmpty(1);
        // The turn that opens nine days after period 1 still takes blobs.
        uint256 turn = (PERIOD + 9 * DAY) / 30;
        _goto(turn * 30 - PERIOD);
        inbox.draw();
        _post(turn, 1);
        _goto((turn + 1) * 30 + 1);
        vm.blobhashes(_blobs(1, 1));
        vm.prank(odd);
        vm.expectRevert(KnomosisInbox.Paused.selector);
        inbox.post(turn + 1, 1);
    }

    /// Claim a period whose last turn has so many segments and settle it.
    function _claimAndSettle(uint256 period, uint256 segments) internal {
        uint256 blob = (59 + 60 * (segments - 1)) / 4096;
        _settleEmpty(period);
        _goto((period + 1) * PERIOD + 30);
        vm.deal(even, BOND);
        vm.startPrank(even);
        uint256 bond = chain.lockBond{value: BOND}();
        bytes32[] memory blobs = _blobs(99, blob + 1);
        vm.blobhashes(blobs);
        uint256 seen = block.number - 1;
        chain.claim(bond, period, bytes32(uint256(77)), seen, blockhash(seen), true);
        KnomosisClaimChain.Claim memory k = KnomosisClaimChain.Claim(
            bond, period, bytes32(uint256(77)), blobs, block.number - start, block.number - start
        );
        _goto(k.since + 7 * DAY);
        vm.mockCall(address(0x0a), "", abi.encode(uint256(4096), _fieldOrder()));
        chain.settle(k, abi.encodePacked(uint256(78), blobs[blob], new bytes(64)), new uint256[](0));
        vm.stopPrank();
    }

    function _fieldOrder() internal pure returns (uint256) {
        return 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001;
    }

    // --------------------------------------------------------- Posting again

    /// A period with postings of 3, 1 and 2 blobs, in turns 60, 70 and 119.
    function _threePostings() internal returns (bytes32[] memory all) {
        _drawFor(1);
        _post(60, 257);
        _post(70, 9);
        _post(119, 256);
        all = new bytes32[](6);
        for (uint256 i = 0; i < 6; ++i) {
            all[i] = i < 3
                ? records[60].blobs[i]
                : i == 3 ? records[70].blobs[0] : records[119].blobs[i - 4];
        }
    }

    function _some(bytes32[] memory all, uint256 from, uint256 to)
        internal
        pure
        returns (bytes32[] memory out)
    {
        out = new bytes32[](to - from);
        for (uint256 i = from; i < to; ++i) {
            out[i - from] = all[i];
        }
    }

    function _shown(uint256 a, uint256 b, uint256 c)
        internal
        view
        returns (KnomosisInbox.Posting[] memory out)
    {
        uint256 count = (a == 0 ? 0 : 1) + (b == 0 ? 0 : 1) + (c == 0 ? 0 : 1);
        out = new KnomosisInbox.Posting[](count);
        uint256 i = 0;
        if (a != 0) out[i++] = records[a];
        if (b != 0) out[i++] = records[b];
        if (c != 0) out[i++] = records[c];
    }

    function test_posting_a_period_again_at_once() public {
        bytes32[] memory all = _threePostings();
        vm.blobhashes(all);
        _goto(2 * PERIOD + 24);
        vm.expectRevert(KnomosisInbox.NotNeeded.selector);
        inbox.repost(1, false, _shown(60, 70, 119));
        _goto(11 * DAY);
        inbox.repost(1, false, _shown(60, 70, 119));
        assertEq(inbox.reposted(1), 11 * DAY);
    }

    /// In pieces, cut inside a turn's blobs, with somebody else in between.
    /// The new time counts from the first piece.
    function test_posting_a_period_again_in_pieces() public {
        bytes32[] memory all = _threePostings();
        _goto(11 * DAY);
        vm.startPrank(even);
        vm.blobhashes(_some(all, 0, 2));
        inbox.repost(1, false, _shown(60, 0, 0));
        vm.stopPrank();
        vm.prank(odd);
        inbox.repost(1, false, _shown(60, 0, 0));
        _goto(11 * DAY + 5);
        vm.startPrank(even);
        vm.blobhashes(_some(all, 2, 5));
        inbox.repost(1, false, _shown(60, 70, 119));
        assertEq(inbox.reposted(1), 0, "one is missing");
        vm.blobhashes(_some(all, 5, 6));
        inbox.repost(1, false, _shown(119, 0, 0));
        assertEq(inbox.reposted(1), 11 * DAY);
        vm.stopPrank();

        // The other's round is older than what a later one would give, and a
        // fresh start forgets it.
        _goto(12 * DAY);
        vm.blobhashes(all);
        vm.prank(odd);
        inbox.repost(1, true, _shown(60, 70, 119));
        assertEq(inbox.reposted(1), 12 * DAY);
    }

    function test_posting_again_takes_the_same_blobs_in_order() public {
        bytes32[] memory all = _threePostings();
        _goto(11 * DAY);
        vm.blobhashes(_some(all, 1, 3));
        vm.expectRevert(KnomosisInbox.WrongBlobs.selector);
        inbox.repost(1, false, _shown(60, 0, 0));
        vm.blobhashes(all);
        vm.expectRevert(KnomosisInbox.WrongRecord.selector);
        inbox.repost(1, false, _shown(60, 119, 70));
        vm.blobhashes(new bytes32[](0));
        vm.expectRevert(KnomosisInbox.WrongBlobs.selector);
        inbox.repost(1, false, _shown(60, 70, 119));
        // A blob too many is one L1 did not record.
        bytes32[] memory more = new bytes32[](7);
        for (uint256 i = 0; i < 7; ++i) {
            more[i] = i < 6 ? all[i] : all[0];
        }
        vm.blobhashes(more);
        vm.expectRevert(KnomosisInbox.WrongBlobs.selector);
        inbox.repost(1, false, _shown(60, 70, 119));
    }

    function test_a_settled_period_needs_no_blobs() public {
        _threePostings();
        _claimAndSettle(1, 256);
        vm.expectRevert(KnomosisInbox.NotNeeded.selector);
        inbox.repost(1, false, _shown(60, 70, 119));
    }
}
