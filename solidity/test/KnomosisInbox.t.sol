// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Vm} from "forge-std/Vm.sol";

import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {L1Header} from "src/lib/L1Header.sol";
import {IKnomosisInbox} from "src/interfaces/IKnomosisInbox.sol";
import {InboxTestBase} from "./utils/InboxTestBase.sol";

/// @title KnomosisInboxTest
/// @notice Postings, draws and posting again.
contract KnomosisInboxTest is InboxTestBase {
    // --------------------------------------------------------------- Posting

    function test_a_posting_is_the_turns_content() public {
        _drawFor(1);
        vm.fee(9 gwei);
        vm.blobBaseFee(3 gwei);
        bytes32 opening = keccak256("the turn's opening block");
        _goto(61 * 30 + 7);
        vm.setBlockhash(start + 61 * 30, opening);
        _postNow(61, 1037);

        KnomosisInbox.Posting memory p = records[61];
        assertEq(p.turn, 61);
        assertEq(p.slots, 1037);
        assertEq(p.poster, 0, "an address without an account");
        assertEq(p.blobs.length, 2);
        assertEq(p.baseFee, 9 gwei);
        assertEq(p.blobBaseFee, block.blobbasefee);
        assertGt(p.blobBaseFee, 1 gwei);
        assertEq(p.opening, opening);
        assertEq(inbox.slots(61), 1037);
        assertTrue(inbox.hasBatch(1));
        assertFalse(inbox.hasBatch(0));

        _goto(62 * 30 + 25);
        bytes memory record = _record(61);
        _assertBatch(inbox.batch(61, 0, record), p.blobs[0], 0, 1024);
        _assertBatch(inbox.batch(61, 1023, record), p.blobs[0], 0, 1024);
        _assertBatch(inbox.batch(61, 1024, record), p.blobs[1], 1024, 1037);
        _assertBatch(inbox.batch(61, 1037, ""), 0, 1037, 3272);
        IKnomosisInbox.Batch memory b = inbox.batch(61, 1024, record);
        assertEq(b.sharing, 1037, "of both blobs");
        assertEq(b.placeFee, 0);
        assertFalse(b.relayed);
        assertEq(b.baseFee, p.baseFee);
        assertEq(b.blobBaseFee, p.blobBaseFee);
        assertEq(inbox.batch(61, 1037, "").sharing, 0);
        // The turn beside it is empty, and that needs no record.
        _assertBatch(inbox.batch(60, 0, ""), 0, 0, 3272);
        vm.expectRevert(KnomosisInbox.NoSuchSlot.selector);
        inbox.batch(61, 3272, "");
    }

    /// A poster that queued something once has an account, and is paid there.
    function test_the_record_names_the_posters_account() public {
        _drawFor(1);
        vm.fee(0);
        vm.prank(even);
        inbox.enqueue(hex"0300", 1000);
        assertEq(inbox.accountOf(even), 4);
        _post(66, 3);
        assertEq(records[66].poster, 4);
        _goto(68 * 30);
        assertEq(inbox.batch(66, 0, _record(66)).account, 4);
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

    function test_blobs_and_slots_agree() public {
        _drawFor(1);
        _goto(60 * 30 + 1);
        vm.startPrank(even);
        uint256[4] memory slots = [uint256(0), 1024, 2049, 3273];
        uint256[4] memory blobs = [uint256(1), 2, 2, 4];
        for (uint256 i = 0; i < 4; ++i) {
            vm.blobhashes(_blobs(1, blobs[i]));
            vm.expectRevert(KnomosisInbox.WrongBlobs.selector);
            inbox.post(60, slots[i]);
        }
        inbox.post(60, 3272);
        assertEq(inbox.slots(60), 3272);
    }

    // --------------------------------------------------------------- Drawing

    /// One block of a period draws for the next, whoever shows it and when.
    function test_a_fixed_block_draws() public {
        bytes memory header = _headerOf(start + 300, uint256(6) << 200 | 4);
        _goto(300);
        vm.expectRevert(L1Header.WrongHeader.selector);
        inbox.draw(header);
        _goto(301);
        _headerOf(start + 300, uint256(6) << 200 | 4);
        // The proposer of the block that draws has no say.
        vm.prevrandao(uint256(5));
        vm.expectEmit(address(inbox));
        emit KnomosisInbox.Drawn(1, 4);
        inbox.draw(header);
        assertEq(inbox.drawOf(1), 4, "the low 168 bits");
        assertEq(inbox.drawOf(0), 0);
        vm.expectRevert(KnomosisInbox.NothingToDraw.selector);
        inbox.draw(header);
        _goto(60 * 30 + 1);
        _postNow(60, 1);
        assertEq(inbox.drawOf(2), 0, "a posting draws nothing");
        _goto(2 * PERIOD - 1);
        _drawNow(inbox, uint256(1) << 168);
        assertEq(inbox.drawOf(2), 1, "0 would mean no draw");
    }

    function test_no_other_block_draws() public {
        bytes memory before = _headerOf(start + 299, 4);
        bytes memory behind = _headerOf(start + 301, 4);
        _goto(1000);
        vm.expectRevert(L1Header.WrongHeader.selector);
        inbox.draw(before);
        vm.expectRevert(L1Header.WrongHeader.selector);
        inbox.draw(behind);
        bytes memory right = _headerOf(start + 300, 4);
        right[right.length - 20] ^= 0x01;
        vm.expectRevert(L1Header.WrongHeader.selector);
        inbox.draw(right);
        // The next period has a block of its own.
        _headerOf(start + 300, 4);
        _goto(PERIOD + 200);
        vm.expectRevert(L1Header.WrongHeader.selector);
        inbox.draw(_headerOf(start + 300, 4));
        assertEq(inbox.drawOf(1), 0, "too late for this period");
    }

    /// A header as a node made it: anvil's, under the rules of Glamsterdam.
    function test_a_nodes_header() public {
        bytes memory header = vm.parseBytes(vm.readFile("test/CrossCheck/fixtures/l1_header.txt"));
        _goto(301);
        _l1Has(start + 300, keccak256(header));
        inbox.draw(header);
        assertEq(
            inbox.drawOf(1),
            uint168(uint256(0x8f7c24233b70993498b6e6db55d03842a31793deadb8355d5f906080dd680db5))
        );
    }

    /// Items of any length before the randomness.
    function testFuzz_the_randomness_of_any_header(uint256 random, uint64 number, uint8 extra)
        public
    {
        bytes memory hash = abi.encodePacked(bytes1(0xa0), keccak256(abi.encode(random)));
        bytes memory body = bytes.concat(
            hash, hash, hex"94", bytes20(address(7)), hash, hash, hash, hex"b90100", new bytes(256)
        );
        body = bytes.concat(
            body, hex"80", _item(number), _item(60_000_000), _item(random % 128), _item(number / 7)
        );
        extra %= 33;
        body = bytes.concat(body, bytes1(0x80 + extra), new bytes(extra), hex"a0", bytes32(random));
        bytes memory header =
            bytes.concat(hex"f9", bytes2(uint16(body.length + 9)), body, hex"88", new bytes(8));
        _goto(301);
        _l1Has(start + 300, keccak256(header));
        inbox.draw(header);
        uint168 low = uint168(random);
        assertEq(inbox.drawOf(1), low == 0 ? 1 : low);
    }

    /// A number in RLP.
    function _item(uint256 n) internal pure returns (bytes memory) {
        if (n != 0 && n < 128) return abi.encodePacked(uint8(n));
        uint256 length = 0;
        while (n >> (8 * length) != 0) ++length;
        bytes memory out = new bytes(length);
        for (uint256 i = 0; i < length; ++i) {
            out[length - 1 - i] = bytes1(uint8(n >> (8 * i)));
        }
        return bytes.concat(bytes1(uint8(0x80 + length)), out);
    }

    /// Nothing is written for a period 128 after the marker, and a settled one
    /// goes 176 after it.
    function test_no_draw_into_an_unsettled_periods_place() public {
        _drawFor(127);
        _goto(127 * PERIOD + 301);
        bytes memory header = _headerOf(start + 127 * PERIOD + 300, 2);
        vm.expectRevert(KnomosisInbox.NothingToDraw.selector);
        inbox.draw(header);
        _settleEmpty(1);
        _drawFor(128);
        assertEq(inbox.drawOf(128), 2);
        assertFalse(inbox.hasBatch(0), "kept for 48 periods after it settled");
        _settleAndDraw(176);
        assertEq(inbox.drawOf(176), 2);
        vm.expectRevert(KnomosisInbox.Gone.selector);
        inbox.hasBatch(0);
    }

    // -------------------------------------------------------------- The ring

    function test_an_old_posting_never_passes_for_a_new_one() public {
        _drawFor(1);
        _post(60, 37);
        _claimAndSettle(1, 1);
        _settleAndDraw(177);
        uint256 later = 177 * 60;

        // One lap on nothing was posted yet, and the old one is still there.
        assertEq(inbox.slots(later), 0);
        assertFalse(inbox.hasBatch(177));
        assertEq(inbox.slots(60), 37);
        _goto((later + 1) * 30 + 25);
        _assertBatch(inbox.batch(later, 0, _record(60)), 0, 0, 3272);

        _post(later, 1);
        assertEq(inbox.slots(later), 1);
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
        _settleAndDraw(177);
        _goto(177 * PERIOD + 1);
        vm.blobhashes(_blobs(2, 1));
        vm.startStateDiffRecording();
        vm.prank(even);
        inbox.post(177 * 60, 1);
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
        assertEq(writes, 3, "the posting, twice, and its period");
    }

    // ------------------------------------------------- With the claim chain

    /// The poster is one claimant among others: it needs a bond and it waits.
    function test_the_poster_claims_like_anybody() public {
        _drawFor(1);
        _post(60, 1);
        _goto(2 * PERIOD + 30);
        vm.blobhashes(_blobs(3, 1));
        uint256 last = vm.getBlockNumber() - 1;
        // forge-lint: disable-next-line(environment-read-across-mutation)
        bytes32 named = blockhash(last);
        vm.prank(even);
        vm.expectRevert(KnomosisClaimChain.NotYourBond.selector);
        chain.claim(0, 1, bytes32(uint256(2) << 248 | 77), last, named, true);
        _claimAndSettle(1, 1);
        assertEq(chain.marker(), 2);
    }

    function test_no_blobs_while_the_oldest_period_is_too_old() public {
        _drawFor(1);
        _post(60, 1);
        _settleEmpty(1);
        // The turn that opens nine days after period 1 still takes blobs.
        uint256 turn = (PERIOD + 9 * DAY) / 30;
        _drawFor(turn * 30 / PERIOD);
        _post(turn, 1);
        _goto((turn + 1) * 30 + 1);
        vm.blobhashes(_blobs(1, 1));
        vm.prank(odd);
        vm.expectRevert(KnomosisInbox.Paused.selector);
        inbox.post(turn + 1, 1);
    }

    // --------------------------------------------------------- Posting again

    /// A period with postings of 3, 1 and 2 blobs, in turns 60, 70 and 119.
    function _threePostings() internal returns (bytes32[] memory all) {
        _drawFor(1);
        _post(60, 2049);
        _post(70, 70);
        _post(119, 2048);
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
        inbox.repost(1, false, new KnomosisInbox.Relay[](0), _shown(60, 70, 119));
        _goto(11 * DAY);
        inbox.repost(1, false, new KnomosisInbox.Relay[](0), _shown(60, 70, 119));
        assertEq(inbox.reposted(1), 11 * DAY);
    }

    /// In pieces, cut inside a turn's blobs, with somebody else in between.
    /// The new time counts from the first piece.
    function test_posting_a_period_again_in_pieces() public {
        bytes32[] memory all = _threePostings();
        _goto(11 * DAY);
        vm.startPrank(even);
        vm.blobhashes(_some(all, 0, 2));
        inbox.repost(1, false, new KnomosisInbox.Relay[](0), _shown(60, 0, 0));
        vm.stopPrank();
        vm.prank(odd);
        inbox.repost(1, false, new KnomosisInbox.Relay[](0), _shown(60, 0, 0));
        _goto(11 * DAY + 5);
        vm.startPrank(even);
        vm.blobhashes(_some(all, 2, 5));
        inbox.repost(1, false, new KnomosisInbox.Relay[](0), _shown(60, 70, 119));
        assertEq(inbox.reposted(1), 0, "one is missing");
        vm.blobhashes(_some(all, 5, 6));
        inbox.repost(1, false, new KnomosisInbox.Relay[](0), _shown(119, 0, 0));
        assertEq(inbox.reposted(1), 11 * DAY);
        vm.stopPrank();

        // The other's round is older than what a later one would give, and a
        // fresh start forgets it.
        _goto(12 * DAY);
        vm.blobhashes(all);
        vm.prank(odd);
        inbox.repost(1, true, new KnomosisInbox.Relay[](0), _shown(60, 70, 119));
        assertEq(inbox.reposted(1), 12 * DAY);
    }

    function test_posting_again_takes_the_same_blobs_in_order() public {
        bytes32[] memory all = _threePostings();
        _goto(11 * DAY);
        vm.blobhashes(_some(all, 1, 3));
        vm.expectRevert(KnomosisInbox.WrongBlobs.selector);
        inbox.repost(1, false, new KnomosisInbox.Relay[](0), _shown(60, 0, 0));
        vm.blobhashes(all);
        vm.expectRevert(KnomosisInbox.WrongRecord.selector);
        inbox.repost(1, false, new KnomosisInbox.Relay[](0), _shown(60, 119, 70));
        vm.blobhashes(new bytes32[](0));
        vm.expectRevert(KnomosisInbox.WrongBlobs.selector);
        inbox.repost(1, false, new KnomosisInbox.Relay[](0), _shown(60, 70, 119));
        // A blob too many is one L1 did not record.
        bytes32[] memory more = new bytes32[](7);
        for (uint256 i = 0; i < 7; ++i) {
            more[i] = i < 6 ? all[i] : all[0];
        }
        vm.blobhashes(more);
        vm.expectRevert(KnomosisInbox.WrongBlobs.selector);
        inbox.repost(1, false, new KnomosisInbox.Relay[](0), _shown(60, 70, 119));
    }

    function test_a_settled_period_needs_no_blobs() public {
        _threePostings();
        _claimAndSettle(1, 512);
        vm.expectRevert(KnomosisInbox.NotNeeded.selector);
        inbox.repost(1, false, new KnomosisInbox.Relay[](0), _shown(60, 70, 119));
    }
}
