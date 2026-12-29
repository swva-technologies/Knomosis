// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Vm} from "forge-std/Vm.sol";

import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {IKnomosisInbox} from "src/interfaces/IKnomosisInbox.sol";
import {InboxTestBase} from "./utils/InboxTestBase.sol";

/// @title KnomosisInboxRelayTest
/// @notice Users' signed actions get onto the list whoever holds the turns:
///         anybody relays a blob of them, for a fee.  The numbers of places
///         and fees are those of `LegalKernel.Test.Runtime.ActionList`.
contract KnomosisInboxRelayTest is InboxTestBase {
    address internal rick = makeAddr("rick");

    function setUp() public override {
        super.setUp();
        vm.fee(1 gwei);
        vm.deal(rick, 1000 ether);
    }

    /// Relay a blob of so many slots with exactly its fee.
    function _relay(uint256 seed, uint256 slots) internal returns (KnomosisInbox.Relay memory r) {
        (,, uint256 fee) = inbox.relayQuote(slots, block.basefee);
        vm.blobhashes(_blobs(seed, 1));
        vm.recordLogs();
        vm.prank(rick);
        inbox.relay{value: fee}(slots, type(uint256).max);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        // The call may draw for the next period first.
        Vm.Log memory log = logs[logs.length - 1];
        assertEq(log.topics[0], KnomosisInbox.Relayed.selector);
        r = abi.decode(log.data, (KnomosisInbox.Relay));
        assertEq(uint256(log.topics[1]), r.turn);
        assertEq(r.placeFee, fee);
    }

    function _assertPlace(KnomosisInbox.Relay memory r, uint256 turn, uint256 first) internal pure {
        assertEq(r.turn, turn, "turn");
        assertEq(r.first, first, "first");
    }

    function _relays(KnomosisInbox.Relay memory a)
        internal
        pure
        returns (KnomosisInbox.Relay[] memory out)
    {
        out = new KnomosisInbox.Relay[](1);
        out[0] = a;
    }

    // ----------------------------------------------------- Places and fees

    function test_batches_take_whole_segments_in_line() public {
        _goto(3532);
        _assertPlace(_relay(1, 9), 120, 0);
        _assertPlace(_relay(2, 1), 120, 12);
        _assertPlace(_relay(3, 1008), 120, 16);
        _assertPlace(_relay(4, 1), 121, 0);
        assertEq(inbox.slots(120), 1024);
        assertEq(inbox.slots(121), 4);
        assertTrue(inbox.hasBatch(2));
    }

    function test_a_place_costs_an_eighth_more_for_every_turn_of_waiting() public {
        _goto(3532);
        assertEq(_relay(1, 9).placeFee, 12 * 2000 gwei, "three segments");
        assertEq(_relay(2, 1008).placeFee, 1008 * 2000 gwei);
        assertEq(_relay(3, 9).placeFee, 12 * 2250 gwei, "a turn later");
        // The same number of blocks later nobody waits any more.
        _goto(3532 + 60);
        assertEq(_relay(4, 9).placeFee, 12 * 2000 gwei);
    }

    function test_what_the_call_brings_above_the_fee_goes_back() public {
        vm.blobhashes(_blobs(1, 1));
        vm.prank(rick);
        inbox.relay{value: 1 ether}(9, 1000);
        assertEq(address(inbox).balance, 12 * 2000 gwei);
        assertEq(rick.balance, 1000 ether - 12 * 2000 gwei);
    }

    function test_the_record_has_the_blocks_fees_and_the_relayers_account() public {
        vm.fee(9 gwei);
        vm.blobBaseFee(3 gwei);
        KnomosisInbox.Relay memory r = _relay(1, 9);
        assertEq(r.relayer, 0, "an address without an account");
        assertEq(r.slots, 9);
        assertEq(r.blob, _blobs(1, 1)[0]);
        assertEq(r.baseFee, 9 gwei);
        assertEq(r.blobBaseFee, block.blobbasefee);
        vm.prank(rick);
        inbox.enqueue{value: 1 ether}(hex"0300", 1000);
        assertEq(_relay(2, 9).relayer, inbox.accountOf(rick));
    }

    // ------------------------------------------------------------ Refusals

    function test_one_blob_with_at_most_its_slots() public {
        vm.startPrank(rick);
        uint256[4] memory slots = [uint256(0), 1025, 1, 1];
        uint256[4] memory blobs = [uint256(1), 1, 0, 2];
        for (uint256 i = 0; i < 4; ++i) {
            vm.blobhashes(_blobs(1, blobs[i]));
            vm.expectRevert(KnomosisInbox.WrongBlobs.selector);
            inbox.relay{value: 1 ether}(slots[i], 1000);
        }
    }

    function test_a_caller_names_its_last_turn_and_pays() public {
        _goto(3532);
        vm.blobhashes(_blobs(1, 1));
        vm.startPrank(rick);
        vm.expectRevert(KnomosisInbox.NoPlace.selector);
        inbox.relay{value: 1 ether}(8, 119);
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisInbox.FeeTooLow.selector, uint256(16_000 gwei))
        );
        inbox.relay{value: 16_000 gwei - 1}(8, 120);
        inbox.relay{value: 16_000 gwei}(8, 120);
    }

    function test_no_place_more_than_sixty_turns_ahead() public {
        vm.fee(0);
        for (uint256 i = 0; i < 58; ++i) {
            _relay(i, 1024);
        }
        vm.blobhashes(_blobs(1, 1));
        vm.prank(rick);
        vm.expectRevert(KnomosisInbox.NoPlace.selector);
        inbox.relay(1, 1000);
    }

    function test_no_blobs_while_the_oldest_period_is_too_old() public {
        _drawFor(1);
        _post(60, 1);
        _settleEmpty(1);
        uint256 turn = (PERIOD + 9 * DAY) / 30;
        _goto((turn - 3) * 30);
        _assertPlace(_relay(1, 1), turn, 0);
        _goto((turn - 2) * 30);
        vm.blobhashes(_blobs(1, 1));
        vm.prank(rick);
        vm.expectRevert(KnomosisInbox.Paused.selector);
        inbox.relay{value: 1 ether}(1, type(uint256).max);
    }

    // --------------------------------------------------------- What it reads

    /// A turn with all four parts, and one whose holder is silent.
    function test_relayed_batches_run_behind_the_entries_whoever_posts() public {
        _goto(30 * 30);
        vm.prank(rick);
        inbox.enqueue{value: 1 ether}(hex"0300", 1000);
        KnomosisInbox.Relay memory a = _relay(1, 9);
        KnomosisInbox.Relay memory b = _relay(2, 1);
        assertEq(a.turn, 33);
        _goto(35 * 30);
        assertEq(inbox.slots(33), 20);
        bytes memory record = abi.encode(a);
        _assertBatch(inbox.batch(33, 4, record), a.blob, 4, 13);
        _assertBatch(inbox.batch(33, 12, record), a.blob, 4, 13);
        _assertBatch(inbox.batch(33, 13, record), 0, 13, 16);
        _assertBatch(inbox.batch(33, 15, record), 0, 13, 16);
        _assertBatch(inbox.batch(33, 16, abi.encode(b)), b.blob, 16, 17);
        _assertBatch(inbox.batch(33, 20, ""), 0, 20, 3272);

        IKnomosisInbox.Batch memory got = inbox.batch(33, 4, record);
        assertTrue(got.relayed);
        assertEq(got.sharing, 9);
        assertEq(got.account, 4);
        assertEq(got.baseFee, a.baseFee);
        assertEq(got.blobBaseFee, a.blobBaseFee);
        assertEq(got.placeFee, a.placeFee);
        got = inbox.batch(33, 13, record);
        assertFalse(got.relayed);
        assertEq(got.sharing, 0);

        // The holder's own come last, in what is left.
        _drawFor(2);
        _goto(3535);
        KnomosisInbox.Relay memory c = _relay(3, 1024);
        _goto(c.turn * 30 + 1);
        vm.blobhashes(_blobs(1, 3));
        vm.prank(even);
        vm.expectRevert(KnomosisInbox.WrongBlobs.selector);
        inbox.post(c.turn, 3272 - 1024 + 1);
        _postNow(c.turn, 3);
        _goto((c.turn + 2) * 30);
        _assertBatch(inbox.batch(c.turn, 1023, abi.encode(c)), c.blob, 0, 1024);
        _assertBatch(
            inbox.batch(c.turn, 1024, _record(c.turn)), records[c.turn].blobs[0], 1024, 1027
        );
    }

    function test_only_the_true_record_opens_a_batch() public {
        KnomosisInbox.Relay memory a = _relay(1, 9);
        KnomosisInbox.Relay memory b = _relay(2, 1);
        _goto((a.turn + 2) * 30);
        vm.expectRevert(KnomosisInbox.WrongRecord.selector);
        inbox.batch(a.turn, 0, abi.encode(b));
        vm.expectRevert(KnomosisInbox.WrongRecord.selector);
        inbox.batch(a.turn, 12, abi.encode(a));
        --a.placeFee;
        vm.expectRevert(KnomosisInbox.WrongRecord.selector);
        inbox.batch(a.turn, 0, abi.encode(a));
    }

    // --------------------------------------------------------- Posting again

    /// A turn's relayed blobs come before its holder's, and one that nobody
    /// serves keeps the period from counting as posted again.
    function test_a_periods_relayed_blobs_are_posted_again_too() public {
        _drawFor(1);
        _goto(60 * 30 - 64);
        KnomosisInbox.Relay memory a = _relay(8, 9);
        assertEq(a.turn, 60);
        _post(60, 2);
        KnomosisInbox.Posting[] memory posts = new KnomosisInbox.Posting[](1);
        posts[0] = records[60];
        bytes32[] memory both = new bytes32[](2);
        (both[0], both[1]) = (a.blob, posts[0].blobs[0]);

        _goto(11 * DAY);
        vm.blobhashes(posts[0].blobs);
        vm.expectRevert(KnomosisInbox.WrongBlobs.selector);
        inbox.repost(1, false, _relays(a), posts);
        // In one transaction,
        uint256 snapshot = vm.snapshotState();
        vm.blobhashes(both);
        inbox.repost(1, false, _relays(a), posts);
        assertEq(inbox.reposted(1), 11 * DAY);
        // or in two.
        vm.revertToState(snapshot);
        vm.blobhashes(_blobs(8, 1));
        inbox.repost(1, false, _relays(a), new KnomosisInbox.Posting[](0));
        assertEq(inbox.reposted(1), 0);
        _goto(11 * DAY + 5);
        vm.blobhashes(posts[0].blobs);
        inbox.repost(1, false, new KnomosisInbox.Relay[](0), posts);
        assertEq(inbox.reposted(1), 11 * DAY);
    }

    // ----------------------------------------------------------------- Gas

    /// What a batch costs does not depend on how many actions it has, so the
    /// more there are, the less each of them pays.
    function test_gas_of_a_batch() public {
        _drawFor(1);
        _relay(1, 1);
        uint256 last;
        uint256[3] memory actions = [uint256(1), 10, 100];
        for (uint256 i = 0; i < 3; ++i) {
            vm.blobhashes(_blobs(i, 1));
            vm.prank(rick);
            uint256 before = gasleft();
            inbox.relay{value: 1 ether}(2 * actions[i], 1000);
            uint256 used = before - gasleft();
            // A batch's record is a new storage slot until the ring is full,
            // and L1 takes 97,920 gas for one (EIP-8037).
            assertLt(used, 70_000 + 97_920);
            if (i > 0) assertApproxEqAbs(used, last, 5000);
            last = used;
        }
    }
}
