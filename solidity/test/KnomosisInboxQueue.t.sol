// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Vm} from "forge-std/Vm.sol";

import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {IKnomosisInbox} from "src/interfaces/IKnomosisInbox.sol";
import {InboxTestBase} from "./utils/InboxTestBase.sol";

/// @notice A wallet that calls once two of its three owners agree.
contract TwoOfThree {
    mapping(address => bool) internal _owner;
    mapping(bytes32 call => mapping(address => bool)) internal _agreed;
    mapping(bytes32 call => uint256) internal _count;

    error NotOwner();
    error AgreedAlready();

    constructor(address a, address b, address c) {
        _owner[a] = _owner[b] = _owner[c] = true;
    }

    receive() external payable {}

    function agree(address target, uint256 value, bytes calldata data) external {
        if (!_owner[msg.sender]) revert NotOwner();
        bytes32 id = keccak256(abi.encode(target, value, data));
        if (_agreed[id][msg.sender]) revert AgreedAlready();
        _agreed[id][msg.sender] = true;
        if (++_count[id] == 2) {
            (bool ok,) = target.call{value: value}(data);
            require(ok);
        }
    }
}

/// @notice Queues an action and takes no change back.
contract TakesNothing {
    function enqueue(KnomosisInbox inbox) external payable {
        inbox.enqueue{value: msg.value}(hex"0301", type(uint256).max);
    }
}

/// @title KnomosisInboxQueueTest
/// @notice The queue of `KnomosisInbox`: what it costs, whom an entry acts
///         for, and that no holder of a turn has a say in it.  Its places are
///         held to Lean's in `CrossCheck/InboxQueue.t.sol`.
contract KnomosisInboxQueueTest is InboxTestBase {
    uint256 internal constant ANY = type(uint256).max;

    address internal ann = makeAddr("ann");
    address internal ben = makeAddr("ben");

    function _action(uint256 slots) internal pure returns (bytes memory) {
        return new bytes(slots * 123);
    }

    /// Queue an action, paying what it costs, and give back its record.
    function _enqueue(address who, bytes memory action)
        internal
        returns (KnomosisInbox.Entry memory entry)
    {
        (,, uint256 fee) = inbox.quote((action.length + 122) / 123, block.basefee);
        vm.deal(who, fee);
        vm.recordLogs();
        vm.prank(who);
        inbox.enqueue{value: fee}(action, ANY);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        for (uint256 i = 0; i < logs.length; ++i) {
            if (logs[i].topics[0] != KnomosisInbox.Queued.selector) continue;
            bytes memory logged;
            (entry, logged) = abi.decode(logs[i].data, (KnomosisInbox.Entry, bytes));
            assertEq(uint256(logs[i].topics[1]), entry.turn);
            assertEq(uint256(logs[i].topics[2]), entry.account);
            assertEq(logged, action, "anybody can replay it");
            assertEq(entry.content, keccak256(action));
        }
        assertEq(who.balance, 0);
    }

    function _assertQueued(KnomosisInbox.Entry memory e) internal view {
        IKnomosisInbox.Batch memory b = inbox.batch(e.turn, e.first, abi.encode(e));
        assertFalse(b.posted);
        assertEq(b.content, e.content);
        assertEq(b.account, e.account);
        assertEq(b.first, e.first);
        assertEq(b.end, e.first + e.slots);
    }

    // -------------------------------------------------- No holder has a say

    /// Turn 63 is posted by nobody, turn 64 with other actions only.
    function test_a_silent_or_unwilling_holder_keeps_nothing_out() public {
        _drawFor(1);
        _goto(60 * 30);
        KnomosisInbox.Entry memory a = _enqueue(ann, _action(3));
        KnomosisInbox.Entry memory b = _enqueue(ben, _action(8));
        _goto(61 * 30);
        KnomosisInbox.Entry memory c = _enqueue(ann, _action(10));
        assertEq(a.turn, 63);
        assertEq(b.first, 3);
        assertEq(c.turn, 64);
        _post(64, 32);

        _goto(66 * 30);
        assertEq(inbox.slots(63), 12);
        _assertQueued(a);
        _assertQueued(b);
        // Slots up to the segment's end are empty, and so is the holder's part.
        IKnomosisInbox.Batch memory gap = inbox.batch(63, 11, "");
        assertEq(gap.content, 0);
        assertEq(gap.first, 11);
        assertEq(gap.end, 12);
        IKnomosisInbox.Batch memory rest = inbox.batch(63, 12, "");
        assertEq(rest.content, 0);
        assertEq(rest.end, 3272);

        assertEq(inbox.slots(64), 12 + 32);
        _assertQueued(c);
        assertEq(records[64].first, 12);
        IKnomosisInbox.Batch memory posted = inbox.batch(64, 12, _record(64));
        assertEq(posted.content, records[64].blobs[0]);
        assertEq(posted.first, 12);
        assertEq(posted.end, 44);
    }

    /// The turn's limit counts the queue's range.
    function test_a_posting_leaves_the_queue_its_range() public {
        _drawFor(1);
        _goto(60 * 30);
        for (uint256 i = 0; i < 11; ++i) {
            _enqueue(ann, _action(i == 10 ? 4 : 10));
        }
        _goto(63 * 30 + 1);
        vm.blobhashes(_blobs(1, 4));
        vm.startPrank(odd);
        vm.expectRevert(KnomosisInbox.WrongBlobs.selector);
        inbox.post(63, 3169);
        inbox.post(63, 3168);
        vm.stopPrank();
        assertEq(inbox.slots(63), 3272);
    }

    /// Lean's `forced_included`, for a flood that somebody pays for.
    function test_a_flood_delays_an_entry_by_the_turns_it_fills() public {
        uint256 backlog = 0;
        for (uint256 i = 0; i < 200; ++i) {
            uint256 slots = 1 + uint256(keccak256(abi.encode(i))) % 10;
            _enqueue(ann, _action(slots));
            backlog += slots;
        }
        KnomosisInbox.Entry memory e = _enqueue(ben, _action(1));
        // Every turn before the entry's has more than 104 - 10 slots taken.
        assertLe(e.turn - 3, backlog / 95 + 1);
        assertGt(e.turn, 3);
    }

    /// Queue entries go on while turns take no blobs, nine days late.
    function test_the_queue_goes_on_while_postings_pause() public {
        _drawFor(1);
        _post(60, 1);
        uint256 turn = (2 * PERIOD + 9 * DAY) / 30 + 1;
        _goto(turn * 30);
        assertTrue(chain.paused(turn));
        KnomosisInbox.Entry memory e = _enqueue(ann, _action(1));
        _goto((e.turn + 1) * 30 + 25);
        _assertQueued(e);
    }

    // ---------------------------------------------------- Whose account it is

    function test_an_address_has_one_account_and_nobody_elses() public {
        assertEq(inbox.accountOf(ann), 0);
        vm.expectEmit(address(inbox));
        emit KnomosisInbox.AccountGiven(ann, 4);
        assertEq(_enqueue(ann, _action(1)).account, 4);
        // The same bytes from another caller act for the other.
        assertEq(_enqueue(ben, _action(1)).account, 5);
        assertEq(_enqueue(ann, _action(2)).account, 4);
        assertEq(inbox.accountOf(ann), 4);
        assertEq(inbox.accountOf(ben), 5);
    }

    function test_nobody_shows_an_entry_as_anothers() public {
        KnomosisInbox.Entry memory e = _enqueue(ann, _action(2));
        _enqueue(ben, _action(2));
        _goto((e.turn + 1) * 30 + 25);
        _assertQueued(e);
        vm.expectRevert(KnomosisInbox.WrongRecord.selector);
        inbox.batch(e.turn, 2, abi.encode(e));
        e.account = 5;
        vm.expectRevert(KnomosisInbox.WrongRecord.selector);
        inbox.batch(e.turn, 0, abi.encode(e));
        e.account = 4;
        e.content = keccak256("another action");
        vm.expectRevert(KnomosisInbox.WrongRecord.selector);
        inbox.batch(e.turn, 0, abi.encode(e));
    }

    /// A contract wallet acts on L2 when its own rule passes, without a key.
    function test_a_wallet_of_two_of_three_queues_when_two_agree() public {
        address cat = makeAddr("cat");
        TwoOfThree wallet = new TwoOfThree(ann, ben, cat);
        (,, uint256 fee) = inbox.quote(1, block.basefee);
        vm.deal(address(wallet), fee);
        bytes memory data = abi.encodeCall(KnomosisInbox.enqueue, (hex"0301", ANY));
        vm.prank(ann);
        wallet.agree(address(inbox), fee, data);
        assertEq(inbox.accountOf(address(wallet)), 0, "one is not enough");
        vm.prank(ann);
        vm.expectRevert(TwoOfThree.AgreedAlready.selector);
        wallet.agree(address(inbox), fee, data);
        // What an owner queues alone is the owner's.
        assertEq(_enqueue(ann, hex"0301").account, 4);
        vm.expectEmit(true, true, false, false, address(inbox));
        KnomosisInbox.Entry memory any;
        emit KnomosisInbox.Queued(3, 5, any, "");
        vm.prank(cat);
        wallet.agree(address(inbox), fee, data);
        assertEq(inbox.accountOf(address(wallet)), 5);
    }

    // ------------------------------------------------------- What is refused

    function test_an_action_has_at_least_one_slot_and_at_most_ten() public {
        vm.fee(0);
        vm.expectRevert(KnomosisInbox.WrongSize.selector);
        inbox.enqueue("", ANY);
        vm.expectRevert(KnomosisInbox.WrongSize.selector);
        inbox.enqueue(new bytes(1231), ANY);
        inbox.enqueue(new bytes(1230), ANY);
        inbox.enqueue(new bytes(1), ANY);
        assertEq(inbox.slots(3), 12);
    }

    function test_a_call_that_is_refused_changes_nothing() public {
        vm.fee(1 gwei);
        (uint256 turn,, uint256 fee) = inbox.quote(1, block.basefee);
        vm.deal(ann, 1 ether);
        vm.startPrank(ann);
        vm.expectRevert(KnomosisInbox.NoPlace.selector);
        inbox.enqueue{value: fee}(hex"0301", turn - 1);
        vm.expectRevert(abi.encodeWithSelector(KnomosisInbox.FeeTooLow.selector, fee));
        inbox.enqueue{value: fee - 1}(hex"0301", turn);
        assertEq(inbox.accountOf(ann), 0);
        assertEq(inbox.slots(turn), 0);
        assertFalse(inbox.hasBatch(0));
        inbox.enqueue{value: fee}(hex"0301", turn);
        vm.stopPrank();
        assertTrue(inbox.hasBatch(0));
    }

    /// Settling is what frees the ring, for entries as for draws.  An entry
    /// may draw for the period after it, so that one's place must be free too.
    function test_no_entry_into_an_unsettled_periods_place() public {
        _enqueue(ann, _action(1));
        _goto(127 * PERIOD - 3 * 30 + 1);
        vm.expectRevert(KnomosisInbox.NoPlace.selector);
        inbox.quote(1, block.basefee);
        _goto(127 * PERIOD - 3 * 30 - 4);
        assertEq(_enqueue(ann, _action(1)).turn, 127 * 60 - 1);
        assertEq(inbox.drawOf(127), 2, "the entry drew");
        assertTrue(inbox.hasBatch(0), "and period 0 is still there");
    }

    /// Nobody settled for so long that the next draw would take the marker's
    /// place.  An entry that did it would stop the chain for good.
    function test_an_entry_never_draws_over_the_period_at_the_marker() public {
        _goto(127 * PERIOD);
        vm.expectRevert(KnomosisInbox.NoPlace.selector);
        inbox.enqueue(_action(1), ANY);
        chain.settleEmpty();
        vm.fee(0);
        _enqueue(ann, _action(1));
        assertEq(inbox.drawOf(128), 2);
        assertFalse(inbox.hasBatch(1));
    }

    // --------------------------------------------------------- What it costs

    function test_what_is_too_much_goes_back_and_the_fee_stays() public {
        vm.fee(3 gwei);
        vm.deal(ann, 1 ether);
        vm.prank(ann);
        inbox.enqueue{value: 1 ether}(_action(2), ANY);
        assertEq(address(inbox).balance, 2 * 20_000 * 3 gwei);
        assertEq(ann.balance, 1 ether - 2 * 20_000 * 3 gwei);

        TakesNothing contract_ = new TakesNothing();
        vm.deal(ann, 1 ether);
        vm.startPrank(ann);
        vm.expectRevert(KnomosisInbox.TransferFailed.selector);
        contract_.enqueue{value: 1 ether}(inbox);
        contract_.enqueue{value: 20_000 * 3 gwei}(inbox);
        vm.stopPrank();
    }

    /// A backlog makes a place dearer, and what goes to the pot stays the same.
    function test_half_of_the_floor_is_for_those_who_claim() public {
        vm.fee(3 gwei);
        vm.deal(ann, 1 ether);
        vm.startPrank(ann);
        inbox.enqueue{value: 0.1 ether}(_action(2), ANY);
        assertEq(inbox.pot(), 2 * 10_000 * 3);
        for (uint256 i = 0; i < 20; ++i) inbox.enqueue{value: 0.1 ether}(_action(10), ANY);
        assertEq(inbox.pot(), 202 * 10_000 * 3);
        assertGt(address(inbox).balance, 202 * 20_000 * 3 gwei);
        vm.expectRevert(KnomosisInbox.NotTheChain.selector);
        inbox.payFromPot(ann, 1);
        vm.stopPrank();

        address who = address(0xCA501);
        vm.startPrank(address(chain));
        inbox.payFromPot(who, 60_000);
        assertEq(who.balance, 60_000 gwei);
        inbox.payFromPot(who, type(uint256).max);
        assertEq(who.balance, 202 * 30_000 * 1 gwei, "no more than there is");
        assertEq(inbox.pot(), 0);
        vm.expectRevert(KnomosisInbox.TransferFailed.selector);
        inbox.payFromPot(address(this), 0);
        vm.stopPrank();
    }

    /// The table of `blob_da_design.md` §7.3: at 1 gwei a slot costs 3.2, 10.5,
    /// 111 and 1,173 times the floor behind 10, 20, 40 and 60 turns.
    function test_the_price_grows_an_eighth_for_every_turn_of_backlog() public {
        vm.fee(1 gwei);
        uint256 floor = 20_000 gwei;
        uint256 paid = 0;
        for (uint256 turns = 0; turns < 58; ++turns) {
            (uint256 turn, uint256 first, uint256 fee) = inbox.quote(1, block.basefee);
            assertEq(turn, 3 + turns);
            assertEq(first, 0);
            paid += fee;
            if (turns == 0) assertEq(fee, floor);
            if (turns == 10) assertApproxEqRel(fee, floor * 325 / 100, 0.01e18);
            if (turns == 20) assertApproxEqRel(fee, floor * 1055 / 100, 0.01e18);
            if (turns == 40) assertApproxEqRel(fee, floor * 11_120 / 100, 0.01e18);
            for (uint256 i = 0; i < 10; ++i) {
                _enqueue(ann, _action(10));
            }
            _enqueue(ann, _action(4));
        }
        // Turn 61 is past the horizon.
        vm.expectRevert(KnomosisInbox.NoPlace.selector);
        inbox.quote(1, block.basefee);
        assertGt(address(inbox).balance, 100 * paid);
    }

    // ------------------------------------------------- With the claim chain

    /// A period with nothing but entries is not empty, and to claim it late
    /// takes no blob.
    function test_a_period_of_entries_is_claimed_like_any_other() public {
        _enqueue(ann, _action(1));
        _goto(PERIOD + 25);
        vm.expectRevert(KnomosisClaimChain.CannotSettle.selector);
        chain.settleEmpty();
        _goto(12 * DAY);
        vm.blobhashes(_blobs(1, 1));
        vm.expectRevert(KnomosisInbox.WrongBlobs.selector);
        inbox.repost(0, false, new KnomosisInbox.Relay[](0), new KnomosisInbox.Posting[](0));
        vm.blobhashes(new bytes32[](0));
        inbox.repost(0, false, new KnomosisInbox.Relay[](0), new KnomosisInbox.Posting[](0));
        assertEq(inbox.reposted(0), 12 * DAY);
    }

    /// The first inbox transaction of a period draws for the next.
    function test_an_entry_draws() public {
        vm.prevrandao(uint256(4));
        _enqueue(ann, _action(1));
        assertEq(inbox.drawOf(1), 4);
        vm.prevrandao(uint256(6));
        _enqueue(ann, _action(1));
        assertEq(inbox.drawOf(1), 4);
    }

    /// An entry one lap old never passes for one of the turn that has its
    /// place now.
    function test_an_old_entry_never_passes_for_a_new_one() public {
        _drawFor(1);
        _goto(60 * 30 + 1);
        KnomosisInbox.Entry memory old = _enqueue(ann, _action(2));
        _post(119, 1);
        _claimAndSettle(1, 1);
        _settleAndDraw(129);
        uint256 later = old.turn + 128 * 60;
        assertEq(inbox.slots(later), 0);
        _goto(129 * PERIOD + 1);
        KnomosisInbox.Entry memory e = _enqueue(ben, _action(3));
        assertEq(e.turn, later);
        vm.expectRevert(KnomosisInbox.Gone.selector);
        inbox.slots(old.turn);
        _goto((later + 1) * 30 + 25);
        _assertQueued(e);
        vm.expectRevert(KnomosisInbox.WrongRecord.selector);
        inbox.batch(later, 0, abi.encode(old));
    }
}
