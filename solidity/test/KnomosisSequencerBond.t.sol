// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;


import {Vm} from "forge-std/Vm.sol";

import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {KnomosisSequencerBond} from "src/contracts/KnomosisSequencerBond.sol";
import {ISequencerSeats} from "src/interfaces/ISequencerSeats.sol";
import {CalldataActionSource} from "./BlobActionSource.t.sol";
import {L1Blocks} from "./utils/L1Blocks.sol";
import {OpenChain} from "./utils/OpenChain.sol";
import {RefundAssert} from "./utils/RefundAssert.sol";

/// @title KnomosisSequencerBondTest
/// @notice Seats, the turns they are drawn for, and what a broken promise
///         costs, beside the inbox that asks who may post.
contract KnomosisSequencerBondTest is RefundAssert, L1Blocks {
    uint256 internal constant BOND = 4 ether;
    uint256 internal constant PERIOD = 1800;
    uint256 internal constant TURN = 120;

    KnomosisInbox internal inbox;
    KnomosisSequencerBond internal bond;
    uint256 internal start;

    address internal alice;
    uint256 internal aliceKey;
    address internal bob;
    uint256 internal bobKey;

    /// The hash of the block that opens the turn.
    bytes32 internal constant OPENING = keccak256("opening");

    /// The record of the turn's posting, and the data it put there.
    bytes internal record;
    bytes internal data;

    function setUp() public {
        (alice, aliceKey) = makeAddrAndKey("alice");
        (bob, bobKey) = makeAddrAndKey("bob");
        vm.deal(alice, 100 ether);
        vm.deal(bob, 100 ether);
        vm.roll(5_000_000);
        start = block.number;
        address to = vm.computeCreateAddress(address(this), vm.getNonce(address(this)) + 3);
        inbox = new KnomosisInbox(new OpenChain(), ISequencerSeats(to), address(0));
        bond = new KnomosisSequencerBond(inbox, new CalldataActionSource());
        assertEq(address(bond), to);
    }

    // --------------------------------------------------------------- Helpers

    function _goto(uint256 blockNumber) internal {
        vm.roll(start + blockNumber);
    }

    function _enter(address who) internal returns (uint256) {
        vm.prank(who);
        return bond.enter{value: BOND}();
    }

    /// Alice has the one seat, and period 2 is drawn.
    function _aliceAlone() internal {
        _enter(alice);
        _goto(PERIOD + 301);
        _drawNow(inbox, 5);
        assertEq(bond.holder(TURN, inbox.drawOf(2)), alice);
    }

    /// L1 has this hash for the block that opened the turn.
    function _opened(bytes32 hash) internal {
        _l1Has(start + TURN * 30, hash);
    }

    /// Sixteen slots, each filled with its number and one.
    function _post() internal {
        for (uint256 i = 0; i < 64; ++i) {
            data = bytes.concat(data, bytes32(i / 4 + 1));
        }
        bytes32[] memory blobs = new bytes32[](1);
        blobs[0] = keccak256(data);
        _goto(TURN * 30 + 1);
        vm.blobhashes(blobs);
        vm.recordLogs();
        vm.prank(alice);
        inbox.post(TURN, 16);
        record = abi.encode(abi.decode(vm.getRecordedLogs()[0].data, (KnomosisInbox.Posting)));
        vm.blobhashes(new bytes32[](0));
    }

    /// The promise of what `_post` puts in some slots of a turn without
    /// entries.
    function _promise(uint32 first, uint32 slots)
        internal
        pure
        returns (KnomosisSequencerBond.Promise memory)
    {
        bytes memory held;
        for (uint256 i = 0; i < 4 * uint256(slots); ++i) {
            held = bytes.concat(held, bytes32(first + i / 4 + 1));
        }
        return KnomosisSequencerBond.Promise(TURN, OPENING, first, slots, keccak256(held));
    }

    function _signed(uint256 key, KnomosisSequencerBond.Promise memory p)
        internal
        view
        returns (bytes memory)
    {
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(key, bond.promiseHash(p));
        return abi.encodePacked(r, s, v);
    }

    function _closed() internal {
        _goto((TURN + 1) * 30 + 25);
        _opened(OPENING);
    }

    function _slash(KnomosisSequencerBond.Promise memory p) internal {
        bond.slash(p, _signed(aliceKey, p), record, data);
    }

    function _assertBroken(KnomosisSequencerBond.Promise memory p) internal {
        bytes memory signature = _signed(aliceKey, p);
        vm.expectEmit(address(bond));
        emit KnomosisSequencerBond.Slashed(0, alice);
        bond.slash(p, signature, record, data);
        assertEq(bond.holder(TURN, inbox.drawOf(2)), address(0));
        (,,, bool gone) = bond.seats(0);
        assertTrue(gone);
    }

    // ----------------------------------------------------------------- Seats

    function test_anybody_takes_a_seat_for_four_ether() public {
        assertEq(_enter(alice), 0);
        assertEq(_enter(bob), 1);
        assertEq(_enter(bob), 2);
        vm.expectRevert(KnomosisSequencerBond.WrongBond.selector);
        vm.prank(bob);
        bond.enter{value: BOND - 1}();
    }

    /// Ten seats are taken and given up again and again, beside one that
    /// stays.  A list that kept their places would leave most turns without a
    /// holder.
    function test_seats_that_come_and_go_leave_no_empty_places() public {
        address eve = makeAddr("eve");
        vm.deal(eve, 10 * BOND);
        uint256 alices = _enter(alice);
        uint256 period = 0;
        for (uint256 lap = 0; lap < 20; ++lap) {
            uint256[10] memory ids;
            for (uint256 i = 0; i < ids.length; ++i) ids[i] = _enter(eve);
            for (uint256 i = 0; i < ids.length; ++i) {
                vm.prank(eve);
                bond.giveUp(ids[i]);
            }
            period += 30;
            _goto(period * PERIOD);
            for (uint256 i = 0; i < ids.length; ++i) bond.release(ids[i]);
            assertEq(eve.balance, 10 * BOND);
            for (uint256 i = 0; i < 20; ++i) {
                assertEq(bond.holder((period - 28 + i) * 60 + i, i + 1), alice, "a turn without a holder");
            }
        }
        (, uint40 leaves,, bool gone) = bond.seats(alices);
        assertTrue(leaves == 0 && !gone);
    }

    function test_a_seat_bought_after_the_draw_is_not_in_it() public {
        _aliceAlone();
        uint256 draw = inbox.drawOf(2);
        for (uint256 i = 0; i < 20; ++i) {
            _enter(bob);
        }
        uint256 bobs = 0;
        for (uint256 turn = TURN; turn < TURN + 60; ++turn) {
            assertEq(bond.holder(turn, draw), alice);
            if (bond.holder(turn + 60, draw) == bob) ++bobs;
        }
        assertGt(bobs, 40);
    }

    function test_an_owner_says_where_its_node_is() public {
        vm.prank(alice);
        bond.announce("192.0.2.1:7656");
        assertEq(bond.nodes(alice), "192.0.2.1:7656");
        assertEq(bond.nodes(address(this)), "");
        vm.prank(alice);
        bond.announce("");
        assertEq(bond.nodes(alice), "");
    }

    function test_only_the_holder_posts() public {
        _aliceAlone();
        _enter(bob);
        _goto(TURN * 30 + 1);
        vm.expectRevert(KnomosisInbox.NotHolder.selector);
        vm.prank(bob);
        inbox.post(TURN, 1);
        _post();
        assertEq(inbox.slots(TURN), 16);
    }

    function test_without_seats_the_queue_still_runs() public {
        _goto(PERIOD + 301);
        _drawNow(inbox, 5);
        assertEq(bond.holder(TURN, inbox.drawOf(2)), address(0));
        _goto(TURN * 30 - 70);
        vm.fee(0);
        inbox.enqueue(hex"10", TURN);
        assertEq(inbox.slots(TURN), 4);
    }

    function test_nobody_holds_the_turns_of_a_period_without_a_draw() public {
        _aliceAlone();
        assertEq(bond.holder(TURN, 0), address(0));
    }

    function test_a_seat_keeps_the_turns_already_drawn_when_it_leaves() public {
        _aliceAlone();
        uint256 draw = inbox.drawOf(2);
        vm.expectRevert(KnomosisSequencerBond.NotYourSeat.selector);
        vm.prank(bob);
        bond.giveUp(0);
        vm.prank(alice);
        bond.giveUp(0);
        vm.expectRevert(KnomosisSequencerBond.NotYourSeat.selector);
        vm.prank(alice);
        bond.giveUp(0);
        assertEq(bond.holder(TURN + 59, draw), alice);
        assertEq(bond.holder(TURN + 60, draw), address(0));
    }

    function test_a_bond_goes_back_a_week_after_its_last_period() public {
        _aliceAlone();
        vm.expectRevert(KnomosisSequencerBond.BondNotFree.selector);
        bond.release(0);
        vm.prank(alice);
        bond.giveUp(0);
        // Left in period 1, so the last is 2.
        _goto(31 * PERIOD - 1);
        vm.expectRevert(KnomosisSequencerBond.BondNotFree.selector);
        bond.release(0);
        _goto(31 * PERIOD);
        bond.release(0);
        assertEq(alice.balance, 100 ether);
        vm.expectRevert(KnomosisSequencerBond.BondNotFree.selector);
        bond.release(0);
    }

    function test_an_owner_that_takes_no_money_leaves_its_bond() public {
        vm.deal(address(this), BOND);
        bond.enter{value: BOND}();
        bond.giveUp(0);
        _goto(30 * PERIOD);
        vm.expectRevert(KnomosisSequencerBond.TransferFailed.selector);
        bond.release(0);
    }

    // -------------------------------------------------------------- Promises

    function test_a_kept_promise_costs_nothing() public {
        _aliceAlone();
        _post();
        _closed();
        KnomosisSequencerBond.Promise memory p = _promise(3, 10);
        bytes memory signature = _signed(aliceKey, p);
        vm.expectRevert(KnomosisSequencerBond.PromiseKept.selector);
        bond.slash(p, signature, record, data);
    }

    function test_other_content_breaks_a_promise() public {
        _aliceAlone();
        _post();
        _closed();
        KnomosisSequencerBond.Promise memory p = _promise(3, 2);
        p.first = 4;
        _assertBroken(p);
        // The bond is gone for good.
        vm.expectRevert(KnomosisSequencerBond.NotHolder.selector);
        this.slashAgain(p);
        _goto(32 * PERIOD);
        vm.expectRevert(KnomosisSequencerBond.BondNotFree.selector);
        bond.release(0);
        assertEq(alice.balance, 96 ether);
        assertEq(address(bond).balance, BOND);
    }

    /// Whether most of its gas goes into data or into work.
    /// forge-config: default.isolate = true
    function test_an_accuser_gets_its_gas_back() public {
        _aliceAlone();
        uint256 seated = vm.snapshotState();
        _post();
        _closed();
        KnomosisSequencerBond.Promise memory p = _promise(3, 2);
        p.first = 4;
        _assertRefunded(p);
        vm.revertToState(seated);
        _closed();
        delete record;
        delete data;
        _assertRefunded(_promise(0, 1));
    }

    function _assertRefunded(KnomosisSequencerBond.Promise memory p) internal {
        bytes memory signature = _signed(aliceKey, p);
        bytes memory held = record;
        bytes memory opening = data;
        vm.fee(100 gwei);
        address carol = address(0xCA501);
        vm.deal(carol, 1 ether);
        vm.prank(carol);
        bond.slash(p, signature, held, opening);
        assertRefunded(carol.balance - 1 ether, 100 gwei, 1);
        assertEq(address(bond).balance + carol.balance, BOND + 1 ether, "the rest stays");
    }

    function slashAgain(KnomosisSequencerBond.Promise memory p) external {
        _slash(p);
    }

    function test_a_posting_that_ends_before_it_breaks_a_promise() public {
        _aliceAlone();
        _post();
        _closed();
        _assertBroken(_promise(15, 2));
    }

    function test_silence_breaks_a_promise() public {
        _aliceAlone();
        _closed();
        _assertBroken(_promise(0, 1));
    }

    function test_the_slot_of_an_entry_breaks_a_promise() public {
        _aliceAlone();
        _goto(TURN * 30 - 70);
        vm.recordLogs();
        vm.prank(alice);
        inbox.enqueue(hex"10", TURN);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        (KnomosisInbox.Entry memory entry,) =
            abi.decode(logs[logs.length - 1].data, (KnomosisInbox.Entry, bytes));
        record = abi.encode(entry);
        _closed();
        _assertBroken(_promise(0, 1));
    }

    function test_what_no_turn_can_hold_breaks_a_promise() public {
        _aliceAlone();
        _post();
        _closed();
        uint256 snapshot = vm.snapshotState();
        KnomosisSequencerBond.Promise memory p = _promise(3, 10);
        p.first = type(uint32).max;
        _assertBroken(p);
        vm.revertToState(snapshot);
        p = _promise(3, 11);
        _assertBroken(p);
        vm.revertToState(snapshot);
        _assertBroken(_promise(3, 0));
    }

    function test_a_turn_can_still_keep_its_promise_until_it_closes() public {
        _aliceAlone();
        _closed();
        _goto((TURN + 1) * 30 + 24);
        KnomosisSequencerBond.Promise memory p = _promise(0, 1);
        vm.expectRevert(KnomosisSequencerBond.NotClosed.selector);
        this.slashAgain(p);
    }

    function test_a_reorganised_opening_block_ends_a_promise() public {
        _aliceAlone();
        _closed();
        _opened(keccak256("another"));
        vm.expectRevert(KnomosisSequencerBond.WrongBlock.selector);
        this.slashAgain(_promise(0, 1));
    }

    function test_a_broken_promise_can_be_shown_for_8191_blocks() public {
        _aliceAlone();
        _closed();
        _goto(TURN * 30 + 8192);
        vm.expectRevert(KnomosisSequencerBond.WrongBlock.selector);
        this.slashAgain(_promise(0, 1));
        _goto(TURN * 30 + 8191);
        // The later block had written over it.
        _opened(OPENING);
        _assertBroken(_promise(0, 1));
    }

    function test_only_the_holder_can_break_a_promise() public {
        _aliceAlone();
        _enter(bob);
        _closed();
        KnomosisSequencerBond.Promise memory p = _promise(0, 1);
        bytes memory signature = _signed(bobKey, p);
        vm.expectRevert(KnomosisSequencerBond.NotHolder.selector);
        bond.slash(p, signature, "", "");
    }

    /// Leaving does not save a sequencer from a promise of its last turns.
    function test_a_seat_that_left_still_answers() public {
        _aliceAlone();
        vm.prank(alice);
        bond.giveUp(0);
        _closed();
        _assertBroken(_promise(0, 1));
        _goto(31 * PERIOD);
        vm.expectRevert(KnomosisSequencerBond.BondNotFree.selector);
        bond.release(0);
        assertEq(alice.balance, 96 ether);
    }

    /// When a seat leaves, the last one gets its place, and answers for what
    /// it promises there.
    function test_a_seat_that_moved_still_answers() public {
        _enter(bob);
        uint256 id = _enter(alice);
        vm.prank(bob);
        bond.giveUp(0);
        (,, uint32 place,) = bond.seats(id);
        assertEq(place, 0);
        _goto(PERIOD + 301);
        _drawNow(inbox, 5);
        _closed();
        KnomosisSequencerBond.Promise memory p = _promise(0, 1);
        bytes memory signature = _signed(aliceKey, p);
        vm.expectEmit(address(bond));
        emit KnomosisSequencerBond.Slashed(id, alice);
        bond.slash(p, signature, record, data);
        (,,, bool gone) = bond.seats(id);
        assertTrue(gone);
    }

    function test_the_signed_form() public view {
        KnomosisSequencerBond.Promise memory p = _promise(3, 2);
        bytes32 domain = keccak256(
            abi.encode(
                keccak256(
                    "EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)"
                ),
                keccak256("Knomosis sequencer"),
                keccak256("1"),
                block.chainid,
                address(bond)
            )
        );
        bytes32 body = keccak256(
            abi.encode(
                keccak256(
                    "Promise(uint256 turn,bytes32 opening,uint32 first,uint32 slots,bytes32 content)"
                ),
                p
            )
        );
        assertEq(bond.promiseHash(p), keccak256(abi.encodePacked(hex"1901", domain, body)));
    }
}
