// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Test} from "forge-std/Test.sol";
import {KnomosisAdmission} from "src/contracts/KnomosisAdmission.sol";
import {KnomosisRefuter} from "src/contracts/KnomosisRefuter.sol";
import {KnomosisStepVMRoot} from "src/contracts/KnomosisStepVMRoot.sol";
import {IActionSource} from "src/interfaces/IActionSource.sol";
import {IKnomosisInbox} from "src/interfaces/IKnomosisInbox.sol";
import {CBEEncode} from "src/lib/CBEEncode.sol";
import {L1Root} from "src/lib/L1Root.sol";
import {Approval, LedgerAction} from "src/lib/LedgerAction.sol";
import {SmtMultiVerifier} from "src/lib/SmtMultiVerifier.sol";
import {StepWrites} from "src/lib/StepWrites.sol";
import {CalldataActionSource} from "./BlobActionSource.t.sol";
import {TestInbox} from "./utils/TestInbox.sol";

/// @notice A step whose root names all it was given.  The law refuses to
///         freeze resource 98.
contract TestStep {
    error Unopened();

    function executeStepToRootMulti(
        bytes32 pre,
        LedgerAction calldata action,
        uint256 index,
        StepWrites.OpenedCell[] calldata opened,
        SmtMultiVerifier.Proof calldata
    ) external pure returns (bytes32, bool) {
        if (opened.length == 0) revert Unopened();
        return (
            stepped(pre, action, index),
            keccak256(action.fields) != keccak256(abi.encodePacked(uint64(98)))
        );
    }
}

/// @notice That root.  It ends as a tree's does.
function stepped(bytes32 pre, LedgerAction memory action, uint256 index) pure returns (bytes32) {
    return (keccak256(abi.encode(pre, action, index)) >> 8 << 8) | bytes32(uint256(2));
}

/// @notice Refuses to freeze resource 99.
contract TestAdmission {
    function admits(
        bytes calldata,
        LedgerAction calldata action,
        Approval calldata,
        uint256,
        StepWrites.OpenedCell[] calldata
    ) external pure returns (bool) {
        return keccak256(action.fields) != keccak256(abi.encodePacked(uint64(99)));
    }
}

/// @title KnomosisRefuterTest
/// @notice Which slots `KnomosisRefuter` runs, and when it reverts.
/// @dev    `RefutedSegments.t.sol` runs it with the contracts it is made of,
///         against Lean.
contract KnomosisRefuterTest is Test {
    uint256 private constant TURN = 4;
    uint256 private constant SEGMENT = 2;
    /// The first slot of the segment.
    uint256 private constant START = 16;
    uint64 private constant SIGNER = 7;
    uint8 private constant FREEZE = 3;
    uint8 private constant POLICY = 15;
    bytes32 private constant PRE = bytes32(uint256(2) << 248 | 0xabcd);

    /// A posting of 1,100 slots, so of two blobs, in a block with these fees.
    uint64 private constant POSTER = 9;
    uint256 private constant POSTING = 1100;
    uint256 private constant BASE_FEE = 100 gwei;
    uint256 private constant BLOB_BASE_FEE = 5 gwei;
    /// 7,010,720 gwei of cost: 6,373.4 a slot, with a fifth and a tenth more.
    uint256 private constant PRICE = 7649;
    uint256 private constant PAY = 7010;

    TestInbox private inbox;
    KnomosisRefuter private refuter;

    function setUp() public {
        inbox = new TestInbox();
        refuter = new KnomosisRefuter(
            inbox,
            new CalldataActionSource(),
            KnomosisAdmission(address(new TestAdmission())),
            KnomosisStepVMRoot(address(new TestStep()))
        );
    }

    // ------------------------------------------------------------- What runs

    function test_slots_run_in_order() public {
        bytes memory data;
        for (uint8 i = 0; i < 8; ++i) {
            data = bytes.concat(data, _freeze(i));
        }
        bytes32 root = _start();
        for (uint8 i = 0; i < 8; ++i) {
            root = _after(root, _frozen(i), START + i);
        }
        _assertReaches(root, _posted(START, data), 8);
    }

    function test_what_the_ledger_refuses_changes_nothing() public {
        bytes memory data = bytes.concat(_freeze(1), _freeze(99), _freeze(98), _freeze(2), _nothing(4));
        bytes32 root = _after(_start(), _frozen(1), START);
        _assertReaches(_after(root, _frozen(2), START + 3), _posted(START, data), 4);
    }

    /// No cells are asked for a kind that no dispute can settle.
    function test_a_bulk_action_needs_no_step() public {
        bytes memory bulk = _slots(bytes.concat(_head(), hex"06000000"));
        _assertReaches(_start(), _posted(START, bytes.concat(bulk, _nothing(7))), 0);
    }

    function test_an_action_may_go_on_after_the_segment() public {
        bytes memory long = _slots(bytes.concat(_head(), bytes1(POLICY), _policy()));
        assertEq(long.length, 128 * 9);
        bytes memory data = bytes.concat(_nothing(7), long);
        LedgerAction memory action = LedgerAction(POLICY, _policy(), SIGNER, false, 9 * PRICE, POSTER, 9 * PAY, false);
        _assertReaches(_after(_start(), action, START + 7), _posted(START, data), 1);
    }

    function test_an_action_ends_with_its_batch() public {
        bytes memory long = _slots(bytes.concat(_head(), bytes1(POLICY), _policy()));
        bytes memory cut = new bytes(128 * 8);
        for (uint256 i = 0; i < cut.length; ++i) {
            cut[i] = long[i];
        }
        KnomosisRefuter.Shown[] memory batches = new KnomosisRefuter.Shown[](2);
        batches[0] = _posted(START - 1, cut);
        // The next batch goes on as the action would have.
        bytes memory rest = new bytes(128);
        for (uint256 i = 0; i < 128; ++i) {
            rest[i] = long[cut.length + i];
        }
        batches[1] = _posted(START + 7, rest);
        _assertReaches(_start(), batches, 0);
    }

    function test_a_queued_action_runs_in_its_first_slot() public {
        KnomosisRefuter.Shown[] memory batches = new KnomosisRefuter.Shown[](4);
        batches[0] = _queued(START - 2, START + 1, 5);
        batches[1] = _queued(START + 1, START + 4, 6);
        batches[2] = _record(false, "", START + 4, START + 7);
        batches[3] = _queued(START + 7, START + 9, 7);
        bytes32 root = _after(_start(), _queuedFreeze(6), START + 1);
        _assertReaches(_after(root, _queuedFreeze(7), START + 7), batches, 2);
    }

    function test_every_slot_may_be_of_another_batch() public {
        KnomosisRefuter.Shown[] memory batches = new KnomosisRefuter.Shown[](8);
        bytes32 root = _start();
        for (uint8 i = 0; i < 8; ++i) {
            batches[i] = _queued(START + i, START + i + 1, i);
            root = _after(root, _queuedFreeze(i), START + i);
        }
        _assertReaches(root, batches, 8);
    }

    /// An action the inbox recorded from bytes that are none does nothing.
    function test_queued_bytes_that_are_no_action_do_nothing() public {
        KnomosisRefuter.Shown[] memory batches = new KnomosisRefuter.Shown[](2);
        batches[0] = _record(false, hex"0301", START, START + 1);
        batches[1] = _record(false, "", START + 1, START + 8);
        _assertReaches(_start(), batches, 0);
    }

    // ----------------------------------------------------------- In two parts

    function test_a_segment_runs_in_parts() public {
        bytes memory data = bytes.concat(_freeze(1), _freeze(2), _freeze(3), _nothing(5));
        KnomosisRefuter.Shown memory shown = _posted(START, data);
        bytes32 two = _after(_after(_start(), _frozen(1), START), _frozen(2), START + 1);
        vm.expectRevert(KnomosisRefuter.NotReached.selector);
        refuter.advance(TURN, SEGMENT, PRE, 5, _witness(2, _one(shown), 1));
        refuter.advance(TURN, SEGMENT, PRE, 1, _witness(0, _one(shown), 1));
        refuter.advance(TURN, SEGMENT, PRE, 2, _witness(1, _one(shown), 1));
        _assertReached(TURN, SEGMENT, PRE, 2, two);
        bytes32 root = _after(two, _frozen(3), START + 2);
        bytes memory rest = abi.encode(_witness(2, _one(shown), 1));
        assertFalse(refuter.refuted(TURN, SEGMENT, PRE, L1Root.pack(root), rest));
        assertTrue(refuter.refuted(TURN, SEGMENT, PRE, L1Root.pack(two), rest));

        // What was reached is known of that turn, segment and root alone.
        _assertNotReached(TURN + 1, SEGMENT, PRE, 2);
        _assertNotReached(TURN, SEGMENT + 1, PRE, 2);
        _assertNotReached(TURN, SEGMENT, 0, 2);
        _assertNotReached(TURN, SEGMENT, PRE, 3);
    }

    /// The root of an empty ledger is 0, and that counts as reached.
    function test_an_empty_ledger_runs_in_parts() public {
        KnomosisRefuter.Shown[] memory batches = _one(_posted(START, _nothing(8)));
        refuter.advance(TURN, SEGMENT, 0, 3, _witness(0, batches, 0));
        _assertReached(TURN, SEGMENT, 0, 3, 0);
        bytes memory rest = abi.encode(_witness(3, batches, 0));
        assertFalse(refuter.refuted(TURN, SEGMENT, 0, 0, rest));
    }

    function test_only_the_slots_of_a_segment_run() public {
        KnomosisRefuter.Shown[] memory batches = _one(_posted(START, _nothing(8)));
        vm.expectRevert(KnomosisRefuter.NoSuchSlots.selector);
        refuter.advance(TURN, SEGMENT, PRE, 8, _witness(0, batches, 0));
        vm.expectRevert(KnomosisRefuter.NoSuchSlots.selector);
        refuter.advance(TURN, SEGMENT, PRE, 0, _witness(0, batches, 0));
        refuter.advance(TURN, SEGMENT, PRE, 3, _witness(0, batches, 0));
        vm.expectRevert(KnomosisRefuter.NoSuchSlots.selector);
        refuter.advance(TURN, SEGMENT, PRE, 3, _witness(3, batches, 0));
        vm.expectRevert(KnomosisRefuter.NoSuchSlots.selector);
        refuter.refuted(TURN, SEGMENT, PRE, PRE, abi.encode(_witness(8, batches, 0)));
        vm.expectRevert(KnomosisRefuter.NoSuchSlots.selector);
        refuter.refuted(
            TURN, SEGMENT, PRE, PRE, abi.encode(_witness(type(uint256).max, batches, 0))
        );
    }

    // -------------------------------------------------- What proves nothing

    function test_what_is_not_shown_reverts() public {
        KnomosisRefuter.Shown memory shown = _posted(START, bytes.concat(_freeze(1), _nothing(7)));
        _assertProvesNothing(_witness(0, _one(shown), 0), "a missing step");
        KnomosisRefuter.Witness memory w = _witness(0, _one(shown), 1);
        w.steps[0].opened = new StepWrites.OpenedCell[](0);
        _assertProvesNothing(w, "cells that do not open");
        _assertProvesNothing(_witness(0, new KnomosisRefuter.Shown[](0), 1), "a missing batch");

        bytes memory other = bytes.concat(_freeze(2), _nothing(7));
        vm.expectRevert(IActionSource.BadOpening.selector);
        _refuted(_witness(0, _one(KnomosisRefuter.Shown(shown.record, other)), 1));

        shown = _posted(START + 8, _nothing(8));
        vm.expectRevert(TestInbox.WrongRecord.selector);
        _refuted(_witness(0, _one(shown), 0));
    }

    function test_another_queued_action_reverts() public {
        KnomosisRefuter.Shown memory shown = _queued(START, START + 8, 1);
        shown.data = _short(2);
        vm.expectRevert(KnomosisRefuter.WrongAction.selector);
        _refuted(_witness(0, _one(shown), 1));
    }

    function test_the_first_byte_of_a_root_counts() public {
        bytes memory witness = abi.encode(_witness(0, _one(_posted(START, _nothing(8))), 0));
        assertFalse(refuter.refuted(TURN, SEGMENT, PRE, PRE, witness));
        assertTrue(
            refuter.refuted(TURN, SEGMENT, PRE, PRE ^ bytes32(uint256(1) << 248), witness)
        );
    }

    // --------------------------------------------------------------- Helpers

    function _assertReached(
        uint256 turn,
        uint256 segment,
        bytes32 pre,
        uint256 slots,
        bytes32 root
    ) private view {
        (bool found, bytes32 there) = refuter.reached(turn, segment, pre, slots);
        assertTrue(found);
        assertEq(there, root);
    }

    function _assertNotReached(uint256 turn, uint256 segment, bytes32 pre, uint256 slots)
        private
        view
    {
        (bool found, bytes32 there) = refuter.reached(turn, segment, pre, slots);
        assertFalse(found);
        assertEq(there, 0);
    }

    function _start() private pure returns (bytes32) {
        return L1Root.whole(PRE);
    }

    function _after(bytes32 pre, LedgerAction memory action, uint256 slot)
        private
        pure
        returns (bytes32)
    {
        return stepped(pre, action, TURN * 3272 + slot);
    }

    function _frozen(uint8 resource) private pure returns (LedgerAction memory) {
        return LedgerAction(FREEZE, abi.encodePacked(uint64(resource)), SIGNER, false, PRICE, POSTER, PAY, false);
    }

    function _queuedFreeze(uint8 resource) private pure returns (LedgerAction memory) {
        return LedgerAction(FREEZE, abi.encodePacked(uint64(resource)), SIGNER, true, 0, 0, 0, false);
    }

    /// The signer, the signature and the limits: 255 units, and turn 255.
    function _head() private pure returns (bytes memory) {
        // forge-lint: disable-next-line(unsafe-typecast)
        return abi.encodePacked(uint8(1), uint8(SIGNER), new bytes(65), hex"0001ff01ff"); // SIGNER is 7
    }

    function _short(uint8 resource) private pure returns (bytes memory) {
        return resource == 0
            ? abi.encodePacked(FREEZE, uint8(0))
            : abi.encodePacked(FREEZE, uint8(1), resource);
    }

    function _freeze(uint8 resource) private pure returns (bytes memory) {
        return _slots(bytes.concat(_head(), _short(resource)));
    }

    /// A policy of one clause that allows many recipients.
    function _policy() private pure returns (bytes memory policy) {
        policy = bytes.concat(
            _array(1), CBEEncode.uintValue(1), CBEEncode.uintValue(0), _array(109)
        );
        for (uint64 i = 0; i < 109; ++i) {
            policy = bytes.concat(policy, CBEEncode.uintValue(i));
        }
    }

    function _array(uint8 count) private pure returns (bytes memory) {
        return abi.encodePacked(bytes1(0x04), count, bytes7(0));
    }

    function _nothing(uint256 count) private pure returns (bytes memory) {
        return new bytes(128 * count);
    }

    /// The slots an action is written to, as elements.
    function _slots(bytes memory action) private pure returns (bytes memory data) {
        uint256 count = (action.length + 122) / 123;
        data = new bytes(128 * count);
        // One action here spans at most a few slots.
        // forge-lint: disable-next-line(unsafe-typecast)
        data[1] = bytes1(uint8(count));
        for (uint256 i = 0; i < action.length; ++i) {
            uint256 inSlot = 1 + i % 123;
            data[128 * (i / 123) + 32 * (inSlot / 31) + 1 + inSlot % 31] = action[i];
        }
    }

    function _record(bool posted, bytes memory data, uint256 first, uint256 end)
        private
        returns (KnomosisRefuter.Shown memory)
    {
        bytes32 content = data.length == 0 ? bytes32(0) : keccak256(data);
        return KnomosisRefuter.Shown(
            inbox.addBatch(
                TURN,
                posted
                    ? IKnomosisInbox.Batch(
                        true, content, POSTER, first, end, POSTING, BASE_FEE, BLOB_BASE_FEE, 0, false
                    )
                    : IKnomosisInbox.Batch(false, content, SIGNER, first, end, 0, 0, 0, 0, false)
            ),
            data
        );
    }

    function _posted(uint256 first, bytes memory data)
        private
        returns (KnomosisRefuter.Shown memory)
    {
        return _record(true, data, first, first + data.length / 128);
    }

    function _queued(uint256 first, uint256 end, uint8 resource)
        private
        returns (KnomosisRefuter.Shown memory)
    {
        return _record(false, _short(resource), first, end);
    }

    function _one(KnomosisRefuter.Shown memory shown)
        private
        pure
        returns (KnomosisRefuter.Shown[] memory batches)
    {
        batches = new KnomosisRefuter.Shown[](1);
        batches[0] = shown;
    }

    function _witness(uint256 from, KnomosisRefuter.Shown[] memory batches, uint256 steps)
        private
        pure
        returns (KnomosisRefuter.Witness memory w)
    {
        w.from = from;
        w.batches = batches;
        w.steps = new KnomosisRefuter.Step[](steps);
        for (uint256 i = 0; i < steps; ++i) {
            w.steps[i].opened = new StepWrites.OpenedCell[](1);
        }
    }

    function _refuted(KnomosisRefuter.Witness memory w) private view returns (bool) {
        return refuter.refuted(TURN, SEGMENT, PRE, PRE, abi.encode(w));
    }

    function _assertProvesNothing(KnomosisRefuter.Witness memory w, string memory what)
        private
        view
    {
        (bool ok,) = address(refuter).staticcall(
            abi.encodeCall(refuter.refuted, (TURN, SEGMENT, PRE, bytes32(0), abi.encode(w)))
        );
        assertFalse(ok, what);
    }

    function _assertReaches(bytes32 root, KnomosisRefuter.Shown memory shown, uint256 steps)
        private
        view
    {
        _assertReaches(root, _one(shown), steps);
    }

    /// The segment reaches the root with those steps, and needs each.
    function _assertReaches(bytes32 root, KnomosisRefuter.Shown[] memory batches, uint256 steps)
        private
        view
    {
        bytes memory witness = abi.encode(_witness(0, batches, steps));
        assertFalse(refuter.refuted(TURN, SEGMENT, PRE, L1Root.pack(root), witness), "the true root");
        assertTrue(refuter.refuted(TURN, SEGMENT, PRE, L1Root.pack(root) ^ bytes32(uint256(1)), witness));
        if (steps != 0) _assertProvesNothing(_witness(0, batches, steps - 1), "one step less");
    }
}
