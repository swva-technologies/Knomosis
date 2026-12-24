// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Vm} from "forge-std/Vm.sol";
import {KnomosisAdmission} from "src/contracts/KnomosisAdmission.sol";
import {KnomosisRefuter} from "src/contracts/KnomosisRefuter.sol";
import {KnomosisStepVMRoot} from "src/contracts/KnomosisStepVMRoot.sol";
import {IKnomosisInbox} from "src/interfaces/IKnomosisInbox.sol";
import {CBEEncode} from "src/lib/CBEEncode.sol";
import {PolicyTableDecode} from "src/lib/PolicyTableDecode.sol";
import {SignInput} from "src/lib/SignInput.sol";
import {SlotReader} from "src/lib/SlotReader.sol";
import {StepWrites} from "src/lib/StepWrites.sol";
import {CalldataActionSource} from "./BlobActionSource.t.sol";
import {CrossCheckFramework} from "./CrossCheck/Framework.t.sol";
import {TestInbox} from "./utils/TestInbox.sol";

/// @title RefutedSegmentsTest
/// @notice `KnomosisRefuter` reaches the roots that
///         `LegalKernel/FaultProof/Refutation.lean` reaches, on the random
///         segments of `LegalKernel/Test/Gen/Segments.lean`.
/// @dev    Lean writes a mark for a signature that counts, and this test
///         signs in its place, with the nonce and the key of the cells.
contract RefutedSegmentsTest is CrossCheckFramework {
    /// @notice A batch: nothing (0), slots of a blob that a turn's holder
    ///         posted (1) or somebody relayed (3), or an action from the queue
    ///         or a deposit (2).
    struct Piece {
        uint256 kind;
        uint256 account;
        uint256 first;
        uint256 end;
        uint256 sharing;
        uint256 baseFee;
        uint256 blobBaseFee;
        uint256 placeFee;
        bytes data;
    }

    /// @notice How many steps come before a slot, and the root there.
    struct Mark {
        uint256 steps;
        bytes32 root;
    }

    /// @notice Lean's `segmentLine`.
    struct SegmentCase {
        bytes policyTable;
        bytes32 deploymentId;
        uint256 turn;
        uint256 segment;
        bytes32 pre;
        bytes32 post;
        Piece[] pieces;
        KnomosisRefuter.Step[] steps;
        Mark[] marks;
    }

    /// @dev The secret keys 1 to this one are ours.
    uint256 private constant KEYS = 8;

    KnomosisStepVMRoot private step;
    CalldataActionSource private source;
    mapping(bytes32 cell => uint256 secret) private secretOf;
    bytes32 private mark;

    uint256 private signed;
    uint256 private moved;

    function setUp() public {
        step = new KnomosisStepVMRoot();
        source = new CalldataActionSource();
        for (uint256 secret = 1; secret <= KEYS; ++secret) {
            Vm.Wallet memory w = vm.createWallet(secret);
            bytes1 parity = w.publicKeyY % 2 == 0 ? bytes1(0x02) : bytes1(0x03);
            secretOf[keccak256(CBEEncode.bytesValue(abi.encodePacked(parity, w.publicKeyX)))] =
            secret;
        }
        bytes memory m = new bytes(65);
        m[0] = 0xff;
        mark = keccak256(m);
    }

    function test_generated_segments_match_lean() public {
        string memory path = vm.envOr("KNOMOSIS_SEGMENT_FILE", string(""));
        if (bytes(path).length == 0) {
            _skipWithReason("KNOMOSIS_SEGMENT_FILE is not set");
            return;
        }
        uint256 count = 0;
        while (this.next(path, count)) ++count;
        assertEq(count, vm.envUint("KNOMOSIS_SEGMENT_COUNT"), "segments in the file");
        assertGt(signed, count, "signed actions");
        assertGt(moved, count / 2, "segments that change the state");
    }

    /// The next line of the file, in a call of its own, whose memory goes
    /// with it.
    function next(string calldata path, uint256 number) external returns (bool) {
        string memory line = vm.readLine(path);
        if (bytes(line).length == 0) return false;
        SegmentCase memory c = abi.decode(vm.parseBytes(line), (SegmentCase));
        string memory name = string.concat("segment ", vm.toString(number), ": ");
        assertEq(_sign(c), c.steps.length, string.concat(name, "steps"));
        _check(c, number, name);
        return true;
    }

    function _check(SegmentCase memory c, uint256 number, string memory name) private {
        TestInbox inbox = new TestInbox();
        KnomosisRefuter refuter = new KnomosisRefuter(
            inbox,
            source,
            new KnomosisAdmission(this.hashOfTable(c.policyTable), c.deploymentId),
            step
        );
        KnomosisRefuter.Shown[] memory shown = new KnomosisRefuter.Shown[](c.pieces.length);
        for (uint256 i = 0; i < shown.length; ++i) {
            Piece memory p = c.pieces[i];
            bytes32 content = p.kind == 0 ? bytes32(0) : keccak256(p.data);
            bytes memory number_ = inbox.addBatch(
                c.turn,
                IKnomosisInbox.Batch(
                    p.kind % 2 == 1, content, uint64(p.account), p.first, p.end,
                    p.sharing, p.baseFee, p.blobBaseFee, p.placeFee, p.kind == 3
                )
            );
            shown[i] = KnomosisRefuter.Shown(number_, p.data);
        }

        KnomosisRefuter.Witness memory w =
            KnomosisRefuter.Witness(0, c.policyTable, shown, c.steps);
        bytes memory witness = abi.encode(w);
        assertFalse(_refuted(refuter, c, c.post, witness), string.concat(name, "the true root"));
        assertTrue(_refuted(refuter, c, c.post ^ bytes32(uint256(1)), witness), name);
        assertTrue(_refuted(refuter, c, c.post ^ bytes32(uint256(1) << 248), witness), name);
        assertTrue(_refuted(refuter, c, 0, witness), name);
        assertEq(_refuted(refuter, c, c.pre, witness), c.pre != c.post, name);
        if (c.pre != c.post) ++moved;

        // Stop after some slots and go on from there.
        uint256 k = 1 + number % 7;
        refuter.advance(c.turn, c.segment, c.pre, k, w);
        (bool found, bytes32 root) = refuter.reached(c.turn, c.segment, c.pre, k);
        assertTrue(found, name);
        assertEq(root, c.marks[k].root, string.concat(name, "the root on the way"));
        w.from = k;
        w.batches = _from(c, shown, 8 * c.segment + k);
        w.steps = new KnomosisRefuter.Step[](c.steps.length - c.marks[k].steps);
        for (uint256 i = 0; i < w.steps.length; ++i) {
            w.steps[i] = c.steps[c.marks[k].steps + i];
        }
        witness = abi.encode(w);
        assertFalse(_refuted(refuter, c, c.post, witness), string.concat(name, "in two parts"));
        assertTrue(_refuted(refuter, c, c.post ^ bytes32(uint256(1)), witness), name);
    }

    function _refuted(
        KnomosisRefuter refuter,
        SegmentCase memory c,
        bytes32 post,
        bytes memory witness
    ) private view returns (bool) {
        return refuter.refuted(c.turn, c.segment, c.pre, post, witness);
    }

    /// The batches from the one that holds a slot on.
    function _from(SegmentCase memory c, KnomosisRefuter.Shown[] memory shown, uint256 slot)
        private
        pure
        returns (KnomosisRefuter.Shown[] memory rest)
    {
        uint256 passed = 0;
        while (c.pieces[passed].end <= slot) ++passed;
        rest = new KnomosisRefuter.Shown[](shown.length - passed);
        for (uint256 i = 0; i < rest.length; ++i) rest[i] = shown[passed + i];
    }

    function hashOfTable(bytes calldata table) external pure returns (bytes32) {
        return PolicyTableDecode.hash(table);
    }

    // --------------------------------------------------------------- Signing

    /// Put a signature wherever Lean put a mark, and count the steps.
    function _sign(SegmentCase memory c) private returns (uint256 steps) {
        (uint256 slot, uint256 end) = (8 * c.segment, 8 * c.segment + 8);
        for (uint256 i = 0; slot < end; ++i) {
            Piece memory p = c.pieces[i];
            if (p.kind == 2 && slot == p.first) {
                (bool found, uint8 kind,) = this.readAction(p.data);
                if (found && StepWrites.isAdjudicable(kind)) ++steps;
            }
            if (p.kind % 2 == 0) {
                slot = p.end;
                continue;
            }
            bytes32[] memory elements = new bytes32[](p.data.length / 32);
            for (uint256 j = 0; j < elements.length; ++j) elements[j] = _word(p.data, 32 * j);
            for (; slot < end && slot < p.end; ++slot) {
                SlotReader.Posted memory a = SlotReader.read(elements, 4 * (slot - p.first));
                if (!a.found || !StepWrites.isAdjudicable(a.kind)) continue;
                StepWrites.OpenedCell[] memory cells = c.steps[steps++].opened;
                if (keccak256(a.approval.signature) == mark) _signSlot(c, p, slot - p.first, a, cells);
            }
        }
    }

    function readAction(bytes calldata short) external pure returns (bool, uint8, bytes memory) {
        return SlotReader.readAction(short);
    }

    function _word(bytes memory data, uint256 from) private pure returns (bytes32 word) {
        assembly ("memory-safe") {
            word := mload(add(add(data, 32), from))
        }
    }

    /// Sign the action of a slot, if its signer's key is one of ours.
    function _signSlot(
        SegmentCase memory c,
        Piece memory p,
        uint256 slot,
        SlotReader.Posted memory a,
        StepWrites.OpenedCell[] memory cells
    ) private {
        uint256 secret = 0;
        uint64 nonce = 0;
        for (uint256 i = 0; i < cells.length; ++i) {
            if (cells[i].keyA != a.signer) continue;
            if (cells[i].cellKind == StepWrites.CELL_REGISTRY) {
                secret = secretOf[keccak256(cells[i].preValue)];
            }
            if (cells[i].cellKind == StepWrites.CELL_NONCE) {
                nonce = uint64(StepWrites.decodeCounter(cells[i].preValue));
            }
        }
        if (secret == 0) return;
        (uint8 v, bytes32 r, bytes32 s) =
            vm.sign(secret, this.digest(a, nonce, c.deploymentId));
        bytes memory signature = abi.encodePacked(r, s, v);
        // The signature follows the signer, a number after its length.
        uint256 from = 1 + uint8(p.data[128 * slot + 2]);
        for (uint256 i = 0; i < 65; ++i) {
            p.data[128 * slot + _place(from + i)] = signature[i];
        }
        ++signed;
    }

    function digest(SlotReader.Posted calldata a, uint64 nonce, bytes32 id)
        external
        pure
        returns (bytes32)
    {
        return SignInput.signingDigest(
            a.kind, a.fields, a.signer, nonce, a.approval.limits, abi.encodePacked(id));
    }

    /// Where a byte of an action stands among the bytes of its slots: a slot
    /// has a byte before its 123, and an element one before its 31.
    function _place(uint256 i) private pure returns (uint256) {
        uint256 inSlot = 1 + i % 123;
        return 128 * (i / 123) + 32 * (inSlot / 31) + 1 + inSlot % 31;
    }
}
