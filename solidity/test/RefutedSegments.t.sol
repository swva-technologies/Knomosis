// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {KnomosisAdmission} from "src/contracts/KnomosisAdmission.sol";
import {KnomosisRefuter} from "src/contracts/KnomosisRefuter.sol";
import {KnomosisLawGate} from "src/contracts/KnomosisLawGate.sol";
import {KnomosisStepLaws} from "src/contracts/KnomosisStepLaws.sol";
import {KnomosisStepVMRoot} from "src/contracts/KnomosisStepVMRoot.sol";
import {IKnomosisInbox} from "src/interfaces/IKnomosisInbox.sol";
import {ClaimClock} from "src/lib/ClaimClock.sol";
import {CalldataActionSource} from "./BlobActionSource.t.sol";
import {CrossCheckFramework} from "./CrossCheck/Framework.t.sol";
import {SegmentCases} from "./utils/SegmentCases.sol";
import {TestInbox} from "./utils/TestInbox.sol";

/// @title RefutedSegmentsTest
/// @notice `KnomosisRefuter` reaches the roots that
///         `LegalKernel/FaultProof/Refutation.lean` reaches, on the random
///         segments of `LegalKernel/Test/Gen/Segments.lean`.
contract RefutedSegmentsTest is CrossCheckFramework, SegmentCases {
    KnomosisStepVMRoot private step;
    CalldataActionSource private source;
    uint256 private moved;

    function setUp() public {
        step = new KnomosisStepVMRoot(new KnomosisStepLaws(), new KnomosisLawGate());
        source = new CalldataActionSource();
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
        assertGt(signed, count / 2, "signed actions");
        assertGt(moved, count / 2, "segments that change the state");
        assertGt(ballots, count / 50, "ballots");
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
        for (uint256 i = 0; i < c.draws.length; ++i) {
            // Only the lowest 8 bytes of a draw count.
            inbox.setDraw(c.draws[i].period, uint256(1) << 100 | c.draws[i].random);
        }
        KnomosisRefuter.Shown[] memory shown = new KnomosisRefuter.Shown[](c.pieces.length);
        for (uint256 i = 0; i < shown.length; ++i) {
            Piece memory p = c.pieces[i];
            bytes32 content = p.kind == 0 ? bytes32(0) : keccak256(p.data);
            bytes memory number_ = inbox.addBatch(
                c.turn,
                IKnomosisInbox.Batch(
                    p.kind % 2 == 1, content, uint64(p.account), p.first, p.end,
                    p.sharing, p.gasUsed, p.baseFee, p.blobBaseFee, p.placeFee, p.kind == 3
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
        uint256 k = 1 + number % (ClaimClock.SEGMENT_SLOTS - 1);
        refuter.advance(c.turn, c.segment, c.pre, k, w);
        (bool found, bytes32 root) = refuter.reached(c.turn, c.segment, c.pre, k);
        assertTrue(found, name);
        assertEq(root, c.marks[k].root, string.concat(name, "the root on the way"));
        w.from = k;
        w.batches = _from(c, shown, ClaimClock.SEGMENT_SLOTS * c.segment + k);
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
}
