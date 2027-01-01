// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {Vm} from "forge-std/Vm.sol";
import {KnomosisAdmission} from "src/contracts/KnomosisAdmission.sol";
import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {KnomosisRefuter} from "src/contracts/KnomosisRefuter.sol";
import {KnomosisLawGate} from "src/contracts/KnomosisLawGate.sol";
import {KnomosisStepLaws} from "src/contracts/KnomosisStepLaws.sol";
import {KnomosisStepVMRoot} from "src/contracts/KnomosisStepVMRoot.sol";
import {IKnomosisClaimChain} from "src/interfaces/IKnomosisClaimChain.sol";
import {IKnomosisInbox} from "src/interfaces/IKnomosisInbox.sol";
import {ClaimClock} from "src/lib/ClaimClock.sol";
import {L1Root} from "src/lib/L1Root.sol";
import {PolicyTableDecode} from "src/lib/PolicyTableDecode.sol";
import {CalldataActionSource} from "./BlobActionSource.t.sol";
import {BlobFee} from "./utils/BlobFee.sol";
import {ToldInbox} from "./utils/ToldInbox.sol";
import {L1Blocks} from "./utils/L1Blocks.sol";
import {ClaimRunner} from "./utils/ClaimRunner.sol";
import {TwoSeats} from "./utils/InboxTestBase.sol";
import {SlotSigner} from "./utils/SlotSigner.sol";

/// @title L1RunsTest
/// @notice `KnomosisInbox`, `KnomosisClaimChain` and `KnomosisRefuter` do
///         together what Lean's models of them do, on the random runs of
///         `LegalKernel/Test/Gen/L1Runs.lean`.  The claimed roots are those of
///         real states, and a refutation runs the actions that the inbox
///         recorded.
/// @dev    The hash of a blob is that of its slots, which the action source
///         gets whole.
contract L1RunsTest is ClaimRunner, SlotSigner, BlobFee, L1Blocks {
    struct Deployment {
        bytes policyTable;
        bytes32 deploymentId;
        uint256 genesis;
    }

    struct Signature {
        uint256 slot;
        uint256 secret;
        uint256 nonce;
    }

    /// @dev Queue (0), deposit (1), relay (2), post (3) or draw (4).
    struct InboxCall {
        uint256 kind;
        address caller;
        uint256 random;
        uint256 gasUsed;
        uint256 baseFee;
        uint256 blobBaseFee;
        uint256[] numbers;
        bytes data;
        Signature[] signatures;
    }

    address internal constant BRIDGE = address(99);

    ToldInbox internal real;
    KnomosisRefuter internal refuter;
    bytes internal policyTable;
    bytes32 internal deploymentId;

    /// What the inbox logged for a turn, in order, and the bytes behind it.
    mapping(uint256 turn => KnomosisRefuter.Shown[]) internal logged;
    mapping(uint256 turn => KnomosisInbox.Relay[]) internal relays;
    mapping(uint256 turn => KnomosisInbox.Posting[]) internal postings;

    function test_generated_l1_runs_match_lean() public {
        _replay("KNOMOSIS_L1_RUN_FILE", "KNOMOSIS_L1_RUN_COUNT");
    }

    function _deploy(bytes calldata deployed) internal override {
        Deployment memory d = abi.decode(deployed, (Deployment));
        policyTable = d.policyTable;
        deploymentId = d.deploymentId;
        TwoSeats seats = new TwoSeats(address(201), address(202));
        KnomosisAdmission admission =
            new KnomosisAdmission(this.hashOfTable(d.policyTable), d.deploymentId);
        CalldataActionSource source = new CalldataActionSource();
        KnomosisStepVMRoot step = new KnomosisStepVMRoot(new KnomosisStepLaws(), new KnomosisLawGate());
        address to = vm.computeCreateAddress(address(this), vm.getNonce(address(this)) + 2);
        real = new ToldInbox(IKnomosisClaimChain(to), seats, BRIDGE);
        inbox = real;
        refuter = new KnomosisRefuter(real, source, admission, step);
        chain = new KnomosisClaimChain(real, refuter, BOND, L1Root.whole(bytes32(d.genesis)));
        assertEq(address(chain), to);
    }

    function hashOfTable(bytes calldata table) external pure returns (bytes32) {
        return PolicyTableDecode.hash(table);
    }

    // ------------------------------------------------------------- The inbox

    function _toInbox(ClaimStep calldata step) internal override returns (bool ok) {
        if (step.kind == 1) return _repost(step.numbers[0]);
        InboxCall memory c = abi.decode(step.more, (InboxCall));
        for (uint256 i = 0; i < c.signatures.length; ++i) {
            Signature memory s = c.signatures[i];
            _signSlot(c.data, s.slot, s.secret, uint64(s.nonce), deploymentId);
        }
        vm.fee(c.baseFee);
        real.tell(c.gasUsed);
        if (c.kind == 2 || c.kind == 3) _setBlobBaseFee(c.blobBaseFee);
        bytes32[] memory blobs = new bytes32[](c.kind == 2 || c.kind == 3 ? 1 : 0);
        if (blobs.length != 0) blobs[0] = keccak256(c.data);
        vm.blobhashes(blobs);
        vm.recordLogs();
        vm.deal(c.caller, 1_000_000 ether);
        uint256 value = c.kind < 3 ? 1_000 ether : 0;
        bytes memory call = _calldata(c);
        vm.prank(c.caller);
        (ok,) = address(real).call{value: value}(call);
        if (ok) _keepLogs(c.data);
    }

    function _calldata(InboxCall memory c) private returns (bytes memory) {
        uint256[] memory n = c.numbers;
        if (c.kind == 0) return abi.encodeCall(real.enqueue, (c.data, n[0]));
        if (c.kind == 1) {
            return abi.encodeCall(
                real.deposit, (address(uint160(n[0])), uint64(n[1]), n[2], n[3], n[4])
            );
        }
        if (c.kind == 2) return abi.encodeCall(real.relay, (n[0], n[1]));
        if (c.kind == 3) return abi.encodeCall(real.post, (n[0], n[1]));
        return abi.encodeCall(real.draw, (_drawingHeader(c.random)));
    }

    /// L1 has the block that draws in this period, whether it is there yet or not.
    function _drawingHeader(uint256 random) private returns (bytes memory) {
        uint256 period = (vm.getBlockNumber() - start) / ClaimClock.PERIOD_BLOCKS;
        return _headerOf(start + ClaimClock.drawBlock(period), random);
    }

    function _keepLogs(bytes memory data) private {
        Vm.Log[] memory logs = vm.getRecordedLogs();
        for (uint256 i = 0; i < logs.length; ++i) {
            Vm.Log memory l = logs[i];
            uint256 turn = uint256(l.topics[1]);
            if (l.topics[0] == KnomosisInbox.Queued.selector || l.topics[0] == KnomosisInbox.Deposited.selector) {
                (KnomosisInbox.Entry memory e, bytes memory action) =
                    abi.decode(l.data, (KnomosisInbox.Entry, bytes));
                logged[turn].push(KnomosisRefuter.Shown(abi.encode(e), action));
            } else if (l.topics[0] == KnomosisInbox.Relayed.selector) {
                KnomosisInbox.Relay memory r = abi.decode(l.data, (KnomosisInbox.Relay));
                relays[turn].push(r);
                logged[turn].push(KnomosisRefuter.Shown(abi.encode(r), data));
            } else if (l.topics[0] == KnomosisInbox.Posted.selector) {
                KnomosisInbox.Posting memory p = abi.decode(l.data, (KnomosisInbox.Posting));
                postings[turn].push(p);
                logged[turn].push(KnomosisRefuter.Shown(abi.encode(p), data));
            }
        }
    }

    /// Post all blobs of a period again, in one transaction.
    function _repost(uint256 period) private returns (bool ok) {
        uint256 first = 60 * period;
        uint256 relayed = 0;
        uint256 posted = 0;
        for (uint256 turn = first; turn < first + 60; ++turn) {
            relayed += relays[turn].length;
            posted += postings[turn].length;
        }
        KnomosisInbox.Relay[] memory rs = new KnomosisInbox.Relay[](relayed);
        KnomosisInbox.Posting[] memory ps = new KnomosisInbox.Posting[](posted);
        bytes32[] memory blobs = new bytes32[](relayed + posted);
        (relayed, posted) = (0, 0);
        for (uint256 turn = first; turn < first + 60; ++turn) {
            for (uint256 i = 0; i < relays[turn].length; ++i) {
                blobs[relayed + posted] = relays[turn][i].blob;
                rs[relayed++] = relays[turn][i];
            }
            for (uint256 i = 0; i < postings[turn].length; ++i) {
                blobs[relayed + posted] = postings[turn][i].blobs[0];
                ps[posted++] = postings[turn][i];
            }
        }
        vm.blobhashes(blobs);
        (ok,) = address(real).call(abi.encodeCall(real.repost, (period, true, rs, ps)));
    }

    // ----------------------------------------------------------- The refuter

    function _witness(ClaimStep calldata step) internal view override returns (bytes memory) {
        uint256[] calldata n = step.numbers;
        KnomosisRefuter.Witness memory w;
        w.policyTable = policyTable;
        w.steps = abi.decode(step.more, (KnomosisRefuter.Step[]));
        w.batches = _batches(60 * n[1] + n[2], ClaimClock.SEGMENT_SLOTS * n[3]);
        return abi.encode(w);
    }

    /// The batches that hold the eight slots from `slot` on: for each, the
    /// record that the inbox knows.
    function _batches(uint256 turn, uint256 slot)
        private
        view
        returns (KnomosisRefuter.Shown[] memory found)
    {
        found = new KnomosisRefuter.Shown[](ClaimClock.SEGMENT_SLOTS);
        uint256 count = 0;
        KnomosisRefuter.Shown[] storage all = logged[turn];
        for (uint256 end = slot + ClaimClock.SEGMENT_SLOTS; slot < end; ++count) {
            bool ok = false;
            // The one past the last is for slots that nobody used.
            for (uint256 i = 0; !ok && i <= all.length; ++i) {
                KnomosisRefuter.Shown memory s;
                if (i < all.length) s = all[i];
                try real.batch(turn, slot, s.record) returns (IKnomosisInbox.Batch memory b) {
                    (ok, slot, found[count]) = (true, b.end, s);
                } catch {}
            }
            // The turn is open, or has no such slot.
            if (!ok) break;
        }
    }
}
