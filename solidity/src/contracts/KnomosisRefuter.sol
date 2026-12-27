// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {IActionSource} from "../interfaces/IActionSource.sol";
import {IKnomosisInbox} from "../interfaces/IKnomosisInbox.sol";
import {IKnomosisRefuter} from "../interfaces/IKnomosisRefuter.sol";
import {ClaimClock} from "../lib/ClaimClock.sol";
import {L1Root} from "../lib/L1Root.sol";
import {Approval, LedgerAction} from "../lib/LedgerAction.sol";
import {SlotPrice} from "../lib/SlotPrice.sol";
import {SlotReader} from "../lib/SlotReader.sol";
import {SmtMultiVerifier} from "../lib/SmtMultiVerifier.sol";
import {StepWrites} from "../lib/StepWrites.sol";
import {KnomosisAdmission} from "./KnomosisAdmission.sol";
import {KnomosisStepVMRoot} from "./KnomosisStepVMRoot.sol";

/// @title KnomosisRefuter
/// @notice Runs the slots of a segment from the root before it, on the cells
///         that whoever disputes a claim opens.  Lean's `advance` and
///         `refuteFrom` (`LegalKernel/FaultProof/Refutation.lean`).
/// @dev    A slot does what its action does, and nothing if it holds none or
///         one the ledger refuses.  Whatever does not open makes the whole
///         call revert, so a verdict is never taken from it.
///
///         No owner, no proxy.
contract KnomosisRefuter is IKnomosisRefuter {
    /// @notice A batch that holds some of the slots.
    /// @param  record its record, as the inbox logged it.
    /// @param  data   the opening of the blob's slots, up to nine past the last
    ///                that is run; or the queued action in its short form.
    struct Shown {
        bytes record;
        bytes data;
    }

    /// @notice The cells of one action, opened at the root before it.
    struct Step {
        StepWrites.OpenedCell[] opened;
        SmtMultiVerifier.Proof proof;
    }

    /// @notice What it takes to run a segment.
    /// @param  from        the slots of the segment that `advance` has run.
    /// @param  policyTable the deployment's policy table, encoded.
    /// @param  batches     what holds the slots, in their order.
    /// @param  steps       the cells of each action that a dispute can settle,
    ///                     in their order.
    struct Witness {
        uint256 from;
        bytes policyTable;
        Shown[] batches;
        Step[] steps;
    }

    /// @dev The slots to run, and how many batches and steps were used.
    struct Run {
        uint256 turn;
        uint256 slot;
        uint256 end;
        uint256 batches;
        uint256 steps;
        bytes32 root;
    }

    /// @notice Nobody has run the segment that far from that root.
    error NotReached();
    /// @notice The segment has no such slots, or none is left to run.
    error NoSuchSlots();
    /// @notice That is not the action L1 recorded.
    error WrongAction();

    /// @dev Marks a kept root, which has a small number in its first byte.
    ///      The root of an empty ledger is 0, and so is what was never kept.
    bytes32 private constant KEPT = bytes32(uint256(1) << 255);

    /// @dev The kind of a ballot.
    uint8 private constant BALLOT = 40;

    /// @dev Field elements in a slot.
    uint256 private constant ELEMENTS = 4;

    IKnomosisInbox public immutable INBOX;
    IActionSource public immutable SOURCE;
    KnomosisAdmission public immutable ADMISSION;
    KnomosisStepVMRoot public immutable STEP;

    /// @dev State roots that `advance` reached, as claims have them and with
    ///      the mark.  Each is a fact about a closed
    ///      turn, whoever claims what of it.
    mapping(bytes32 where => bytes32 kept) private _reached;

    constructor(
        IKnomosisInbox inbox,
        IActionSource source,
        KnomosisAdmission admission,
        KnomosisStepVMRoot step
    ) {
        INBOX = inbox;
        SOURCE = source;
        ADMISSION = admission;
        STEP = step;
    }

    /// @inheritdoc IKnomosisRefuter
    /// @dev `witness` is the ABI encoding of a `Witness`.
    function refuted(
        uint256 turn,
        uint256 segment,
        bytes32 pre,
        bytes32 post,
        bytes calldata witness
    ) external view returns (bool) {
        Witness calldata w;
        assembly ("memory-safe") {
            w := add(witness.offset, calldataload(witness.offset))
        }
        return L1Root.pack(_run(turn, segment, pre, ClaimClock.SEGMENT_SLOTS, w)) != post;
    }

    /// @notice Run the first slots of a segment and keep the root they reach.
    ///         A refutation that does not fit one transaction goes on from it.
    /// @param  pre a claimed root before the segment.
    /// @param  to  how many slots of the segment are run then.
    function advance(uint256 turn, uint256 segment, bytes32 pre, uint256 to, Witness calldata w)
        external
    {
        if (to >= ClaimClock.SEGMENT_SLOTS) revert NoSuchSlots();
        _reached[_where(turn, segment, pre, to)] =
            L1Root.pack(_run(turn, segment, pre, to, w)) | KEPT;
    }

    /// @notice Whether `advance` has run the first slots of a segment from
    ///         `pre`, and the state root after them.
    function reached(uint256 turn, uint256 segment, bytes32 pre, uint256 slots)
        public
        view
        returns (bool found, bytes32 root)
    {
        bytes32 kept = _reached[_where(turn, segment, pre, slots)];
        found = kept != 0;
        root = found ? L1Root.whole(kept ^ KEPT) : bytes32(0);
    }

    function _where(uint256 turn, uint256 segment, bytes32 pre, uint256 slots)
        private
        pure
        returns (bytes32)
    {
        return keccak256(abi.encode(turn, segment, pre, slots));
    }

    /// @dev The state root after the first `to` slots of a segment.
    function _run(uint256 turn, uint256 segment, bytes32 pre, uint256 to, Witness calldata w)
        private
        view
        returns (bytes32)
    {
        if (w.from >= to) revert NoSuchSlots();
        Run memory r;
        if (w.from == 0) {
            r.root = L1Root.whole(pre);
        } else {
            bool found;
            (found, r.root) = reached(turn, segment, pre, w.from);
            if (!found) revert NotReached();
        }
        r.turn = turn;
        r.slot = segment * ClaimClock.SEGMENT_SLOTS + w.from;
        r.end = segment * ClaimClock.SEGMENT_SLOTS + to;
        while (r.slot < r.end) {
            Shown calldata shown = w.batches[r.batches++];
            IKnomosisInbox.Batch memory b = INBOX.batch(turn, r.slot, shown.record);
            if (b.posted) {
                _runBlob(r, b, shown.data, w);
            } else {
                if (b.content != 0 && r.slot == b.first) _runQueued(r, b, shown.data, w);
                r.slot = b.end;
            }
        }
        return r.root;
    }

    /// @dev Run the slots of a blob, to its end or the last one wanted.
    function _runBlob(
        Run memory r,
        IKnomosisInbox.Batch memory b,
        bytes calldata opening,
        Witness calldata w
    ) private view {
        uint256 end = r.end < b.end ? r.end : b.end;
        // The last action may take slots after its own.
        uint256 most = end + SlotReader.MAX_ACTION_SLOTS - 1;
        bytes32[] memory elements = SOURCE.slots(
            b.content, r.slot - b.first, (most < b.end ? most : b.end) - r.slot, opening
        );
        (uint256 price, uint256 pay) =
            SlotPrice.rates(b.sharing, b.baseFee, b.blobBaseFee, b.placeFee, b.relayed);
        for (uint256 from = 0; r.slot < end; from += ELEMENTS) {
            SlotReader.Posted memory p = SlotReader.read(elements, from);
            if (p.found) {
                _step(
                    r,
                    LedgerAction(
                        p.kind, p.fields, p.signer, false,
                        p.slots * price, b.account, p.slots * pay, b.relayed
                    ),
                    p.approval,
                    w
                );
            }
            ++r.slot;
        }
    }

    /// @dev Run an action that L1 recorded in the caller's name.
    function _runQueued(
        Run memory r,
        IKnomosisInbox.Batch memory b,
        bytes calldata short,
        Witness calldata w
    ) private view {
        if (keccak256(short) != b.content) revert WrongAction();
        (bool found, uint8 kind, bytes memory fields) = SlotReader.readAction(short);
        Approval memory none;
        if (found) _step(r, LedgerAction(kind, fields, b.account, true, 0, 0, 0, false), none, w);
    }

    /// @dev Whether a ballot names the draw that L1 recorded for its own
    ///      period, or for one not too long before.  Mirrors `Runtime.trueDraw`.
    function _trueDraw(uint256 turn, bytes memory fields) private view returns (bool) {
        (uint256 period, uint64 random) = StepWrites.namedDraw(fields);
        uint256 now_ = turn / ClaimClock.PERIOD_TURNS;
        if (now_ < period || now_ >= period + ClaimClock.DRAW_PERIODS) return false;
        uint256 draw = INBOX.drawOf(period);
        // A juror's draw has eight bytes, and 0 is no draw.
        // forge-lint: disable-next-line(unsafe-typecast)
        return draw != 0 && uint64(draw) == random;
    }

    /// @dev Lean's `actionPostRoot`.
    function _step(
        Run memory r,
        LedgerAction memory action,
        Approval memory approval,
        Witness calldata w
    ) private view {
        // The ledger refuses a kind that no dispute can settle.
        if (!StepWrites.isAdjudicable(action.kind)) return;
        // Nor does it see a ballot whose draw is not L1's.
        if (action.kind == BALLOT && !_trueDraw(r.turn, action.fields)) return;
        Step calldata s = w.steps[r.steps++];
        uint256 index = r.turn * ClaimClock.TURN_SLOTS + r.slot;
        // This shows the cells, which admission takes as shown.
        (bytes32 root, bool applies) = STEP.executeStepToRootMulti(r.root, action, index, s.opened, s.proof);
        if (applies && ADMISSION.admits(w.policyTable, action, approval, index, s.opened)) r.root = root;
    }
}
