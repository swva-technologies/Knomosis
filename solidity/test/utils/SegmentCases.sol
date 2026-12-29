// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Vm} from "forge-std/Vm.sol";
import {KnomosisRefuter} from "src/contracts/KnomosisRefuter.sol";
import {CBEEncode} from "src/lib/CBEEncode.sol";
import {ClaimClock} from "src/lib/ClaimClock.sol";
import {PolicyTableDecode} from "src/lib/PolicyTableDecode.sol";
import {SlotReader} from "src/lib/SlotReader.sol";
import {StepWrites} from "src/lib/StepWrites.sol";
import {SlotSigner} from "./SlotSigner.sol";

/// @title SegmentCases
/// @notice The segments that `LegalKernel/Test/Gen/Segments.lean` writes.
/// @dev    Lean writes a mark for a signature that counts, and `_sign`
///         signs in its place, with the nonce and the key of the cells.
abstract contract SegmentCases is SlotSigner {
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

    /// @notice What L1 drew for a period, its lowest 8 bytes.
    struct Draw {
        uint256 period;
        uint256 random;
    }

    /// @notice Lean's `segmentLine`.
    struct SegmentCase {
        bytes policyTable;
        bytes32 deploymentId;
        uint256 turn;
        Draw[] draws;
        uint256 segment;
        bytes32 pre;
        bytes32 post;
        Piece[] pieces;
        KnomosisRefuter.Step[] steps;
        Mark[] marks;
    }

    /// @dev The secret keys 1 to this one are ours.
    uint256 private constant KEYS = 8;

    mapping(bytes32 cell => uint256 secret) private secretOf;
    bytes32 private mark;

    /// How many actions `_sign` has signed.
    uint256 internal signed;
    /// How many ballots name a draw of L1's.
    uint256 internal ballots;

    constructor() {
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

    function hashOfTable(bytes calldata table) external pure returns (bytes32) {
        return PolicyTableDecode.hash(table);
    }

    // --------------------------------------------------------------- Signing

    /// Put a signature wherever Lean put a mark, and count the steps.
    function _sign(SegmentCase memory c) internal returns (uint256 steps) {
        (uint256 slot, uint256 end) =
            (ClaimClock.SEGMENT_SLOTS * c.segment, ClaimClock.SEGMENT_SLOTS * (c.segment + 1));
        for (uint256 i = 0; slot < end; ++i) {
            Piece memory p = c.pieces[i];
            if (p.kind == 2 && slot == p.first) {
                (bool found, uint8 kind, bytes memory fields) = this.readAction(p.data);
                if (found && _runs(c, kind, fields)) ++steps;
            }
            if (p.kind % 2 == 0) {
                slot = p.end;
                continue;
            }
            bytes32[] memory elements = _elements(p.data);
            for (; slot < end && slot < p.end; ++slot) {
                SlotReader.Posted memory a = SlotReader.read(elements, 4 * (slot - p.first));
                if (!a.found || !_runs(c, a.kind, a.fields)) continue;
                StepWrites.OpenedCell[] memory cells = c.steps[steps++].opened;
                if (keccak256(a.approval.signature) == mark) _signFor(c, p, slot - p.first, a, cells);
            }
        }
    }

    /// @dev Whether the refuter opens the cells of an action.
    function _runs(SegmentCase memory c, uint8 kind, bytes memory fields)
        private
        returns (bool)
    {
        if (kind != 40) return StepWrites.isAdjudicable(kind);
        (uint256 period, uint64 random) = StepWrites.namedDraw(fields);
        for (uint256 i = 0; i < c.draws.length; ++i) {
            if (c.draws[i].period == period && c.draws[i].random == random) {
                ++ballots;
                return period <= c.turn / 60 && c.turn / 60 < period + ClaimClock.DRAW_PERIODS;
            }
        }
        return false;
    }

    function readAction(bytes calldata short) external pure returns (bool, uint8, bytes memory) {
        return SlotReader.readAction(short);
    }

    /// Sign the action of a slot, if its signer's key is one of ours.
    function _signFor(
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
        _signSlot(p.data, slot, secret, nonce, c.deploymentId);
        ++signed;
    }
}
