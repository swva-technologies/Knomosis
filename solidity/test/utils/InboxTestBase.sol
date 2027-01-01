// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {Vm} from "forge-std/Vm.sol";

import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {IKnomosisClaimChain} from "src/interfaces/IKnomosisClaimChain.sol";
import {IKnomosisInbox} from "src/interfaces/IKnomosisInbox.sol";
import {IKnomosisRefuter} from "src/interfaces/IKnomosisRefuter.sol";
import {ISequencerSeats} from "src/interfaces/ISequencerSeats.sol";
import {L1Root} from "src/lib/L1Root.sol";
import {L1Blocks} from "./L1Blocks.sol";
import {L1Clock} from "./L1Clock.sol";

/// @notice Two seats that take turns.
contract TwoSeats is ISequencerSeats {
    address internal immutable EVEN;
    address internal immutable ODD;

    constructor(address even, address odd) {
        EVEN = even;
        ODD = odd;
    }

    function holder(uint256 turn, uint256 draw) external view returns (address) {
        return (turn + draw) % 2 == 0 ? EVEN : ODD;
    }
}

/// @title InboxTestBase
/// @notice The inbox beside the claim chain it asks, with nobody who refutes.
abstract contract InboxTestBase is L1Blocks, L1Clock {
    uint256 internal constant BOND = 1 ether;
    uint256 internal constant GENESIS = (77 << 8) | 2;
    uint256 internal constant PERIOD = 1800;
    uint256 internal constant DAY = 7200;

    KnomosisInbox internal inbox;
    KnomosisClaimChain internal chain;
    uint256 internal start;

    address internal recorder;
    address internal even = makeAddr("even");
    address internal odd = makeAddr("odd");

    /// What the inbox logged for each turn.
    mapping(uint256 turn => KnomosisInbox.Posting) internal records;

    function setUp() public virtual {
        _toBlock(FIRST_BLOCK);
        start = vm.getBlockNumber();
        ISequencerSeats seats = new TwoSeats(even, odd);
        address to = vm.computeCreateAddress(address(this), vm.getNonce(address(this)) + 1);
        inbox = new KnomosisInbox(IKnomosisClaimChain(to), seats, recorder);
        // The clock is the inbox's, whenever the chain is deployed.
        _toBlock(start + 3);
        chain = new KnomosisClaimChain(inbox, IKnomosisRefuter(address(0)), BOND, _genesis());
        assertEq(address(chain), to);
        assertEq(chain.START(), start);
    }

    /// The root before the first action.
    function _genesis() internal virtual returns (bytes32) {
        return bytes32(GENESIS);
    }

    // --------------------------------------------------------------- Helpers

    function _goto(uint256 blockNumber) internal {
        _toBlock(start + blockNumber);
    }

    /// Draw for a period, in the one before it.
    function _drawFor(uint256 period) internal {
        _goto((period - 1) * PERIOD + 301);
        _drawNow(inbox, 2);
    }

    function _blobs(uint256 seed, uint256 count) internal pure returns (bytes32[] memory out) {
        out = new bytes32[](count);
        for (uint256 i = 0; i < count; ++i) {
            out[i] = keccak256(abi.encode(seed, i));
        }
    }

    /// Post a turn in the block after its opening, by whoever holds it.
    function _post(uint256 turn, uint256 slots) internal {
        _goto(turn * 30 + 1);
        _postNow(turn, slots);
    }

    function _postNow(uint256 turn, uint256 slots) internal {
        vm.blobhashes(_blobs(turn, (slots + 1023) / 1024));
        vm.recordLogs();
        vm.prank(turn % 2 == 0 ? even : odd);
        inbox.post(turn, slots);
        Vm.Log memory log = vm.getRecordedLogs()[0];
        assertEq(log.topics[0], KnomosisInbox.Posted.selector);
        assertEq(uint256(log.topics[1]), turn);
        records[turn] = abi.decode(log.data, (KnomosisInbox.Posting));
    }

    function _record(uint256 turn) internal view returns (bytes memory) {
        return abi.encode(records[turn]);
    }

    function _assertBatch(
        IKnomosisInbox.Batch memory b,
        bytes32 content,
        uint256 first,
        uint256 end
    ) internal pure {
        assertEq(b.posted, content != 0, "posted");
        assertEq(b.content, content, "content");
        assertEq(b.first, first, "first");
        assertEq(b.end, end, "end");
    }

    /// Settle the periods before `to`, in which nothing was posted.
    function _settleEmpty(uint256 to) internal {
        _goto(to * PERIOD + 25);
        while (chain.marker() < to) chain.settleEmpty();
    }

    /// The most periods after which somebody has to settle.
    function _settleAndDraw(uint256 to) internal {
        for (uint256 p = chain.marker() + 30; p < to; p += 30) {
            _settleEmpty(p);
        }
        _settleEmpty(to - 1);
        _drawFor(to);
    }

    /// Claim a period whose last turn has so many segments and settle it.
    function _claimAndSettle(uint256 period, uint256 segments) internal {
        _claimAndSettle(period, segments, L1Root.pack(bytes32(GENESIS)), bytes32(uint256(78)));
    }

    /// The roots are as claims have them.
    function _claimAndSettle(uint256 period, uint256 segments, bytes32 from, bytes32 to) internal {
        uint256 blob = (59 + 60 * (segments - 1)) / 4096;
        _settleEmpty(period);
        _goto((period + 1) * PERIOD + 30);
        vm.deal(even, BOND);
        vm.startPrank(even);
        uint256 bond = chain.lockBond{value: BOND}();
        bytes32[] memory blobs = _blobs(99, blob + 1);
        vm.blobhashes(blobs);
        uint256 seen = block.number - 1;
        chain.claim(bond, period, from, seen, blockhash(seen), true);
        KnomosisClaimChain.Claim memory k = KnomosisClaimChain.Claim(
            bond, period, from, blobs, block.number - start, block.number - start, block.timestamp
        );
        _goto(k.since + 7 * DAY);
        vm.mockCall(address(0x0a), bytes(""), abi.encode(uint256(4096), _fieldOrder()));
        chain.settle(k, abi.encodePacked(to, blobs[blob], new bytes(64)), new uint256[](0));
        vm.stopPrank();
    }

    function _fieldOrder() internal pure returns (uint256) {
        return 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001;
    }
}
