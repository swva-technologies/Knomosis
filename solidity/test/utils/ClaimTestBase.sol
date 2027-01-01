// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {IKnomosisRefuter} from "src/interfaces/IKnomosisRefuter.sol";
import {BlobDomain} from "src/lib/BlobDomain.sol";
import {L1Clock} from "./L1Clock.sol";
import {TestInbox} from "./TestInbox.sol";

/// @notice A ledger over numbers: a segment of a turn with a batch adds one,
///         any other does nothing.
contract TestRefuter is IKnomosisRefuter {
    TestInbox internal immutable INBOX;

    error BadWitness();

    constructor(TestInbox inbox) {
        INBOX = inbox;
    }

    function refuted(uint256 turn, uint256, bytes32 pre, bytes32 post, bytes calldata witness)
        external
        view
        returns (bool)
    {
        if (witness.length != 0) revert BadWitness();
        return uint256(post) != uint256(pre) + (INBOX.slots(turn) == 0 ? 0 : 1);
    }
}

/// @title ClaimTestBase
/// @notice A claim chain over that ledger, and claims in it.
/// @dev    Blobs are made up: the precompile is told what each element is.
///         `ElementOpening.t.sol` opens real ones.
abstract contract ClaimTestBase is L1Clock {
    uint256 internal constant BOND = 17 ether;
    uint256 internal constant GENESIS = uint256(2) << 248 | 1000;
    uint256 internal constant NOT_A_ROOT = 3 << 248;

    uint256 internal constant PERIOD = 1800;
    uint256 internal constant STAND = 50_400;
    uint256 internal constant DAY = 7200;
    uint256 internal constant EXIT = 165_600;
    uint256 internal constant NOTICE = 57_600;

    TestInbox internal inbox;
    KnomosisClaimChain internal chain;
    uint256 internal start;

    address internal alice = makeAddr("alice");
    address internal bob = makeAddr("bob");

    /// What each made-up blob holds.
    mapping(bytes32 blob => uint256[]) internal held;
    uint256[] internal none;

    function setUp() public virtual {
        _toBlock(FIRST_BLOCK);
        inbox = new TestInbox();
        chain = new KnomosisClaimChain(
            inbox, new TestRefuter(inbox), BOND, bytes32((GENESIS << 8) | 2)
        );
        start = chain.START();
        vm.deal(alice, 100 ether);
        vm.deal(bob, 100 ether);
    }

    // ------------------------------------------------------------- Helpers

    function _goto(uint256 blockNumber) internal {
        _toBlock(start + blockNumber);
    }

    /// Close the chain over a period that did not settle, in the first block
    /// that lets anybody.
    function _closeOver(uint256 period) internal {
        _goto((period + 1) * PERIOD + EXIT);
        chain.giveNotice();
        _goto((period + 1) * PERIOD + EXIT + NOTICE);
        chain.close();
    }

    function _closes(uint256 period) internal pure returns (uint256) {
        return (period + 1) * PERIOD + 25;
    }

    function _lock(address who) internal returns (uint256 bond) {
        vm.prank(who);
        bond = chain.lockBond{value: BOND}();
    }

    /// The true roots of a period from `from` on.
    function _truth(uint256 period, uint256 from) internal view returns (uint256[] memory out) {
        uint256 most = 1;
        for (uint256 t = 0; t < 60; ++t) {
            uint256 n = _segments(period, t);
            if (n > most) most = n;
        }
        out = new uint256[](60 * most);
        for (uint256 t = 0; t < 60; ++t) {
            for (uint256 j = 0; j < _segments(period, t); ++j) {
                if (inbox.slots(period * 60 + t) != 0) ++from;
                out[t + 60 * j] = from;
            }
        }
    }

    function _segments(uint256 period, uint256 turn) internal view returns (uint256) {
        uint256 slots = inbox.slots(period * 60 + turn);
        return slots == 0 ? 1 : (slots + 3) / 4;
    }

    function _blob(uint256[] memory elements) internal returns (bytes32 blob) {
        blob = keccak256(abi.encode(elements));
        held[blob] = elements;
    }

    function _one(bytes32 x) internal pure returns (bytes32[] memory out) {
        out = new bytes32[](1);
        out[0] = x;
    }

    function _attach(uint256[] memory elements) internal returns (bytes32[] memory blobs) {
        blobs = _one(_blob(elements));
        vm.blobhashes(blobs);
    }

    /// An opening of a blob's element, which the precompile accepts.
    function _open(bytes32 blob, uint256 index) internal returns (bytes memory opening) {
        uint256 value = index < held[blob].length ? held[blob][index] : 0;
        opening = abi.encodePacked(value, blob, index, uint256(0));
        vm.mockCall(
            address(0x0a),
            abi.encodePacked(blob, BlobDomain.point(index), opening),
            abi.encode(uint256(4096), BlobDomain.R)
        );
    }

    function _open(KnomosisClaimChain.Claim memory k, uint256 place)
        internal
        returns (bytes memory)
    {
        return _open(k.blobs[place / 4096], place % 4096);
    }

    function _seg(uint256 turn, uint256 index)
        internal
        pure
        returns (KnomosisClaimChain.Segment memory)
    {
        return KnomosisClaimChain.Segment(turn, index);
    }

    function _claim(address who, uint256 bond, uint256 period, uint256 from, uint256[] memory roots)
        internal
        returns (KnomosisClaimChain.Claim memory k)
    {
        uint256 made = vm.getBlockNumber() - start;
        k = KnomosisClaimChain.Claim(bond, period, bytes32(from), _attach(roots), made, made, vm.getBlockTimestamp());
        vm.prank(who);
        chain.claim(
            bond,
            period,
            bytes32(from),
            vm.getBlockNumber() - 1,
            blockhash(vm.getBlockNumber() - 1),
            true
        );
        assertTrue(chain.isClaim(k), "claimed");
    }

    function _endOpening(KnomosisClaimChain.Claim memory k) internal returns (bytes memory) {
        return _open(k, 59 + 60 * (_segments(k.period, 59) - 1));
    }

    function _settle(KnomosisClaimChain.Claim memory k) internal {
        chain.settle(k, _endOpening(k), none);
    }

    /// Five slots in turn 0 and one in turn 59 of a period: three segments
    /// that do something.
    function _record(uint256 period) internal {
        inbox.record(period * 60, 5);
        inbox.record(period * 60 + 59, 1);
    }

    /// Period 0 with batches, closed, and a true claim of it.
    function _claimed() internal returns (KnomosisClaimChain.Claim memory) {
        _record(0);
        uint256 bond = _lock(alice);
        _goto(_closes(0));
        return _claim(alice, bond, 0, GENESIS, _truth(0, GENESIS));
    }

    function _expect(bytes4 selector) internal {
        vm.expectRevert(selector);
    }

    function _join(address who, uint256 bond, uint256 from, KnomosisClaimChain.Claim memory k)
        internal
        returns (KnomosisClaimChain.Claim memory joined)
    {
        bytes32 named = blockhash(vm.getBlockNumber() - 1);
        vm.prank(who);
        chain.join(bond, bytes32(from), k, vm.getBlockNumber() - 1, named);
        joined = KnomosisClaimChain.Claim(
            bond, k.period, bytes32(from), k.blobs, k.oldest, vm.getBlockNumber() - start, vm.getBlockTimestamp()
        );
        assertTrue(chain.isClaim(joined));
    }

    function _dead(uint256 bond) internal pure returns (uint256[] memory out) {
        out = new uint256[](1);
        out[0] = bond;
    }
}
