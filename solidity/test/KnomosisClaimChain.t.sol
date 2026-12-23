// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Test} from "forge-std/Test.sol";
import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {IKnomosisInbox} from "src/interfaces/IKnomosisInbox.sol";
import {IKnomosisRefuter} from "src/interfaces/IKnomosisRefuter.sol";
import {BlobDomain} from "src/lib/BlobDomain.sol";
import {ElementOpening} from "src/lib/ElementOpening.sol";

/// @notice An inbox that says what a test tells it.
contract TestInbox is IKnomosisInbox {
    mapping(uint256 => uint256) public slots;
    mapping(uint256 => bool) public hasBatch;
    mapping(uint256 => uint256) public reposted;

    function record(uint256 turn, uint256 count) external {
        slots[turn] += count;
        hasBatch[turn / 60] = true;
    }

    function postAgain(uint256 period, uint256 inBlock) external {
        reposted[period] = inBlock;
    }
}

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

/// @title KnomosisClaimChainTest
/// @notice The rules of `LegalKernel/FaultProof/ClaimChain.lean`, one by one.
/// @dev    Blobs are made up: the precompile is told what each element is.
///         `ElementOpening.t.sol` opens real ones.
contract KnomosisClaimChainTest is Test {
    uint256 internal constant BOND = 17 ether;
    uint256 internal constant GENESIS = 1000;
    uint256 internal constant NOT_A_ROOT = 1 << 248;

    uint256 internal constant PERIOD = 1800;
    uint256 internal constant STAND = 50_400;
    uint256 internal constant DAY = 7200;
    uint256 internal constant EXIT = 216_000;

    TestInbox internal inbox;
    KnomosisClaimChain internal chain;
    uint256 internal start;

    address internal alice = makeAddr("alice");
    address internal bob = makeAddr("bob");

    /// What each made-up blob holds.
    mapping(bytes32 blob => uint256[]) internal held;
    uint256[] internal none;

    function setUp() public {
        vm.roll(5_000_000);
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
        vm.roll(start + blockNumber);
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
        return slots == 0 ? 1 : (slots + 7) / 8;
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
        k = KnomosisClaimChain.Claim(bond, period, bytes32(from), _attach(roots), made, made);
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

    /// Nine slots in turn 0 and one in turn 59 of a period: three segments
    /// that do something.
    function _record(uint256 period) internal {
        inbox.record(period * 60, 9);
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

    // ------------------------------------------------------------ The start

    function test_genesis_has_to_be_a_node() public {
        TestRefuter refuter = new TestRefuter(inbox);
        _expect(KnomosisClaimChain.NotARoot.selector);
        new KnomosisClaimChain(inbox, refuter, BOND, bytes32((GENESIS << 8) | 1));
    }

    function test_a_claim_settles_after_seven_days_and_its_bond_is_free_a_day_later() public {
        KnomosisClaimChain.Claim memory k = _claimed();
        bytes memory end = _endOpening(k);

        _goto(k.since + STAND - 1);
        _expect(KnomosisClaimChain.CannotSettle.selector);
        chain.settle(k, end, none);

        _goto(k.since + STAND);
        _expect(KnomosisClaimChain.NoRecord.selector);
        chain.confirmedStateRoot(0);
        chain.settle(k, end, none);
        assertEq(chain.marker(), 1);
        assertEq(chain.confirmedStateRoot(0), bytes32(((GENESIS + 3) << 8) | 2), "whole root");

        vm.startPrank(alice);
        _goto(k.since + STAND + DAY - 1);
        _expect(KnomosisClaimChain.BondNotFree.selector);
        chain.release(k.bond);
        _goto(k.since + STAND + DAY);
        chain.release(k.bond);
        assertEq(alice.balance, 100 ether);
        _expect(KnomosisClaimChain.NotYourBond.selector);
        chain.release(k.bond);
        vm.stopPrank();
    }

    // --------------------------------------------------------------- Bonds

    function test_a_bond_has_one_size_and_one_owner() public {
        vm.prank(alice);
        _expect(KnomosisClaimChain.WrongBond.selector);
        chain.lockBond{value: BOND - 1}();
        uint256 bond = _lock(alice);
        vm.prank(bob);
        _expect(KnomosisClaimChain.NotYourBond.selector);
        chain.release(bond);
        vm.prank(alice);
        chain.release(bond);
        assertEq(_lock(alice), bond + 1, "no number twice");
    }

    function test_a_bond_waits_for_the_last_of_its_periods() public {
        _record(0);
        _record(1);
        uint256 bond = _lock(alice);
        _goto(_closes(1));
        // The later one first.
        KnomosisClaimChain.Claim memory k1 =
            _claim(alice, bond, 1, GENESIS + 3, _truth(1, GENESIS + 3));
        KnomosisClaimChain.Claim memory k0 = _claim(alice, bond, 0, GENESIS, _truth(0, GENESIS));
        _goto(k0.since + STAND);
        _settle(k0);
        _goto(k0.since + STAND + DAY);
        vm.prank(alice);
        _expect(KnomosisClaimChain.BondNotFree.selector);
        chain.release(bond);
        _settle(k1);
        _goto(k0.since + STAND + 2 * DAY);
        vm.prank(alice);
        chain.release(bond);
    }

    // --------------------------------------------------------- When to claim

    function _refuseClaim(address who, uint256 bond, uint256 period, bytes4 selector) internal {
        _attach(_truth(period, GENESIS));
        bytes32 named = blockhash(vm.getBlockNumber() - 1);
        vm.prank(who);
        _expect(selector);
        chain.claim(bond, period, bytes32(GENESIS), vm.getBlockNumber() - 1, named, true);
    }

    function test_a_period_is_claimed_once_closed_and_while_its_data_is_young() public {
        uint256 bond = _lock(alice);
        _record(0);
        _goto(_closes(0) - 1);
        _refuseClaim(alice, bond, 0, KnomosisClaimChain.NotClaimable.selector);
        _goto(_closes(0));
        _refuseClaim(bob, bond, 0, KnomosisClaimChain.NotYourBond.selector);
        _goto(72_000);
        _refuseClaim(alice, bond, 0, KnomosisClaimChain.NotClaimable.selector);
        // Its blobs are posted again.
        inbox.postAgain(0, 72_000);
        _claim(alice, bond, 0, GENESIS, _truth(0, GENESIS));
    }

    function test_a_claim_has_to_end_before_the_exit_opens() public {
        _record(0);
        uint256 bond = _lock(alice);
        uint256 last = PERIOD + EXIT - STAND;
        inbox.postAgain(0, last);
        _goto(last + 1);
        _refuseClaim(alice, bond, 0, KnomosisClaimChain.NotClaimable.selector);
        _goto(last);
        _claim(alice, bond, 0, GENESIS, _truth(0, GENESIS));
    }

    function test_an_empty_or_settled_period_takes_no_claim() public {
        uint256 bond = _lock(alice);
        _goto(_closes(0));
        _refuseClaim(alice, bond, 0, KnomosisClaimChain.NotClaimable.selector);
        chain.settleEmpty();
        inbox.record(0, 1);
        _refuseClaim(alice, bond, 0, KnomosisClaimChain.NotClaimable.selector);
    }

    function test_the_named_block_is_a_recent_one_after_the_period() public {
        _record(0);
        uint256 bond = _lock(alice);
        _goto(_closes(0) + 1);
        _attach(_truth(0, GENESIS));
        uint256 tip = vm.getBlockNumber() - 1;
        bytes32 before = blockhash(tip - 2);
        bytes32 named = blockhash(tip - 1);
        vm.startPrank(alice);
        _expect(KnomosisClaimChain.WrongBlock.selector);
        chain.claim(bond, 0, bytes32(GENESIS), tip - 2, before, true);
        _expect(KnomosisClaimChain.WrongBlock.selector);
        chain.claim(bond, 0, bytes32(GENESIS), tip, named, true);
        // A block L1 no longer knows has the hash 0.
        vm.roll(vm.getBlockNumber() + 300);
        _expect(KnomosisClaimChain.WrongBlock.selector);
        chain.claim(bond, 0, bytes32(GENESIS), tip - 1, 0, true);
        vm.roll(vm.getBlockNumber() - 300);
        chain.claim(bond, 0, bytes32(GENESIS), tip - 1, named, true);
        vm.stopPrank();
    }

    function test_a_start_is_a_root() public {
        _record(0);
        uint256 bond = _lock(alice);
        _goto(_closes(0));
        _attach(_truth(0, GENESIS));
        bytes32 named = blockhash(vm.getBlockNumber() - 1);
        vm.prank(alice);
        _expect(KnomosisClaimChain.NotARoot.selector);
        chain.claim(bond, 0, bytes32(NOT_A_ROOT), vm.getBlockNumber() - 1, named, true);
    }

    function test_a_period_is_claimed_once_and_its_place_is_used_again() public {
        KnomosisClaimChain.Claim memory k = _claimed();
        _refuseClaim(alice, k.bond, 0, KnomosisClaimChain.AlreadyClaimed.selector);
        _goto(k.since + STAND);
        _settle(k);
        _record(128);
        _goto(_closes(127));
        for (uint256 p = 1; p < 128; ++p) {
            chain.settleEmpty();
        }
        _goto(_closes(128));
        KnomosisClaimChain.Claim memory later =
            _claim(alice, k.bond, 128, GENESIS + 3, _truth(128, GENESIS + 3));
        assertFalse(chain.isClaim(k), "the older one is gone");
        _goto(later.since + STAND);
        _settle(later);
        assertEq(chain.confirmedStateRoot(1), bytes32(((GENESIS + 3) << 8) | 2));
        _expect(KnomosisClaimChain.NoRecord.selector);
        chain.confirmedStateRoot(0);
    }

    /// Whatever is changed in a claim, it is no longer that claim.
    function testFuzz_only_the_claim_itself_is_known(uint256 field, uint256 value) public {
        KnomosisClaimChain.Claim memory k = _claimed();
        bytes32 word = keccak256(abi.encode(k));
        field = bound(field, 0, 5);
        if (field == 0) k.bond = value;
        if (field == 1) k.period = value;
        if (field == 2) k.start = bytes32(value);
        if (field == 3) k.blobs[0] = bytes32(value);
        if (field == 4) k.oldest = value;
        if (field == 5) k.since = value;
        vm.assume(keccak256(abi.encode(k)) != word);
        assertFalse(chain.isClaim(k));
    }

    // -------------------------------------------- Claims in several transactions

    function test_a_claim_with_blobs_to_come_is_not_a_claim_yet() public {
        _record(0);
        uint256 bond = _lock(alice);
        uint256 other = _lock(bob);
        _goto(_closes(0));
        uint256 made = _closes(0);
        uint256[] memory roots = _truth(0, GENESIS);
        bytes32[] memory blobs = _attach(roots);
        vm.prank(alice);
        chain.claim(
            bond,
            0,
            bytes32(GENESIS),
            vm.getBlockNumber() - 1,
            blockhash(vm.getBlockNumber() - 1),
            false
        );
        KnomosisClaimChain.Claim memory k =
            KnomosisClaimChain.Claim(bond, 0, bytes32(GENESIS), blobs, made, 0);
        assertTrue(chain.isClaim(k));
        KnomosisClaimChain.Claim memory whole =
            _claim(bob, other, 0, GENESIS, _truth(0, GENESIS + 1));

        bytes memory opening = _open(k, 0);
        bytes memory end = _endOpening(k);
        bytes memory otherOpening = _open(whole, 0);
        bytes32 named = blockhash(vm.getBlockNumber() - 1);
        bytes4 no = KnomosisClaimChain.NoSuchClaim.selector;
        _expect(no);
        chain.refute(k, _seg(0, 0), "", opening, "");
        _expect(no);
        chain.showRival(k, whole, _seg(0, 0), opening, otherOpening);
        _expect(no);
        chain.showRival(whole, k, _seg(0, 0), otherOpening, opening);
        uint256 third = _lock(bob);
        vm.prank(bob);
        _expect(no);
        chain.join(third, bytes32(GENESIS), k, vm.getBlockNumber() - 1, named);

        // Its time runs from the last.
        _goto(made + 100);
        uint256[] memory more = new uint256[](1);
        more[0] = 7;
        bytes32 second = _blob(more);
        vm.blobhashes(_one(second));
        vm.prank(bob);
        _expect(KnomosisClaimChain.NotYourBond.selector);
        chain.addBlobs(k, true);
        vm.prank(alice);
        chain.addBlobs(k, true);
        k.blobs = new bytes32[](2);
        k.blobs[0] = blobs[0];
        k.blobs[1] = second;
        k.since = made + 100;
        assertTrue(chain.isClaim(k), "both blobs, the first one's age");
        vm.prank(alice);
        _expect(no);
        chain.addBlobs(k, true);

        _goto(made + STAND);
        _expect(KnomosisClaimChain.CannotSettle.selector);
        chain.settle(k, end, none);
        _goto(made + 100 + STAND);
        chain.settle(k, end, none);
    }

    function test_a_claim_has_one_to_six_blobs_and_young_ones() public {
        _record(0);
        uint256 bond = _lock(alice);
        uint256 made = _closes(0);
        _goto(made);
        bytes32 named = blockhash(vm.getBlockNumber() - 1);
        bytes32[] memory blobs = new bytes32[](7);
        for (uint256 i = 0; i < 7; ++i) {
            blobs[i] = keccak256(abi.encode(i));
        }
        vm.startPrank(alice);
        _expect(KnomosisClaimChain.WrongBlobs.selector);
        chain.claim(bond, 0, bytes32(GENESIS), vm.getBlockNumber() - 1, named, true);
        vm.blobhashes(blobs);
        _expect(KnomosisClaimChain.WrongBlobs.selector);
        chain.claim(bond, 0, bytes32(GENESIS), vm.getBlockNumber() - 1, named, true);
        assembly ("memory-safe") {
            mstore(blobs, 6)
        }
        vm.blobhashes(blobs);
        chain.claim(bond, 0, bytes32(GENESIS), vm.getBlockNumber() - 1, named, false);
        KnomosisClaimChain.Claim memory k =
            KnomosisClaimChain.Claim(bond, 0, bytes32(GENESIS), blobs, made, 0);
        assertTrue(chain.isClaim(k));
        vm.blobhashes(_one(blobs[0]));
        _expect(KnomosisClaimChain.WrongBlobs.selector);
        chain.addBlobs(k, true);
        inbox.postAgain(0, made + 72_000);
        _goto(made + 72_000);
        _expect(KnomosisClaimChain.TooLate.selector);
        chain.addBlobs(k, true);
        vm.stopPrank();
    }

    // ------------------------------------------------------------ Joining

    function _join(uint256 bond, uint256 from, KnomosisClaimChain.Claim memory k)
        internal
        returns (KnomosisClaimChain.Claim memory joined)
    {
        bytes32 named = blockhash(vm.getBlockNumber() - 1);
        vm.prank(bob);
        chain.join(bond, bytes32(from), k, vm.getBlockNumber() - 1, named);
        joined = KnomosisClaimChain.Claim(
            bond, k.period, bytes32(from), k.blobs, k.oldest, vm.getBlockNumber() - start
        );
        assertTrue(chain.isClaim(joined));
    }

    function test_a_joined_claim_has_its_own_time() public {
        KnomosisClaimChain.Claim memory k = _claimed();
        uint256 bond = _lock(bob);
        _goto(k.since + 1000);
        KnomosisClaimChain.Claim memory joined = _join(bond, GENESIS, k);
        bytes memory end = _endOpening(joined);
        _goto(k.since + STAND);
        _expect(KnomosisClaimChain.CannotSettle.selector);
        chain.settle(joined, end, none);
        // It stands when the first one falls.
        _goto(k.since + 1000 + STAND);
        chain.settle(joined, end, none);
        assertEq(chain.marker(), 1);
    }

    function test_old_blobs_are_not_joined() public {
        KnomosisClaimChain.Claim memory k = _claimed();
        uint256 bond = _lock(bob);
        uint256 late = k.oldest + 72_000;
        inbox.postAgain(0, late);
        _goto(late);
        bytes32 named = blockhash(vm.getBlockNumber() - 1);
        vm.prank(bob);
        _expect(KnomosisClaimChain.TooLate.selector);
        chain.join(bond, bytes32(GENESIS), k, vm.getBlockNumber() - 1, named);
        _goto(late - 1);
        _join(bond, GENESIS, k);
    }

    // ---------------------------------------------------------- Refutations

    function _false(uint256 place, uint256 value)
        internal
        returns (KnomosisClaimChain.Claim memory)
    {
        _record(0);
        uint256 bond = _lock(bob);
        _goto(_closes(0));
        uint256[] memory roots = _truth(0, GENESIS);
        roots[place] = value;
        return _claim(bob, bond, 0, GENESIS, roots);
    }

    function test_a_true_root_is_not_refuted() public {
        KnomosisClaimChain.Claim memory k = _claimed();
        uint256[2][4] memory segs =
            [[uint256(0), 0], [uint256(0), 1], [uint256(1), 0], [uint256(59), 0]];
        uint256[4] memory before = [uint256(0), 0, 60, 58];
        for (uint256 i = 0; i < 4; ++i) {
            bytes memory pre = _open(k, before[i]);
            bytes memory post = _open(k, segs[i][0] + 60 * segs[i][1]);
            _expect(KnomosisClaimChain.NothingShown.selector);
            chain.refute(k, _seg(segs[i][0], segs[i][1]), pre, post, "");
            _expect(TestRefuter.BadWitness.selector);
            chain.refute(k, _seg(segs[i][0], segs[i][1]), pre, post, "bad");
        }
        assertTrue(chain.isClaim(k));
    }

    function test_a_false_first_root_is_refuted_from_the_start() public {
        KnomosisClaimChain.Claim memory k = _false(0, 5);
        bytes memory post = _open(k, 0);
        chain.refute(k, _seg(0, 0), "", post, "");
        assertFalse(chain.isClaim(k));
        (address owner,) = chain.bonds(k.bond);
        assertEq(owner, address(0));
        assertEq(address(chain).balance, BOND, "the money stays");
        _expect(KnomosisClaimChain.NoSuchClaim.selector);
        chain.refute(k, _seg(0, 0), "", post, "");
    }

    function test_a_false_root_is_refuted_from_the_segment_before() public {
        KnomosisClaimChain.Claim memory k = _false(60, 5);
        bytes memory pre = _open(k, 0);
        bytes memory post = _open(k, 60);
        chain.refute(k, _seg(0, 1), pre, post, "");
        assertFalse(chain.isClaim(k));
    }

    function test_a_false_root_is_refuted_from_the_turn_before() public {
        KnomosisClaimChain.Claim memory k = _false(1, 5);
        // The last root of turn 0 is that of its second segment.
        bytes memory pre = _open(k, 60);
        bytes memory post = _open(k, 1);
        chain.refute(k, _seg(1, 0), pre, post, "");
        assertFalse(chain.isClaim(k));
    }

    function test_a_missing_root_is_false_without_a_run() public {
        KnomosisClaimChain.Claim memory k = _false(30, NOT_A_ROOT);
        bytes memory post = _open(k, 31);
        bytes memory missing = _open(k, 30);
        // Nothing is known of what comes after it.
        _expect(KnomosisClaimChain.NothingShown.selector);
        chain.refute(k, _seg(31, 0), missing, post, "");
        chain.refute(k, _seg(30, 0), "", missing, "");
        assertFalse(chain.isClaim(k));
    }

    function test_a_claim_without_a_blob_for_a_root_is_false() public {
        // 70 segments in turn 3: the last one's place is in a second blob.
        inbox.record(3, 560);
        uint256 bond = _lock(bob);
        _goto(_closes(0));
        KnomosisClaimChain.Claim memory k = _claim(bob, bond, 0, GENESIS, _truth(0, GENESIS));
        _expect(KnomosisClaimChain.NoSuchSegment.selector);
        chain.refute(k, _seg(3, 70), "", "", "");
        _expect(KnomosisClaimChain.NoSuchSegment.selector);
        chain.refute(k, _seg(60, 0), "", "", "");
        chain.refute(k, _seg(3, 69), "", "", "");
        assertFalse(chain.isClaim(k));
    }

    function test_an_opening_of_something_else_is_refused() public {
        KnomosisClaimChain.Claim memory k = _claimed();
        bytes memory post = _open(k, 60);
        // The precompile refuses, and the call takes all the gas it gets.
        _expect(ElementOpening.BadElementOpening.selector);
        chain.refute{gas: 1_000_000}(k, _seg(0, 0), "", post, "");
        _expect(ElementOpening.BadElementOpening.selector);
        chain.refute(k, _seg(0, 0), "", abi.encodePacked(post, uint8(0)), "");
    }

    function test_one_refutation_removes_every_claim_of_the_bond() public {
        KnomosisClaimChain.Claim memory k = _false(0, 5);
        _record(1);
        _goto(_closes(1));
        KnomosisClaimChain.Claim memory good =
            _claim(bob, k.bond, 1, GENESIS + 3, _truth(1, GENESIS + 3));
        bytes memory post = _open(k, 0);
        chain.refute(k, _seg(0, 0), "", post, "");
        assertFalse(chain.isClaim(good));
        _refuseClaim(bob, k.bond, 1, KnomosisClaimChain.NotYourBond.selector);
    }

    function test_a_settled_period_is_not_refuted() public {
        KnomosisClaimChain.Claim memory k = _false(0, 5);
        bytes memory post = _open(k, 0);
        _goto(k.since + STAND);
        _settle(k);
        _expect(KnomosisClaimChain.TooLate.selector);
        chain.refute(k, _seg(0, 0), "", post, "");
    }

    // --------------------------------------------------------------- Rivals

    function _rivals()
        internal
        returns (KnomosisClaimChain.Claim memory good, KnomosisClaimChain.Claim memory bad)
    {
        good = _claimed();
        uint256 bond = _lock(bob);
        uint256[] memory roots = _truth(0, GENESIS);
        roots[59] = 9;
        bad = _claim(bob, bond, 0, GENESIS, roots);
    }

    function _dead(uint256 bond) internal pure returns (uint256[] memory out) {
        out = new uint256[](1);
        out[0] = bond;
    }

    function test_a_claim_waits_for_its_rival_to_go() public {
        (KnomosisClaimChain.Claim memory good, KnomosisClaimChain.Claim memory bad) = _rivals();
        bytes memory opening = _open(good, 59);
        bytes memory other = _open(bad, 59);
        chain.showRival(good, bad, _seg(59, 0), opening, other);
        assertEq(chain.rivalCount(good.bond, 0), 1);
        _expect(KnomosisClaimChain.NothingShown.selector);
        chain.showRival(good, bad, _seg(59, 0), opening, other);
        chain.showRival(bad, good, _seg(59, 0), other, opening);

        _goto(good.since + STAND);
        _expect(KnomosisClaimChain.CannotSettle.selector);
        chain.settle(good, opening, none);
        _expect(KnomosisClaimChain.CannotSettle.selector);
        chain.settle(bad, other, none);
        // A living rival is not struck off.
        _expect(KnomosisClaimChain.NothingShown.selector);
        chain.settle(good, opening, _dead(bad.bond));

        bytes memory pre = _open(bad, 58);
        chain.refute(bad, _seg(59, 0), pre, other, "");
        // It is named, and only once.
        _expect(KnomosisClaimChain.CannotSettle.selector);
        chain.settle(good, opening, none);
        uint256[] memory twice = new uint256[](2);
        (twice[0], twice[1]) = (bad.bond, bad.bond);
        _expect(KnomosisClaimChain.NothingShown.selector);
        chain.settle(good, opening, twice);
        chain.settle(good, opening, _dead(bad.bond));
        assertEq(chain.marker(), 1);
    }

    function test_rivals_are_struck_off_ahead_of_settlement() public {
        (KnomosisClaimChain.Claim memory good, KnomosisClaimChain.Claim memory bad) = _rivals();
        bytes memory opening = _open(good, 59);
        bytes memory other = _open(bad, 59);
        bytes memory pre = _open(bad, 58);
        chain.showRival(good, bad, _seg(59, 0), opening, other);
        chain.refute(bad, _seg(59, 0), pre, other, "");
        chain.clearRivals(good.bond, 0, _dead(bad.bond));
        _goto(good.since + STAND);
        chain.settle(good, opening, none);
    }

    function test_rivals_have_one_start_and_different_roots() public {
        (KnomosisClaimChain.Claim memory good, KnomosisClaimChain.Claim memory bad) = _rivals();
        bytes memory opening = _open(good, 58);
        bytes memory other = _open(bad, 58);
        _expect(KnomosisClaimChain.NothingShown.selector);
        chain.showRival(good, bad, _seg(58, 0), opening, other);
        _expect(KnomosisClaimChain.NothingShown.selector);
        chain.showRival(good, good, _seg(58, 0), opening, opening);
        uint256 bond = _lock(bob);
        KnomosisClaimChain.Claim memory elsewhere = _join(bond, 7, bad);
        opening = _open(good, 59);
        other = _open(elsewhere, 59);
        _expect(KnomosisClaimChain.NothingShown.selector);
        chain.showRival(good, elsewhere, _seg(59, 0), opening, other);
    }

    function test_two_missing_roots_do_not_differ() public {
        _record(0);
        uint256 a = _lock(alice);
        uint256 b = _lock(bob);
        _goto(_closes(0));
        uint256[] memory roots = _truth(0, GENESIS);
        roots[5] = NOT_A_ROOT;
        KnomosisClaimChain.Claim memory k = _claim(alice, a, 0, GENESIS, roots);
        roots[5] = NOT_A_ROOT + 1;
        KnomosisClaimChain.Claim memory l = _claim(bob, b, 0, GENESIS, roots);
        bytes memory opening = _open(k, 5);
        bytes memory other = _open(l, 5);
        _expect(KnomosisClaimChain.NothingShown.selector);
        chain.showRival(k, l, _seg(5, 0), opening, other);
    }

    function test_a_rival_shown_in_the_last_day_does_not_count() public {
        (KnomosisClaimChain.Claim memory good, KnomosisClaimChain.Claim memory bad) = _rivals();
        bytes memory opening = _open(good, 59);
        bytes memory other = _open(bad, 59);
        _goto(good.since + STAND - DAY);
        _expect(KnomosisClaimChain.TooLate.selector);
        chain.showRival(good, bad, _seg(59, 0), opening, other);
        _goto(good.since + STAND - DAY - 1);
        chain.showRival(good, bad, _seg(59, 0), opening, other);
    }

    // ------------------------------------------- What settlement shows false

    function test_a_false_start_burns_when_the_marker_comes() public {
        _record(1);
        uint256 bond = _lock(bob);
        _goto(_closes(1));
        KnomosisClaimChain.Claim memory k = _claim(bob, bond, 1, 7, _truth(1, 7));
        _expect(KnomosisClaimChain.NoRecord.selector);
        chain.burnStart(k);
        chain.settleEmpty();
        chain.burnStart(k);
        assertFalse(chain.isClaim(k));
    }

    function test_a_false_start_neither_settles_nor_hides_a_true_one() public {
        KnomosisClaimChain.Claim memory k = _claimed();
        uint256 bond = _lock(bob);
        KnomosisClaimChain.Claim memory bad = _claim(bob, bond, 0, 7, _truth(0, 7));
        bytes memory end = _endOpening(bad);
        _goto(k.since + STAND);
        _expect(KnomosisClaimChain.CannotSettle.selector);
        chain.settle(bad, end, none);
        _expect(KnomosisClaimChain.NothingShown.selector);
        chain.burnStart(k);
        chain.burnStart(bad);
    }

    function test_a_claim_unlike_the_settled_one_burns() public {
        (KnomosisClaimChain.Claim memory good, KnomosisClaimChain.Claim memory bad) = _rivals();
        bytes memory opening = _open(good, 59);
        bytes memory other = _open(bad, 59);
        bytes memory same = _open(good, 58);
        bytes memory otherSame = _open(bad, 58);
        bytes4 no = KnomosisClaimChain.NothingShown.selector;
        _expect(KnomosisClaimChain.NoRecord.selector);
        chain.burnSettled(bad, _seg(59, 0), other, good.blobs, opening);
        _goto(good.since + STAND);
        chain.settle(good, opening, none);
        _expect(no);
        chain.burnSettled(good, _seg(59, 0), opening, good.blobs, opening);
        _expect(no);
        chain.burnSettled(bad, _seg(58, 0), otherSame, good.blobs, same);
        _expect(no);
        chain.burnSettled(good, _seg(59, 0), opening, bad.blobs, other);
        chain.burnSettled(bad, _seg(59, 0), other, good.blobs, opening);
        assertFalse(chain.isClaim(bad));
        assertTrue(chain.isClaim(good));
    }

    // ---------------------------------------------------------- Settlement

    function test_periods_settle_in_order() public {
        _record(0);
        _record(1);
        uint256 bond = _lock(alice);
        _goto(_closes(1));
        KnomosisClaimChain.Claim memory k0 = _claim(alice, bond, 0, GENESIS, _truth(0, GENESIS));
        KnomosisClaimChain.Claim memory k1 =
            _claim(alice, bond, 1, GENESIS + 3, _truth(1, GENESIS + 3));
        bytes memory end = _endOpening(k1);
        _goto(k1.since + STAND);
        _expect(KnomosisClaimChain.CannotSettle.selector);
        chain.settle(k1, end, none);
        _settle(k0);
        _settle(k1);
        assertEq(chain.confirmedStateRoot(1), bytes32(((GENESIS + 6) << 8) | 2));
        assertEq(chain.confirmedStateRoot(0), bytes32(((GENESIS + 3) << 8) | 2));
    }

    function test_an_empty_period_settles_by_itself() public {
        _record(1);
        _goto(_closes(0) - 1);
        _expect(KnomosisClaimChain.CannotSettle.selector);
        chain.settleEmpty();
        _goto(_closes(1));
        chain.settleEmpty();
        assertEq(chain.confirmedStateRoot(0), bytes32((GENESIS << 8) | 2));
        _expect(KnomosisClaimChain.CannotSettle.selector);
        chain.settleEmpty();
    }

    function test_a_claim_without_an_end_does_not_settle() public {
        KnomosisClaimChain.Claim memory k = _false(59, NOT_A_ROOT);
        bytes memory end = _endOpening(k);
        _goto(k.since + STAND);
        _expect(KnomosisClaimChain.CannotSettle.selector);
        chain.settle(k, end, none);
    }

    // -------------------------------------------------------------- The end

    function test_a_stuck_chain_closes_after_a_month_and_a_day() public {
        KnomosisClaimChain.Claim memory k = _claimed();
        _false(0, 5);
        uint256 end = PERIOD + EXIT + DAY;
        _goto(end - 1);
        _expect(KnomosisClaimChain.CannotClose.selector);
        chain.close();
        _goto(end);
        chain.close();
        assertEq(chain.closed(), end + 1);

        bytes4 no = KnomosisClaimChain.IsClosed.selector;
        bytes memory opening = _endOpening(k);
        _expect(no);
        chain.close();
        _expect(no);
        chain.settle(k, opening, none);
        _expect(no);
        chain.settleEmpty();
        _expect(no);
        chain.showRival(k, k, _seg(0, 0), "", "");
        _expect(no);
        chain.join(k.bond, k.start, k, 0, 0);
        _expect(no);
        chain.addBlobs(k, true);
        _expect(no);
        chain.claim(k.bond, 0, k.start, 0, 0, true);
        vm.prank(alice);
        _expect(no);
        chain.lockBond{value: BOND}();
    }

    function test_after_the_end_false_claims_burn_for_a_day_and_then_bonds_are_free() public {
        KnomosisClaimChain.Claim memory k = _claimed();
        uint256 bond = _lock(bob);
        uint256[] memory roots = _truth(0, GENESIS);
        roots[0] = 5;
        KnomosisClaimChain.Claim memory bad = _claim(bob, bond, 0, GENESIS, roots);
        uint256 end = PERIOD + EXIT + DAY;
        _goto(end);
        chain.close();
        bytes memory post = _open(bad, 0);
        chain.refute(bad, _seg(0, 0), "", post, "");
        vm.startPrank(alice);
        _goto(end + DAY - 1);
        _expect(KnomosisClaimChain.BondNotFree.selector);
        chain.release(k.bond);
        _goto(end + DAY);
        chain.release(k.bond);
        vm.stopPrank();
        assertEq(address(chain).balance, BOND, "what burned stays");
    }

    function test_an_idle_chain_does_not_close() public {
        _goto(10 * EXIT);
        _expect(KnomosisClaimChain.CannotClose.selector);
        chain.close();
    }

    // ----------------------------------------------------------- The pause

    function test_a_turn_is_paused_by_the_period_nine_days_before_it_opens() public {
        // Turn 2160 opens at block 64,800, nine days after period 0 did.
        assertFalse(chain.paused(2160));
        assertTrue(chain.paused(2161));
        _goto(64_830);
        chain.settleEmpty();
        assertFalse(chain.paused(2161), "settled when it opened");
        assertTrue(chain.paused(2221), "period 1 is not");
        _goto(66_631);
        chain.settleEmpty();
        assertTrue(chain.paused(2221), "settled too late for it");
        assertFalse(chain.paused(2222));
    }
}
