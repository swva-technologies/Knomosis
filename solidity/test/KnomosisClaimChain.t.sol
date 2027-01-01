// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {ElementOpening} from "src/lib/ElementOpening.sol";
import {ClaimTestBase, TestRefuter} from "./utils/ClaimTestBase.sol";
import {RefundAssert} from "./utils/RefundAssert.sol";

/// @title KnomosisClaimChainTest
/// @notice The rules of `LegalKernel/FaultProof/ClaimChain.lean`, one by one.
contract KnomosisClaimChainTest is ClaimTestBase, RefundAssert {
    // ------------------------------------------------------------ The start

    function test_genesis_has_to_be_a_node() public {
        TestRefuter refuter = new TestRefuter(inbox);
        _expect(KnomosisClaimChain.NotARoot.selector);
        new KnomosisClaimChain(inbox, refuter, BOND, bytes32((GENESIS << 8) | 3));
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

    function test_a_period_takes_no_claim_once_notice_may_be_given() public {
        _record(0);
        uint256 bond = _lock(alice);
        uint256 last = PERIOD + EXIT - 1;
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
        _record(176);
        _goto(_closes(175));
        for (uint256 p = 1; p < 176; ++p) {
            chain.settleEmpty();
        }
        _goto(_closes(176));
        KnomosisClaimChain.Claim memory later =
            _claim(alice, k.bond, 176, GENESIS + 3, _truth(176, GENESIS + 3));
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
            KnomosisClaimChain.Claim(bond, 0, bytes32(GENESIS), blobs, made, 0, 0);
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
        (k.since, k.time) = (made + 100, vm.getBlockTimestamp());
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

    function test_a_claim_has_one_to_twelve_blobs_and_young_ones() public {
        _record(0);
        uint256 bond = _lock(alice);
        uint256 made = _closes(0);
        _goto(made);
        bytes32 named = blockhash(vm.getBlockNumber() - 1);
        bytes32[] memory blobs = new bytes32[](13);
        for (uint256 i = 0; i < 13; ++i) {
            blobs[i] = keccak256(abi.encode(i));
        }
        vm.startPrank(alice);
        _expect(KnomosisClaimChain.WrongBlobs.selector);
        chain.claim(bond, 0, bytes32(GENESIS), vm.getBlockNumber() - 1, named, true);
        vm.blobhashes(blobs);
        _expect(KnomosisClaimChain.WrongBlobs.selector);
        chain.claim(bond, 0, bytes32(GENESIS), vm.getBlockNumber() - 1, named, true);
        assembly ("memory-safe") {
            mstore(blobs, 12)
        }
        vm.blobhashes(blobs);
        chain.claim(bond, 0, bytes32(GENESIS), vm.getBlockNumber() - 1, named, false);
        KnomosisClaimChain.Claim memory k =
            KnomosisClaimChain.Claim(bond, 0, bytes32(GENESIS), blobs, made, 0, 0);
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

    function test_a_joined_claim_has_its_own_time() public {
        KnomosisClaimChain.Claim memory k = _claimed();
        uint256 bond = _lock(bob);
        _goto(k.since + 1000);
        KnomosisClaimChain.Claim memory joined = _join(bob, bond, GENESIS, k);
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
        _join(bob, bond, GENESIS, k);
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

    /// forge-config: default.isolate = true
    function test_a_refuter_gets_its_gas_back() public {
        KnomosisClaimChain.Claim memory k = _false(0, 5);
        bytes memory post = _open(k, 0);
        vm.fee(100 gwei);
        address carol = address(0xCA501);
        vm.deal(carol, 1 ether);
        vm.prank(carol);
        chain.refute(k, _seg(0, 0), "", post, "");
        assertRefunded(carol.balance - 1 ether, 100 gwei, 0);
        assertEq(address(chain).balance + carol.balance, BOND + 1 ether, "the rest stays");
    }

    function test_a_refund_is_at_most_the_bond() public {
        KnomosisClaimChain.Claim memory k = _false(0, 5);
        _lock(alice);
        bytes memory post = _open(k, 0);
        vm.fee(1 ether);
        address carol = address(0xCA501);
        vm.deal(carol, 1 ether);
        vm.prank(carol);
        chain.refute(k, _seg(0, 0), "", post, "");
        assertEq(carol.balance, BOND + 1 ether);
        assertEq(address(chain).balance, BOND, "the other bond is whole");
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

    function test_what_is_no_root_is_false() public {
        KnomosisClaimChain.Claim memory k = _false(30, NOT_A_ROOT);
        bytes memory pre = _open(k, 29);
        bytes memory post = _open(k, 30);
        chain.refute(k, _seg(30, 0), pre, post, "");
        assertFalse(chain.isClaim(k));
    }

    function test_a_claim_without_a_blob_for_a_root_is_false() public {
        // 70 segments in turn 3: the last one's place is in a second blob.
        inbox.record(3, 280);
        uint256 bond = _lock(bob);
        _goto(_closes(0));
        KnomosisClaimChain.Claim memory k = _claim(bob, bond, 0, GENESIS, _truth(0, GENESIS));
        _expect(KnomosisClaimChain.NoSuchSegment.selector);
        chain.refute(k, _seg(3, 70), "", "", "");
        _expect(KnomosisClaimChain.NoSuchSegment.selector);
        chain.refute(k, _seg(60, 0), "", "", "");
        // Nothing is known of what comes after it.
        bytes memory next = _open(k, 4);
        _expect(KnomosisClaimChain.NothingShown.selector);
        chain.refute(k, _seg(4, 0), "", next, "");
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
        KnomosisClaimChain.Claim memory elsewhere = _join(bob, bond, 7, bad);
        opening = _open(good, 59);
        other = _open(elsewhere, 59);
        _expect(KnomosisClaimChain.NothingShown.selector);
        chain.showRival(good, elsewhere, _seg(59, 0), opening, other);
    }

    function test_two_missing_roots_do_not_differ() public {
        // 70 segments in turn 3: the last one's place is in a second blob.
        inbox.record(3, 280);
        uint256 a = _lock(alice);
        uint256 b = _lock(bob);
        _goto(_closes(0));
        KnomosisClaimChain.Claim memory k = _claim(alice, a, 0, GENESIS, _truth(0, GENESIS));
        KnomosisClaimChain.Claim memory l = _claim(bob, b, 0, GENESIS, _truth(0, GENESIS + 1));
        _expect(KnomosisClaimChain.NothingShown.selector);
        chain.showRival(k, l, _seg(3, 69), "", "");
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
        inbox.record(59, 560);
        uint256 bond = _lock(alice);
        _goto(_closes(0));
        KnomosisClaimChain.Claim memory k = _claim(alice, bond, 0, GENESIS, _truth(0, GENESIS));
        _goto(k.since + STAND);
        _expect(KnomosisClaimChain.CannotSettle.selector);
        chain.settle(k, "", none);
    }

    // -------------------------------------------------------------- The end

    function test_a_stuck_chain_closes_after_a_month_and_a_day() public {
        KnomosisClaimChain.Claim memory k = _claimed();
        _false(0, 5);
        bytes4 early = KnomosisClaimChain.CannotClose.selector;
        uint256 end = PERIOD + EXIT + NOTICE;
        _goto(PERIOD + EXIT - 1);
        _expect(early);
        chain.giveNotice();
        _expect(early);
        chain.close();
        _goto(PERIOD + EXIT);
        chain.giveNotice();
        // A second notice would move the day on which the chain can be closed.
        _goto(PERIOD + EXIT + 1);
        _expect(early);
        chain.giveNotice();
        _goto(end - 1);
        _expect(early);
        chain.close();
        _goto(end);
        chain.close();
        assertEq(chain.closed(), vm.getBlockTimestamp());

        bytes4 no = KnomosisClaimChain.IsClosed.selector;
        bytes memory opening = _endOpening(k);
        _expect(no);
        chain.giveNotice();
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
        uint256 end = PERIOD + EXIT + NOTICE;
        _closeOver(0);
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
        chain.giveNotice();
    }

    /// A notice is about one period: once that has settled nobody can close the
    /// chain by it, and the next period takes a notice of its own.
    function test_a_notice_ends_with_its_period() public {
        KnomosisClaimChain.Claim memory k = _claimed();
        _record(1);
        _goto(PERIOD + EXIT);
        chain.giveNotice();
        _settle(k);
        _goto(PERIOD + EXIT + NOTICE);
        _expect(KnomosisClaimChain.CannotClose.selector);
        chain.close();
        chain.giveNotice();
        _goto(PERIOD + EXIT + 2 * NOTICE);
        chain.close();
    }

    // ----------------------------------------------------------- Two clocks

    /// An L1 with a block every six seconds: every window lasts its time.
    function test_quick_blocks_shorten_no_window() public {
        (KnomosisClaimChain.Claim memory good, KnomosisClaimChain.Claim memory bad) = _rivals();
        bytes memory opening = _open(good, 59);
        bytes memory other = _open(bad, 59);
        bytes memory before = _open(bad, 58);
        bytes memory end = _endOpening(good);
        vm.roll(start + good.since + STAND);
        vm.warp(good.time + 6 days - 1);
        chain.showRival(good, bad, _seg(59, 0), opening, other);
        vm.warp(good.time + 6 days);
        _expect(KnomosisClaimChain.TooLate.selector);
        chain.showRival(bad, good, _seg(59, 0), other, opening);
        chain.refute(bad, _seg(59, 0), before, other, "");
        vm.warp(good.time + 7 days - 1);
        _expect(KnomosisClaimChain.CannotSettle.selector);
        chain.settle(good, end, _dead(bad.bond));
        vm.warp(good.time + 7 days);
        chain.settle(good, end, _dead(bad.bond));
        vm.roll(start + good.since + STAND + DAY);
        vm.warp(good.time + 8 days - 1);
        vm.startPrank(alice);
        _expect(KnomosisClaimChain.BondNotFree.selector);
        chain.release(good.bond);
        vm.warp(good.time + 8 days);
        chain.release(good.bond);
        vm.stopPrank();
    }

    /// An L1 that stands still: every window has its blocks.
    function test_a_standstill_shortens_no_window() public {
        (KnomosisClaimChain.Claim memory good, KnomosisClaimChain.Claim memory bad) = _rivals();
        bytes memory opening = _open(good, 59);
        bytes memory other = _open(bad, 59);
        bytes memory before = _open(bad, 58);
        bytes memory end = _endOpening(good);
        vm.warp(good.time + 30 days);
        vm.roll(start + good.since + STAND - DAY - 1);
        chain.showRival(good, bad, _seg(59, 0), opening, other);
        vm.roll(start + good.since + STAND - DAY);
        _expect(KnomosisClaimChain.TooLate.selector);
        chain.showRival(bad, good, _seg(59, 0), other, opening);
        chain.refute(bad, _seg(59, 0), before, other, "");
        vm.roll(start + good.since + STAND - 1);
        _expect(KnomosisClaimChain.CannotSettle.selector);
        chain.settle(good, end, _dead(bad.bond));
        vm.roll(start + good.since + STAND);
        chain.settle(good, end, _dead(bad.bond));
    }

    function test_the_notice_lasts_by_both_clocks() public {
        _claimed();
        _goto(PERIOD + EXIT);
        chain.giveNotice();
        uint256 given = vm.getBlockTimestamp();
        vm.roll(start + PERIOD + EXIT + NOTICE);
        vm.warp(given + 8 days - 1);
        _expect(KnomosisClaimChain.CannotClose.selector);
        chain.close();
        vm.roll(start + PERIOD + EXIT + NOTICE - 1);
        vm.warp(given + 8 days);
        _expect(KnomosisClaimChain.CannotClose.selector);
        chain.close();
        vm.roll(start + PERIOD + EXIT + NOTICE);
        chain.close();
    }

    // ----------------------------------------------------------- The pause

    function test_a_turn_is_paused_while_nothing_settles() public {
        // Turn 2160 opens at block 64,800, nine days after period 0 did.
        assertFalse(chain.paused(2160));
        assertTrue(chain.paused(2161));
        _goto(64_831);
        chain.settleEmpty();
        assertFalse(chain.paused(2161), "what settles later opens it again");
        // Period 1 is old from turn 2221 on, and two days without a settlement
        // are over with turn 2642.
        assertFalse(chain.paused(2221));
        assertFalse(chain.paused(2641));
        assertTrue(chain.paused(2642));
        _goto(64_831 + 2 * DAY);
        chain.settleEmpty();
        assertFalse(chain.paused(2642));
        for (uint256 p = 2; p < 30; ++p) {
            chain.settleEmpty();
        }
        // Period 30 is young, however long nothing settles.
        assertFalse(chain.paused(30 * 60 + 2160));
        assertTrue(chain.paused(30 * 60 + 2161));
    }
}
