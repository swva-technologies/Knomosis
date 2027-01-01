// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {ClaimTestBase} from "./utils/ClaimTestBase.sol";

/// @title AttackSuiteTest
/// @notice What somebody with money and patience can try against settlement.
///         No attack settles a false root, and none removes a claim of a
///         claimant that claimed only true roots.
///
/// @dev    Attacks that other tests make:
///
///         - a rival raised at the last moment, a claim that lacks a blob or
///           holds what is no root, a claim on a settled period, a claim with
///           blobs still to come, a claim made on a block that L1 took back,
///           a false refutation: `KnomosisClaimChain.t.sol`
///         - a stored partial refutation used elsewhere, a segment of as many
///           batches as it has slots, a missing or changed batch:
///           `KnomosisRefuter.t.sol`
///         - a tampered cell proof: `SmtMultiVerifier.t.sol`
///         - slots of every malformed shape: `RefutedSegments.t.sol`
///         - blobs of zeros in a turn: `BlobActionSource.t.sol`
///         - a flood of the queue: `KnomosisInboxQueue.t.sol`; of deposits:
///           `KnomosisInboxDeposits.t.sol`; of relayed batches:
///           `KnomosisInboxRelay.t.sol`
///         - a posting after its turn has closed, or while the oldest period
///           is too old: `KnomosisInbox.t.sol`
///         - blocks taken back under claims and refutations, with the watcher
///           killed over and over: `runtime/knomosis-l1/tests/live_chaos.rs`
contract AttackSuiteTest is ClaimTestBase {
    /// For how long L1 keeps a blob: 4,096 epochs.
    uint256 private constant BLOB_BLOCKS = 131_072;

    /// The point at infinity is the commitment to zeros, and the proof of
    /// every opening of them.
    bytes private constant INFINITY =
        hex"c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000";

    address private mallory = makeAddr("mallory");

    // ------------------------------------------------------------- Helpers

    /// What everybody can call against a claim, for all its segments.
    function _attack(KnomosisClaimChain.Claim memory k) private {
        vm.startPrank(mallory);
        for (uint256 turn = 0; turn < 60; ++turn) {
            for (uint256 index = 0; index < _segments(k.period, turn); ++index) {
                bytes memory pre = _before(k, turn, index);
                bytes memory post = _open(k, turn + 60 * index);
                KnomosisClaimChain.Segment memory s = _seg(turn, index);
                try chain.refute(k, s, pre, post, "") {} catch {}
                try chain.burnSettled(k, s, post, k.blobs, post) {} catch {}
            }
        }
        try chain.burnStart(k) {} catch {}
        vm.stopPrank();
        assertTrue(chain.isClaim(k), "a true claim stands");
    }

    /// The opening of the root before a segment.
    function _before(KnomosisClaimChain.Claim memory k, uint256 turn, uint256 index)
        private
        returns (bytes memory)
    {
        if (index != 0) return _open(k, turn + 60 * (index - 1));
        if (turn == 0) return "";
        return _open(k, turn - 1 + 60 * (_segments(k.period, turn - 1) - 1));
    }

    function _refute(KnomosisClaimChain.Claim memory k, uint256 turn, uint256 index) private {
        bytes memory pre = _before(k, turn, index);
        bytes memory post = _open(k, turn + 60 * index);
        chain.refute(k, _seg(turn, index), pre, post, "");
        assertFalse(chain.isClaim(k), "a false claim falls");
    }

    function _bond() private returns (uint256) {
        vm.deal(mallory, mallory.balance + BOND);
        return _lock(mallory);
    }

    /// A claim of mallory's that is true but for one root.
    function _lie(uint256 bond, uint256 period, uint256 from, uint256 turn)
        private
        returns (KnomosisClaimChain.Claim memory)
    {
        uint256[] memory roots = _truth(period, from);
        roots[turn] += 1_000_000;
        return _claim(mallory, bond, period, from, roots);
    }

    function _assertSettled(uint256 periods, uint256 root) private view {
        assertEq(chain.marker(), periods);
        assertEq(chain.confirmedStateRoot(periods - 1), bytes32((root << 8) | 2), "the true root");
    }

    // -------------------------------------------------------- False claims

    function test_many_false_claims_delay_nothing() public {
        KnomosisClaimChain.Claim memory good = _claimed();
        uint256[] memory dead = new uint256[](12);
        for (uint256 i = 0; i < dead.length; ++i) {
            uint256 turn = 5 * i;
            KnomosisClaimChain.Claim memory bad = _lie(_bond(), 0, GENESIS, turn);
            dead[i] = bad.bond;
            bytes memory opening = _open(good, turn);
            bytes memory other = _open(bad, turn);
            chain.showRival(good, bad, _seg(turn, 0), opening, other);
            _refute(bad, turn, 0);
        }
        _attack(good);
        bytes memory end = _endOpening(good);
        _goto(good.since + STAND);
        chain.settle(good, end, dead);
        _assertSettled(1, GENESIS + 3);
        assertEq(address(chain).balance, 13 * BOND, "every bond of theirs burned");
    }

    function test_false_claims_on_true_ones_and_true_ones_on_false() public {
        _record(0);
        _record(1);
        _record(2);
        uint256 bond = _lock(alice);
        _goto(_closes(2));
        KnomosisClaimChain.Claim[3] memory good;
        for (uint256 p = 0; p < 3; ++p) {
            uint256 from = GENESIS + 3 * p;
            good[p] = _claim(alice, bond, p, from, _truth(p, from));
        }
        // False from the first period on, each step right but the first.
        KnomosisClaimChain.Claim memory onGood = _lie(_bond(), 1, GENESIS + 3, 59);
        uint256 lie = GENESIS + 1_000_006;
        KnomosisClaimChain.Claim memory onBad = _claim(mallory, _bond(), 2, lie, _truth(2, lie));

        _attack(good[1]);
        _attack(good[2]);
        // What starts from a lie has no false step: its start is what is wrong.
        _attack(onBad);
        _refute(onGood, 59, 0);

        _goto(good[2].since + STAND);
        _settle(good[0]);
        _settle(good[1]);
        bytes memory end = _endOpening(onBad);
        vm.expectRevert(KnomosisClaimChain.CannotSettle.selector);
        chain.settle(onBad, end, none);
        chain.burnStart(onBad);
        _settle(good[2]);
        _assertSettled(3, GENESIS + 9);
    }

    function test_two_blobs_with_the_same_roots_are_no_rivals() public {
        KnomosisClaimChain.Claim memory plain = _claimed();
        // Turn 5 has one segment, so there is no root at place 65.
        uint256[] memory roots = _truth(0, GENESIS);
        roots[65] = NOT_A_ROOT;
        KnomosisClaimChain.Claim memory padded = _claim(bob, _lock(bob), 0, GENESIS, roots);
        assertTrue(plain.blobs[0] != padded.blobs[0]);

        bytes memory opening = _open(plain, 65);
        bytes memory other = _open(padded, 65);
        vm.expectRevert(KnomosisClaimChain.NoSuchSegment.selector);
        chain.showRival(plain, padded, _seg(5, 1), opening, other);
        _attack(plain);
        _attack(padded);
        _goto(plain.since + STAND);
        _settle(padded);
        vm.expectRevert(KnomosisClaimChain.NoSuchSegment.selector);
        chain.burnSettled(plain, _seg(5, 1), opening, padded.blobs, other);
        _attack(plain);
        _attack(padded);
        _assertSettled(1, GENESIS + 3);
    }

    /// A week has 28 periods.
    function test_a_week_of_false_claims_under_one_bond() public {
        uint256 bond = _lock(alice);
        uint256 lies = _bond();
        for (uint256 p = 0; p < 28; ++p) {
            _record(p);
        }
        _goto(_closes(27));
        KnomosisClaimChain.Claim[28] memory good;
        KnomosisClaimChain.Claim[28] memory bad;
        for (uint256 p = 0; p < 28; ++p) {
            uint256 from = GENESIS + 3 * p;
            good[p] = _claim(alice, bond, p, from, _truth(p, from));
            bad[p] = _lie(lies, p, from, p);
        }
        _refute(bad[13], 13, 0);
        _goto(good[0].since + STAND);
        for (uint256 p = 0; p < 28; ++p) {
            assertFalse(chain.isClaim(bad[p]));
            _settle(good[p]);
        }
        _assertSettled(28, GENESIS + 84);
    }

    /// The commitment to zeros is a point that pairings treat apart.
    function test_a_claim_of_zeros_is_refuted() public {
        _record(0);
        uint256 bond = _bond();
        _goto(_closes(0));
        bytes32 blob = sha256(INFINITY);
        blob = (blob & (bytes32(type(uint256).max) >> 8)) | bytes32(uint256(1) << 248);
        vm.blobhashes(_one(blob));
        uint256 made = vm.getBlockNumber() - start;
        bytes32 named = blockhash(vm.getBlockNumber() - 1);
        vm.prank(mallory);
        chain.claim(bond, 0, bytes32(GENESIS), vm.getBlockNumber() - 1, named, true);
        KnomosisClaimChain.Claim memory k =
            KnomosisClaimChain.Claim(bond, 0, bytes32(GENESIS), _one(blob), made, made, vm.getBlockTimestamp());
        bytes memory zero = abi.encodePacked(uint256(0), INFINITY, INFINITY);
        chain.refute(k, _seg(0, 0), "", zero, "");
        assertFalse(chain.isClaim(k));
    }

    // ------------------------------------------------------ Bonds and time

    function test_a_cheat_that_refutes_itself_loses_its_bond() public {
        _record(0);
        uint256 bond = _bond();
        _goto(_closes(0));
        KnomosisClaimChain.Claim memory bad = _lie(bond, 0, GENESIS, 0);
        bytes memory post = _open(bad, 0);
        vm.fee(1000 gwei);
        vm.startPrank(mallory);
        // As a contract could make it: for the longest call it gets the most,
        // whatever the call has cost.
        bytes memory long = abi.encodePacked(
            abi.encodeCall(chain.refute, (bad, _seg(0, 0), "", post, "")), new bytes(1 << 20)
        );
        (bool ok,) = address(chain).call(long);
        assertTrue(ok);
        vm.expectRevert(KnomosisClaimChain.NotYourBond.selector);
        chain.release(bond);
        vm.stopPrank();
        assertGt(mallory.balance, 0);
        assertLt(mallory.balance, BOND * 11 / 20, "hardly more than half comes back");
    }

    /// Mallory claims what is true, and burns the bond when others have come
    /// to rely on it.
    function test_true_claims_dropped_in_their_last_hour() public {
        _record(0);
        _record(1);
        uint256 bond = _bond();
        _goto(_closes(0));
        KnomosisClaimChain.Claim memory dropped =
            _claim(mallory, bond, 0, GENESIS, _truth(0, GENESIS));
        KnomosisClaimChain.Claim memory joined = _join(bob, _lock(bob), GENESIS, dropped);
        _goto(_closes(1));
        KnomosisClaimChain.Claim memory lie = _lie(bond, 1, GENESIS + 3, 0);
        _goto(dropped.since + STAND - 1);
        _refute(lie, 0, 0);
        assertFalse(chain.isClaim(dropped));

        // Who has a claim of its own waits for nobody.
        uint256 snapshot = vm.snapshotState();
        _goto(joined.since + STAND);
        _settle(joined);
        _assertSettled(1, GENESIS + 3);
        vm.revertToStateAndDelete(snapshot);

        // Without one there is time to claim, even if the blobs are too old.
        uint256 late = 100_000;
        inbox.postAgain(0, late);
        _goto(late + 1);
        KnomosisClaimChain.Claim memory good =
            _claim(alice, _lock(alice), 0, GENESIS, _truth(0, GENESIS));
        _goto(good.since + STAND);
        _settle(good);
        _assertSettled(1, GENESIS + 3);
        vm.expectRevert(KnomosisClaimChain.CannotClose.selector);
        chain.close();
    }

    function test_a_false_claim_after_the_cut_off_delays_nothing() public {
        KnomosisClaimChain.Claim memory good = _claimed();
        uint256 bond = _bond();
        _goto(good.since + STAND - DAY);
        KnomosisClaimChain.Claim memory bad = _lie(bond, 0, GENESIS, 59);
        bytes memory opening = _open(good, 59);
        bytes memory other = _open(bad, 59);
        vm.expectRevert(KnomosisClaimChain.TooLate.selector);
        chain.showRival(good, bad, _seg(59, 0), opening, other);
        _goto(good.since + STAND);
        _settle(good);
        // Nor does it get its bond back.
        chain.burnSettled(bad, _seg(59, 0), other, good.blobs, opening);
        assertFalse(chain.isClaim(bad));
        _assertSettled(1, GENESIS + 3);
    }

    /// While a claim can be refuted, L1 still has the blobs of its period.
    function test_no_claim_outlasts_the_blobs() public {
        _record(0);
        uint256 bond = _bond();
        uint256 snapshot = vm.snapshotState();
        uint256 last;
        for (uint256 b = 71_990; b < 72_010; ++b) {
            _goto(b);
            _attach(_truth(0, GENESIS));
            bytes32 named = blockhash(vm.getBlockNumber() - 1);
            vm.prank(mallory);
            try chain.claim(bond, 0, bytes32(GENESIS), vm.getBlockNumber() - 1, named, true) {
                last = b;
            } catch {}
            vm.revertToState(snapshot);
        }
        assertEq(last, 71_999);
        assertLt(last + STAND, BLOB_BLOCKS);
    }

    // ----------------------------------------------- Full and empty periods

    /// 3,272 slots in each of 60 turns are 24,540 segments, and the last
    /// one's root is in the sixth blob.
    function test_a_period_with_every_slot_used() public {
        for (uint256 turn = 0; turn < 60; ++turn) {
            inbox.record(turn, 3272);
        }
        uint256 a = _lock(alice);
        uint256 m = _bond();
        _goto(_closes(0));
        uint256 end = GENESIS + 49_080;
        KnomosisClaimChain.Claim memory good = _full(alice, a, end);
        KnomosisClaimChain.Claim memory bad = _full(mallory, m, end + 1);

        uint256 place = 59 + 60 * 817;
        bytes memory opening = _open(good, place);
        bytes memory other = _open(bad, place);
        chain.showRival(good, bad, _seg(59, 817), opening, other);
        bytes memory pre = _open(good, place - 60);
        vm.expectRevert(KnomosisClaimChain.NothingShown.selector);
        chain.refute(good, _seg(59, 817), pre, opening, "");
        _refute(bad, 59, 817);
        _goto(good.since + STAND);
        chain.settle(good, opening, _dead(bad.bond));
        _assertSettled(1, end);
    }

    /// A claim of twelve blobs in two transactions.  Only the last one's end is
    /// made up.
    function _full(address who, uint256 bond, uint256 end)
        private
        returns (KnomosisClaimChain.Claim memory)
    {
        uint256[] memory roots = new uint256[](4024);
        roots[4023] = end;
        roots[3963] = GENESIS + 49_079;
        bytes32[] memory blobs = new bytes32[](12);
        bytes32[][2] memory parts = [new bytes32[](6), new bytes32[](6)];
        for (uint256 i = 0; i < 12; ++i) {
            blobs[i] = i == 11 ? _blob(roots) : keccak256(abi.encode(end, i));
            parts[i / 6][i % 6] = blobs[i];
        }
        uint256 made = vm.getBlockNumber() - start;
        bytes32 named = blockhash(vm.getBlockNumber() - 1);
        vm.startPrank(who);
        vm.blobhashes(parts[0]);
        chain.claim(bond, 0, bytes32(GENESIS), vm.getBlockNumber() - 1, named, false);
        vm.blobhashes(parts[1]);
        chain.addBlobs(
            KnomosisClaimChain.Claim(bond, 0, bytes32(GENESIS), parts[0], made, 0, 0), true
        );
        vm.stopPrank();
        return KnomosisClaimChain.Claim(bond, 0, bytes32(GENESIS), blobs, made, made, vm.getBlockTimestamp());
    }

    /// Nobody comes for 100 days, and then somebody does.  Whoever settles the
    /// empty periods can't close the chain over the first one that is not.
    function test_a_chain_starts_again_after_months() public {
        _record(400);
        uint256 bond = _lock(alice);
        _goto(_closes(400));
        for (uint256 p = 0; p < 400; ++p) {
            vm.expectRevert(KnomosisClaimChain.CannotClose.selector);
            chain.giveNotice();
            chain.settleEmpty();
        }
        vm.expectRevert(KnomosisClaimChain.CannotSettle.selector);
        chain.settleEmpty();
        vm.expectRevert(KnomosisClaimChain.CannotClose.selector);
        chain.giveNotice();
        KnomosisClaimChain.Claim memory good =
            _claim(alice, bond, 400, GENESIS, _truth(400, GENESIS));
        KnomosisClaimChain.Claim memory bad = _lie(_bond(), 400, GENESIS, 30);
        _refute(bad, 30, 0);
        _attack(good);
        _goto(good.since + STAND);
        _settle(good);
        _assertSettled(401, GENESIS + 3);
    }
}
