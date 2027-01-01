// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {BlobFee} from "./utils/BlobFee.sol";
import {ClaimTestBase} from "./utils/ClaimTestBase.sol";

/// @title WatcherPayTest
/// @notice Who is paid for claiming state roots, and how much
///         (`docs/planning/watcher_pay_design.md`).  The pot is what the test
///         inbox has.
contract WatcherPayTest is ClaimTestBase, BlobFee {
    uint256 internal constant POT = 128 ether;
    uint256 internal constant ASIDE = 1 ether;

    /// A price of blobs that L1 can have.
    uint256 internal constant FEE = 1000;

    address internal carol = makeAddr("carol");

    /// Alice claims period 0.
    KnomosisClaimChain.Claim internal first;

    function setUp() public override {
        super.setUp();
        vm.deal(carol, 100 ether);
        vm.deal(address(inbox), POT);
        vm.fee(1 gwei);
        _setBlobBaseFee(FEE);
        first = _claimed();
    }

    function _collect(address who, KnomosisClaimChain.Claim memory k)
        internal
        returns (uint256 paid)
    {
        KnomosisClaimChain.Claim[] memory ks = new KnomosisClaimChain.Claim[](1);
        ks[0] = k;
        paid = who.balance;
        vm.prank(who);
        chain.collect(ks);
        paid = who.balance - paid;
    }

    function _refuse(address who, KnomosisClaimChain.Claim memory k, bytes4 selector) internal {
        KnomosisClaimChain.Claim[] memory ks = new KnomosisClaimChain.Claim[](1);
        ks[0] = k;
        vm.prank(who);
        vm.expectRevert(selector);
        chain.collect(ks);
    }

    /// `first` settles, and a day passes.
    function _settled() internal {
        _goto(first.since + STAND);
        _settle(first);
        _goto(first.since + STAND + DAY);
    }

    function test_three_watchers_are_paid_and_the_first_has_its_cost() public {
        KnomosisClaimChain.Claim memory b = _join(bob, _lock(bob), GENESIS, first);
        // One that agrees and has blobs of its own is paid as well.
        KnomosisClaimChain.Claim memory c =
            _claim(carol, _lock(carol), 0, GENESIS, _truth(0, GENESIS));
        _settled();
        uint256 share = _collect(bob, b);
        uint256 cost = _collect(alice, first) - share;
        assertGt(cost, 131_072 * FEE);
        assertEq(share, (ASIDE - cost) / 3 / 1 gwei * 1 gwei);
        assertEq(_collect(carol, c), share);
        assertApproxEqAbs(address(inbox).balance, POT - ASIDE, 3 gwei);
    }

    function test_the_first_gets_half_at_the_most() public {
        KnomosisClaimChain.Claim memory b = _join(bob, _lock(bob), GENESIS, first);
        // A claim's gas costs more than this at 1 gwei.
        uint256 aside = 50_000 gwei;
        vm.deal(address(inbox), 128 * aside);
        _settled();
        assertApproxEqAbs(_collect(alice, first), aside * 3 / 4, 2 gwei);
        assertApproxEqAbs(_collect(bob, b), aside / 4, 2 gwei);
    }

    function test_a_claim_is_paid_once_and_to_its_owner() public {
        _settled();
        _refuse(bob, first, KnomosisClaimChain.NotYourBond.selector);
        _collect(alice, first);
        _refuse(alice, first, KnomosisClaimChain.NoSuchClaim.selector);
        // Its bond is as free as before.
        vm.prank(alice);
        chain.release(first.bond);
    }

    function test_a_claim_is_paid_a_day_after_settling() public {
        _refuse(alice, first, KnomosisClaimChain.NoRecord.selector);
        _goto(first.since + STAND);
        _settle(first);
        _goto(first.since + STAND + DAY - 1);
        _refuse(alice, first, KnomosisClaimChain.NotPaid.selector);
        _goto(first.since + STAND + DAY);
        _collect(alice, first);
    }

    function test_a_late_claim_settles_and_is_not_paid() public {
        // Nobody else is in time, so nothing is set aside.
        _record(1);
        uint256 bond = _lock(bob);
        _goto(_closes(1) + 600);
        KnomosisClaimChain.Claim memory late =
            _claim(bob, bond, 1, GENESIS + 3, _truth(1, GENESIS + 3));
        _goto(late.since + STAND);
        _settle(first);
        _settle(late);
        _goto(late.since + STAND + DAY);
        _refuse(bob, late, KnomosisClaimChain.NotPaid.selector);
        assertEq(address(inbox).balance, POT);
    }

    function test_the_last_block_in_time() public {
        _record(1);
        uint256 bond = _lock(bob);
        _goto(_closes(1) + 599);
        KnomosisClaimChain.Claim memory k =
            _claim(bob, bond, 1, GENESIS + 3, _truth(1, GENESIS + 3));
        _goto(k.since + STAND);
        _settle(first);
        _settle(k);
        _goto(k.since + STAND + DAY);
        assertApproxEqAbs(_collect(bob, k), ASIDE, 2 gwei);
    }

    function test_a_burned_bond_gets_nothing_and_its_share_stays() public {
        uint256[] memory roots = _truth(0, GENESIS);
        roots[0] = 5;
        KnomosisClaimChain.Claim memory lie = _claim(bob, _lock(bob), 0, GENESIS, roots);
        bytes memory post = _open(lie, 0);
        chain.refute(lie, _seg(0, 0), "", post, "");
        _settled();
        _refuse(bob, lie, KnomosisClaimChain.NoSuchClaim.selector);
        // Half, and half of its cost.
        uint256 paid = _collect(alice, first);
        assertGt(paid, ASIDE / 2);
        assertLt(paid, ASIDE * 51 / 100);
        assertEq(address(inbox).balance, POT - paid);
    }

    function test_a_closed_chain_pays_nothing() public {
        _record(1);
        _settled();
        _closeOver(1);
        _refuse(alice, first, KnomosisClaimChain.IsClosed.selector);
    }

    /// Forty periods with one claimant that collects all of them at once.
    function test_a_month_is_collected_in_one_call() public {
        _settled();
        uint256 bond = first.bond;
        uint256 count = 40;
        KnomosisClaimChain.Claim[] memory ks = new KnomosisClaimChain.Claim[](count);
        for (uint256 i = 0; i < count; ++i) {
            uint256 period = 40 + i;
            while (chain.marker() < period && vm.getBlockNumber() - start >= _closes(chain.marker())) {
                chain.settleEmpty();
            }
            _record(period);
        }
        for (uint256 i = 0; i < count; ++i) {
            uint256 period = 40 + i;
            _goto(_closes(period));
            uint256 from = GENESIS + 3 + 3 * i;
            ks[i] = _claim(alice, bond, period, from, _truth(period, from));
        }
        while (chain.marker() < 40) chain.settleEmpty();
        _goto(ks[count - 1].since + STAND);
        for (uint256 i = 0; i < count; ++i) _settle(ks[i]);
        _goto(ks[count - 1].since + STAND + DAY);
        uint256 before = alice.balance;
        vm.prank(alice);
        chain.collect(ks);
        // No period's money has been taken before the next one settles.
        assertApproxEqAbs(alice.balance - before, count * ASIDE, 2 * count * 1 gwei);
    }
}
