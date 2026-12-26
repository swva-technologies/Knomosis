// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {SmtMultiVerifier} from "src/lib/SmtMultiVerifier.sol";

import {BoldTestSupport} from "./utils/BoldTestSupport.sol";
import {boldArgs} from "./utils/BridgeArgs.sol";
import {FreeInbox} from "./utils/FreeInbox.sol";
import {SettledWithdrawal} from "./utils/SettledWithdrawal.sol";

/// @title BridgeWithdrawalsTest
/// @notice What `withdrawWithProof` pays, and what it refuses.
/// @dev    `test/CrossCheck/WithdrawalClaim.t.sol` holds its check to Lean's.
contract BridgeWithdrawalsTest is BoldTestSupport, SettledWithdrawal {
    address private constant RECIPIENT = address(0xE7B1);

    KnomosisBridge private bridge;
    uint256 private period;
    KnomosisBridge.PendingWithdrawal private wd;
    SmtMultiVerifier.Proof private proof;

    function setUp() public {
        _etchBold();
        bridge = new KnomosisBridge(boldArgs(BOLD));
        vm.deal(address(this), 10 ether);
        bridge.depositETH{value: 10 ether}(10 ether);
        (period, wd, proof) = _settleWithdrawal(bridge, 0, RECIPIENT, 1 ether, 5);
    }

    function test_paysTheRecipientOnce() public {
        assertFalse(bridge.isRedeemed(wd.wdId));
        vm.expectEmit(address(bridge));
        emit KnomosisBridge.WithdrawalRedeemed(wd.wdId, RECIPIENT, 0, 1 ether, period);
        // Whoever sends it, the recipient is paid.
        vm.prank(address(0xCA11));
        bridge.withdrawWithProof(period, wd, proof);
        assertEq(RECIPIENT.balance, 1 ether);
        assertTrue(bridge.isRedeemed(wd.wdId));

        vm.expectRevert(KnomosisBridge.AlreadyRedeemed.selector);
        bridge.withdrawWithProof(period, wd, proof);
    }

    /// @notice A later period shows the same withdrawal, and it is still paid
    ///         once.
    function test_aLaterPeriodDoesNotPayAgain() public {
        bridge.withdrawWithProof(period, wd, proof);
        KnomosisBridge.PendingWithdrawal memory same = wd;
        SmtMultiVerifier.Proof memory none;
        none.gapMask = new bytes(32);
        uint256 later = _settle(this.rootWith(same, none));
        vm.expectRevert(KnomosisBridge.AlreadyRedeemed.selector);
        bridge.withdrawWithProof(later, same, none);
    }

    /// @notice Every field of the record is in the root.
    function test_refusesAnotherRecord(uint256 which, uint256 change) public {
        KnomosisBridge.PendingWithdrawal memory other = wd;
        // forge-lint: disable-start(unsafe-typecast)
        uint64 narrow = uint64(bound(change, 1, type(uint64).max));
        which %= 6;
        if (which == 0) other.resourceId ^= narrow;
        else if (which == 1) other.recipientL1 = address(uint160(other.recipientL1) ^ narrow);
        else if (which == 2) other.amount ^= bound(change, 1, type(uint256).max);
        else if (which == 3) other.position ^= narrow;
        else if (which == 4) other.maxFee ^= bound(change, 1, type(uint256).max);
        else other.wdId ^= narrow;
        // forge-lint: disable-end(unsafe-typecast)
        vm.expectRevert(
            other.recipientL1 == address(0)
                ? KnomosisBridge.InvalidRecipient.selector
                : KnomosisBridge.InvalidProof.selector
        );
        bridge.withdrawWithProof(period, other, proof);
    }

    function test_refusesAnotherPeriod() public {
        uint256 other = _settle(keccak256("another state"));
        vm.expectRevert(KnomosisBridge.InvalidProof.selector);
        bridge.withdrawWithProof(other, wd, proof);
    }

    /// @notice A deposit is gone from the bridge's books when it is paid out, so
    ///         a withdrawal above what is left is refused and stays unpaid.
    function test_refusesMoreThanTheBridgeHolds() public {
        (
            uint256 settled,
            KnomosisBridge.PendingWithdrawal memory most,
            SmtMultiVerifier.Proof memory p
        ) = _settleWithdrawal(bridge, 0, RECIPIENT, 10 ether + 1, 0);
        vm.expectRevert(
            abi.encodeWithSelector(
                KnomosisBridge.BridgeAccountingMismatch.selector, 10 ether, 10 ether + 1
            )
        );
        bridge.withdrawWithProof(settled, most, p);
        assertFalse(bridge.isRedeemed(most.wdId));
    }

    function test_refusesTheZeroAddress() public {
        (
            uint256 settled,
            KnomosisBridge.PendingWithdrawal memory lost,
            SmtMultiVerifier.Proof memory p
        ) = _settleWithdrawal(bridge, 0, address(0), 1, 0);
        vm.expectRevert(KnomosisBridge.InvalidRecipient.selector);
        bridge.withdrawWithProof(settled, lost, p);
    }

    function test_refusesAResourceWithoutAToken() public {
        (
            uint256 settled,
            KnomosisBridge.PendingWithdrawal memory odd,
            SmtMultiVerifier.Proof memory p
        ) = _settleWithdrawal(bridge, 77, RECIPIENT, 1, 0);
        // Nothing of it was ever deposited.
        vm.expectRevert(
            abi.encodeWithSelector(KnomosisBridge.BridgeAccountingMismatch.selector, 0, 1)
        );
        bridge.withdrawWithProof(settled, odd, p);
    }

    function _settle(bytes32 root) private returns (uint256) {
        return FreeInbox(address(bridge.inbox())).settle(root);
    }
}
