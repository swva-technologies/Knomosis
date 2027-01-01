// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Vm} from "forge-std/Vm.sol";

import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {ClaimClock} from "src/lib/ClaimClock.sol";
import {InboxTestBase} from "./utils/InboxTestBase.sol";

/// @title InboxGasTest
/// @notice The gas that a batch's record names is that of its transaction.
/// @dev    Each call is a transaction (`isolate`).  Foundry's figure leaves out
///         what L1 charges for new storage (EIP-8037).
/// forge-config: default.isolate = true
contract InboxGasTest is InboxTestBase {
    uint256 internal constant NEW_SLOT = 97_920;

    function setUp() public override {
        super.setUp();
        vm.fee(1 gwei);
        vm.deal(even, 1 ether);
    }

    function _assertCounted(uint256 gasUsed, uint256 newSlots) internal view {
        uint256 paid = vm.lastFrameGas().gasTotalUsed + NEW_SLOT * newSlots;
        assertGe(gasUsed, paid, "nobody posts at a loss");
        assertLe(gasUsed, paid + 3000, "and nobody is paid for more");
    }

    function _posted(uint256 turn, uint256 slots, uint256 newSlots) internal {
        vm.blobhashes(_blobs(turn, (slots + 1023) / 1024));
        vm.recordLogs();
        vm.prank(turn % 2 == 0 ? even : odd);
        inbox.post(turn, slots);
        uint256 gasUsed = abi.decode(vm.getRecordedLogs()[0].data, (KnomosisInbox.Posting)).gasUsed;
        _assertCounted(gasUsed, newSlots);
    }

    function test_a_posting_counts_its_gas() public {
        _drawFor(1);
        _goto(60 * 30 + 1);
        _posted(60, 1, 1);
        _goto(61 * 30 + 1);
        _posted(61, 3272, 1);
    }

    /// From the second lap on a posting takes an old one's place.
    function test_a_posting_in_an_old_place() public {
        _drawFor(1);
        _post(61, 7);
        uint256 later = 1 + ClaimClock.RING_PERIODS;
        _claimAndSettle(1, 1);
        _settleAndDraw(later);
        uint256 turn = later * ClaimClock.PERIOD_TURNS + 1;
        _goto(turn * 30 + 1);
        _posted(turn, 7, 0);
    }

    function _relayed(uint256 slots, uint256 value, uint256 newSlots) internal {
        vm.blobhashes(_blobs(slots, 1));
        vm.recordLogs();
        vm.prank(even);
        inbox.relay{value: value}(slots, 1000);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        // The first log is that of the ether's transfer.
        assertEq(logs[1].topics[0], KnomosisInbox.Relayed.selector);
        uint256 gasUsed = abi.decode(logs[1].data, (KnomosisInbox.Relay)).gasUsed;
        _assertCounted(gasUsed, newSlots);
    }

    function test_a_relayed_batch_counts_its_gas() public {
        _goto(3532);
        _relayed(9, 0.1 ether, 4);
        _relayed(1, 0.1 ether, 1);
        // With exactly its fee nothing goes back.
        _relayed(1, 4 * 2000 gwei, 1);
    }
}
