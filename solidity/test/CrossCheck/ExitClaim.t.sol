// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {Vm} from "forge-std/Vm.sol";

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {IKnomosisDepositInbox} from "src/interfaces/IKnomosisDepositInbox.sol";

import {BoldTestSupport} from "../utils/BoldTestSupport.sol";
import {boldArgs} from "../utils/BridgeArgs.sol";
import {FreeInbox} from "../utils/FreeInbox.sol";
import {CrossCheckFramework} from "./Framework.t.sol";

/// @title ExitClaimCrossCheck
/// @notice The bridge of a closed chain pays for a claim what Lean's
///         `ExitClaim.shown` says, on the claims that
///         `LegalKernel.Test.Bridge.CrossCheck.ExitClaim` writes.
contract ExitClaimCrossCheck is CrossCheckFramework, BoldTestSupport {
    struct Case {
        bytes32 root;
        uint256 marker;
        bytes call;
        address to;
        uint256 resource;
        uint256 amount;
    }

    struct Placed {
        uint256 turn;
        uint256 first;
        IKnomosisDepositInbox.Deposit deposit;
    }

    /// Some of the ledger's amounts are as large as can be.
    uint256 private constant RICH = type(uint256).max;

    function test_the_bridge_pays_what_lean_pays() public {
        string memory json = readFixture("exit_claim.json");
        assertEq(vm.parseJsonString(json, ".identifier"), "knomosis-bridge/exit-claim/v2");
        Case[] memory cases = abi.decode(vm.parseJsonBytes(json, ".casesHex"), (Case[]));
        Placed[] memory deposits =
            abi.decode(vm.parseJsonBytes(json, ".depositsHex"), (Placed[]));

        _etchBold();
        KnomosisBridge bridge = new KnomosisBridge(boldArgs(BOLD));
        FreeInbox inbox = FreeInbox(address(bridge.inbox()));
        // Lean's `holderOf`.
        for (uint64 account = 4; account < 8; ++account) {
            inbox.register(address(uint160(100 + account)), account);
        }
        for (uint256 i = 0; i < deposits.length; ++i) {
            inbox.record(deposits[i].turn, deposits[i].first, deposits[i].deposit);
        }
        _enrich(bridge);

        uint256 paid = 0;
        uint256 before = vm.snapshotState();
        for (uint256 i = 0; i < cases.length; ++i) {
            inbox.settle(cases[i].root);
            inbox.setMarker(cases[i].marker);
            inbox.close();
            if (_check(bridge, cases[i], vm.toString(i))) ++paid;
            assertTrue(vm.revertToState(before));
        }
        assertGt(paid, 50, "claims that are paid");
        assertGt(cases.length - paid, 200, "claims that are not");
    }

    /// @dev Make a case's call, twice, and compare.
    function _check(KnomosisBridge bridge, Case memory c, string memory name)
        private
        returns (bool paid)
    {
        vm.recordLogs();
        (paid,) = address(bridge).call(c.call);
        assertEq(paid, c.amount != 0, name);
        if (!paid) return false;
        Vm.Log[] memory logs = vm.getRecordedLogs();
        Vm.Log memory log = logs[logs.length - 1];
        assertEq(log.topics[0], KnomosisBridge.ExitPaid.selector, name);
        assertEq(uint256(log.topics[2]), uint160(c.to), name);
        assertEq(uint256(log.topics[3]), c.resource, name);
        assertEq(abi.decode(log.data, (uint256)), c.amount, name);
        assertTrue(bridge.exitPaid(log.topics[1]), name);
        assertEq(bridge.lockedOf(uint64(c.resource)), RICH - c.amount, name);

        (bool again, bytes memory why) = address(bridge).call(c.call);
        assertFalse(again, name);
        // forge-lint: disable-next-line(unsafe-typecast)
        assertEq(bytes4(why), KnomosisBridge.NothingOwed.selector, name);
    }

    /// @dev Give the bridge the money.  A deposit cannot be so large.
    function _enrich(KnomosisBridge bridge) private {
        vm.deal(address(bridge), RICH);
        _mintApprove(bridge, address(bridge), RICH);
        for (uint64 resource = 0; resource < 2; ++resource) {
            vm.record();
            bridge.lockedOf(resource);
            (bytes32[] memory reads,) = vm.accesses(address(bridge));
            vm.store(address(bridge), reads[reads.length - 1], bytes32(RICH));
            assertEq(bridge.lockedOf(resource), RICH);
        }
    }
}
