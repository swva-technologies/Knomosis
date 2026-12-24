// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Vm} from "forge-std/Vm.sol";
import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {IKnomosisClaimChain} from "src/interfaces/IKnomosisClaimChain.sol";
import {ISequencerSeats} from "src/interfaces/ISequencerSeats.sol";
import {CrossCheckFramework} from "./Framework.t.sol";

/// @title InboxLogCrossCheck
/// @notice Holds what `KnomosisInbox` logs for an entry to the bytes
///         `LegalKernel.Test.Bridge.CrossCheck.InboxLog` writes.  A node
///         reads its list from those logs, and `knomosis-l1` is held to the
///         same file.
contract InboxLogCrossCheck is CrossCheckFramework {
    string internal constant FIXTURE = "test/CrossCheck/fixtures/inbox_log.json";

    /// The corpus schema this suite is written against.
    string internal constant IDENTIFIER = "knomosis-inbox/log/v1";

    /// A call as Lean writes it.
    struct Call {
        uint256 height;
        uint256 who;
        bool isDeposit;
        uint64 resource;
        uint256 forOwner;
        uint256 forPool;
        uint256 seed;
    }

    function test_every_entry_is_logged_as_lean_reads_it() public {
        string memory json = vm.readFile(FIXTURE);
        assertEq(vm.parseJsonString(json, ".identifier"), IDENTIFIER);
        bytes[] memory calls = vm.parseJsonBytesArray(json, ".calls");
        bytes[] memory actions = vm.parseJsonBytesArray(json, ".actions");
        bytes[] memory topics = vm.parseJsonBytesArray(json, ".topics");
        bytes[] memory data = vm.parseJsonBytesArray(json, ".data");
        assertGt(calls.length, 0);

        address chain = makeAddr("chain");
        vm.mockCall(chain, abi.encodeCall(IKnomosisClaimChain.marker, ()), abi.encode(uint256(0)));
        vm.mockCall(chain, abi.encodeCall(IKnomosisClaimChain.closed, ()), abi.encode(uint256(0)));
        KnomosisInbox inbox = new KnomosisInbox(
            IKnomosisClaimChain(chain), ISequencerSeats(address(0)), address(this)
        );
        vm.fee(0);
        for (uint256 i = 0; i < calls.length; ++i) {
            Call memory c = abi.decode(calls[i], (Call));
            address who = vm.addr(c.who);
            vm.roll(inbox.START() + c.height);
            vm.recordLogs();
            if (c.isDeposit) {
                inbox.deposit(who, c.resource, c.forOwner, c.forPool, c.seed);
            } else {
                vm.prank(who);
                inbox.enqueue(actions[i], type(uint256).max);
            }
            _assertLogged(vm.getRecordedLogs(), topics[i], data[i]);
        }
    }

    /// Exactly one of the logs is an entry's, and it is the one Lean has.
    function _assertLogged(Vm.Log[] memory logs, bytes memory topics, bytes memory data)
        internal
        pure
    {
        uint256 entries = 0;
        for (uint256 i = 0; i < logs.length; ++i) {
            bytes32 kind = logs[i].topics[0];
            if (kind != KnomosisInbox.Queued.selector && kind != KnomosisInbox.Deposited.selector) {
                continue;
            }
            ++entries;
            assertEq(abi.encodePacked(logs[i].topics), topics);
            assertEq(logs[i].data, data);
        }
        assertEq(entries, 1);
    }
}
