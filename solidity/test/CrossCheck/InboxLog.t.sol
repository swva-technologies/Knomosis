// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {Vm} from "forge-std/Vm.sol";
import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {IKnomosisClaimChain} from "src/interfaces/IKnomosisClaimChain.sol";
import {ISequencerSeats} from "src/interfaces/ISequencerSeats.sol";
import {BlobFee} from "../utils/BlobFee.sol";
import {L1Blocks} from "../utils/L1Blocks.sol";
import {ToldInbox} from "../utils/ToldInbox.sol";
import {CrossCheckFramework} from "./Framework.t.sol";

/// @title InboxLogCrossCheck
/// @notice Holds what `KnomosisInbox` logs for an entry to the bytes
///         `LegalKernel.Test.Bridge.CrossCheck.InboxLog` writes.  A node
///         reads its list from those logs, and `knomosis-l1` is held to the
///         same file.
contract InboxLogCrossCheck is CrossCheckFramework, BlobFee, L1Blocks {
    string internal constant FIXTURE = "test/CrossCheck/fixtures/inbox_log.json";

    /// The corpus schema this suite is written against.
    string internal constant IDENTIFIER = "knomosis-inbox/log/v4";

    /// What a call asks for.
    enum Kind {
        Queue,
        Deposit,
        Relay,
        Draw
    }

    /// A call as Lean writes it.
    struct Call {
        uint256 height;
        uint256 who;
        Kind kind;
        uint64 resource;
        /// A deposit's amount for its owner, how many slots a batch has, or
        /// the randomness of the block that draws.
        uint256 amount;
        /// What of a deposit goes to the pool, or the base fee.
        uint256 second;
        /// What of a deposit seeds the pool, or the base fee for blobs.
        uint256 third;
        /// The gas of a batch.
        uint256 gasUsed;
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
        vm.mockCall(chain, abi.encodePacked(IKnomosisClaimChain.paused.selector), abi.encode(false));
        ToldInbox inbox = new ToldInbox(
            IKnomosisClaimChain(chain), ISequencerSeats(address(0)), address(this)
        );
        for (uint256 i = 0; i < calls.length; ++i) {
            _run(inbox, abi.decode(calls[i], (Call)), actions[i]);
            _assertLogged(vm.getRecordedLogs(), topics[i], data[i]);
        }
    }

    function _run(ToldInbox inbox, Call memory c, bytes memory action) internal {
        address who = vm.addr(c.who);
        vm.roll(inbox.START() + c.height);
        // Only a batch's fees are in its log, so nothing else pays any.
        vm.fee(c.kind == Kind.Relay ? c.second : 0);
        vm.recordLogs();
        if (c.kind == Kind.Deposit) {
            inbox.deposit(who, c.resource, c.amount, c.second, c.third);
        } else if (c.kind == Kind.Relay) {
            _setBlobBaseFee(c.third);
            inbox.tell(c.gasUsed);
            bytes32[] memory blobs = new bytes32[](1);
            blobs[0] = keccak256(action);
            vm.blobhashes(blobs);
            vm.deal(who, 1000 ether);
            vm.prank(who);
            inbox.relay{value: 1000 ether}(c.amount, type(uint256).max);
        } else if (c.kind == Kind.Draw) {
            _drawNow(inbox, c.amount);
        } else {
            vm.prank(who);
            inbox.enqueue(action, type(uint256).max);
        }
    }

    /// Exactly one of the logs is an entry's or a draw's, and it is the one
    /// Lean has.
    function _assertLogged(Vm.Log[] memory logs, bytes memory topics, bytes memory data)
        internal
        pure
    {
        uint256 entries = 0;
        for (uint256 i = 0; i < logs.length; ++i) {
            bytes32 kind = logs[i].topics[0];
            if (
                kind != KnomosisInbox.Queued.selector && kind != KnomosisInbox.Deposited.selector
                    && kind != KnomosisInbox.Relayed.selector
                    && kind != KnomosisInbox.Drawn.selector
            ) continue;
            ++entries;
            assertEq(abi.encodePacked(logs[i].topics), topics);
            assertEq(logs[i].data, data);
        }
        assertEq(entries, 1);
    }
}
