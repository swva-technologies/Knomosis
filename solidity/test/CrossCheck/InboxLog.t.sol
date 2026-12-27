// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Vm} from "forge-std/Vm.sol";
import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {IKnomosisClaimChain} from "src/interfaces/IKnomosisClaimChain.sol";
import {ISequencerSeats} from "src/interfaces/ISequencerSeats.sol";
import {BlobFee} from "../utils/BlobFee.sol";
import {CrossCheckFramework} from "./Framework.t.sol";

/// @title InboxLogCrossCheck
/// @notice Holds what `KnomosisInbox` logs for an entry to the bytes
///         `LegalKernel.Test.Bridge.CrossCheck.InboxLog` writes.  A node
///         reads its list from those logs, and `knomosis-l1` is held to the
///         same file.
contract InboxLogCrossCheck is CrossCheckFramework, BlobFee {
    string internal constant FIXTURE = "test/CrossCheck/fixtures/inbox_log.json";

    /// The corpus schema this suite is written against.
    string internal constant IDENTIFIER = "knomosis-inbox/log/v2";

    /// What a call asks for.
    enum Kind {
        Queue,
        Deposit,
        Relay
    }

    /// A call as Lean writes it.
    struct Call {
        uint256 height;
        uint256 who;
        Kind kind;
        uint64 resource;
        /// A deposit's amount for its owner, or how many slots a batch has.
        uint256 amount;
        /// What of a deposit goes to the pool, or the base fee.
        uint256 second;
        /// What of a deposit seeds the pool, or the base fee for blobs.
        uint256 third;
        /// The block's randomness.
        uint256 random;
    }

    function test_every_entry_is_logged_as_lean_reads_it() public {
        string memory json = vm.readFile(FIXTURE);
        assertEq(vm.parseJsonString(json, ".identifier"), IDENTIFIER);
        bytes[] memory calls = vm.parseJsonBytesArray(json, ".calls");
        bytes[] memory actions = vm.parseJsonBytesArray(json, ".actions");
        bytes[] memory topics = vm.parseJsonBytesArray(json, ".topics");
        bytes[] memory data = vm.parseJsonBytesArray(json, ".data");
        assertGt(calls.length, 0);
        drawTopics = vm.parseJsonBytesArray(json, ".drawTopics");
        drawData = vm.parseJsonBytesArray(json, ".drawData");

        address chain = makeAddr("chain");
        vm.mockCall(chain, abi.encodeCall(IKnomosisClaimChain.marker, ()), abi.encode(uint256(0)));
        vm.mockCall(chain, abi.encodeCall(IKnomosisClaimChain.closed, ()), abi.encode(uint256(0)));
        vm.mockCall(chain, abi.encodePacked(IKnomosisClaimChain.paused.selector), abi.encode(false));
        KnomosisInbox inbox = new KnomosisInbox(
            IKnomosisClaimChain(chain), ISequencerSeats(address(0)), address(this)
        );
        for (uint256 i = 0; i < calls.length; ++i) {
            Call memory c = abi.decode(calls[i], (Call));
            address who = vm.addr(c.who);
            vm.roll(inbox.START() + c.height);
            // Only a batch's fees are in its log, so nothing else pays any.
            vm.fee(c.kind == Kind.Relay ? c.second : 0);
            vm.prevrandao(c.random);
            vm.recordLogs();
            if (c.kind == Kind.Deposit) {
                inbox.deposit(who, c.resource, c.amount, c.second, c.third);
            } else if (c.kind == Kind.Relay) {
                _setBlobBaseFee(c.third);
                bytes32[] memory blobs = new bytes32[](1);
                blobs[0] = keccak256(actions[i]);
                vm.blobhashes(blobs);
                vm.deal(who, 1000 ether);
                vm.prank(who);
                inbox.relay{value: 1000 ether}(c.amount, type(uint256).max);
            } else {
                vm.prank(who);
                inbox.enqueue(actions[i], type(uint256).max);
            }
            _assertLogged(vm.getRecordedLogs(), topics[i], data[i]);
        }
        assertEq(drawn, drawTopics.length, "draws");
    }

    /// The draws' logs as Lean has them, and how many there were.
    bytes[] internal drawTopics;
    bytes[] internal drawData;
    uint256 internal drawn;

    /// Exactly one of the logs is an entry's, and it is the one Lean has.  So
    /// is each that is a draw's.
    function _assertLogged(Vm.Log[] memory logs, bytes memory topics, bytes memory data)
        internal
    {
        uint256 entries = 0;
        for (uint256 i = 0; i < logs.length; ++i) {
            bytes32 kind = logs[i].topics[0];
            if (kind == KnomosisInbox.Drawn.selector) {
                assertEq(abi.encodePacked(logs[i].topics), drawTopics[drawn]);
                assertEq(logs[i].data, drawData[drawn++]);
            }
            if (
                kind != KnomosisInbox.Queued.selector && kind != KnomosisInbox.Deposited.selector
                    && kind != KnomosisInbox.Relayed.selector
            ) continue;
            ++entries;
            assertEq(abi.encodePacked(logs[i].topics), topics);
            assertEq(logs[i].data, data);
        }
        assertEq(entries, 1);
    }
}
