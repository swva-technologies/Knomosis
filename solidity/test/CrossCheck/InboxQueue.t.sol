// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {IKnomosisClaimChain} from "src/interfaces/IKnomosisClaimChain.sol";
import {ISequencerSeats} from "src/interfaces/ISequencerSeats.sol";
import {CrossCheckFramework} from "./Framework.t.sol";

/// @title InboxQueueCrossCheck
/// @notice Holds the queue of `KnomosisInbox` to Lean's `Inbox.record` over
///         the calls `LegalKernel.Test.Bridge.CrossCheck.InboxQueue` writes:
///         the same calls are taken, at the same places, for the same
///         accounts.
contract InboxQueueCrossCheck is CrossCheckFramework {
    string internal constant FIXTURE = "test/CrossCheck/fixtures/inbox_queue.json";

    /// The corpus schema this suite is written against.
    string internal constant IDENTIFIER = "knomosis-inbox/queue/v1";

    uint256 internal constant ROW = 20;

    /// The number in `size` bytes of a row.
    function _read(bytes memory rows, uint256 pos, uint256 size)
        internal
        pure
        returns (uint256 value)
    {
        for (uint256 i = 0; i < size; ++i) {
            value = value << 8 | uint8(rows[pos + i]);
        }
    }

    function test_every_call_gets_the_place_lean_gives_it() public {
        string memory json = vm.readFile(FIXTURE);
        assertEq(vm.parseJsonString(json, ".identifier"), IDENTIFIER);
        bytes memory rows = vm.parseJsonBytes(json, ".rowsHex");
        assertEq(rows.length % ROW, 0);
        assertGt(rows.length, 0);

        address chain = makeAddr("chain");
        vm.mockCall(chain, abi.encodeCall(IKnomosisClaimChain.marker, ()), abi.encode(uint256(0)));
        vm.mockCall(chain, abi.encodeCall(IKnomosisClaimChain.closed, ()), abi.encode(uint256(0)));
        KnomosisInbox inbox =
            new KnomosisInbox(IKnomosisClaimChain(chain), ISequencerSeats(address(0)), address(0));
        vm.fee(0);
        for (uint256 pos = 0; pos < rows.length; pos += ROW) {
            _call(inbox, rows, pos);
        }
    }

    function _call(KnomosisInbox inbox, bytes memory rows, uint256 pos) internal {
        address caller = vm.addr(_read(rows, pos, 1));
        bytes memory action = new bytes(_read(rows, pos + 5, 2));
        uint256 latest = _read(rows, pos + 7, 4);
        KnomosisInbox.Entry memory e = KnomosisInbox.Entry({
            turn: _read(rows, pos + 11, 4),
            first: _read(rows, pos + 15, 1),
            slots: _read(rows, pos + 16, 1),
            // forge-lint: disable-next-line(unsafe-typecast)
            account: uint64(_read(rows, pos + 17, 3)),
            content: keccak256(action)
        });
        vm.roll(inbox.START() + _read(rows, pos + 1, 4));
        uint64 known = inbox.accountOf(caller);
        if (e.turn == 0) {
            vm.expectRevert(KnomosisInbox.NoPlace.selector);
        } else {
            vm.expectEmit(address(inbox));
            emit KnomosisInbox.Queued(e.turn, e.account, e, action);
        }
        vm.prank(caller);
        inbox.enqueue(action, latest);
        // A refused call gives no number out.
        assertEq(inbox.accountOf(caller), e.turn == 0 ? known : e.account);
    }
}
