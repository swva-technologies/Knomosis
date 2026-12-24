// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {KnomosisSequencerBond} from "src/contracts/KnomosisSequencerBond.sol";
import {IActionSource} from "src/interfaces/IActionSource.sol";
import {IKnomosisClaimChain} from "src/interfaces/IKnomosisClaimChain.sol";
import {ISequencerSeats} from "src/interfaces/ISequencerSeats.sol";
import {CrossCheckFramework} from "./Framework.t.sol";

/// @notice The bond, with a slash that asks for no broken promise.
contract SlashableSeats is KnomosisSequencerBond {
    constructor(KnomosisInbox inbox) KnomosisSequencerBond(inbox, IActionSource(address(0))) {}

    function slashAt(uint256 place) external {
        _slash(place);
    }
}

/// @title SequencerSeatsCrossCheck
/// @notice Holds the seats of `KnomosisSequencerBond` to Lean's `changeSeats`
///         and `holder` over the calls that
///         `LegalKernel.Test.Bridge.CrossCheck.SequencerSeats` writes: the
///         same calls are taken, and the same seat is drawn after each.
contract SequencerSeatsCrossCheck is CrossCheckFramework {
    string internal constant FIXTURE = "test/CrossCheck/fixtures/sequencer_seats.json";

    /// The corpus schema this suite is written against.
    string internal constant IDENTIFIER = "knomosis-sequencer/seats/v1";

    uint256 internal constant ROW = 14;

    SlashableSeats internal seats;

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

    function test_the_seats_are_leans() public {
        string memory json = vm.readFile(FIXTURE);
        assertEq(vm.parseJsonString(json, ".identifier"), IDENTIFIER);
        bytes memory rows = vm.parseJsonBytes(json, ".rowsHex");
        assertEq(rows.length % ROW, 0);
        assertGt(rows.length, 0);

        seats = new SlashableSeats(
            new KnomosisInbox(
                IKnomosisClaimChain(address(0)), ISequencerSeats(address(0)), address(0)
            )
        );
        uint256 start = seats.INBOX().START();
        for (uint256 pos = 0; pos < rows.length; pos += ROW) {
            vm.roll(start + _read(rows, pos + 1, 3) * 1800);
            _call(rows, pos);
            uint256 holder = _read(rows, pos + 13, 1);
            assertEq(
                seats.holder(_read(rows, pos + 8, 4), _read(rows, pos + 12, 1)),
                holder == 0 ? address(0) : vm.addr(holder),
                "holder"
            );
        }
    }

    function _call(bytes memory rows, uint256 pos) internal {
        address caller = vm.addr(_read(rows, pos, 1));
        uint256 kind = _read(rows, pos + 4, 1);
        uint256 place = _read(rows, pos + 5, 2);
        bool taken = _read(rows, pos + 7, 1) == 1;
        if (kind == 2) {
            seats.slashAt(place);
        } else if (kind == 1) {
            if (!taken) vm.expectRevert(KnomosisSequencerBond.NotYourSeat.selector);
            vm.prank(caller);
            seats.giveUp(place);
        } else {
            // The model frees a place by itself when its time has come.
            if (place < seats.places()) {
                if (!taken) vm.expectRevert(KnomosisSequencerBond.BondNotFree.selector);
                seats.release(place);
            }
            hoax(caller, 4 ether);
            if (!taken) vm.expectRevert(KnomosisSequencerBond.PlaceTaken.selector);
            seats.enter{value: 4 ether}(place);
        }
    }
}
