// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {Test} from "forge-std/Test.sol";
import {ClaimClock} from "src/lib/ClaimClock.sol";
import {L1Header} from "src/lib/L1Header.sol";
import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";

/// @notice L1's memory of its blocks, and headers to go with it.
abstract contract L1Blocks is Test {
    /// The code L1 has at `L1Header.HISTORY` (EIP-2935).
    bytes internal constant HISTORY =
        hex"3373fffffffffffffffffffffffffffffffffffffffe14604657602036036042575f35600143038111604257611fff81430311604257611fff9006545f5260205ff35b5f5ffd5b5f35611fff60014303065500";

    /// L1 has this hash for a block.
    function _l1Has(uint256 number, bytes32 hash) internal {
        vm.etch(L1Header.HISTORY, HISTORY);
        vm.store(L1Header.HISTORY, bytes32(number % 8191), hash);
    }

    /// The header of a block with that randomness, which L1 now has.
    function _headerOf(uint256 number, uint256 random) internal returns (bytes memory header) {
        bytes memory hash = abi.encodePacked(bytes1(0xa0), keccak256("a hash"));
        bytes memory body = bytes.concat(
            hash, hash, hex"94", bytes20(address(7)), hash, hash, hash, hex"b90100", new bytes(256)
        );
        // Difficulty, number, gas limit, gas used, time and extra data.
        body = bytes.concat(
            body,
            hex"80",
            hex"83",
            bytes3(uint24(number)),
            hex"8401c9c380",
            hex"05",
            hex"8465f0a1b2",
            hex"8462756964"
        );
        body = bytes.concat(body, hex"a0", bytes32(random), hex"88", new bytes(8), hex"843b9aca00");
        header = bytes.concat(hex"f9", bytes2(uint16(body.length)), body);
        _l1Has(number, keccak256(header));
    }

    /// Draw now for the next period, with that randomness.
    function _drawNow(KnomosisInbox inbox, uint256 random) internal {
        uint256 start = inbox.START();
        uint256 period = (vm.getBlockNumber() - start) / ClaimClock.PERIOD_BLOCKS;
        inbox.draw(_headerOf(start + ClaimClock.drawBlock(period), random));
    }
}
