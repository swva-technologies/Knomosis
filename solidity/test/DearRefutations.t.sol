// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {CrossCheckFramework} from "./CrossCheck/Framework.t.sol";
import {RefutationMeter} from "./utils/RefutationMeter.sol";

/// @title DearRefutationsTest
/// @notice Every segment of `LegalKernel/Test/Gen/DearSegments.lean` is
///         refuted in one transaction, with room to spare under L1's limits
///         (remediation plan DG.7).
contract DearRefutationsTest is CrossCheckFramework, RefutationMeter {
    /// @dev Of 16,777,216 (EIP-7825), and of the 131,072 bytes nodes relay.
    uint256 private constant MOST_GAS = 15_000_000;
    uint256 private constant MOST_BYTES = 120_000;

    /// @dev The bytes of a transaction beside its data, at most.
    uint256 private constant ENVELOPE = 200;

    function setUp() public override {
        super.setUp();
    }

    function test_every_segment_fits_a_transaction() public {
        string memory path = vm.envOr("KNOMOSIS_DEAR_SEGMENTS", string(""));
        if (bytes(path).length == 0) {
            _skipWithReason("KNOMOSIS_DEAR_SEGMENTS is not set");
            return;
        }
        uint256 count = 0;
        while (this.next(path)) ++count;
        assertEq(count, vm.envUint("KNOMOSIS_DEAR_SEGMENT_COUNT"), "segments in the file");
    }

    /// The next line of the file, in a call of its own, whose memory goes
    /// with it.
    function next(string calldata path) external returns (bool) {
        string memory line = vm.readLine(path);
        if (bytes(line).length == 0) return false;
        string[] memory parts = vm.split(line, "|");
        SegmentCase memory c = abi.decode(vm.parseBytes(parts[1]), (SegmentCase));
        bool alone = keccak256(bytes(parts[0])) == keccak256("one order at the deepest path");
        (uint256 gas, bytes memory data) = alone
            ? _advance(c, 1, "DearRefutations", parts[0])
            : _refute(c, "DearRefutations", parts[0]);
        uint256 size = data.length + ENVELOPE;
        vm.snapshotValue("DearRefutations", string.concat(parts[0], ".bytes"), size);
        assertLe(gas, MOST_GAS, string.concat(parts[0], ": gas"));
        assertLe(size, MOST_BYTES, string.concat(parts[0], ": bytes"));
        return true;
    }
}
