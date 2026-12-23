// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {IKnomosisInbox} from "src/interfaces/IKnomosisInbox.sol";

/// @notice An inbox that says what a test tells it.
contract TestInbox is IKnomosisInbox {
    uint256 public immutable START = block.number;
    mapping(uint256 turn => uint256 count) internal _slots;
    mapping(uint256 period => bool) public hasBatch;
    mapping(uint256 period => uint256) public reposted;
    mapping(uint256 turn => Batch[]) internal _batches;

    error WrongRecord();

    function record(uint256 turn, uint256 count) external {
        _slots[turn] += count;
        hasBatch[turn / 60] = true;
    }

    function postAgain(uint256 period, uint256 inBlock) external {
        reposted[period] = inBlock;
    }

    /// The batch's record is its number in the turn, encoded.
    function addBatch(uint256 turn, Batch calldata b) external returns (bytes memory) {
        _batches[turn].push(b);
        return abi.encode(_batches[turn].length - 1);
    }

    function slots(uint256 turn) external view virtual returns (uint256) {
        return _slots[turn];
    }

    function batch(uint256 turn, uint256 slot, bytes calldata number)
        external
        view
        returns (Batch memory b)
    {
        b = _batches[turn][abi.decode(number, (uint256))];
        if (slot < b.first || slot >= b.end) revert WrongRecord();
    }
}
