// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {IKnomosisInbox} from "src/interfaces/IKnomosisInbox.sol";

/// @notice An inbox that says what a test tells it.
contract TestInbox is IKnomosisInbox {
    uint256 public immutable START = block.number;
    mapping(uint256 turn => uint256 count) internal _slots;
    mapping(uint256 period => bool) public hasBatch;
    mapping(uint256 period => uint256) public drawOf;
    mapping(uint256 period => uint256) public reposted;
    mapping(uint256 turn => mapping(bytes32 record => bool)) internal _batches;

    error WrongRecord();

    function record(uint256 turn, uint256 count) external {
        _slots[turn] += count;
        hasBatch[turn / 60] = true;
    }

    function setDraw(uint256 period, uint256 draw) external {
        drawOf[period] = draw;
    }

    function postAgain(uint256 period, uint256 inBlock) external {
        reposted[period] = inBlock;
    }

    /// The batch's record is the batch, encoded, and is kept as its hash.
    function addBatch(uint256 turn, Batch calldata b) external returns (bytes memory record_) {
        record_ = abi.encode(b);
        _batches[turn][keccak256(record_)] = true;
    }

    function pot() external view returns (uint256) {
        return address(this).balance / 1 gwei;
    }

    function payFromPot(address to, uint256 amount) external {
        payable(to).transfer(amount * 1 gwei);
    }

    function slots(uint256 turn) external view virtual returns (uint256) {
        return _slots[turn];
    }

    function batch(uint256 turn, uint256 slot, bytes calldata record_)
        external
        view
        returns (Batch memory b)
    {
        if (!_batches[turn][keccak256(record_)]) revert WrongRecord();
        b = abi.decode(record_, (Batch));
        if (slot < b.first || slot >= b.end) revert WrongRecord();
    }
}
