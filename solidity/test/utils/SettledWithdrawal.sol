// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity ^0.8.36;

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {SmtMultiVerifier} from "src/lib/SmtMultiVerifier.sol";
import {StepWrites} from "src/lib/StepWrites.sol";

import {OpenChain} from "./OpenChain.sol";

/// @notice Settles, in an `OpenChain`, a state that holds one withdrawal.
abstract contract SettledWithdrawal {
    /// @dev How many withdrawals this test has made.  They are numbered from 300,
    ///      and the log index is another number.
    uint64 private _made;

    /// @param siblings how many neighbours the withdrawal's cell has on its way
    ///        to the root.  With none, the state holds nothing else.
    function _settleWithdrawal(
        KnomosisBridge bridge,
        uint64 resource,
        address recipient,
        uint256 amount,
        uint256 siblings
    )
        internal
        returns (
            uint256 period,
            KnomosisBridge.PendingWithdrawal memory wd,
            SmtMultiVerifier.Proof memory proof
        )
    {
        wd = KnomosisBridge.PendingWithdrawal(resource, recipient, amount, 11 + _made, 7 + _made, 300 + _made);
        ++_made;
        // The gaps nearest the root are the last ones.
        proof.gapMask = abi.encodePacked(
            bytes32(
                SmtMultiVerifier.reverseBytes(siblings == 0 ? 0 : ~(type(uint256).max >> siblings))
            )
        );
        proof.siblings = new bytes32[](siblings);
        for (uint256 i = 0; i < siblings; ++i) {
            proof.siblings[i] = keccak256(abi.encode("sibling", i));
        }
        period = OpenChain(address(bridge.inbox().CHAIN())).settle(this.rootWith(wd, proof));
    }

    /// @notice The root of a state in which `proof` opens the withdrawal's cell.
    function rootWith(
        KnomosisBridge.PendingWithdrawal calldata wd,
        SmtMultiVerifier.Proof calldata proof
    ) external pure returns (bytes32) {
        bytes32 key = StepWrites.cellKey(StepWrites.CELL_BRIDGE_PENDING, wd.wdId, 0);
        bytes memory value = StepWrites.derivePendingCellValue(
            wd.resourceId, abi.encodePacked(wd.recipientL1), wd.amount, wd.maxFee, wd.position, wd.wdId
        );
        return SmtMultiVerifier.rootOf(key, SmtMultiVerifier.leafHash(key, keccak256(value)), proof);
    }

    /// @dev Settle a withdrawal and have it paid.
    function _withdraw(KnomosisBridge bridge, uint64 resource, address recipient, uint256 amount)
        internal
    {
        (
            uint256 period,
            KnomosisBridge.PendingWithdrawal memory wd,
            SmtMultiVerifier.Proof memory proof
        ) = _settleWithdrawal(bridge, resource, recipient, amount, 0);
        bridge.withdrawWithProof(period, wd, proof);
    }
}
