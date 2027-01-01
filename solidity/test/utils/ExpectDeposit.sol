// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.39;

import {Vm} from "forge-std/Vm.sol";

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {IKnomosisDepositInbox} from "src/interfaces/IKnomosisDepositInbox.sol";

/// @notice The bridge is to record this deposit in its inbox, or the test
///         fails.
function expectDeposit(
    KnomosisBridge bridge,
    address owner,
    uint64 resource,
    uint256 forOwner,
    uint256 forPool,
    uint256 seed
) {
    Vm(address(uint160(uint256(keccak256("hevm cheat code"))))).expectCall(
        address(bridge.inbox()),
        abi.encodeCall(IKnomosisDepositInbox.deposit, (owner, resource, forOwner, forPool, seed))
    );
}
