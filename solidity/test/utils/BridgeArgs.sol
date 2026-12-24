// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity ^0.8.36;

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {freeInbox} from "./FreeInbox.sol";

/// @notice A limit that does not rise.
function fixedLimit(uint128 limit) pure returns (KnomosisBridge.Limit memory) {
    return KnomosisBridge.Limit({start: limit, perBlock: 0});
}

/// @notice A bridge for ETH alone, of every size and fee that one may have.
///         A test changes what it is about.
function bridgeArgs() returns (KnomosisBridge.ConstructorArgs memory args) {
    args.knomosisVersionTag = keccak256("knomosis-test-v1");
    args.ethLimit = fixedLimit(type(uint128).max);
    args.inbox = freeInbox();
    args.maxFeeBps = 5000;
}

/// @notice The same with BOLD.
function boldArgs(address bold) returns (KnomosisBridge.ConstructorArgs memory args) {
    args = bridgeArgs();
    args.boldTokenAddress = bold;
    args.boldLimit = args.ethLimit;
}
