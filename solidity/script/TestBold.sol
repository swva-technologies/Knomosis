// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {ERC20} from "@openzeppelin/contracts/token/ERC20/ERC20.sol";

/// @title TestBold
/// @notice A stand-in for BOLD on a test network.  Whoever deploys it gets all
///         there will ever be and gives it to testers.  If anybody could make
///         more, one stranger could fill the bridge up to its limit, and
///         nobody else could deposit.
contract TestBold is ERC20 {
    uint256 public constant SUPPLY = 100_000_000 ether;

    constructor() ERC20("Test BOLD", "BOLD") {
        _mint(msg.sender, SUPPLY);
    }
}
