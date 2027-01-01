// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {DeploySepolia} from "script/DeploySepolia.s.sol";
import {TestBold} from "script/TestBold.sol";

/// @title DeploySepoliaLocal
/// @notice `DeploySepolia` for a local node (`make deploy-local`): it deploys a
///         stand-in for BOLD first, and seeds the pool with a tenth of the
///         fees unless told otherwise.  On mainnet the bridge refuses the
///         stand-in.
contract DeploySepoliaLocal is DeploySepolia {
    function run() external override {
        vm.broadcast();
        TestBold bold = new TestBold();

        DeployConfig memory cfg = _readConfig();
        cfg.boldToken = address(bold);
        if (cfg.ammSeedRatioBps == 0) cfg.ammSeedRatioBps = 1_000;
        _deployAll(cfg);
    }
}
