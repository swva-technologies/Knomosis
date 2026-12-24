// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {KnomosisBridge} from "src/contracts/KnomosisBridge.sol";
import {SmtMultiVerifier} from "src/lib/SmtMultiVerifier.sol";
import {AmmTestBase} from "../utils/AmmTestBase.sol";
import {FreeInbox} from "../utils/FreeInbox.sol";
import {CrossCheckFramework} from "./Framework.t.sol";

/// @title WithdrawalClaimCrossCheck
/// @notice `KnomosisBridge.withdrawWithProof` says of a record, a proof and a
///         root what Lean's `withdrawalOpens` says, on the claims that
///         `LegalKernel.Test.Bridge.CrossCheck.WithdrawalClaim` writes.
contract WithdrawalClaimCrossCheck is CrossCheckFramework, AmmTestBase {
    struct Claim {
        bytes32 root;
        KnomosisBridge.PendingWithdrawal wd;
        SmtMultiVerifier.Proof proof;
        bool opens;
    }

    function test_the_bridge_opens_what_lean_opens() public {
        string memory json = readFixture("withdrawal_claim.json");
        assertEq(vm.parseJsonString(json, ".identifier"), "knomosis-bridge/withdrawal-claim/v1");
        Claim[] memory claims = abi.decode(vm.parseJsonBytes(json, ".claimsHex"), (Claim[]));

        _etchBold();
        KnomosisBridge bridge = new KnomosisBridge(_boldEnabledArgs());
        uint256 opened = 0;
        for (uint256 i = 0; i < claims.length; ++i) {
            Claim memory c = claims[i];
            uint256 period = FreeInbox(address(bridge.inbox())).settle(c.root);
            // The bridge holds nothing, so it stops at the first thing it does
            // after the check.
            try bridge.withdrawWithProof(period, c.wd, c.proof) {
                fail();
            } catch (bytes memory why) {
                // forge-lint: disable-next-line(unsafe-typecast)
                assertEq(bytes4(why) == KnomosisBridge.BridgeAccountingMismatch.selector, c.opens);
            }
            if (c.opens) ++opened;
        }
        assertGt(opened, 50, "claims that open");
        assertGt(claims.length - opened, 150, "claims that do not");
    }
}
