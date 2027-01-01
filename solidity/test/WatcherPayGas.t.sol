// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {ClaimTestBase} from "./utils/ClaimTestBase.sol";

/// @title WatcherPayGasTest
/// @notice The first claim of a period gets what its transaction and the one
///         that settles the period cost.
/// @dev    Each call is a transaction (`isolate`).  Foundry's figure leaves out
///         what L1 charges for new storage (EIP-8037).
/// forge-config: default.isolate = true
contract WatcherPayGasTest is ClaimTestBase {
    uint256 internal constant NEW_SLOT = 97_920;

    function setUp() public override {
        super.setUp();
        vm.deal(address(inbox), 128 ether);
        vm.fee(1 gwei);
        vm.blobBaseFee(0);
    }

    function test_the_first_claim_gets_its_gas() public {
        _record(0);
        uint256 a = _lock(alice);
        uint256 b = _lock(bob);
        _goto(_closes(0));
        uint256[] memory roots = _truth(0, GENESIS);
        uint256 made = vm.getBlockNumber() - start;
        KnomosisClaimChain.Claim memory k = KnomosisClaimChain.Claim(
            a, 0, bytes32(GENESIS), _attach(roots), made, made, vm.getBlockTimestamp()
        );
        uint256 seen = vm.getBlockNumber() - 1;
        vm.prank(alice);
        chain.claim(a, 0, bytes32(GENESIS), seen, blockhash(seen), true);
        // The claim's word and the pay's.
        uint256 paid = vm.lastFrameGas().gasTotalUsed + 2 * NEW_SLOT;
        KnomosisClaimChain.Claim memory joined = _join(bob, b, GENESIS, k);

        _goto(made + STAND);
        bytes memory opening = _endOpening(k);
        chain.settle(k, opening, none);
        // The settled period's three words, and the marker's first.
        paid += vm.lastFrameGas().gasTotalUsed + 4 * NEW_SLOT;

        _goto(made + STAND + DAY);
        uint256 cost = (_collect(alice, k) - _collect(bob, joined)) / 1 gwei;
        assertGe(cost, paid);
        assertLe(cost, paid + 6000);
    }

    function _collect(address who, KnomosisClaimChain.Claim memory k) internal returns (uint256) {
        uint256 before = who.balance;
        KnomosisClaimChain.Claim[] memory ks = new KnomosisClaimChain.Claim[](1);
        ks[0] = k;
        vm.prank(who);
        chain.collect(ks);
        return who.balance - before;
    }
}
