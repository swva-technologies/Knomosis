// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.39;

import {KnomosisClaimChain} from "src/contracts/KnomosisClaimChain.sol";
import {IKnomosisRefuter} from "src/interfaces/IKnomosisRefuter.sol";
import {ClaimClock} from "src/lib/ClaimClock.sol";
import {ClaimRunner} from "./utils/ClaimRunner.sol";
import {TestInbox} from "./utils/TestInbox.sol";

/// @notice The inbox of a run.  Which batches are taken is Lean's word.
contract RunInbox is TestInbox {
    error Overwritten();

    function slots(uint256 turn) external view override returns (uint256) {
        if (_slots[turn + ClaimClock.RING_PERIODS * ClaimClock.PERIOD_TURNS] != 0) revert Overwritten();
        return _slots[turn];
    }
}

/// @notice The refuter of a run: a segment of a turn with a batch adds one.
contract RunRefuter is IKnomosisRefuter {
    RunInbox internal immutable INBOX;

    constructor(RunInbox inbox) {
        INBOX = inbox;
    }

    function refuted(uint256 turn, uint256, bytes32 pre, bytes32 post, bytes calldata)
        external
        view
        returns (bool)
    {
        return uint256(post) != uint256(pre) + (INBOX.slots(turn) == 0 ? 0 : 1);
    }
}

/// @title ClaimRunsTest
/// @notice `KnomosisClaimChain` does what `LegalKernel/FaultProof/ClaimChain.lean`
///         does, on the random runs of `LegalKernel/Test/Gen/ClaimRuns.lean`,
///         whose roots are numbers.
contract ClaimRunsTest is ClaimRunner {
    function test_generated_runs_match_lean() public {
        _replay("KNOMOSIS_CLAIM_RUN_FILE", "KNOMOSIS_CLAIM_RUN_COUNT");
    }

    function _deploy(bytes calldata) internal override {
        RunInbox fake = new RunInbox();
        inbox = fake;
        chain = new KnomosisClaimChain(fake, new RunRefuter(fake), BOND, bytes32(0));
    }

    /// Lean's word decides.
    function _toInbox(ClaimStep calldata step) internal override returns (bool) {
        if (step.taken == 1) {
            RunInbox fake = RunInbox(address(inbox));
            if (step.kind == 0) fake.record(step.numbers[0], step.numbers[1]);
            else fake.postAgain(step.numbers[0], step.inBlock);
        }
        return step.taken == 1;
    }

    function _witness(ClaimStep calldata) internal pure override returns (bytes memory) {}
}
