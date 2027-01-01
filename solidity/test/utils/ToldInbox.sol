// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity 0.8.39;

import {KnomosisInbox} from "src/contracts/KnomosisInbox.sol";
import {IKnomosisClaimChain} from "src/interfaces/IKnomosisClaimChain.sol";
import {ISequencerSeats} from "src/interfaces/ISequencerSeats.sol";

/// @title ToldInbox
/// @notice The inbox, but for the gas it counts for a batch: a test says it, as
///         it says it to Lean.  `InboxGas.t.sol` tests the count itself.
contract ToldInbox is KnomosisInbox {
    uint256 public told;

    constructor(IKnomosisClaimChain chain, ISequencerSeats seats, address bridge)
        KnomosisInbox(chain, seats, bridge)
    {}

    function tell(uint256 gasUsed) external {
        told = gasUsed;
    }

    function _gasSince(uint256) internal view override returns (uint256) {
        return told;
    }
}
