// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {Admission} from "../lib/Admission.sol";
import {Approval, LedgerAction} from "../lib/LedgerAction.sol";
import {PolicyTableDecode} from "../lib/PolicyTableDecode.sol";
import {StepWrites} from "../lib/StepWrites.sol";

/// @title KnomosisAdmission
/// @notice One deployment's answer to whether its ledger admits an action.
///
/// @dev    A contract of its own because the step verifier has no room for
///         the rules (EIP-170).  It holds no state and has no owner: the
///         table's hash and the deployment's id are fixed when it is
///         deployed, and the table itself comes with each call.
contract KnomosisAdmission {
    /// @notice The hash of the deployment's policy table, Lean's
    ///         `PolicyTable.hash`.
    bytes32 public immutable policyTableHash;

    /// @notice The deployment whose signatures count.
    bytes32 public immutable deploymentId;

    /// @notice The table is not the deployment's.
    /// @param  expected the hash of the deployment's table.
    /// @param  got the hash of the one given.
    error PolicyTableMismatch(bytes32 expected, bytes32 got);

    /// @param _policyTableHash the hash of the deployment's policy table.
    /// @param _deploymentId    the deployment's id.
    constructor(bytes32 _policyTableHash, bytes32 _deploymentId) {
        policyTableHash = _policyTableHash;
        deploymentId = _deploymentId;
    }

    /// @notice Whether the ledger admits an action, if its law applies and its
    ///         signer can pay, which `KnomosisStepVMRoot` says.
    /// @dev    The caller has proved `opened` against the state root before
    ///         the action, as the cells the step opens.
    /// @param  policyTable the deployment's policy table, encoded.
    /// @param  action      the action.
    /// @param  approval    its signer's approval; nobody reads that of a queued one.
    /// @param  logIndex    its position in the log.
    /// @param  opened      the cells the step opens.
    /// @return whether it does.
    function admits(
        bytes calldata policyTable,
        LedgerAction calldata action,
        Approval calldata approval,
        uint256 logIndex,
        StepWrites.OpenedCell[] calldata opened
    ) external view returns (bool) {
        (PolicyTableDecode.Table memory table, bytes32 got) =
            PolicyTableDecode.decodeAndHash(policyTable);
        if (got != policyTableHash) revert PolicyTableMismatch(policyTableHash, got);
        return Admission.admits(table, deploymentId, action, approval, logIndex, opened);
    }
}
