// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity ^0.8.36;

/// @notice A deployment's id: the hash of the EIP-712 domain that every
///         signature on its ledger is for (`docs/abi.md` §7).
/// @param  chainId the L1 it is on.
/// @param  bridge  its bridge.
/// @return the id.
function deploymentIdOf(uint256 chainId, address bridge) pure returns (bytes32) {
    return keccak256(
        abi.encode(
            keccak256(
                "EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)"
            ),
            keccak256("Knomosis"),
            keccak256("1"),
            chainId,
            bridge
        )
    );
}
