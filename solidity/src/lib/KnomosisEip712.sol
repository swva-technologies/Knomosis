// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

/// @title KnomosisEip712
/// @notice EIP-712 for the messages that live on L1: state-root
///         attestations, dispute verdicts and migration attestations.
///         What a user signs to act on the ledger is `SignInput`'s.
///
/// @dev    The domain is `LegalKernel.Bridge.Eip712`'s, type string
///         included.  `verifyingContract` is declared `bytes`, not
///         `address`, so EIP-712 hashes it before it is encoded.
library KnomosisEip712 {
    bytes2 internal constant EIP712_PREFIX = 0x1901;

    string internal constant EIP712_DOMAIN_TYPE_STRING =
        "EIP712Domain(string name,string version,uint256 chainId,"
        "uint256 rollupId,bytes verifyingContract)";

    string internal constant KNOMOSIS_MIGRATION_TYPE_STRING =
        "KnomosisMigration(bytes32 predecessorDeploymentId,"
        "bytes32 successorDeploymentId,bytes32 migrationStateRoot,"
        "uint64 migrationStateRootLogIdx,uint256 graceWindowBlocks)";

    /// @notice Type hash for the `EIP712Domain` struct.
    function domainTypeHash() internal pure returns (bytes32) {
        return keccak256(bytes(EIP712_DOMAIN_TYPE_STRING));
    }

    /// @notice Type hash for the `KnomosisMigration` struct.
    function knomosisMigrationTypeHash() internal pure returns (bytes32) {
        return keccak256(bytes(KNOMOSIS_MIGRATION_TYPE_STRING));
    }

    /// @notice Compute the EIP-712 domain separator.  Mirrors
    ///         `eip712DomainSeparator` in Lean.
    /// @dev    `verifyingContract` is declared as `bytes` in the
    ///         type string, so we hash its bytes representation
    ///         (the 20-byte address as a packed bytes value) before
    ///         placing it in the preimage.
    function domainSeparator(
        string memory name,
        string memory version,
        uint256 chainId,
        uint256 rollupId,
        address verifyingContract
    ) internal pure returns (bytes32) {
        return keccak256(
            abi.encode(
                domainTypeHash(),
                keccak256(bytes(name)),
                keccak256(bytes(version)),
                chainId,
                rollupId,
                keccak256(abi.encodePacked(verifyingContract))
            )
        );
    }

    /// @notice Compute the EIP-712 struct hash for a Knomosis migration
    ///         attestation (Genesis Plan §9.5).
    function migrationStructHash(
        bytes32 predecessorDeploymentId,
        bytes32 successorDeploymentId,
        bytes32 migrationStateRoot,
        uint64 migrationStateRootLogIdx,
        uint256 graceWindowBlocks
    ) internal pure returns (bytes32) {
        return keccak256(
            abi.encode(
                knomosisMigrationTypeHash(),
                predecessorDeploymentId,
                successorDeploymentId,
                migrationStateRoot,
                uint256(migrationStateRootLogIdx),
                graceWindowBlocks
            )
        );
    }

    /// @notice Compute the full EIP-712 sign-input hash:
    ///         `keccak256(\x19\x01 ‖ domainSeparator ‖ structHash)`.
    function digest(bytes32 _domainSeparator, bytes32 _structHash)
        internal
        pure
        returns (bytes32)
    {
        return keccak256(abi.encodePacked(EIP712_PREFIX, _domainSeparator, _structHash));
    }
}
