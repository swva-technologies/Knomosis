// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

/// @title IKnomosisIdentityRegistry
/// @notice External-facing surface of `KnomosisIdentityRegistry.sol`.
///         Mirror of the Lean `KeyRegistry` (Authority/Identity.lean).
interface IKnomosisIdentityRegistry {
    /// @notice An actor's registered key.  An unregistered actor's
    ///         record is all zero, so its `pubkey` is empty.
    struct IdentityRecord {
        bytes pubkey; // 64 bytes uncompressed secp256k1
        uint64 registeredAt;
    }

    function lookup(address actor) external view returns (IdentityRecord memory);

    function isRegistered(address actor) external view returns (bool);

    function registerECDSA(bytes calldata uncompressedPubkey) external;

    function revoke() external;

    event RegisteredECDSA(address indexed actor, bytes pubkey);
    event Revoked(address indexed actor);
}
