// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity ^0.8.36;

import {IKnomosisIdentityRegistry} from "src/interfaces/IKnomosisIdentityRegistry.sol";

/// @title KnomosisIdentityRegistry
/// @notice Mirror of the Lean `KeyRegistry` (Authority/Identity.lean) on
///         Ethereum: each externally owned account registers the
///         secp256k1 key it signs L2 actions with.
///
/// @dev    **Immutability discipline (§4.8 / §20).**  No proxy, no
///         `initialize`, no admin role, no upgrade hook.  Each user
///         registers their own key by calling `registerECDSA`
///         directly.  Re-registration without revocation is
///         forbidden.  Re-deploying this contract requires a new
///         bridge deployment + a `KnomosisMigration` handoff (§9.5).
///
///         **Front-running protection** (`registerECDSA`): we
///         verify that `keccak256(uncompressedPubkey) == addr(msg.sender)`
///         so an attacker cannot register Alice's pubkey as their
///         own identity.
contract KnomosisIdentityRegistry is IKnomosisIdentityRegistry {
    // ------------------------------------------------------------------
    // Custom errors
    // ------------------------------------------------------------------

    /// @notice The supplied uncompressed pubkey doesn't match the
    ///         derived address `keccak256(pubkey)[12:]`.  Closes
    ///         the front-running vector where Eve registers Alice's
    ///         pubkey for her own address.
    error PubkeyAddressMismatch(address expected, address derived);

    /// @notice The supplied uncompressed pubkey is not exactly 64
    ///         bytes (canonical secp256k1 uncompressed form, sans
    ///         0x04 prefix).
    error WrongPubkeyLength(uint256 actual);

    /// @notice Re-registration without revocation forbidden.
    error AlreadyRegistered(address actor);

    /// @notice Cannot revoke when not registered (defensive; UX).
    error NotRegistered(address actor);

    /// @notice Constructor guard: the deployment version tag must be
    ///         non-zero; a zero tag signals an uninitialised/misconfigured
    ///         deploy and would strip the tag's namespacing entropy from the
    ///         derived `deploymentId`.
    error ZeroVersionTag();

    // ------------------------------------------------------------------
    // Immutable deployment metadata
    // ------------------------------------------------------------------

    /// @notice Deployment-id mirror of the Lean §8.8.5 deploymentId.
    bytes32 public immutable deploymentId;

    // ------------------------------------------------------------------
    // State (per-user, mutable only by the owner of each entry)
    // ------------------------------------------------------------------

    mapping(address => IdentityRecord) private _identities;

    // ------------------------------------------------------------------
    // Constructor
    // ------------------------------------------------------------------

    /// @param _knomosisVersionTag a deployment-namespacing tag used in
    ///        the deploymentId derivation.  Constant for the lifetime
    ///        of this contract.
    constructor(bytes32 _knomosisVersionTag) {
        if (_knomosisVersionTag == bytes32(0)) revert ZeroVersionTag();
        deploymentId =
            keccak256(abi.encode(block.chainid, address(this), _knomosisVersionTag));
    }

    // ------------------------------------------------------------------
    // External: register / revoke / lookup
    // ------------------------------------------------------------------

    /// @inheritdoc IKnomosisIdentityRegistry
    function registerECDSA(bytes calldata uncompressedPubkey) external {
        if (uncompressedPubkey.length != 64) {
            revert WrongPubkeyLength(uncompressedPubkey.length);
        }

        // Derive the canonical secp256k1 EVM address from the
        // pubkey: keccak256(pubkey)[12:].  This matches the
        // standard `address := uint160(keccak256(pubkey))` used
        // by every secp256k1-EVM library.
        bytes32 pkHash = keccak256(uncompressedPubkey);
        address derived = address(uint160(uint256(pkHash)));
        if (derived != msg.sender) {
            revert PubkeyAddressMismatch(msg.sender, derived);
        }

        if (isRegistered(msg.sender)) {
            revert AlreadyRegistered(msg.sender);
        }

        _identities[msg.sender] = IdentityRecord({
            pubkey: uncompressedPubkey,
            registeredAt: uint64(block.number)
        });

        emit RegisteredECDSA(msg.sender, uncompressedPubkey);
    }

    /// @inheritdoc IKnomosisIdentityRegistry
    function revoke() external {
        if (!isRegistered(msg.sender)) {
            revert NotRegistered(msg.sender);
        }
        delete _identities[msg.sender];
        emit Revoked(msg.sender);
    }

    /// @inheritdoc IKnomosisIdentityRegistry
    function lookup(address actor) external view returns (IdentityRecord memory) {
        return _identities[actor];
    }

    /// @inheritdoc IKnomosisIdentityRegistry
    function isRegistered(address actor) public view returns (bool) {
        return _identities[actor].pubkey.length != 0;
    }
}
