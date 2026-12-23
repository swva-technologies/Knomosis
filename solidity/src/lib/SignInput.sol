// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

/// @title SignInput
/// @notice The digest a wallet signs to act on the ledger, rebuilt on L1
///         from the packed `(kind, fields)` pair a batch commits
///         (Genesis Plan §8.8.5, §15D.7; `docs/abi.md` §7).
///
/// @dev    Lean's `Authority.signingInput`
///         (`LegalKernel/Authority/TypedAction.lean`) is the byte
///         authority.  Every kind has its own EIP-712 type, whose members
///         are the action's fields, the signer and the nonce.  The packed
///         fields are those same members big-endian and narrow, so each
///         one is widened to a word, and a byte string is hashed.
///
///         `signing_input.json` pins this library to Lean, and to
///         Foundry's own EIP-712, on every kind.
library SignInput {
    /// @notice No action has this kind.
    /// @param  kind the offending kind byte.
    error UnknownActionKind(uint8 kind);

    /// @notice The packed fields are not as long as the kind's layout.
    /// @param  kind the action kind.
    /// @param  got the supplied length.
    /// @param  expected the layout's length, without a trailing byte
    ///         string.
    error FieldsWrongLength(uint8 kind, uint256 got, uint256 expected);

    /// @dev A layout entry for the rest of the fields, as one byte string.
    uint8 private constant REST = 0;

    bytes32 private constant DOMAIN_TYPE_HASH =
        keccak256("EIP712Domain(string name,string version,bytes32 salt)");
    bytes32 private constant NAME_HASH = keccak256("Knomosis");
    bytes32 private constant VERSION_HASH = keccak256("1");

    /// @notice The EIP-712 domain separator of a deployment.  Its salt is
    ///         the hash of the deployment id, which itself commits to the
    ///         chain and the bridge.
    /// @param  deploymentId the deployment's id.
    /// @return the separator.
    function domainSeparator(bytes memory deploymentId) internal pure returns (bytes32) {
        return keccak256(
            abi.encode(DOMAIN_TYPE_HASH, NAME_HASH, VERSION_HASH, keccak256(deploymentId))
        );
    }

    /// @dev A kind's EIP-712 type hash, and the byte width of each packed
    ///      field in order (`REST` for a trailing byte string).
    function _layout(uint8 kind) private pure returns (bytes32, bytes memory) {
        if (kind == 0) {
            return (
                keccak256(
                    "Transfer(uint64 resource,uint64 sender,uint64 recipient,uint256 amount,uint64 signer,uint64 nonce)"
                ),
                hex"08080820"
            );
        }
        if (kind == 1) {
            return (
                keccak256(
                    "Mint(uint64 resource,uint64 recipient,uint256 amount,uint64 signer,uint64 nonce)"
                ),
                hex"080820"
            );
        }
        if (kind == 2) {
            return (
                keccak256(
                    "Burn(uint64 resource,uint64 actor,uint256 amount,uint64 signer,uint64 nonce)"
                ),
                hex"080820"
            );
        }
        if (kind == 3) {
            return (keccak256("FreezeResource(uint64 resource,uint64 signer,uint64 nonce)"), hex"08");
        }
        if (kind == 4) {
            return (
                keccak256("ReplaceKey(uint64 actor,bytes newKey,uint64 signer,uint64 nonce)"),
                hex"0800"
            );
        }
        if (kind == 5) {
            return (
                keccak256(
                    "Reward(uint64 resource,uint64 recipient,uint256 amount,uint64 signer,uint64 nonce)"
                ),
                hex"080820"
            );
        }
        if (kind == 6) {
            return (
                keccak256(
                    "DistributeOthers(uint64 resource,uint64 excluded,uint256 amount,uint64 signer,uint64 nonce)"
                ),
                hex"080820"
            );
        }
        if (kind == 7) {
            return (
                keccak256(
                    "ProportionalDilute(uint64 resource,uint64 excluded,uint256 amount,uint64 signer,uint64 nonce)"
                ),
                hex"080820"
            );
        }
        if (kind == 12) {
            return (
                keccak256("RegisterIdentity(uint64 actor,bytes key,uint64 signer,uint64 nonce)"),
                hex"0800"
            );
        }
        if (kind == 13) {
            return (
                keccak256(
                    "Deposit(uint64 resource,uint64 recipient,uint256 amount,uint64 depositId,uint64 signer,uint64 nonce)"
                ),
                hex"08082008"
            );
        }
        if (kind == 14) {
            return (
                keccak256(
                    "Withdraw(uint64 resource,uint64 sender,uint256 amount,address recipientL1,uint64 signer,uint64 nonce)"
                ),
                hex"08082014"
            );
        }
        if (kind == 15) {
            return (
                keccak256("DeclareLocalPolicy(bytes policy,uint64 signer,uint64 nonce)"), hex"00"
            );
        }
        if (kind == 16) {
            return (keccak256("RevokeLocalPolicy(uint64 signer,uint64 nonce)"), "");
        }
        if (kind == 19) {
            return (
                keccak256(
                    "DepositWithFee(uint64 recipient,uint256 userAmount,uint256 poolAmount,uint64 depositId,uint256 seedAmount,uint64 signer,uint64 nonce)"
                ),
                hex"0820200820"
            );
        }
        if (kind == 20) {
            return (
                keccak256(
                    "TopUpActionBudget(uint64 recipient,uint64 units,uint64 signer,uint64 nonce)"
                ),
                hex"0808"
            );
        }
        if (kind == 24) {
            return (
                keccak256(
                    "ReclaimAmmReserves(uint64 resource,uint256 amount,uint64 reserveActor,uint64 poolActor,uint64 signer,uint64 nonce)"
                ),
                hex"08200808"
            );
        }
        if (kind == 25) {
            return (
                keccak256(
                    "ReserveSwap(uint64 fromResource,uint64 toResource,uint64 actor,uint256 amountIn,uint256 minAmountOut,uint64 reserveActor,uint64 signer,uint64 nonce)"
                ),
                hex"080808202008"
            );
        }
        revert UnknownActionKind(kind);
    }

    /// @notice The digest a signature is over.
    /// @param  kind the action kind.
    /// @param  fields the packed `actionFieldsForL1` bytes.
    /// @param  signer the signer's actor id.
    /// @param  nonce the nonce the signature attests: at terminate, the
    ///         one the pre-state expects, the only admissible value.
    /// @param  deploymentId the deployment's id.
    /// @return what `ecrecover` takes.
    function signingDigest(
        uint8 kind,
        bytes calldata fields,
        uint64 signer,
        uint64 nonce,
        bytes memory deploymentId
    ) internal pure returns (bytes32) {
        (bytes32 typeHash, bytes memory widths) = _layout(kind);
        uint256 count = widths.length;
        // The type hash, one word per field, the signer and the nonce.
        bytes32[] memory words = new bytes32[](count + 3);
        words[0] = typeHash;
        uint256 at = 0;
        bool rest = false;
        for (uint256 i = 0; i < count; i++) {
            uint256 width = uint8(widths[i]);
            if (width == REST) {
                rest = true;
                if (fields.length >= at) words[i + 1] = keccak256(fields[at:]);
            } else {
                if (fields.length >= at + width) {
                    words[i + 1] = bytes32(fields[at:at + width]) >> (256 - 8 * width);
                }
                at += width;
            }
        }
        if (rest ? fields.length < at : fields.length != at) {
            revert FieldsWrongLength(kind, fields.length, at);
        }
        words[count + 1] = bytes32(uint256(signer));
        words[count + 2] = bytes32(uint256(nonce));
        return keccak256(
            abi.encodePacked(
                hex"1901", domainSeparator(deploymentId), keccak256(abi.encodePacked(words))
            )
        );
    }
}
