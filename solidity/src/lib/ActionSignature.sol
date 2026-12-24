// SPDX-License-Identifier: GPL-3.0-or-later
//
//  Knomosis  - A Societal Kernel
//  Copyright (C) 2026  Adam Hall
pragma solidity 0.8.36;

import {CBEEncode} from "./CBEEncode.sol";
import {Approval} from "./LedgerAction.sol";
import {Secp256k1} from "./Secp256k1.sol";
import {SignInput} from "./SignInput.sol";
import {StepWrites} from "./StepWrites.sol";

/// @title ActionSignature
/// @notice Whether the key an account registered signed an action.
///
/// @dev    Everything that is not a signature is `false`, never a revert:
///         an account with no key, a key that is no point on the curve, a
///         signature of another length or with a high `s`.  Each means that
///         the ledger refused the action, and a dispute has to be able to
///         say so.  Mirrors the ledger's own verifier
///         (`knomosis-verify-secp256k1`).
library ActionSignature {
    /// @dev The length of a registry cell that holds a compressed key: a
    ///      9-byte head and the key.
    uint256 private constant KEY_CELL_LEN = 42;

    /// @notice Whether the approval is `signer`'s, over the action, its
    ///         limits and the one nonce the ledger expects next.
    /// @param  deploymentId  the deployment the action is for.
    /// @param  kind          the action's kind.
    /// @param  fields        its fields.
    /// @param  signer        who is said to have signed it.
    /// @param  approval      65 bytes, `r`, `s` and `v`, and the limits.
    /// @param  registryValue the proven value of the signer's registry
    ///         cell; empty where the account has no key.
    /// @param  nonceValue    the proven value of the signer's nonce cell.
    /// @return whether it is.
    function valid(
        bytes32 deploymentId,
        uint8 kind,
        bytes calldata fields,
        uint64 signer,
        Approval calldata approval,
        bytes calldata registryValue,
        bytes calldata nonceValue
    ) internal view returns (bool) {
        bytes calldata signature = approval.signature;
        if (signature.length != 65 || registryValue.length != KEY_CELL_LEN) return false;
        bytes calldata key = registryValue[9:];
        if (keccak256(registryValue) != keccak256(CBEEncode.bytesValue(key))) return false;
        (bool onCurve, address account) = Secp256k1.tryToAddress(key);
        uint8 v = uint8(signature[64]);
        bytes32 s = bytes32(signature[32:64]);
        // `ecrecover` accepts a high `s`; the ledger does not.
        if (!onCurve || (v != 27 && v != 28) || uint256(s) > Secp256k1.N_HALF) return false;
        // The cell holds eight bytes.
        // forge-lint: disable-next-line(unsafe-typecast)
        uint64 nonce = uint64(StepWrites.decodeCounter(nonceValue));
        bytes32 digest =
            SignInput.signingDigest(
                kind, fields, signer, nonce, approval.limits, abi.encodePacked(deploymentId));
        address recovered = ecrecover(digest, v, bytes32(signature[0:32]), s);
        return recovered != address(0) && recovered == account;
    }
}
