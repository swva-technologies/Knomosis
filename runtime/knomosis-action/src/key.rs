// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! A secp256k1 key that signs actions.
//!
//! A signature is the 65-byte Ethereum form `(r ‖ s ‖ v)`: low-s, and
//! `v` 27 or 28.  That is what `knomosis-verify-secp256k1`, the ledger's
//! `Verify`, takes, and what L1's `ecrecover` takes when a refutation
//! re-runs the action.

use k256::ecdsa::{RecoveryId, SigningKey, VerifyingKey};
use k256::elliptic_curve::scalar::IsHigh;
use sha3::{Digest, Keccak256};

/// Length of a private key, in bytes.
pub const PRIVATE_KEY_LEN: usize = 32;

/// Length of a SEC1-compressed public key, in bytes.
pub const COMPRESSED_PUBKEY_LEN: usize = 33;

/// Length of a signature `(r ‖ s ‖ v)`, in bytes.
pub const SIGNATURE_LEN: usize = 65;

/// The bytes are not a private key: zero, or not below the curve's order.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("not a secp256k1 private key")]
pub struct InvalidKey;

/// A private key.  `SigningKey` scrubs it from memory on drop.
pub struct ActionKey(SigningKey);

impl core::fmt::Debug for ActionKey {
    /// Shows nothing of the key.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ActionKey").finish_non_exhaustive()
    }
}

impl ActionKey {
    /// The key with these bytes, highest first.
    ///
    /// # Errors
    ///
    /// See [`InvalidKey`].
    pub fn from_private_bytes(bytes: &[u8; PRIVATE_KEY_LEN]) -> Result<Self, InvalidKey> {
        SigningKey::from_slice(bytes)
            .map(Self)
            .map_err(|_| InvalidKey)
    }

    /// The public key, compressed.
    #[must_use]
    pub fn public_key_compressed(&self) -> [u8; COMPRESSED_PUBKEY_LEN] {
        let mut out = [0; COMPRESSED_PUBKEY_LEN];
        out.copy_from_slice(VerifyingKey::from(&self.0).to_sec1_point(true).as_bytes());
        out
    }

    /// The key's address on L1.
    #[must_use]
    pub fn address(&self) -> [u8; 20] {
        let point = VerifyingKey::from(&self.0).to_sec1_point(false);
        // The first byte only says that the point is not compressed.
        let hash = Keccak256::digest(&point.as_bytes()[1..]);
        let mut out = [0; 20];
        out.copy_from_slice(&hash[12..]);
        out
    }

    /// Sign the Keccak-256 of `message`, which is usually a
    /// [`crate::typed_action::signing_input`].
    #[must_use]
    pub fn sign_keccak256(&self, message: &[u8]) -> [u8; SIGNATURE_LEN] {
        let (sig, recovery): (_, RecoveryId) =
            self.0.sign_prehash_recoverable(&Keccak256::digest(message));
        // k256 normalises already; the ledger refuses a high s, so this
        // does not rest on that.  Negating s flips the parity of the point
        // that `v` names.
        let (sig, odd) = if bool::from(sig.s().is_high()) {
            (sig.normalize_s(), !recovery.is_y_odd())
        } else {
            (sig, recovery.is_y_odd())
        };
        let mut out = [0; SIGNATURE_LEN];
        out[..SIGNATURE_LEN - 1].copy_from_slice(&sig.to_bytes());
        out[SIGNATURE_LEN - 1] = 27 + u8::from(odd);
        out
    }
}

#[cfg(test)]
mod tests {
    use super::{ActionKey, InvalidKey, SIGNATURE_LEN};
    use knomosis_verify_secp256k1::verify_signed_message;

    /// The key with the scalar `n`.
    fn key(n: u8) -> ActionKey {
        let mut scalar = [0; 32];
        scalar[31] = n;
        ActionKey::from_private_bytes(&scalar).unwrap()
    }

    /// Only a scalar below the order is a key, and zero is none.
    #[test]
    fn keys_out_of_range_are_refused() {
        for bytes in [[0; 32], [0xFF; 32]] {
            assert_eq!(
                ActionKey::from_private_bytes(&bytes).unwrap_err(),
                InvalidKey
            );
        }
    }

    /// The key 1 has the curve's generator as its public key, and the address
    /// that every wallet gives it.
    #[test]
    fn public_key_of_one_is_the_generator() {
        assert_eq!(
            hex::encode(key(1).address()),
            "7e5f4552091a69125d5dfcb7b8c2659029395bdf"
        );
        assert_eq!(
            hex::encode(key(1).public_key_compressed()),
            "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"
        );
    }

    /// The ledger's verifier takes every signature, for its own message and
    /// no other.  It refuses a high `s`, and a `v` that names another key.
    #[test]
    fn signatures_verify_on_the_ledger() {
        let key = key(21);
        let public = key.public_key_compressed();
        for n in 0..16 {
            let message = [n; 40];
            let signature = key.sign_keccak256(&message);
            assert_eq!(signature, key.sign_keccak256(&message));
            assert!(matches!(signature[SIGNATURE_LEN - 1], 27 | 28));
            assert!(verify_signed_message(&public, &message, &signature));
            assert!(!verify_signed_message(&public, &[n + 1; 40], &signature));
        }
    }

    /// Debug output does not show the key.
    #[test]
    fn debug_shows_nothing() {
        assert_eq!(format!("{:?}", key(7)), "ActionKey { .. }");
    }
}
