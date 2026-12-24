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

use k256::ecdsa::{RecoveryId, Signature, SigningKey, VerifyingKey};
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
        address_of(VerifyingKey::from(&self.0))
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

/// A public key's address on L1.
fn address_of(key: VerifyingKey) -> [u8; 20] {
    let point = key.to_sec1_point(false);
    // The first byte only says that the point is not compressed.
    let hash = Keccak256::digest(&point.as_bytes()[1..]);
    let mut out = [0; 20];
    out.copy_from_slice(&hash[12..]);
    out
}

/// The address whose key signed the Keccak-256 of `message`, as L1's
/// contracts recover it: with a low `s`, and `v` 27 or 28.
#[must_use]
pub fn signer(message: &[u8], signature: &[u8; SIGNATURE_LEN]) -> Option<[u8; 20]> {
    let (sig, v) = signature.split_at(SIGNATURE_LEN - 1);
    let sig = Signature::from_slice(sig).ok()?;
    if bool::from(sig.s().is_high()) {
        return None;
    }
    let recovery = RecoveryId::from_byte(v[0].checked_sub(27).filter(|v| *v < 2)?)?;
    let hash = Keccak256::digest(message);
    VerifyingKey::recover_from_prehash(&hash, &sig, recovery)
        .ok()
        .map(address_of)
}

#[cfg(test)]
mod tests {
    use k256::elliptic_curve::PrimeField;

    use super::{signer, ActionKey, InvalidKey, SIGNATURE_LEN};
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

    /// A signature names its signer, for its own message only.  Its twin with
    /// the high `s` names nobody, and neither does another `v`.
    #[test]
    fn signatures_name_their_signer() {
        let key = key(21);
        for n in 0..16 {
            let message = [n; 40];
            let signature = key.sign_keccak256(&message);
            assert_eq!(signer(&message, &signature), Some(key.address()));
            assert_ne!(signer(&[n + 1; 40], &signature), Some(key.address()));
            let s = k256::Scalar::from_repr_vartime(signature[32..64].try_into().unwrap());
            let mut twin = signature;
            twin[32..64].copy_from_slice(&(-s.unwrap()).to_bytes());
            twin[64] = 55 - twin[64];
            assert_eq!(signer(&message, &twin), None);
            for v in [0, 1, 26, 29, 55 - signature[64]] {
                let mut other = signature;
                other[64] = v;
                assert_ne!(signer(&message, &other), Some(key.address()));
            }
        }
    }

    /// Debug output does not show the key.
    #[test]
    fn debug_shows_nothing() {
        assert_eq!(format!("{:?}", key(7)), "ActionKey { .. }");
    }
}
