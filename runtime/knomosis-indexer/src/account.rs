// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Who an account is: its key, its next nonce, and the L1 address it
//! was registered for.
//!
//! | Tag | Event                | Effect                                        |
//! |-----|----------------------|-----------------------------------------------|
//! | 1   | `NonceAdvanced`      | `nonce[actor] = new_nonce`                    |
//! | 2   | `IdentityRegistered` | `key[actor] = key`; the first key of an actor also sets `actor[address of key] = actor` |
//! | 3   | `IdentityRevoked`    | `key[actor]` is removed                       |
//!
//! The keys a deployment registers at genesis have no event:
//! [`crate::indexer::Indexer::register_genesis`] applies them as if they
//! had, before the first.
//!
//! A wallet needs all three before it can sign: which account is mine,
//! does it still answer to my key, and which nonce comes next.
//!
//! Only an account's FIRST key names its address.  A holder can replace
//! its key by any other, including a stranger's public one, so following
//! replacements would let it put its own account in the stranger's place.
//! For the same reason the first account registered for an address keeps it.

use k256::ecdsa::VerifyingKey;
use knomosis_storage::storage::{StorageError, StorageTransaction};
use sha3::{Digest, Keccak256};

use crate::event::{ActorId, EthAddress, Event};

/// The storage key of `actor`'s next nonce, 8 bytes big-endian.
#[must_use]
pub fn nonce_key(actor: ActorId) -> [u8; 10] {
    actor_cell(*b"n/", actor)
}

/// The storage key of `actor`'s public key.
#[must_use]
pub fn public_key_key(actor: ActorId) -> [u8; 10] {
    actor_cell(*b"k/", actor)
}

/// The storage key of the account registered for `address`, 8 bytes
/// big-endian.
#[must_use]
pub fn address_key(address: &EthAddress) -> [u8; 22] {
    let mut key = [0u8; 22];
    key[..2].copy_from_slice(b"a/");
    key[2..].copy_from_slice(address);
    key
}

fn actor_cell(prefix: [u8; 2], actor: ActorId) -> [u8; 10] {
    let mut key = [0u8; 10];
    key[..2].copy_from_slice(&prefix);
    key[2..].copy_from_slice(&actor.to_be_bytes());
    key
}

/// The L1 address of a public key, or `None` where the bytes are not a
/// point of the curve.
#[must_use]
pub fn address_of(public_key: &[u8]) -> Option<EthAddress> {
    let point = VerifyingKey::from_sec1_bytes(public_key)
        .ok()?
        .to_sec1_point(false);
    let digest = Keccak256::digest(&point.as_bytes()[1..]);
    digest[12..].try_into().ok()
}

/// Stage `event`'s effect on the accounts, if it has one, in `tx`.
///
/// # Errors
///
/// A [`StorageError`] of the transaction.
pub fn apply_account_event(
    tx: &mut dyn StorageTransaction,
    event: &Event,
) -> Result<(), StorageError> {
    match event {
        Event::NonceAdvanced {
            actor, new_nonce, ..
        } => tx.put(&nonce_key(*actor), &new_nonce.to_be_bytes()),
        Event::IdentityRegistered { actor, key } => {
            let cell = public_key_key(*actor);
            if tx.get(&cell)?.is_none() {
                if let Some(address) = address_of(key) {
                    let owner = address_key(&address);
                    if tx.get(&owner)?.is_none() {
                        tx.put(&owner, &actor.to_be_bytes())?;
                    }
                }
            }
            tx.put(&cell, key)
        }
        Event::IdentityRevoked { actor } => tx.delete(&public_key_key(*actor)),
        _ => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::{address_key, address_of, nonce_key, public_key_key};
    use crate::event::Event;
    use crate::indexer::{Indexer, IndexerError};
    use k256::ecdsa::SigningKey;
    use knomosis_cli_common::genesis::GenesisKey;
    use knomosis_storage::sqlite::SqliteStorage;
    use knomosis_storage::storage::Storage;

    /// The compressed public key of the private key `n`.
    fn key(n: u8) -> Vec<u8> {
        let mut scalar = [0u8; 32];
        scalar[31] = n;
        let signer = SigningKey::from_slice(&scalar).unwrap();
        signer
            .verifying_key()
            .to_sec1_point(true)
            .as_bytes()
            .to_vec()
    }

    /// The address of private key 1, known from everywhere.
    #[test]
    fn address_of_the_first_key() {
        assert_eq!(
            hex::encode(address_of(&key(1)).unwrap()),
            "7e5f4552091a69125d5dfcb7b8c2659029395bdf"
        );
        assert_eq!(address_of(&[2; 5]), None);
        assert_eq!(address_of(&[]), None);
    }

    #[test]
    fn accounts_follow_the_log() {
        let storage = SqliteStorage::open_in_memory().unwrap();
        let mut indexer = Indexer::open(&storage).unwrap();
        let registered = |actor, n| Event::IdentityRegistered { actor, key: key(n) };
        let owner = |n| {
            storage
                .get(&address_key(&address_of(&key(n)).unwrap()))
                .unwrap()
        };
        let held = |actor| storage.get(&public_key_key(actor)).unwrap();

        indexer.apply_batch(1, &[registered(4, 1)]).unwrap();
        indexer.apply_batch(2, &[registered(5, 2)]).unwrap();
        assert_eq!(owner(1), Some(4u64.to_be_bytes().to_vec()));

        // Account 5 takes the key of someone not yet registered.  That
        // person's address still gets the account registered for it.
        indexer.apply_batch(3, &[registered(5, 3)]).unwrap();
        assert_eq!(held(5), Some(key(3)));
        assert_eq!(owner(3), None);
        assert_eq!(owner(2), Some(5u64.to_be_bytes().to_vec()));
        indexer.apply_batch(4, &[registered(6, 3)]).unwrap();
        assert_eq!(owner(3), Some(6u64.to_be_bytes().to_vec()));

        // A second account for the same address does not take it over.
        indexer.apply_batch(5, &[registered(7, 1)]).unwrap();
        assert_eq!(owner(1), Some(4u64.to_be_bytes().to_vec()));

        let advanced = Event::NonceAdvanced {
            actor: 4,
            old_nonce: 0,
            new_nonce: 1,
        };
        indexer
            .apply_batch(6, &[advanced, Event::IdentityRevoked { actor: 4 }])
            .unwrap();
        assert_eq!(held(4), None);
        assert_eq!(
            storage.get(&nonce_key(4)).unwrap(),
            Some(1u64.to_be_bytes().to_vec())
        );
    }

    #[test]
    fn genesis_accounts_are_known_before_the_first_event() {
        let storage = SqliteStorage::open_in_memory().unwrap();
        let mut indexer = Indexer::open(&storage).unwrap();
        let entry = |actor, n| GenesisKey {
            actor,
            key: key(n).try_into().unwrap(),
        };
        let owner = |n| {
            storage
                .get(&address_key(&address_of(&key(n)).unwrap()))
                .unwrap()
        };
        let actor = |n: u64| Some(n.to_be_bytes().to_vec());

        // Two accounts of one key: the lower one has the address, in
        // whichever order they are given.
        indexer
            .register_genesis(&[entry(9, 1), entry(4, 1), entry(5, 2)])
            .unwrap();
        assert_eq!(storage.get(&public_key_key(9)).unwrap(), Some(key(1)));
        assert_eq!((owner(1), owner(2)), (actor(4), actor(5)));

        // A genesis account's first rotation is a rotation.
        let rotated = Event::IdentityRegistered {
            actor: 5,
            key: key(3),
        };
        indexer.apply_batch(1, &[rotated]).unwrap();
        assert_eq!(owner(3), None);

        // A restart changes nothing; another registry is refused.
        indexer
            .register_genesis(&[entry(4, 1), entry(5, 2), entry(9, 1)])
            .unwrap();
        indexer.register_genesis(&[]).unwrap();
        assert_eq!(storage.get(&public_key_key(5)).unwrap(), Some(key(3)));
        assert!(matches!(
            indexer.register_genesis(&[entry(4, 1)]),
            Err(IndexerError::OtherGenesisKeys)
        ));
    }

    /// An index that has read events without the registry cannot take it
    /// afterwards.
    #[test]
    fn genesis_keys_come_before_events() {
        let storage = SqliteStorage::open_in_memory().unwrap();
        let mut indexer = Indexer::open(&storage).unwrap();
        indexer.register_genesis(&[]).unwrap();
        indexer
            .apply_batch(1, &[Event::IdentityRevoked { actor: 4 }])
            .unwrap();
        let entry = GenesisKey {
            actor: 4,
            key: key(1).try_into().unwrap(),
        };
        assert!(matches!(
            indexer.register_genesis(&[entry]),
            Err(IndexerError::OtherGenesisKeys)
        ));
        assert_eq!(storage.get(&public_key_key(4)).unwrap(), None);
    }
}
