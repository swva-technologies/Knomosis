// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Property-based tests for RH-B.
//!
//! Exercises the encoder, the address-book, the re-org window,
//! and the translation function across pseudo-random inputs to
//! catch edge cases the curated unit tests miss.

use knomosis_l1_ingest::action::{Action, EthAddress, PublicKey};
use knomosis_l1_ingest::address_book::AddressBook;
use knomosis_l1_ingest::encoding::{encode_action, signing_input};
use knomosis_l1_ingest::events::{decode_event, EventTopic, IngestedEvent, RawLog};
use knomosis_l1_ingest::reorg::{AdvanceOutcome, BlockHeader, ReorgWindow};

use proptest::prelude::*;

// `encode_action` is deterministic across random inputs.
proptest! {
    #[test]
    fn encode_action_deterministic(
        actor in 0u64..=u64::from(u32::MAX),
        pubkey in proptest::collection::vec(any::<u8>(), 0..200),
    ) {
        let action = Action::RegisterIdentity {
            actor,
            pk: PublicKey::from_bytes(&pubkey),
        };
        let e1 = encode_action(&action).unwrap();
        let e2 = encode_action(&action).unwrap();
        prop_assert_eq!(e1, e2);
    }
}

// `encode_action` distinguishes distinct register-identity actions.
proptest! {
    #[test]
    fn encode_action_distinguishes_distinct_register_identities(
        a1 in 0u64..1_000_000u64,
        a2 in 1_000_001u64..2_000_000u64,
        pubkey in proptest::collection::vec(any::<u8>(), 0..32),
    ) {
        prop_assume!(a1 != a2);
        let action1 = Action::RegisterIdentity {
            actor: a1,
            pk: PublicKey::from_bytes(&pubkey),
        };
        let action2 = Action::RegisterIdentity {
            actor: a2,
            pk: PublicKey::from_bytes(&pubkey),
        };
        let e1 = encode_action(&action1).unwrap();
        let e2 = encode_action(&action2).unwrap();
        prop_assert_ne!(e1, e2);
    }
}

// `signing_input` is non-empty for any valid action.
proptest! {
    #[test]
    fn signing_input_non_empty(
        signer in 0u64..=u64::from(u32::MAX),
        nonce in 0u128..1u128 << 64,
        deployment in proptest::collection::vec(any::<u8>(), 0..100),
    ) {
        let action = Action::FreezeResource { r: 0 };
        let bytes = signing_input(&action, signer, nonce, &deployment).unwrap();
        prop_assert!(bytes.len() >= 36);
    }
}

// `signing_input` distinguishes deployments.
proptest! {
    #[test]
    fn signing_input_distinguishes_deployments(
        signer in 0u64..=u64::from(u32::MAX),
        nonce in 0u128..1u128 << 32,
        d1 in proptest::collection::vec(any::<u8>(), 1..32),
        d2 in proptest::collection::vec(any::<u8>(), 1..32),
    ) {
        prop_assume!(d1 != d2);
        let action = Action::FreezeResource { r: 0 };
        let s1 = signing_input(&action, signer, nonce, &d1).unwrap();
        let s2 = signing_input(&action, signer, nonce, &d2).unwrap();
        prop_assert_ne!(s1, s2);
    }
}

// `signing_input` distinguishes nonces.
proptest! {
    #[test]
    fn signing_input_distinguishes_nonces(
        signer in 0u64..=u64::from(u32::MAX),
        n1 in 0u128..1u128 << 32,
        n2 in 0u128..1u128 << 32,
        deployment in proptest::collection::vec(any::<u8>(), 0..32),
    ) {
        prop_assume!(n1 != n2);
        let action = Action::FreezeResource { r: 0 };
        let s1 = signing_input(&action, signer, n1, &deployment).unwrap();
        let s2 = signing_input(&action, signer, n2, &deployment).unwrap();
        prop_assert_ne!(s1, s2);
    }
}

// `AddressBook::try_assign` produces monotonically-increasing ids.
proptest! {
    #[test]
    fn address_book_monotone(addrs in proptest::collection::vec(any::<u8>(), 0..256)) {
        let mut book = AddressBook::new();
        let mut last_id = 0u64;
        for byte in addrs {
            let addr = EthAddress::from_bytes(&[byte; 20]).unwrap();
            let (id, is_new) = book.try_assign(&addr).unwrap();
            if is_new {
                prop_assert!(id > last_id);
                last_id = id;
            }
        }
    }
}

// `AddressBook::lookup` after `assign` returns the assigned id.
proptest! {
    #[test]
    fn address_book_lookup_after_assign(
        addr_bytes in proptest::collection::vec(any::<u8>(), 20..21),
    ) {
        let addr = EthAddress::from_bytes(&addr_bytes).unwrap();
        let mut book = AddressBook::new();
        let (assigned_id, _) = book.try_assign(&addr).unwrap();
        prop_assert_eq!(book.lookup(&addr), Some(assigned_id));
    }
}

// Linear advance into ReorgWindow always returns `Advanced`.
proptest! {
    #[test]
    fn reorg_window_linear_advance(
        capacity in 1usize..16usize,
        count in 1usize..32usize,
    ) {
        let mut window = ReorgWindow::new(capacity);
        let mut last_hash = [0u8; 32];
        for i in 0..count {
            let mut hash = [0u8; 32];
            hash[0] = (i & 0xff) as u8;
            hash[31] = ((i >> 8) & 0xff) as u8;
            let header = BlockHeader {
                number: i as u64,
                hash,
                parent_hash: last_hash,
            };
            let outcome = window.advance(header).unwrap();
            prop_assert_eq!(outcome, AdvanceOutcome::Advanced);
            last_hash = hash;
        }
        prop_assert!(window.len() <= capacity);
        prop_assert!(window.len() <= count);
    }
}

// Adversarial robustness (production security review §4.3): the L1-log
// ABI decoder is an *untrusted-input* boundary — an L1 RPC / re-org feed
// can hand it arbitrary topics + data.  It must return `Ok`/`Err` on ANY
// input and **never panic** (an unchecked index / slice / `unwrap` would
// be a DoS on the ingestor).  This fuzz throws random logs at it and
// asserts only that it returns (the harness fails on any panic).
proptest! {
    #[test]
    fn decode_event_never_panics_on_arbitrary_input(
        address in proptest::array::uniform20(any::<u8>()),
        topics in proptest::collection::vec(proptest::array::uniform32(any::<u8>()), 0..6),
        data in proptest::collection::vec(any::<u8>(), 0..1024),
        block_number in any::<u64>(),
        tx_hash in proptest::array::uniform32(any::<u8>()),
        log_index in any::<u64>(),
    ) {
        let log = RawLog {
            address: EthAddress(address),
            topics,
            data,
            block_number,
            tx_hash,
            log_index,
        };
        // The result is intentionally discarded: the property under test
        // is termination-without-panic, not a specific decode outcome.
        let _: Result<Option<IngestedEvent>, _> = decode_event(&log);
    }
}

// Targeted adversarial decode: seed a REAL event-signature `topic0` so
// `EventTopic::from_hash` matches and decoding proceeds into the deeper
// per-event ABI path (fixed-32-byte-word reads, dynamic-`bytes` length
// prefixes, indexed-topic arity), then feed adversarial / boundary
// `topics` arity + `data` payloads at that path.  Fully-random topics
// (the fuzz above) almost never hit a valid `topic0`, so this is the
// case that actually exercises the fund-relevant decoders — the deposit
// paths that credit L2 balances (§4.2/§4.3).  The property is unchanged:
// return `Ok`/`Err` on ANY input, never panic.
proptest! {
    #[test]
    fn decode_event_with_valid_topic0_never_panics_on_adversarial_payload(
        which in 0usize..5,
        // Boundary payload lengths clustered around the ABI word size
        // (32) and the indexed-parameter counts the decoders read, so a
        // truncated / over-long / off-by-one data buffer is well
        // represented rather than drowned out by uniform 0..1024.
        data in prop_oneof![
            proptest::collection::vec(any::<u8>(), 0..=1),
            proptest::collection::vec(any::<u8>(), 30..=34),
            proptest::collection::vec(any::<u8>(), 62..=66),
            proptest::collection::vec(any::<u8>(), 0..=256),
        ],
        // Adversarial indexed-topic arity: a valid event has a fixed
        // number of indexed params, so 0..=5 exercises both too-few
        // (missing the actor/resource topic the decoder indexes) and
        // too-many.
        extra_topics in proptest::collection::vec(
            proptest::array::uniform32(any::<u8>()), 0..5),
        block_number in any::<u64>(),
        tx_hash in proptest::array::uniform32(any::<u8>()),
        log_index in any::<u64>(),
    ) {
        // Every canonical event topic0, so each event's decoder arm is
        // driven with adversarial data + arity.
        let variants = [
            EventTopic::RegisteredEcdsa,
            EventTopic::Revoked,
            EventTopic::DepositInitiated,
            EventTopic::DepositWithFeeInitiated,
            EventTopic::AmmDisabled,
        ];
        let mut topics = vec![variants[which].hash()];
        topics.extend(extra_topics);
        let log = RawLog {
            address: EthAddress([0x11; 20]),
            topics,
            data,
            block_number,
            tx_hash,
            log_index,
        };
        // Load-bearing property: the matched-topic0 decode path returns
        // (never panics) on a truncated / over-long / wrong-arity log.
        let _: Result<Option<IngestedEvent>, _> = decode_event(&log);
    }
}
