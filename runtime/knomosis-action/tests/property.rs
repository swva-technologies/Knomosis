// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Properties of the encoders over random actions.

use knomosis_action::action::{Action, Limits, PublicKey};
use knomosis_action::encoding::encode_action;
use knomosis_action::typed_action::signing_input;

use proptest::prelude::*;

// `encode_action` is deterministic across random inputs.
proptest! {
    #[test]
    fn encode_action_deterministic(
        actor in 0u64..=u64::from(u32::MAX),
        pubkey in proptest::collection::vec(any::<u8>(), 0..200),
    ) {
        let action = Action::ReplaceKey {
            actor,
            new_key: PublicKey::from_bytes(&pubkey),
        };
        let e1 = encode_action(&action).unwrap();
        let e2 = encode_action(&action).unwrap();
        prop_assert_eq!(e1, e2);
    }
}

// `encode_action` distinguishes distinct replace-key actions.
proptest! {
    #[test]
    fn encode_action_distinguishes_distinct_key_changes(
        a1 in 0u64..1_000_000u64,
        a2 in 1_000_001u64..2_000_000u64,
        pubkey in proptest::collection::vec(any::<u8>(), 0..32),
    ) {
        prop_assume!(a1 != a2);
        let action1 = Action::ReplaceKey {
            actor: a1,
            new_key: PublicKey::from_bytes(&pubkey),
        };
        let action2 = Action::ReplaceKey {
            actor: a2,
            new_key: PublicKey::from_bytes(&pubkey),
        };
        let e1 = encode_action(&action1).unwrap();
        let e2 = encode_action(&action2).unwrap();
        prop_assert_ne!(e1, e2);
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
        let action = Action::TopUpActionBudget { recipient: 0, units: 0 };
        let s1 = signing_input(&action, signer, nonce, Limits::NONE, &d1).unwrap();
        let s2 = signing_input(&action, signer, nonce, Limits::NONE, &d2).unwrap();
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
        let action = Action::TopUpActionBudget { recipient: 0, units: 0 };
        let s1 = signing_input(&action, signer, n1, Limits::NONE, &deployment).unwrap();
        let s2 = signing_input(&action, signer, n2, Limits::NONE, &deployment).unwrap();
        prop_assert_ne!(s1, s2);
    }
}
