// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! What the kernel's bytes say: its events and the records in its cells, with
//! those of its rules that an answer needs, such as what an order gets at the
//! price of its round.  The records themselves come from the kernel, so no
//! rule here changes one.

pub mod agent;
pub mod codec;
pub mod deal;
pub mod event;
pub mod room;
pub mod swap;

use k256::ecdsa::VerifyingKey;
use knomosis_l1::inbox::TURN_SLOTS;
use sha3::{Digest, Keccak256};

use self::event::EthAddress;

/// The turn of the log entry with this sequence number.  Sequence numbers
/// start at 1 and the kernel's log positions at 0.
#[must_use]
pub const fn turn_of(seq: u64) -> u64 {
    seq.saturating_sub(1) / TURN_SLOTS as u64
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
