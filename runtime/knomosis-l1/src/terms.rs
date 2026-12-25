// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! What an operator gives a program as numbers: the limits within which it buys
//! withdrawals (`buyer`), and what an address should have (`check`).

use crate::inbox::{read_address, Address};

/// On what terms to buy withdrawals of a resource.  Amounts are in its smallest
/// unit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Terms {
    /// The resource.
    pub resource: u64,
    /// The most to have paid for withdrawals that are not collected.
    pub most: u128,
    /// The least fee for any withdrawal: what the two transactions cost.
    pub least: u128,
    /// The fee to have besides, in millionths of the amount.
    pub millionths: u32,
}

impl Terms {
    /// Read `RESOURCE:MOST:LEAST:MILLIONTHS`.
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        let mut parts = text.split(':');
        let terms = Self {
            resource: parts.next()?.parse().ok()?,
            most: parts.next()?.parse().ok()?,
            least: parts.next()?.parse().ok()?,
            millionths: parts.next()?.parse().ok()?,
        };
        parts.next().is_none().then_some(terms)
    }

    /// The least fee to buy a withdrawal of `amount` for.
    #[must_use]
    pub fn fee(&self, amount: u128) -> u128 {
        self.least
            .saturating_add(share(amount, self.millionths.into(), 1_000_000))
    }
}

/// An address and the ether it should have.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Purse {
    /// The address.
    pub owner: Address,
    /// The least it should have, in wei.
    pub least: u128,
}

impl Purse {
    /// Read `ADDRESS:LEAST`.
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        let (owner, least) = text.split_once(':')?;
        Some(Self {
            owner: read_address(owner)?,
            least: least.parse().ok()?,
        })
    }
}

/// Whose money it is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Owner {
    /// An address: that of an account, of a withdrawal, or both.
    Address(Address),
    /// A room, whose money goes to the address in its charter.
    Room(u64),
}

impl Owner {
    /// Read an address or `room:NUMBER`.
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        let Some(room) = text.strip_prefix("room:") else {
            return read_address(text).map(Self::Address);
        };
        let room: u64 = room.parse().ok()?;
        (room >> 63 == 0).then_some(Self::Room(room))
    }
}

/// `n / of` of an amount, rounded down.  `n` is at most `of`, or the amount is
/// far from the highest.
pub(crate) fn share(amount: u128, n: u64, of: u64) -> u128 {
    let (n, of) = (u128::from(n), u128::from(of));
    (amount / of)
        .saturating_mul(n)
        .saturating_add(amount % of * n / of)
}
