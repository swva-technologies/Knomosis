// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! How to get what one has on the ledger once its claim chain is closed for
//! good.
//!
//! The bridge then pays everybody what the last settled state owes them, for
//! calls that show it the state's cells.  [`Exit::payments`] asks the node's own
//! kernel for the calls, so all it takes is a node that has followed the ledger,
//! which it can from the blobs that anybody has kept.  Anybody can send the calls:
//! the money goes to its owner.

use std::collections::BTreeSet;
use std::path::Path;

use knomosis_amount::Amount;
use knomosis_kernel_process::wire::{
    MadeRequest, OwedRequest, Payment, WireError, WithdrawalRequest,
};
use serde_json::Value;

use crate::buyer;
use crate::claims::ClaimChain;
use crate::follower::{FollowError, Host};
use crate::inbox::{address_word, call_data, number, Address, Inbox, Word, PERIOD_TURNS};
use crate::rpc::{shown, L1Error};
use crate::terms::Owner;

/// The account of the first room's treasury (Lean's `firstTreasury`).
const FIRST_TREASURY: u64 = 1 << 63;

/// The first byte of an action that credits a deposit.
const DEPOSIT: u8 = 13;
/// The first byte of one that credits a deposit with a fee.
const DEPOSIT_WITH_FEE: u8 = 19;

/// The most deposits in a request, which holds 512 KiB.  Each takes a slot, so
/// at most 140 bytes.
const DEPOSITS_AT_ONCE: usize = 1000;

/// Why there are no calls.
#[derive(Debug, thiserror::Error)]
pub enum ExitError {
    /// L1 still settles claims.
    #[error("the claim chain is not closed: withdraw as always")]
    Open,
    /// The node has another state than L1 settled last.
    #[error("this node has not followed L1 to the last settled period yet")]
    Behind,
    /// Something gave no answer.
    #[error(transparent)]
    Failed(#[from] FollowError),
}

impl From<L1Error> for ExitError {
    fn from(error: L1Error) -> Self {
        Self::Failed(error.into())
    }
}

/// The bridge of a closed chain.
#[derive(Debug)]
pub struct Exit {
    chain: ClaimChain,
    /// Where the calls go.
    pub bridge: Address,
}

impl Exit {
    /// The bridge of an inbox.
    ///
    /// # Errors
    ///
    /// The node does not answer, or lacks a contract.
    pub fn new(inbox: Inbox) -> Result<Self, L1Error> {
        Ok(Self {
            bridge: inbox.bridge()?,
            chain: ClaimChain::open(inbox)?,
        })
    }

    /// What the bridge still pays an owner, by the kernel behind the host's
    /// `--l1-socket`.
    ///
    /// # Errors
    ///
    /// The chain is not closed, the node is behind, or something gives no
    /// answer.
    pub fn payments(&self, socket: &Path, owner: Owner) -> Result<Vec<Payment>, ExitError> {
        let inbox = &self.chain.inbox;
        if !self.chain.is_closed()? {
            return Err(ExitError::Open);
        }
        let mut host = Host::connect(socket)?;
        let (account, address) = match owner {
            Owner::Address(owner) => (inbox.account(&owner)?, owner),
            Owner::Room(room) => (FIRST_TREASURY | room, [0; 20]),
        };
        let mut payments = self.of_account(&mut host, account, address)?;
        if let Owner::Address(owner) = owner {
            payments.extend(self.withdrawals(&mut host, &owner)?);
        }
        Ok(payments)
    }

    /// What an account is owed: its own, and the deposits that never got there.
    fn of_account(
        &self,
        host: &mut Host,
        account: u64,
        owner: Address,
    ) -> Result<Vec<Payment>, ExitError> {
        let inbox = &self.chain.inbox;
        // What was deposited before that has been credited.
        let mut deposits = inbox.deposits_from(self.chain.marker()? * PERIOD_TURNS)?;
        deposits.retain(|deposit| is_for(&deposit.action, account));
        let deposits: Vec<_> = deposits
            .into_iter()
            .map(|deposit| (deposit.turn, deposit.first, deposit.action))
            .collect();
        let last = self.chain.last_root()?;
        let mut owed = Vec::new();
        // The account's own payments come before those for deposits.
        let own = self.pages(host, &mut owed, last, (account, owner), 0, &[])?;
        for deposits in deposits.chunks(DEPOSITS_AT_ONCE) {
            self.pages(host, &mut owed, last, (account, owner), own, deposits)?;
        }
        Ok(owed)
    }

    /// Add what the kernel says of an account behind the first `skipped`
    /// payments, page by page, and return how many payments there are.
    fn pages(
        &self,
        host: &mut Host,
        owed: &mut Vec<Payment>,
        last: Word,
        (account, owner): (u64, Address),
        skipped: u64,
        deposits: &[(u64, u32, Vec<u8>)],
    ) -> Result<u64, ExitError> {
        let mut request = OwedRequest {
            account,
            skipped,
            owner,
            deposits: deposits.to_vec(),
        };
        loop {
            let text = host.ask(0, &request.payload())?;
            let (root, more) = OwedRequest::read_answer(&text).map_err(FollowError::from)?;
            if root != last {
                return Err(ExitError::Behind);
            }
            if more.is_empty() {
                return Ok(request.skipped);
            }
            request.skipped += more.len() as u64;
            for payment in more {
                match self.chain.inbox.rpc.eth_call(&self.bridge, &payment.call) {
                    Err(L1Error::Refused { error, .. }) if is_paid(&error) => {}
                    // A call that fails for another reason is still owed.
                    Ok(_) | Err(L1Error::Refused { .. }) => owed.push(payment),
                    Err(error) => return Err(error.into()),
                }
            }
        }
    }

    /// The withdrawals in the last settled state that an address made and has
    /// not sold, or has bought.
    fn withdrawals(&self, host: &mut Host, owner: &Address) -> Result<Vec<Payment>, ExitError> {
        let (inbox, bridge) = (&self.chain.inbox, &self.bridge);
        let who = address_word(owner);
        let sold = buyer::bought(inbox, bridge, owner, 0, inbox.head()?)?;
        let sold: BTreeSet<u64> = sold.into_iter().map(|(id, _)| id).collect();
        let mut found = Vec::new();
        let mut next = 0;
        loop {
            let text = host.ask(0, &MadeRequest { first: next }.payload())?;
            let made = MadeRequest::read_answer(&text).map_err(FollowError::from)?;
            if made.is_empty() {
                break;
            }
            for words in made {
                if words[32..64] == who || sold.contains(&next) {
                    found.push((next, words));
                }
                next += 1;
            }
        }
        let mut owed = Vec::new();
        for (id, words) in found {
            // Anybody can buy a record that is not the ledger's, so L1 is asked
            // about this one.
            let buyer = buyer::buyer_of(inbox, bridge, &words)?;
            let payee = if buyer == [0; 32] {
                &words[32..64]
            } else {
                &buyer
            };
            if payee != who || buyer::is_paid(inbox, bridge, id)? {
                continue;
            }
            let call = match host.ask(0, &WithdrawalRequest { id }.payload()) {
                Ok(text) => hex::decode(text).map_err(|_| WireError::Protocol("not hex")),
                // It was made after the last settled state.
                Err(FollowError::Refused { .. }) => continue,
                Err(error) => return Err(error.into()),
            };
            let word = |i: usize| words[32 * i..32 * (i + 1)].try_into().unwrap_or_default();
            owed.push(Payment {
                what: "withdrawal".to_owned(),
                resource: number(&words[..32]).ok_or(L1Error::Answer("a withdrawal"))?,
                amount: Amount::from_be_bytes(word(2)).to_string(),
                call: call.map_err(FollowError::from)?,
            });
        }
        Ok(owed)
    }
}

/// Whether the bridge refuses a call because it has paid.
fn is_paid(error: &Value) -> bool {
    error["data"] == shown(&call_data("NothingOwed()", &[]))
}

/// Whether an action credits a deposit to an account.  A number is as many bytes
/// as the byte before them says, the lowest first and none for 0.
fn is_for(action: &[u8], account: u64) -> bool {
    let (Some((kind, fields)), significant) = (
        action.split_first(),
        8 - account.leading_zeros() as usize / 8,
    ) else {
        return false;
    };
    let number = &account.to_le_bytes()[..significant];
    let fields = match (*kind, fields.first()) {
        // The resource comes first.
        (DEPOSIT, Some(length)) => fields.get(1 + usize::from(*length)..),
        (DEPOSIT_WITH_FEE, _) => Some(fields),
        _ => None,
    };
    fields
        .and_then(<[u8]>::split_first)
        .is_some_and(|(length, rest)| {
            usize::from(*length) == significant && rest.starts_with(number)
        })
}

#[cfg(test)]
mod tests {
    use super::{is_for, is_paid};
    use serde_json::json;

    #[test]
    fn what_the_bridge_has_paid() {
        // `cast sig 'NothingOwed()'`
        assert!(is_paid(&json!({"code": 3, "data": "0x797dba54"})));
        for error in [json!({"code": 3}), json!({"data": "0x"}), json!(null)] {
            assert!(!is_paid(&error), "{error}");
        }
    }

    #[test]
    fn whose_a_deposit_is() {
        // 9 of resource 0 for account 4, and 9 of resource 300 for account 260.
        let plain = [13, 0, 1, 4, 1, 9, 0];
        let far = [13, 2, 44, 1, 2, 4, 1, 1, 9, 0];
        // The same with a fee of 5.
        let with_fee = [19, 1, 4, 1, 9, 1, 5, 0, 0];
        for (action, account) in [(&plain[..], 4), (&far, 260), (&with_fee, 4)] {
            assert!(is_for(action, account));
            for other in [0, 1, 5, 260 + 65536, 1 << 63] {
                assert!(!is_for(action, other), "{action:?} {other}");
            }
        }
        for action in [
            &[][..],
            &[13],
            &[13, 9],
            &[13, 0],
            &[13, 0, 1],
            &[0, 0, 1, 4],
        ] {
            assert!(!is_for(action, 4), "{action:?}");
        }
    }
}
