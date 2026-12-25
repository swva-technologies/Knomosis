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

use std::path::Path;

use knomosis_kernel_process::wire::{OwedRequest, Payment};
use serde_json::Value;

use crate::claims::ClaimChain;
use crate::follower::{FollowError, Host};
use crate::inbox::{call_data, Address, Inbox, PERIOD_TURNS};
use crate::rpc::{shown, L1Error};
use crate::terms::Owner;

/// The account of the first room's treasury (Lean's `firstTreasury`).
const FIRST_TREASURY: u64 = 1 << 63;

/// The first byte of an action that credits a deposit.
const DEPOSIT: u8 = 13;
/// The first byte of one that credits a deposit with a fee.
const DEPOSIT_WITH_FEE: u8 = 19;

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
        let (account, owner) = match owner {
            Owner::Address(owner) => (inbox.account(&owner)?, owner),
            Owner::Room(room) => (FIRST_TREASURY | room, [0; 20]),
        };
        // What was deposited before that has been credited.
        let mut deposits = inbox.deposits_from(self.chain.marker()? * PERIOD_TURNS)?;
        deposits.retain(|deposit| is_for(&deposit.action, account));
        let request = OwedRequest {
            account,
            owner,
            deposits: deposits
                .into_iter()
                .map(|deposit| (deposit.turn, deposit.first, deposit.action))
                .collect(),
        };
        let text = Host::connect(socket)?.ask(0, &request.payload())?;
        let (root, mut payments) = OwedRequest::read_answer(&text).map_err(FollowError::from)?;
        if root != self.chain.last_root()? {
            return Err(ExitError::Behind);
        }
        let mut failed = None;
        payments.retain(
            |payment| match inbox.rpc.eth_call(&self.bridge, &payment.call) {
                Err(L1Error::Refused { error, .. }) => !is_paid(&error),
                Err(error) => {
                    failed = Some(error);
                    true
                }
                Ok(_) => true,
            },
        );
        failed.map_or(Ok(payments), |error| Err(error.into()))
    }
}

/// Whether the bridge refuses a call because it has paid.  A call that fails for
/// another reason is still owed.
fn is_paid(error: &Value) -> bool {
    error["data"].as_str().is_some_and(|data| {
        ["NothingOwed()", "AlreadyRedeemed()"]
            .iter()
            .any(|name| data == shown(&call_data(name, &[])))
    })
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
        // `cast sig 'NothingOwed()'`, and that of `AlreadyRedeemed()`.
        for data in ["0x797dba54", "0x1b4e0c3c"] {
            assert!(is_paid(&json!({"code": 3, "data": data})));
        }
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
