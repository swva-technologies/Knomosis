// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! A key and what it sends to L1, one transaction at a time.
//!
//! If a transaction does not land, it is sent again with twice the fees.  One
//! that lands and is refused is not sent again: it would cost its fees each
//! time.

use knomosis_action::key::ActionKey;
use knomosis_blob::{BlobProver, ProofError, BLOB_BYTES};
use serde_json::{json, Value};

use crate::inbox::{Address, Inbox};
use crate::rpc::{quantity, shown, L1Error, Rpc};
use crate::transaction::{Fees, Transaction};

/// How many blocks a transaction gets before the same is sent with twice the
/// fees.  A node takes a replacement with blobs only at twice every fee.
pub(crate) const PATIENCE_BLOCKS: u64 = 3;

/// Why nothing was sent.
#[derive(Debug, thiserror::Error)]
pub enum SendError {
    /// L1 gave no usable answer, or refused the transaction.
    #[error(transparent)]
    L1(#[from] L1Error),
    /// The KZG library failed.
    #[error(transparent)]
    Kzg(#[from] ProofError),
}

/// A call of a contract.
pub(crate) struct Call<'a, D> {
    pub(crate) due: D,
    pub(crate) to: Address,
    /// The most gas it may use.
    pub(crate) gas_limit: u64,
    pub(crate) data: Vec<u8>,
    /// The ether it brings, in wei.
    pub(crate) value: u128,
    pub(crate) blobs: &'a [BlobProver],
}

/// A transaction that was sent.
#[derive(Debug)]
struct Sent<D> {
    due: D,
    hash: Value,
    nonce: u64,
    /// How often its fees were to be doubled.
    asked: u32,
    /// How often they were, which is more if it took another one's place.
    doublings: u32,
}

/// A key, and what it has sent.  `D` says what a transaction is for.
#[derive(Debug)]
pub(crate) struct Sender<D> {
    key: ActionKey,
    address: Address,
    /// What was sent last.
    sent: Option<Sent<D>>,
}

/// What to offer now, with the fees doubled `doublings` times: room for the
/// base fees to double, and the tip the node suggests.
fn fees(rpc: &Rpc, doublings: u32) -> Result<Fees, L1Error> {
    let block = rpc.call("eth_getBlockByNumber", &json!(["latest", false]))?;
    let base = quantity(&block["baseFeePerGas"]).ok_or(L1Error::Answer("a block's base fee"))?;
    let tip = rpc.number("eth_maxPriorityFeePerGas")?;
    let blob_base = rpc.number("eth_blobBaseFee")?;
    let raised = |fee: u128| fee << doublings;
    Ok(Fees {
        tip: raised(tip.into()),
        gas: raised(2 * u128::from(base) + u128::from(tip)),
        blob_gas: raised(2 * u128::from(blob_base)),
    })
}

impl<D: Copy + Eq> Sender<D> {
    /// Send with this key.
    pub(crate) fn new(key: ActionKey) -> Self {
        Self {
            address: key.address(),
            key,
            sent: None,
        }
    }

    /// The key.
    pub(crate) fn key(&self) -> &ActionKey {
        &self.key
    }

    /// Its address.
    pub(crate) fn address(&self) -> Address {
        self.address
    }

    /// The hash of what was sent last, if it is for `due`.
    pub(crate) fn sent(&self, due: D) -> Option<&Value> {
        self.sent
            .as_ref()
            .filter(|sent| sent.due == due)
            .map(|sent| &sent.hash)
    }

    /// Take what was sent last for something else than what comes next.
    pub(crate) fn forget(&mut self) {
        self.sent = None;
    }

    /// Send a call with its fees doubled as often as `asked`, unless it was
    /// sent with these or has landed, and return whether it has.  It takes the
    /// place of whatever the key has sent that did not land, for which it
    /// offers twice as much.  It goes to the node `through`, if there is one,
    /// or to the inbox's.
    pub(crate) fn send(
        &mut self,
        inbox: &Inbox,
        through: Option<&Rpc>,
        call: Call<'_, D>,
        asked: u32,
    ) -> Result<bool, SendError> {
        let Call {
            due,
            to,
            gas_limit,
            data,
            value,
            blobs,
        } = call;
        let rpc = &inbox.rpc;
        let nonce = rpc.call(
            "eth_getTransactionCount",
            &json!([shown(&self.address), "latest"]),
        )?;
        let nonce = quantity(&nonce).ok_or(L1Error::Answer("a nonce"))?;
        let mut doublings = asked;
        if let Some(sent) = &self.sent {
            let landed = sent.nonce < nonce;
            if sent.due == due && (landed || sent.asked == asked) {
                return Ok(landed);
            }
            if sent.due != due && !landed {
                doublings = asked.max(sent.doublings + 1);
            } else if !landed && sent.asked < asked {
                doublings = sent.doublings + (asked - sent.asked);
            }
        }
        let transaction = Transaction {
            chain_id: inbox.chain_id,
            nonce,
            fees: fees(rpc, doublings)?,
            gas_limit,
            to,
            value,
            data,
        };
        let raw = shown(&transaction.signed(&self.key, blobs)?);
        let hash: Value = through
            .unwrap_or(rpc)
            .call("eth_sendRawTransaction", &json!([raw]))?;
        tracing::info!(%hash, blobs = blobs.len(), doublings, "sent to L1");
        self.sent = Some(Sent {
            due,
            hash,
            nonce,
            asked,
            doublings,
        });
        Ok(false)
    }
}

/// The blobs that hold some field elements.
pub(crate) fn blobs_of(elements: &[u8]) -> Result<Vec<BlobProver>, ProofError> {
    let blob = |chunk: &[u8]| {
        let mut blob = chunk.to_vec();
        blob.resize(BLOB_BYTES, 0);
        BlobProver::new(&blob)
    };
    elements.chunks(BLOB_BYTES).map(blob).collect()
}
