// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! What the holder of a sequencer's seat does on L1
//! (`docs/planning/open_sequencing_design.md` §3, §4).
//!
//! A turn is over when the next one opens, and L1 takes its posting for 25
//! blocks more.  The kernel says what the blobs hold; this program commits
//! to them and sends them.  If the transaction does not land, it is sent
//! again with twice the fees.  One that lands and is refused is not sent
//! again: it would cost its fees each time.
//!
//! The next period's turns have holders only if an inbox transaction records
//! L1's randomness in this one.  A posting does that.  If there was none in
//! the first half of a period, the poster sends the call that does nothing
//! else.

use std::io::{Read, Write};

use knomosis_action::key::ActionKey;
use knomosis_blob::{BlobProver, ProofError, BLOB_BYTES};
use knomosis_kernel_process::wire::{read_reply, write_request, PostingRequest, Status, WireError};
use serde_json::{json, Value};

use crate::inbox::{
    call_data, follow_request, word, Address, Inbox, CLOSING_BLOCKS, PERIOD_TURNS, TURN_BLOCKS,
};
use crate::rpc::{quantity, shown, L1Error, Rpc};
use crate::transaction::{Fees, Transaction};

/// How many blocks a transaction gets before the same is sent with twice the
/// fees.  A node takes a replacement with blobs only at twice every fee.
const PATIENCE_BLOCKS: u64 = 3;

/// How many blocks a draw gets before it is sent again with twice the fees,
/// in case the node has dropped it: half an hour.  It has three hours to land,
/// so its fees grow by 32 at most.
const DRAW_PATIENCE_BLOCKS: u64 = 5 * TURN_BLOCKS;

/// Bytes of a segment's field elements: 8 slots of 4.
const SEGMENT_BYTES: usize = 8 * 4 * 32;

/// More gas than either call uses.
const GAS_LIMIT: u64 = 250_000;

/// Why nothing was sent.
#[derive(Debug, thiserror::Error)]
pub enum PostError {
    /// L1 gave no usable answer, or refused the transaction.
    #[error(transparent)]
    L1(#[from] L1Error),
    /// The host is not there, or stopped answering.
    #[error("the host does not answer: {0}")]
    Host(#[from] WireError),
    /// The kernel gave no blobs for the turn.
    #[error("the kernel does not post turn {turn}: {text}")]
    Refused {
        /// The turn.
        turn: u64,
        /// The reply's text.
        text: String,
    },
    /// The KZG library failed.
    #[error(transparent)]
    Kzg(#[from] ProofError),
}

/// What a transaction is for.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Due {
    /// The randomness of a period.
    Draw(u64),
    /// The actions of a turn.
    Posting(u64),
}

/// A transaction that was sent.
#[derive(Debug)]
struct Sent {
    due: Due,
    nonce: u64,
    /// How often its fees were doubled.
    doublings: u32,
}

/// Whoever posts for a seat.
#[derive(Debug)]
pub struct Poster {
    key: ActionKey,
    address: Address,
    chain_id: u64,
    /// What was sent last.
    sent: Option<Sent>,
}

/// A number the node gives.
fn asked(rpc: &Rpc, method: &'static str) -> Result<u64, L1Error> {
    quantity(&rpc.call(method, &json!([]))?).ok_or(L1Error::Answer("a number"))
}

/// What to offer now, with the fees doubled `doublings` times: room for the
/// base fees to double, and the tip the node suggests.
fn fees(rpc: &Rpc, doublings: u32) -> Result<Fees, L1Error> {
    let block = rpc.call("eth_getBlockByNumber", &json!(["latest", false]))?;
    let base = quantity(&block["baseFeePerGas"]).ok_or(L1Error::Answer("a block's base fee"))?;
    let tip = asked(rpc, "eth_maxPriorityFeePerGas")?;
    let blob_base = asked(rpc, "eth_blobBaseFee")?;
    let raised = |fee: u128| fee << doublings;
    Ok(Fees {
        tip: raised(tip.into()),
        gas: raised(2 * u128::from(base) + u128::from(tip)),
        blob_gas: raised(2 * u128::from(blob_base)),
    })
}

impl Poster {
    /// Post with the key that holds a seat.
    ///
    /// # Errors
    ///
    /// The node does not answer.
    pub fn new(inbox: &Inbox, key: ActionKey) -> Result<Self, L1Error> {
        Ok(Self {
            address: key.address(),
            chain_id: asked(&inbox.rpc, "eth_chainId")?,
            key,
            sent: None,
        })
    }

    /// Whether the seat holds a turn.
    ///
    /// # Errors
    ///
    /// The node does not answer.
    pub fn holds(&self, inbox: &Inbox, turn: u64) -> Result<bool, L1Error> {
        Ok(inbox.holder(turn)? == self.address)
    }

    /// Do what is due at the block `head`: post the turn before the open one,
    /// or draw for the next period.  The kernel has followed the open turn,
    /// so it takes no more actions into the one before.
    ///
    /// # Errors
    ///
    /// See [`PostError`].  Trying again is safe.
    pub fn tend(
        &mut self,
        inbox: &Inbox,
        host: &mut (impl Read + Write),
        head: u64,
    ) -> Result<(), PostError> {
        let since = head % TURN_BLOCKS;
        // The earliest block it can land in has to be before the closing.
        if let Some(turn) = (head / TURN_BLOCKS)
            .checked_sub(1)
            .filter(|_| TURN_BLOCKS + since + 1 < CLOSING_BLOCKS)
        {
            if self.holds(inbox, turn)? {
                let first = follow_request(turn, 0, inbox.entries(turn)?)?.stop;
                if inbox.slots(turn)? == u64::from(first) {
                    let elements = posting(host, turn, first)?;
                    if !elements.is_empty() {
                        return self.post(inbox, turn, &elements, since / PATIENCE_BLOCKS);
                    }
                }
            }
        }
        let period_blocks = PERIOD_TURNS * TURN_BLOCKS;
        let next = head / period_blocks + 1;
        let late = head % period_blocks;
        if late >= period_blocks / 2 && inbox.draw(next)? == [0; 32] {
            let doublings = (late - period_blocks / 2) / DRAW_PATIENCE_BLOCKS;
            let doublings = doublings.try_into().unwrap_or(0);
            let call = call_data("draw()", &[]);
            self.send(inbox, Due::Draw(next), call, &[], doublings)?;
        }
        Ok(())
    }

    /// Post the blobs that hold `elements` as a turn's actions.
    fn post(
        &mut self,
        inbox: &Inbox,
        turn: u64,
        elements: &[u8],
        doublings: u64,
    ) -> Result<(), PostError> {
        let blobs: Vec<BlobProver> = elements
            .chunks(BLOB_BYTES)
            .map(|chunk| {
                let mut blob = chunk.to_vec();
                blob.resize(BLOB_BYTES, 0);
                BlobProver::new(&blob)
            })
            .collect::<Result<_, _>>()?;
        let segments = elements.len().div_ceil(SEGMENT_BYTES);
        let call = call_data(
            "post(uint256,uint256)",
            &[word(turn), word(segments.try_into().unwrap_or(u64::MAX))],
        );
        let doublings = doublings.try_into().unwrap_or(0);
        self.send(inbox, Due::Posting(turn), call, &blobs, doublings)
    }

    /// Send a call of the inbox, unless it was sent with these fees or has
    /// landed.  It takes the place of whatever the key has sent that did not
    /// land.
    fn send(
        &mut self,
        inbox: &Inbox,
        due: Due,
        data: Vec<u8>,
        blobs: &[BlobProver],
        doublings: u32,
    ) -> Result<(), PostError> {
        let rpc = &inbox.rpc;
        let nonce = rpc.call(
            "eth_getTransactionCount",
            &json!([shown(&self.address), "latest"]),
        )?;
        let nonce = quantity(&nonce).ok_or(L1Error::Answer("a nonce"))?;
        if self.sent.as_ref().is_some_and(|sent| {
            sent.due == due && (sent.doublings == doublings || sent.nonce < nonce)
        }) {
            return Ok(());
        }
        let transaction = Transaction {
            chain_id: self.chain_id,
            nonce,
            fees: fees(rpc, doublings)?,
            gas_limit: GAS_LIMIT,
            to: inbox.address,
            data,
        };
        let raw = shown(&transaction.signed(&self.key, blobs)?);
        let hash: Value = rpc.call("eth_sendRawTransaction", &json!([raw]))?;
        tracing::info!(%hash, blobs = blobs.len(), doublings, "sent to L1");
        self.sent = Some(Sent {
            due,
            nonce,
            doublings,
        });
        Ok(())
    }
}

/// The field elements that the kernel has for a turn.
fn posting(host: &mut (impl Read + Write), turn: u64, first: u32) -> Result<Vec<u8>, PostError> {
    write_request(host, &PostingRequest { turn, first }.payload()).map_err(WireError::from)?;
    let reply = read_reply(host)?;
    if reply.status != Status::Ok {
        return Err(PostError::Refused {
            turn,
            text: reply.text,
        });
    }
    Ok(hex::decode(reply.text).map_err(|_| WireError::Protocol("not hex"))?)
}
