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
//! blocks more.  What is posted is what was promised ([`crate::promises`]):
//! this program commits to the blobs that hold it and sends them.  If the
//! transaction does not land, it is sent again with twice the fees.  One that
//! lands and is refused is not sent again: it would cost its fees each time.
//!
//! The next period's turns have holders only if an inbox transaction records
//! L1's randomness in this one.  A posting does that.  If there was none in
//! the first half of a period, the poster sends the call that does nothing
//! else.

use knomosis_action::key::ActionKey;
use knomosis_blob::{BlobProver, ProofError, BLOB_BYTES};
use knomosis_kernel_process::peers::Promise;
use knomosis_kernel_process::wire::SLOT_BYTES;
use serde_json::{json, Value};

use crate::inbox::{call_data, word, Address, Inbox, CLOSING_BLOCKS, PERIOD_TURNS, TURN_BLOCKS};
use crate::promises::Kept;
use crate::relayer::Relayer;
use crate::rpc::{quantity, shown, L1Error, Rpc};
use crate::transaction::{Fees, Transaction};

/// How many blocks a transaction gets before the same is sent with twice the
/// fees.  A node takes a replacement with blobs only at twice every fee.
pub(crate) const PATIENCE_BLOCKS: u64 = 3;

/// How many blocks a draw gets before it is sent again with twice the fees,
/// in case the node has dropped it: half an hour.  It has three hours to land,
/// so its fees grow by 32 at most.
const DRAW_PATIENCE_BLOCKS: u64 = 5 * TURN_BLOCKS;

/// More gas than either call uses.
const GAS_LIMIT: u64 = 250_000;

/// Why nothing was sent.
#[derive(Debug, thiserror::Error)]
pub enum PostError {
    /// L1 gave no usable answer, or refused the transaction.
    #[error(transparent)]
    L1(#[from] L1Error),
    /// The KZG library failed.
    #[error(transparent)]
    Kzg(#[from] ProofError),
}

/// What a transaction is for.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Due {
    /// The randomness of a period.
    Draw(u64),
    /// The actions of a turn.
    Posting(u64),
    /// The batch with this number that is relayed.
    Relay(u64),
}

/// A call of the inbox.
pub(crate) struct Call<'a> {
    pub(crate) due: Due,
    pub(crate) data: Vec<u8>,
    /// The ether it brings, in wei.
    pub(crate) value: u128,
    pub(crate) blobs: &'a [BlobProver],
}

/// A transaction that was sent.
#[derive(Debug)]
pub(crate) struct Sent {
    pub(crate) due: Due,
    pub(crate) hash: Value,
    nonce: u64,
    /// How often its fees were to be doubled.
    asked: u32,
    /// How often they were, which is more if it took another one's place.
    doublings: u32,
}

/// Whoever posts for a seat.
#[derive(Debug)]
pub struct Poster {
    key: ActionKey,
    address: Address,
    /// What was sent last.
    pub(crate) sent: Option<Sent>,
    /// What it relays for others, if it does.
    pub(crate) relayer: Option<Relayer>,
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

impl Poster {
    /// Post with the key that holds a seat.
    #[must_use]
    pub fn new(key: ActionKey) -> Self {
        Self {
            address: key.address(),
            key,
            sent: None,
            relayer: None,
        }
    }

    /// Relay other people's actions with the same key too.
    #[must_use]
    pub fn relaying(mut self) -> Self {
        self.relayer = Some(Relayer::default());
        self
    }

    /// The address that has the seat.
    #[must_use]
    pub fn address(&self) -> Address {
        self.address
    }

    /// Promise the actions of a turn that `opening` opened, whose field
    /// elements these are, from the slot `first` on.
    #[must_use]
    pub fn promises(
        &self,
        inbox: &Inbox,
        turn: u64,
        opening: [u8; 32],
        first: u32,
        elements: &[u8],
    ) -> Vec<Promise> {
        let mut promises = Vec::new();
        let (mut first, mut rest) = (first, elements);
        // The first byte that a slot's elements carry is how many slots an
        // action has that starts there, or 0.
        while let Some(&slots) = rest.get(1) {
            let action = rest.split_at_checked(usize::from(slots) * SLOT_BYTES);
            let Some((action, behind)) = action.filter(|_| 0 < slots) else {
                first += 1;
                rest = rest.get(SLOT_BYTES..).unwrap_or_default();
                continue;
            };
            let mut promise = Promise {
                opening,
                first,
                signature: [0; 65],
                elements: action.to_vec(),
            };
            let message = inbox.promise_message(turn, &promise);
            promise.signature = self.key.sign_keccak256(&message);
            first = promise.end();
            promises.push(promise);
            rest = behind;
        }
        promises
    }

    /// Do what is due at the block `head`: post what was promised in the turn
    /// before the open one, if that is not on L1, or draw for the next
    /// period.  Returns whether nothing is left to do.
    ///
    /// # Errors
    ///
    /// See [`PostError`].  Trying again is safe.
    pub fn tend(
        &mut self,
        inbox: &Inbox,
        promised: Option<&Kept>,
        head: u64,
    ) -> Result<bool, PostError> {
        let since = head % TURN_BLOCKS;
        // The earliest block it can land in has to be before the closing.
        let due = (head / TURN_BLOCKS)
            .checked_sub(1)
            .filter(|_| TURN_BLOCKS + since + 1 < CLOSING_BLOCKS);
        if let (Some(turn), Some(promised)) = (due, promised) {
            let elements = promised.elements();
            if !elements.is_empty() && inbox.slots(turn)? == u64::from(promised.first) {
                self.post(inbox, turn, elements, since / PATIENCE_BLOCKS)?;
                return Ok(false);
            }
        }
        let period_blocks = PERIOD_TURNS * TURN_BLOCKS;
        let next = head / period_blocks + 1;
        let late = head % period_blocks;
        if late >= period_blocks / 2 && inbox.draw(next)? == [0; 32] {
            let doublings = (late - period_blocks / 2) / DRAW_PATIENCE_BLOCKS;
            let call = Call {
                due: Due::Draw(next),
                data: call_data("draw()", &[]),
                value: 0,
                blobs: &[],
            };
            self.send(inbox, call, doublings.try_into().unwrap_or(0))?;
            return Ok(false);
        }
        Ok(true)
    }

    /// Post the blobs that hold `elements` as a turn's actions.
    fn post(
        &mut self,
        inbox: &Inbox,
        turn: u64,
        elements: &[u8],
        doublings: u64,
    ) -> Result<(), PostError> {
        let blobs = blobs_of(elements)?;
        let slots = elements.len() / SLOT_BYTES;
        let call = Call {
            due: Due::Posting(turn),
            data: call_data(
                "post(uint256,uint256)",
                &[word(turn), word(slots.try_into().unwrap_or(u64::MAX))],
            ),
            value: 0,
            blobs: &blobs,
        };
        self.send(inbox, call, doublings.try_into().unwrap_or(0))
    }

    /// Send a call of the inbox with its fees doubled as often as `asked`,
    /// unless it was sent with these or has landed.  It takes the place of
    /// whatever the key has sent that did not land, for which it offers twice as
    /// much.
    pub(crate) fn send(
        &mut self,
        inbox: &Inbox,
        call: Call<'_>,
        asked: u32,
    ) -> Result<(), PostError> {
        let Call {
            due,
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
                return Ok(());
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
            gas_limit: GAS_LIMIT,
            to: inbox.address,
            value,
            data,
        };
        let raw = shown(&transaction.signed(&self.key, blobs)?);
        let hash: Value = rpc.call("eth_sendRawTransaction", &json!([raw]))?;
        tracing::info!(%hash, blobs = blobs.len(), doublings, "sent to L1");
        self.sent = Some(Sent {
            due,
            hash,
            nonce,
            asked,
            doublings,
        });
        Ok(())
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
