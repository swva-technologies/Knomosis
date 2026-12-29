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
//! this program commits to the blobs that hold it and sends them ([`crate::sender`]).
//!
//! The next period's turns have holders only if somebody shows the inbox, in
//! this one, the block whose randomness is drawn for it.  The poster does, once
//! that block is a turn old and L1 no longer replaces it, unless another seat
//! was first.

use knomosis_action::key::ActionKey;
use knomosis_blob::BlobProver;
use knomosis_kernel_process::peers::Promise;
use knomosis_kernel_process::wire::SLOT_BYTES;
use sha3::{Digest, Keccak256};

use crate::inbox::{
    call_data, word, Address, Inbox, CLOSING_BLOCKS, DRAW_BLOCK, PERIOD_TURNS, TURN_BLOCKS,
};
use crate::promises::Kept;
use crate::relayer::Relayer;
use crate::sender::{blobs_of, Call, SendError, Sender, PATIENCE_BLOCKS};

/// How many blocks a draw gets before it is sent again with twice the fees,
/// in case the node has dropped it: an hour.  It has five hours to land, so its
/// fees grow by 16 at most.
const DRAW_PATIENCE_BLOCKS: u64 = 10 * TURN_BLOCKS;

/// The block of a period that the draw for the next one is sent at.  The block
/// that draws is a turn old then, and L1 does not replace it.
const DRAW_FROM: u64 = DRAW_BLOCK + TURN_BLOCKS;

/// Over how many turns the seats spread their draws.  The first one is
/// enough, and every other in the same block pays for nothing.
const DRAW_TURNS: u8 = 16;

/// More gas than a draw, a posting or a relayed batch uses.  In its first 32
/// days the inbox fills its rings, and every record is a new storage slot, for
/// which L1 takes 97,920 gas (EIP-8037).  The first posting of a period writes
/// two of them.
const GAS_LIMIT: u64 = 500_000;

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

/// Whoever posts for a seat.
#[derive(Debug)]
pub struct Poster {
    pub(crate) sender: Sender<Due>,
    /// What it relays for others, if it does.
    pub(crate) relayer: Option<Relayer>,
}

impl Poster {
    /// Post with the key that holds a seat.
    #[must_use]
    pub fn new(key: ActionKey) -> Self {
        Self {
            sender: Sender::new(key),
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
        self.sender.address()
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
            promise.signature = self.sender.key().sign_keccak256(&message);
            first = promise.end();
            promises.push(promise);
            rest = behind;
        }
        promises
    }

    /// The block of the period before `period` in which this seat draws for
    /// it, if nobody has.  Another seat goes first each time.
    #[must_use]
    pub fn draws_at(&self, period: u64) -> u64 {
        let lot = Keccak256::new()
            .chain_update(self.address())
            .chain_update(period.to_be_bytes())
            .finalize();
        DRAW_FROM + u64::from(lot[0] % DRAW_TURNS) * TURN_BLOCKS
    }

    /// Do what is due at the block `head`: post what was promised in the turn
    /// before the open one, if that is not on L1, or draw for the next
    /// period.  Returns whether nothing is left to do.
    ///
    /// # Errors
    ///
    /// See [`SendError`].  Trying again is safe.
    pub fn tend(
        &mut self,
        inbox: &Inbox,
        promised: Option<&Kept>,
        head: u64,
    ) -> Result<bool, SendError> {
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
        let late = (head % period_blocks).checked_sub(self.draws_at(next));
        if let Some(late) = late {
            if inbox.draw(next)? == [0; 32] {
                let doublings = late / DRAW_PATIENCE_BLOCKS;
                let call = inbox.drawing(next - 1)?;
                self.send(inbox, Due::Draw(next), call, 0, &[], doublings)?;
                return Ok(false);
            }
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
    ) -> Result<(), SendError> {
        let blobs = blobs_of(elements)?;
        let slots = elements.len() / SLOT_BYTES;
        let data = call_data(
            "post(uint256,uint256)",
            &[word(turn), word(slots.try_into().unwrap_or(u64::MAX))],
        );
        self.send(inbox, Due::Posting(turn), data, 0, &blobs, doublings)
            .map(|_| ())
    }

    /// Send a call of the inbox ([`Sender::send`]).
    pub(crate) fn send(
        &mut self,
        inbox: &Inbox,
        due: Due,
        data: Vec<u8>,
        value: u128,
        blobs: &[BlobProver],
        doublings: u64,
    ) -> Result<bool, SendError> {
        let call = Call {
            due,
            to: inbox.address,
            gas_limit: GAS_LIMIT,
            data,
            value,
            blobs,
        };
        let doublings = doublings.try_into().unwrap_or(0);
        self.sender.send(inbox, None, call, doublings)
    }
}
