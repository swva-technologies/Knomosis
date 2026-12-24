// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! What L1 has to be shown to run a segment of a closed turn
//! (`KnomosisRefuter.Witness`, `docs/abi.md` §15).
//!
//! The batches that hold the segment's slots come from L1: each has its record,
//! and an opening of the slots in its blob ([`ClosedTurn`]).  The state's cells
//! come from the kernel ([`SegmentSteps`]).  `tests/live_l1.rs` has the contract
//! read what this writes.

use std::ops::Range;

use knomosis_blob::{BlobProver, ProofError};
use knomosis_kernel_process::peers::MAX_ACTION_SLOTS;
use knomosis_kernel_process::wire::{
    FollowRequest, PostedSlots, PostingFees, SegmentSteps, SLOT_BYTES,
};

use crate::follower::Source;
use crate::inbox::{
    follow_request, word, Entry, Layout, Relay, Word, CLOSING_BLOCKS, SEGMENT_SLOTS, TURN_BLOCKS,
    TURN_SLOTS,
};
use crate::rpc::L1Error;

/// Slots in a blob (`SlotReader.BLOB_SLOTS`).
const BLOB_SLOTS: u32 = 1024;

/// Slots in a cell, the least of a blob that can be opened.
const CELL_SLOTS: u32 = 16;

/// What a batch holds.
enum Content {
    /// An action from the queue or a deposit, in its short form.
    Action(Vec<u8>),
    /// The slots of a blob, from its start on.
    Blob(BlobProver),
    /// Slots that nobody used.
    Nothing,
}

/// A batch, and the slots of the turn that it holds.
struct Batch {
    slots: Range<u32>,
    /// L1's record of it.
    record: Vec<u8>,
    content: Content,
}

/// A turn that has closed, with everything L1 has of it.
pub struct ClosedTurn {
    /// The request that has the ledger run it.
    request: FollowRequest,
    /// Its batches, in the order of their slots.
    batches: Vec<Batch>,
}

impl Source {
    /// Read a turn that has closed.
    ///
    /// # Errors
    ///
    /// The turn is open, or a node does not answer or no longer has a blob.
    pub fn closed_turn(&self, turn: u64) -> Result<ClosedTurn, L1Error> {
        let head = self.inbox.head()?;
        if head < turn * TURN_BLOCKS + CLOSING_BLOCKS {
            return Err(L1Error::Answer("a closed turn"));
        }
        let blob =
            |block: u64, hash: &Word| self.beacon.blob(&self.inbox.beacon_root(block)?, hash);
        let relays = self.inbox.relays(turn)?.into_iter().map(|(block, relay)| {
            let blob = blob(block, &relay.blob)?;
            Ok((relay, blob))
        });
        let relays = relays.collect::<Result<_, L1Error>>()?;
        let posting = self.inbox.posting(turn, head)?;
        let blobs = posting.iter().flat_map(|(block, posting)| {
            let blobs = posting.blobs.iter();
            blobs.map(|hash| blob(*block, hash))
        });
        let blobs = blobs.collect::<Result<_, _>>()?;
        let posting = posting.map(|(_, posting)| (posting.first, posting.fees, posting.record));
        ClosedTurn::new(turn, self.inbox.entries(turn)?, relays, posting, blobs)
    }
}

/// The field elements of the first slots of some blobs.
fn elements<'a>(blobs: impl IntoIterator<Item = &'a BlobProver>, slots: u32) -> Vec<u8> {
    let mut elements = Vec::new();
    for blob in blobs {
        elements.extend_from_slice(blob.blob());
    }
    elements.truncate((slots as usize).saturating_mul(SLOT_BYTES));
    elements
}

impl ClosedTurn {
    /// Put together what L1 has of a turn: its entries, the relayed batches
    /// with their blobs, and the first slot, the fees and the record of what
    /// its holder posted, with those blobs.
    fn new(
        turn: u64,
        entries: Vec<Entry>,
        relays: Vec<(Relay, BlobProver)>,
        posting: Option<(u32, PostingFees, Vec<u8>)>,
        blobs: Vec<BlobProver>,
    ) -> Result<Self, L1Error> {
        let of_slots = |(relay, blob): &(Relay, BlobProver)| {
            (relay.clone(), elements([blob], relay.fees.slots))
        };
        let batches = relays.iter().map(of_slots).collect();
        let (first, fees, record) = posting.unwrap_or_default();
        let mut request = follow_request(turn, 0, fees, entries.clone(), batches)?;
        request.stop = TURN_SLOTS;
        let layout = Layout::new(turn, entries, relays)?;
        let mut batches = Vec::new();
        for (slot, entry) in layout.entries {
            batches.push(Batch {
                slots: slot..slot + entry.slots,
                record: entry.record,
                content: Content::Action(entry.action),
            });
        }
        for (slot, relay, blob) in layout.relays {
            let end = slot + relay.fees.slots;
            batches.push(Batch {
                slots: slot..end,
                record: relay.record.clone(),
                content: Content::Blob(blob),
            });
            // L1 looks the record up for the rest of its last segment too.
            batches.push(Batch {
                slots: end..end.next_multiple_of(SEGMENT_SLOTS),
                record: relay.record,
                content: Content::Nothing,
            });
        }
        if !blobs.is_empty() {
            if first != layout.stop {
                return Err(L1Error::Answer("every entry before a posting"));
            }
            request.posted = Some(PostedSlots {
                first,
                elements: elements(&blobs, fees.slots),
            });
            let end = first + fees.slots;
            for (start, blob) in (first..end).step_by(BLOB_SLOTS as usize).zip(blobs) {
                batches.push(Batch {
                    slots: start..end.min(start + BLOB_SLOTS),
                    record: record.clone(),
                    content: Content::Blob(blob),
                });
            }
        }
        Ok(Self { request, batches })
    }

    /// The request that has the ledger run the turn.
    #[must_use]
    pub fn request(&self) -> &FollowRequest {
        &self.request
    }

    /// The ABI encoding of the `KnomosisRefuter.Witness` that runs `run` of
    /// the eight slots of a segment, whose cells are `cells`.
    ///
    /// # Errors
    ///
    /// The KZG library fails.
    pub fn witness(
        &self,
        segment: u32,
        run: Range<u32>,
        cells: &SegmentSteps,
    ) -> Result<Vec<u8>, ProofError> {
        let start = SEGMENT_SLOTS * segment;
        let slots = start + run.start..start + run.end;
        let mut shown = Vec::new();
        let mut slot = slots.start;
        while slot < slots.end {
            let batch = self.batches.iter().find(|batch| slot < batch.slots.end);
            // Slots that nobody used need no record.
            let (end, record, data) = match batch {
                Some(batch) if batch.slots.start <= slot => {
                    let data = batch.shown(slot, slots.end)?;
                    (batch.slots.end, &batch.record[..], data)
                }
                Some(batch) => (batch.slots.start, &[][..], Vec::new()),
                None => (slots.end, &[][..], Vec::new()),
            };
            shown.push(abi::tuple(&[abi::bytes(record), abi::bytes(&data)]));
            slot = end;
        }
        let steps = cells.steps.iter();
        let steps = steps.filter(|(slot, _)| slots.contains(slot));
        let witness = abi::tuple(&[
            abi::Part::Word(word(run.start.into())),
            abi::bytes(&cells.policy_table),
            abi::array(shown),
            abi::array(steps.map(|(_, step)| step.clone()).collect()),
        ]);
        Ok(abi::tuple(&[abi::Part::Tail(witness)]))
    }
}

impl Batch {
    /// What L1 has to see of the batch to run its slots from `slot` on, but
    /// none from `end` on.
    fn shown(&self, slot: u32, end: u32) -> Result<Vec<u8>, ProofError> {
        let blob = match &self.content {
            Content::Action(action) => return Ok(action.clone()),
            Content::Blob(blob) => blob,
            Content::Nothing => return Ok(Vec::new()),
        };
        // The last action may take slots behind its own.
        let last = (end.min(self.slots.end) + MAX_ACTION_SLOTS - 1).min(self.slots.end) - 1;
        let cell = |slot: u32| ((slot - self.slots.start) / CELL_SLOTS) as usize;
        let first = cell(slot);
        Ok(blob.open_cells(first, cell(last) - first + 1)?.to_bytes())
    }
}

/// As much of Solidity's ABI as a witness needs.
mod abi {
    use crate::inbox::{word, Word};

    /// A member of a tuple.
    pub(super) enum Part {
        /// A word, in its place.
        Word(Word),
        /// Something of any length, behind the tuple, with its offset in its
        /// place.
        Tail(Vec<u8>),
    }

    fn length(n: usize) -> Word {
        word(n as u64)
    }

    /// A tuple.
    pub(super) fn tuple(parts: &[Part]) -> Vec<u8> {
        let (mut heads, mut tails) = (Vec::new(), Vec::new());
        for part in parts {
            match part {
                Part::Word(word) => heads.extend_from_slice(word),
                Part::Tail(tail) => {
                    heads.extend_from_slice(&length(32 * parts.len() + tails.len()));
                    tails.extend_from_slice(tail);
                }
            }
        }
        heads.append(&mut tails);
        heads
    }

    /// A `bytes`.
    pub(super) fn bytes(bytes: &[u8]) -> Part {
        let mut out = length(bytes.len()).to_vec();
        out.extend_from_slice(bytes);
        out.resize(out.len().next_multiple_of(32), 0);
        Part::Tail(out)
    }

    /// An array of tuples that have a member of any length.
    pub(super) fn array(items: Vec<Vec<u8>>) -> Part {
        let mut out = length(items.len()).to_vec();
        let items: Vec<Part> = items.into_iter().map(Part::Tail).collect();
        out.extend(tuple(&items));
        Part::Tail(out)
    }
}

#[cfg(test)]
mod tests {
    use super::abi::{array, bytes, tuple, Part};
    use crate::inbox::word;

    /// What `cast abi-encode` gives for
    /// `((uint256,bytes,(bytes,bytes)[]))` and
    /// `(7, 0x0102, [(0x03, 0x), (0x, 0x0405)])`.
    #[test]
    fn tuples_are_abi_encoded() {
        let items = [(&[3][..], &[][..]), (&[], &[4, 5])];
        let items = items.map(|(a, b)| tuple(&[bytes(a), bytes(b)]));
        let inner = tuple(&[Part::Word(word(7)), bytes(&[1, 2]), array(items.to_vec())]);
        let left = |bytes: &[u8]| {
            let mut word = [0; 32];
            word[..bytes.len()].copy_from_slice(bytes);
            word
        };
        let expected = [
            word(0x20),
            word(7),
            word(0x60),
            word(0xa0),
            word(2),
            left(&[1, 2]),
            word(2),
            word(0x40),
            word(0xe0),
            // The first item.
            word(0x40),
            word(0x80),
            word(1),
            left(&[3]),
            word(0),
            // The second.
            word(0x40),
            word(0x60),
            word(0),
            word(2),
            left(&[4, 5]),
        ];
        assert_eq!(tuple(&[Part::Tail(inner)]), expected.concat());
    }
}
