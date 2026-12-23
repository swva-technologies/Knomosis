// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Slots and blobs (Lean `LegalKernel/Encoding/BlobSlots.lean`).

/// Bytes in a slot.
pub const SLOT_BYTES: usize = 124;
/// The most slots one action takes.
pub const MAX_ACTION_SLOTS: usize = 10;
/// Field elements in a slot.
pub const ELEMENTS_PER_SLOT: usize = 4;
/// Slots in a blob.
pub const SLOTS_PER_BLOB: usize = 1024;
/// Bytes in a blob: 4,096 elements of 32.
pub const BLOB_BYTES: usize = SLOTS_PER_BLOB * ELEMENTS_PER_SLOT * 32;

/// Bytes of an action one slot carries, after its first byte.
const CONTENT_BYTES: usize = SLOT_BYTES - 1;
/// Bytes one field element carries, below its zero top byte.
const ELEMENT_CONTENT_BYTES: usize = SLOT_BYTES / ELEMENTS_PER_SLOT;

/// One slot.
pub type Slot = [u8; SLOT_BYTES];

/// Why an action cannot be laid out.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum SlotError {
    /// An action has at least one byte.
    #[error("an empty action")]
    Empty,
    /// The action needs more slots than one may take.
    #[error("{0} bytes do not fit {MAX_ACTION_SLOTS} slots")]
    TooLong(usize),
}

/// The slots of one action: the first names how many there are, the others
/// start with 0, and zeros fill the last one.
///
/// # Errors
///
/// [`SlotError`] when `action` is empty or needs more than
/// [`MAX_ACTION_SLOTS`] slots.
pub fn to_slots(action: &[u8]) -> Result<Vec<Slot>, SlotError> {
    if action.is_empty() {
        return Err(SlotError::Empty);
    }
    let count = action.len().div_ceil(CONTENT_BYTES);
    let marker = u8::try_from(count)
        .ok()
        .filter(|_| count <= MAX_ACTION_SLOTS)
        .ok_or(SlotError::TooLong(action.len()))?;
    let mut slots: Vec<Slot> = action
        .chunks(CONTENT_BYTES)
        .map(|chunk| {
            let mut slot = [0; SLOT_BYTES];
            slot[1..=chunk.len()].copy_from_slice(chunk);
            slot
        })
        .collect();
    slots[0][0] = marker;
    Ok(slots)
}

/// A blob and what it holds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackedBlob {
    /// The blob, [`BLOB_BYTES`] long.
    pub bytes: Vec<u8>,
    /// The slot each of its actions starts at, in order.
    pub starts: Vec<usize>,
    /// Slots up to and including the last one in use.
    pub used: usize,
}

impl PackedBlob {
    fn new() -> Self {
        Self {
            bytes: vec![0; BLOB_BYTES],
            starts: Vec::new(),
            used: 0,
        }
    }

    fn push(&mut self, slots: &[Slot]) {
        self.starts.push(self.used);
        for slot in slots {
            let at = self.used * ELEMENTS_PER_SLOT * 32;
            for (k, content) in slot.chunks(ELEMENT_CONTENT_BYTES).enumerate() {
                let element = at + 32 * k;
                self.bytes[element + 1..element + 32].copy_from_slice(content);
            }
            self.used += 1;
        }
    }
}

/// Lay actions out in as many blobs as they need, in order.  An action
/// never crosses from one blob into the next: one that would starts the
/// next blob, and the slots it leaves stay empty.
///
/// # Errors
///
/// [`SlotError`] for the first action that cannot be laid out.
pub fn pack<A: AsRef<[u8]>>(actions: &[A]) -> Result<Vec<PackedBlob>, SlotError> {
    let mut blobs: Vec<PackedBlob> = Vec::new();
    for action in actions {
        let slots = to_slots(action.as_ref())?;
        match blobs.last_mut() {
            Some(blob) if blob.used + slots.len() <= SLOTS_PER_BLOB => blob.push(&slots),
            _ => {
                let mut blob = PackedBlob::new();
                blob.push(&slots);
                blobs.push(blob);
            }
        }
    }
    Ok(blobs)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_action_takes_as_many_slots_as_it_needs() {
        for (len, count) in [(1, 1), (123, 1), (124, 2), (1230, 10)] {
            let slots = to_slots(&vec![7; len]).unwrap();
            assert_eq!(slots.len(), count);
            assert_eq!(usize::from(slots[0][0]), count);
            assert!(slots[1..].iter().all(|s| s[0] == 0));
        }
        assert_eq!(to_slots(&[]), Err(SlotError::Empty));
        assert_eq!(to_slots(&[7; 1231]), Err(SlotError::TooLong(1231)));
        // A count that wraps a byte is refused, not truncated.
        assert_eq!(
            to_slots(&vec![7; 257 * 123]),
            Err(SlotError::TooLong(257 * 123))
        );
    }

    #[test]
    fn an_action_never_crosses_a_blob() {
        let mut actions = vec![vec![1; 10]; SLOTS_PER_BLOB - 1];
        actions.push(vec![2; 200]);
        let blobs = pack(&actions).unwrap();
        assert_eq!(blobs.len(), 2);
        assert_eq!(blobs[0].used, SLOTS_PER_BLOB - 1);
        assert_eq!(blobs[1].starts, [0]);
        assert_eq!(blobs[1].used, 2);
        assert!(blobs
            .iter()
            .all(|b| b.bytes.iter().step_by(32).all(|top| *top == 0)));
        // One slot fewer before it, and it fits exactly.
        actions.remove(0);
        assert_eq!(pack(&actions).unwrap()[0].used, SLOTS_PER_BLOB);
    }

    #[test]
    fn nothing_makes_no_blob() {
        assert_eq!(pack::<Vec<u8>>(&[]).unwrap(), []);
    }
}
