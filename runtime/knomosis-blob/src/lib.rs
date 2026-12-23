// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Action data in EIP-4844 blobs (`docs/planning/blob_da_design.md`).
//!
//! * [`post_signed_action`] turns the kernel's encoding of a signed action
//!   into the short form a blob holds.
//! * [`pack`] lays short forms out in slots and blobs.
//! * [`BlobProver`] commits to a blob and proves what its cells and
//!   elements hold, in the byte layout the L1 precompiles take.
//!
//! The reader is not here: what a slot does is decided by Lean
//! (`LegalKernel/Encoding/BlobSlots.lean`), and `tests/lean_slots.rs`
//! holds this writer to Lean's bytes.

mod posted;
mod proofs;
mod slots;

pub use posted::{post_signed_action, PostError};
pub use proofs::{BlobProver, CellOpening, ElementOpening, ProofError};
pub use slots::{
    pack, to_slots, PackedBlob, Slot, SlotError, BLOB_BYTES, ELEMENTS_PER_SLOT, MAX_ACTION_SLOTS,
    SLOTS_PER_BLOB, SLOT_BYTES,
};
