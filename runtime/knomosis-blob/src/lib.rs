// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Action data in EIP-4844 blobs (`docs/planning/blob_da_design.md`).
//!
//! [`BlobProver`] commits to a blob and proves what its cells and elements
//! hold, in the byte layout the L1 precompiles take.  What a blob holds is
//! written and read by Lean (`LegalKernel/Encoding/BlobSlots.lean`).

mod proofs;

pub use proofs::{BlobProver, CellOpening, ElementOpening, ProofError, BLOB_BYTES};
