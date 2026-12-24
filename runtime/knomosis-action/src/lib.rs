// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The ledger's actions outside Lean: their bytes, the message a signature
//! is over, a key that signs them, and the table of who may do what.
//!
//! Lean writes the corpora that `tests/` holds this crate to:
//! `signing_input.json` (every kind of action, its CBE bytes and its signed
//! message) and `policy_table.json`.

pub mod action;
pub mod encoding;
pub mod key;
pub mod policy_table;
pub mod typed_action;
