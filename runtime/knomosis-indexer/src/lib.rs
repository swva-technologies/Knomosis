// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `knomosis-indexer` — RH-E.1.
//!
//! Long-running daemon that follows the final entries of `knomosis-host`'s
//! event stream and keeps the ledger's state in a `knomosis-storage` database.
//! It copies no rule of the ledger: the kernel sends each cell that an entry
//! changed with its new value, and the index stores that ([`cells`]).  Nothing
//! in the index is ever taken back.  The gateway lays the entries that are not
//! final yet over it, with the same code ([`indexer::stage_entry`]).
//!
//! ## Storage layout
//!
//! ```text
//! key              | content                              | format
//! -----------------+--------------------------------------+------------------
//! "s/"             | the cells of the ledger's state      | see [`cells`]
//! "m/"             | the open deals an account is in      | see [`cells`]
//! "e/" + seq(8BE)  | the entry's events                   | see [`event_log`]
//! "c/cursor"       | last entry the index has             | 8-byte BE u64
//! "c/identifier"   | indexer identifier string            | UTF-8 text
//! "c/genesis_keys" | the keys it was given at the start   | see [`indexer`]
//! ```
//!
//! An entry and the cursor go in with one storage transaction.  On startup the
//! indexer subscribes from the cursor, so the host sends every final entry
//! after it, and none twice.
//!
//! The indexer is not part of the kernel's trusted base: a bug here gives a
//! wrong answer to a question, and never a wrong state.

#![doc(html_root_url = "https://docs.rs/knomosis-indexer/0.2.0")]

pub mod cells;
pub mod config;
pub mod cursor;
pub mod daemon;
pub mod event_log;
pub mod indexer;

/// Crate name, mirrored from `Cargo.toml`.
pub const CRATE_NAME: &str = "knomosis-indexer";

/// The crate's published version (auto-populated by `cargo` from
/// `Cargo.toml`).
pub const VERSION: &str = env!("CARGO_PKG_VERSION");

/// The implementation identifier this indexer publishes through
/// startup diagnostics and the storage's `c/identifier` cell.
/// Bumped if the storage layout changes incompatibly.
pub const INDEXER_IDENTIFIER: &str = "knomosis-indexer/v5";

#[cfg(test)]
mod tests {
    use super::{CRATE_NAME, INDEXER_IDENTIFIER, VERSION};

    /// Crate-name constant doesn't drift silently.
    #[test]
    fn crate_name_constant() {
        assert_eq!(CRATE_NAME, "knomosis-indexer");
    }

    /// Identifier constant is the documented string.
    #[test]
    fn identifier_constant() {
        assert_eq!(INDEXER_IDENTIFIER, "knomosis-indexer/v5");
    }

    /// Version constant non-empty (auto-populated by cargo).
    #[test]
    fn version_constant_non_empty() {
        #[allow(clippy::const_is_empty)]
        let v: &str = VERSION;
        assert!(v.chars().next().is_some_and(|c| c.is_ascii_digit()));
    }
}
