// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `knomosis-indexer` — RH-E.1.
//!
//! Long-running daemon that follows the final entries of
//! `knomosis-host`'s event stream and maintains views of the ledger in a
//! `knomosis-storage` (RH-E.0) database.  Nothing in the index is ever
//! taken back.  The gateway lays the entries that are not final yet over
//! it, with the same code ([`indexer::stage_entry`]).
//!
//! ## What this crate provides
//!
//!   * [`event`] — typed Rust `Event` enum mirroring Lean's
//!     `Events.Event` constructor list and frozen tag indices
//!     (0..42).  See `docs/abi.md` §5.3 and
//!     `LegalKernel/Events/Types.lean`.
//!   * [`decoder`] — CBE decoder for `Event` payload bytes.
//!     Mirrors the CBE conventions in `knomosis-action/src/encoding.rs`
//!     and the Lean `Encoding/Event.lean` authority.
//!   * [`balance`] — balance-view abstraction over the `Storage`
//!     trait.  Per-(actor, resource) cells keyed by fixed-length
//!     BE byte strings.
//!   * [`budget_view`] — each actor's remaining action budget, equal
//!     to the kernel's, updated atomically alongside the balance view.
//!   * [`cursor`] — last-processed-seq tracker for idempotent
//!     restart.  Stored under a reserved meta-key in the same
//!     `Storage` so the indexer + cursor commit atomically.
//!   * [`event_log`] — the events themselves, by entry.
//!   * [`indexer`] — applies an entry's events to every view, stores
//!     them and advances the cursor, all in one storage transaction.
//!   * [`daemon`] — follows the host's stream
//!     (`knomosis-event-stream`, `docs/abi.md` §11).
//!   * [`config`] — CLI flag parsing for the binary.
//!
//! ## Storage layout
//!
//! ```text
//! key                                | content                         | format
//! -----------------------------------+---------------------------------+----------------
//! "b/" + actor(8BE) + resource(8BE)  | balance                         | 32-byte BE
//! "u/" + actor(8BE)                  | remaining action budget         | 32-byte BE
//! "r/", "p/"                         | rooms and proposals             | see [`room_view`]
//! "s/", "w/", "o/"                   | swap pool, rounds and orders    | see [`swap_view`]
//! "j/", "l/", "t/", "d/", "v/", "m/" | jury pools, deals and ballots   | see [`deal_view`]
//! "e/" + seq(8BE)                    | the entry's events              | see [`event_log`]
//! "c/cursor"                         | last successfully-processed seq | 8-byte BE u64
//! "c/identifier"                     | indexer identifier string       | UTF-8 text
//! ```
//!
//! The prefixes use distinct leading bytes so a `scan(b"b/")` enumerates
//! all balances without touching the cursor or the budget view.
//!
//! ## Idempotent restart
//!
//! On startup the indexer reads the `c/cursor` key and subscribes from
//! there, so the host sends every final entry after it.
//!
//! ## Event dispatch
//!
//! The indexer dispatches on `Event.tag` to six views: balances,
//! budgets, accounts, rooms, swap rounds and deals.  A gas pool has no view of its own: its balance is its
//! ledger cell, like any other actor's.
//!
//! **Balance view (tags 0/8/9/10):**
//!
//!   * `balanceChanged(r, a, _, newV)` (tag 0) → set
//!     `balance[(a, r)] = newV`.
//!   * `depositCredited(r, a, amount, _)` (tag 10) → increment
//!     `balance[(a, r)] += amount`.
//!   * `withdrawalRequested(r, a, amount, _, _)` (tag 9) →
//!     decrement `balance[(a, r)] -= amount`.
//!   * `rewardIssued(r, a, amount)` (tag 8) → increment
//!     `balance[(a, r)] += amount`.
//!
//! **Budget view (tags 16/17/20):** see [`budget_view`].
//!
//! **Accounts (tags 1/2/3):** see [`account`].
//!
//! **Rooms (tags 25 to 30):** see [`room_view`].
//!
//! **Swap rounds (tags 33 and 34):** see [`swap_view`].
//!
//! **Deals (tags 35 to 42, and 30 where a room opens one):** see
//! [`deal_view`].
//!
//! Every other tag is a no-op.
//!
//! **Mathematical contract.**  After processing every event in
//! the log, the indexer's balance view MUST equal `knomosis-host`'s
//! `getBalance(actor, resource)` for every (actor, resource) pair,
//! and its budget view the kernel's budget for every actor.
//! This invariant is the load-bearing correctness property of the
//! indexer; it is checked by the `--verify-against-knomosis` flag
//! (deferred Lean-side work; the indexer carries the flag in its
//! CLI now so the deployment integration lands without a flag
//! change later).
//!
//! ## Why mathematical soundness matters
//!
//! The indexer is a **derived view**, not part of the kernel TCB.
//! Bugs here produce wrong query answers but cannot violate kernel
//! invariants.  However, deployment-facing components (operator
//! dashboards, billing systems, regulators) consume the indexer's
//! balance view; an off-by-one or stale-snapshot bug propagates
//! to user-visible numbers.  The full property-test suite + the
//! per-event dispatch table contract above pin the math.
//!
//! ## Security posture
//!
//!   * `unsafe_code = "forbid"`.  Pure-Rust orchestration.
//!   * Every error path returns a typed enum; no `panic!` on
//!     attacker-supplied bytes.
//!   * Frames of the event stream are bounded in length before they are
//!     read.
//!   * Database is opened read-write but the wire-format authority
//!     (knomosis-host) is the only writer to the canonical log.
//!   * Arithmetic is checked: an overflow or underflow rejects the
//!     batch with a typed error and leaves every cell unchanged.

#![doc(html_root_url = "https://docs.rs/knomosis-indexer/0.2.0")]

pub mod account;
pub mod balance;
pub mod budget_view;
pub mod config;
pub mod cursor;
pub mod daemon;
pub mod deal;
pub mod deal_view;
pub mod decoder;
pub mod event;
pub mod event_log;
pub mod indexer;
pub mod room;
pub mod room_view;
pub mod swap;
pub mod swap_view;

/// Crate name, mirrored from `Cargo.toml`.
pub const CRATE_NAME: &str = "knomosis-indexer";

/// The crate's published version (auto-populated by `cargo` from
/// `Cargo.toml`).
pub const VERSION: &str = env!("CARGO_PKG_VERSION");

/// The implementation identifier this indexer publishes through
/// startup diagnostics and the storage's `c/identifier` cell.
/// Bumped if the storage layout changes incompatibly.
pub const INDEXER_IDENTIFIER: &str = "knomosis-indexer/v4";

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
        assert_eq!(INDEXER_IDENTIFIER, "knomosis-indexer/v4");
    }

    /// Version constant non-empty (auto-populated by cargo).
    #[test]
    fn version_constant_non_empty() {
        #[allow(clippy::const_is_empty)]
        let v: &str = VERSION;
        assert!(v.chars().next().is_some_and(|c| c.is_ascii_digit()));
    }
}
