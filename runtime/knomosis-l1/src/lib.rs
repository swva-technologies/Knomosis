// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `knomosis-l1` tells the ledger what L1's inbox has of each turn.
//!
//! L1 records an entry at least 64 blocks before the turn it runs in opens,
//! so once a turn has opened its entries are known and stay.  This program
//! reads them from the logs of `KnomosisInbox` ([`inbox`]) over an Ethereum
//! node's JSON-RPC ([`rpc`]) and has the kernel follow them, turn by turn
//! ([`follower`]).
//!
//! With the key of a sequencer's seat it has the kernel take signed actions
//! into the turns that the seat holds, behind their entries, and posts them
//! to L1 when a turn is over ([`poster`]).  Without one the node only
//! follows, because an action that it took could not reach L1.
//!
//! Other nodes run its actions before L1 has them.  Each is promised its slots
//! as soon as it has run, which is signed and kept on disk ([`promises`]),
//! and `knomosis-host` hands it to whoever asks.  In a turn that another seat
//! holds, this program asks that seat's node (`feed`).
//!
//! If asked to, it also relays: signed actions that no holder has run within a
//! turn go to L1 in a batch of their own, for which the key needs no seat
//! (`relayer`).
//!
//! As a process of its own it judges what others claim of the ledger's roots
//! ([`claims`]) by what the kernel has, and burns the bond of whoever claims a
//! false one ([`watcher`]).  [`refutation`] puts together what L1 has to be
//! shown for that.
//!
//! Another process of its own can buy withdrawals, whose owners then need not
//! wait until L1 has settled the claims ([`buyer`]).
//!
//! [`exit`] tells whoever has something on the ledger how to get it from a chain
//! that is closed for good.
//!
//! [`check`] looks at all of this once and says what an operator should see to.
//!
//! The promises are all it has to keep: the kernel says which turn it wants
//! next, and L1 what is posted.  It can also keep the blobs that it reads and
//! give them to nodes that come after beacon nodes have dropped them
//! ([`blobs`]).  What it trusts is the L1 node it asks, which should
//! be the operator's own.

mod abi;
pub mod blobs;
#[cfg(unix)]
pub mod buyer;
#[cfg(unix)]
pub mod check;
pub mod claims;
#[cfg(unix)]
pub mod exit;
mod header;
pub mod inbox;
pub mod rpc;
pub mod transaction;

#[cfg(unix)]
mod feed;
#[cfg(unix)]
pub mod follower;
#[cfg(unix)]
pub mod poster;
#[cfg(unix)]
pub mod promises;
pub mod refutation;
#[cfg(unix)]
mod relayer;
pub mod sender;
pub mod terms;
#[cfg(unix)]
pub mod watcher;
