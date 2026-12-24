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
//! ([`follower`]).  The kernel takes signed actions into the newest turn
//! behind them.
//!
//! It keeps nothing: the kernel says which turn it wants next.  What it
//! trusts is the node it asks, which should be the operator's own.

pub mod inbox;
pub mod rpc;

#[cfg(unix)]
pub mod follower;
