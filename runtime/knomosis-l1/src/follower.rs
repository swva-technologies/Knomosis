// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The loop that keeps the kernel's log a copy of what L1 has: the entries
//! of a turn when it opens, and what its holder posted when that is known.

use std::collections::BTreeMap;
use std::convert::Infallible;
use std::os::unix::net::UnixStream;
use std::path::Path;
use std::time::Duration;

use knomosis_kernel_process::wire::{
    read_reply, write_request, FollowRequest, Followed, PostedSlots, SettleRequest, Status,
    WireError, SLOT_BYTES,
};

use crate::inbox::{
    follow_request, Entry, Inbox, Posting, CLOSING_BLOCKS, SEGMENT_SLOTS, TURN_BLOCKS, TURN_SLOTS,
};
use crate::poster::Poster;
use crate::rpc::{Beacon, L1Error};

/// How long to wait before asking L1 again: one of its slots.
pub const POLL: Duration = Duration::from_secs(12);

/// How many seconds the kernel takes actions into the open turn after it was
/// last told of it.  It outlives a few polls that fail, and ends the turn if
/// L1 stays away, since the entries of the next one are not known then.
const LEASE: u32 = 60;

/// Why a session ended.
#[derive(Debug, thiserror::Error)]
pub enum FollowError {
    /// L1 gave no usable answer.
    #[error(transparent)]
    L1(#[from] L1Error),
    /// The host is not there, or stopped answering.
    #[error("the host does not answer: {0}")]
    Host(#[from] WireError),
    /// The kernel did not take the turn.
    #[error("the kernel refused turn {turn} ({status:?}): {text}")]
    Refused {
        /// The turn.
        turn: u64,
        /// The reply's status.
        status: Status,
        /// The reply's text.
        text: String,
    },
}

impl From<std::io::Error> for FollowError {
    fn from(e: std::io::Error) -> Self {
        Self::Host(e.into())
    }
}

/// An L1 node, as the follower uses it.
#[derive(Clone, Debug)]
pub struct Source {
    /// The inbox, over the node's JSON-RPC.
    pub inbox: Inbox,
    /// Where blobs come from.
    pub beacon: Beacon,
}

/// What L1 has of a turn, without what is in the blobs.
#[derive(Debug, Eq, PartialEq)]
struct Seen {
    entries: Vec<Entry>,
    /// The posting, and the block it is in.
    posting: Option<(u64, Posting)>,
    /// Whether it is too late for a posting.
    closed: bool,
}

impl Source {
    /// What L1 has of a turn that is open or over at the block `head`.
    fn seen(&self, turn: u64, head: u64) -> Result<Seen, L1Error> {
        Ok(Seen {
            entries: self.inbox.entries(turn)?,
            posting: self.inbox.posting(turn, head)?,
            closed: turn * TURN_BLOCKS + CLOSING_BLOCKS <= head,
        })
    }

    /// The request that has the ledger follow a turn.  It speaks of the
    /// whole turn once nothing can be added to it, and before that only of
    /// its entries, for the holder may have run more than L1 shows.
    fn request(&self, turn: u64, lease: u32, seen: &Seen) -> Result<FollowRequest, L1Error> {
        let mut request = follow_request(turn, lease, seen.entries.clone())?;
        if let Some((block, posting)) = &seen.posting {
            if posting.first != request.stop {
                return Err(L1Error::Answer("every entry before a posting"));
            }
            let root = self.inbox.beacon_root(*block)?;
            let mut elements = Vec::new();
            for hash in &posting.blobs {
                elements.extend_from_slice(self.beacon.blob(&root, hash)?.blob());
            }
            let slots = posting.segments.saturating_mul(SEGMENT_SLOTS) as usize;
            // The rest of the last blob is no part of the turn.
            elements.truncate(slots.saturating_mul(SLOT_BYTES));
            request.posted = Some(PostedSlots {
                first: posting.first,
                elements,
            });
        }
        if seen.closed || seen.posting.is_some() {
            request.stop = TURN_SLOTS;
        }
        Ok(request)
    }
}

/// Have the kernel behind the host's `--l1-socket` follow L1, for ever, and
/// post what it takes for the `poster`'s seat.  Whatever fails is tried
/// again after `poll`.
pub fn follow(source: &Source, socket: &Path, poll: Duration, mut poster: Option<Poster>) -> ! {
    loop {
        let Err(error) = session(source, socket, poll, poster.as_mut());
        tracing::warn!(%error, "not following L1; trying again");
        std::thread::sleep(poll);
    }
}

/// Tell the kernel something about a turn, and hear where its log stands.
fn tell(host: &mut UnixStream, turn: u64, payload: &[u8]) -> Result<Followed, FollowError> {
    write_request(host, payload)?;
    let reply = read_reply(host)?;
    if reply.status != Status::Ok {
        return Err(FollowError::Refused {
            turn,
            status: reply.status,
            text: reply.text,
        });
    }
    Ok(Followed::parse(&reply.text)?)
}

/// The first turn of which L1 may still have something else, when it has
/// finalised this block.
fn settled_before(finalised: u64) -> u64 {
    finalised.saturating_sub(CLOSING_BLOCKS - TURN_BLOCKS) / TURN_BLOCKS
}

/// Follow L1 over one connection until something fails.
///
/// Each round reads every turn that is not settled, because its posting may
/// have come or L1 may have changed its mind, and tells the kernel what it
/// was not told yet.
fn session(
    source: &Source,
    socket: &Path,
    poll: Duration,
    mut poster: Option<&mut Poster>,
) -> Result<Infallible, FollowError> {
    let inbox = &source.inbox;
    let mut host = UnixStream::connect(socket)?;
    let mut log = tell(&mut host, 0, &SettleRequest { turn: 0 }.payload())?;
    // What the kernel knows of each turn.
    let mut told: BTreeMap<u64, Seen> = BTreeMap::new();
    let mut turn = log.settled;
    loop {
        // What is read after this is no older than what is final here.
        let settled = settled_before(inbox.finalised()?);
        let head = inbox.head()?;
        let open = head / TURN_BLOCKS;
        if turn <= open {
            let seen = source.seen(turn, head)?;
            // Only the holder of a turn can bring an action into it.
            let ours = match &poster {
                Some(poster) if turn == open => poster.holds(inbox, turn)?,
                _ => false,
            };
            let news = told.get(&turn) != Some(&seen);
            // The open turn is told each time, to renew the lease.
            if news || turn == open {
                let lease = if ours { LEASE } else { 0 };
                let request = source.request(turn, lease, &seen)?;
                log = tell(&mut host, turn, &request.payload())?;
                // A kernel that has started again may want an earlier turn.
                told.split_off(&log.next);
                if turn < log.next {
                    told.insert(turn, seen);
                }
                if news {
                    let Followed { next, entries, .. } = log;
                    tracing::info!(turn, open, next, entries, "followed L1");
                }
            }
            if log.next <= turn {
                turn = log.next;
                continue;
            }
            if turn < settled {
                log = tell(&mut host, turn, &SettleRequest { turn: turn + 1 }.payload())?;
                told.remove(&turn);
            }
        }
        if turn < open {
            turn += 1;
            continue;
        }
        if turn == open {
            if let Some(poster) = &mut poster {
                if let Err(error) = poster.tend(inbox, &mut host, head) {
                    tracing::warn!(%error, "nothing sent to L1; trying again");
                }
            }
        }
        std::thread::sleep(poll);
        turn = log.settled;
    }
}
