// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The loop that keeps the kernel at L1's newest turn.

use std::convert::Infallible;
use std::os::unix::net::UnixStream;
use std::path::Path;
use std::time::Duration;

use knomosis_kernel_process::wire::{read_reply, write_request, Followed, Status, WireError};

use crate::inbox::{follow_request, Inbox, TURN_BLOCKS};
use crate::poster::Poster;
use crate::rpc::L1Error;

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

/// Have the kernel behind the host's `--l1-socket` follow the inbox, for
/// ever, and post what it takes for the `poster`'s seat.  Whatever fails is
/// tried again after `poll`.
pub fn follow(inbox: &Inbox, socket: &Path, poll: Duration, mut poster: Option<Poster>) -> ! {
    loop {
        let Err(error) = session(inbox, socket, poll, poster.as_mut());
        tracing::warn!(%error, "not following L1; trying again");
        std::thread::sleep(poll);
    }
}

/// Follow the inbox over one connection until something fails.
fn session(
    inbox: &Inbox,
    socket: &Path,
    poll: Duration,
    mut poster: Option<&mut Poster>,
) -> Result<Infallible, FollowError> {
    let mut host = UnixStream::connect(socket)?;
    // The kernel does nothing with a turn past the one it wants, and says
    // which that is.
    let mut wanted = u64::MAX;
    loop {
        let head = inbox.head()?;
        let open = head / TURN_BLOCKS;
        let turn = wanted.min(open);
        // Only the holder of a turn can bring an action into it.
        let ours = match &poster {
            Some(poster) => poster.holds(inbox, turn)?,
            None => false,
        };
        let lease = if ours { LEASE } else { 0 };
        let request = follow_request(turn, lease, inbox.entries(turn)?)?;
        write_request(&mut host, &request.payload())?;
        let reply = read_reply(&mut host)?;
        if reply.status != Status::Ok {
            return Err(FollowError::Refused {
                turn,
                status: reply.status,
                text: reply.text,
            });
        }
        let followed = Followed::parse(&reply.text)?;
        if wanted != followed.next {
            wanted = followed.next;
            tracing::info!(
                turn,
                wanted,
                open,
                entries = followed.entries,
                "followed L1"
            );
        }
        if wanted > open {
            if let Some(poster) = &mut poster {
                if let Err(error) = poster.tend(inbox, &mut host, head) {
                    tracing::warn!(%error, "nothing sent to L1; trying again");
                }
            }
            std::thread::sleep(poll);
        }
    }
}
