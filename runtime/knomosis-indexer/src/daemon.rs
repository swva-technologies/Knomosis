// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Following the host's event stream into the index.

use knomosis_event_stream::{EventStream, Frame, StreamError};
use knomosis_storage::sqlite::SqliteStorage;

use crate::decoder::decode_event;
use crate::indexer::{Indexer, IndexerError};

/// Why the indexer stopped following a stream.
#[derive(Debug, thiserror::Error)]
pub enum FollowError {
    /// The stream ended.  Another one goes on from the cursor.
    #[error(transparent)]
    Stream(#[from] StreamError),
    /// An entry could not be applied.
    #[error(transparent)]
    Indexer(#[from] IndexerError),
}

/// Apply the entries of a stream of final entries, each in its own
/// transaction, until the stream ends or an entry is refused.
pub fn follow(indexer: &mut Indexer<'_, SqliteStorage>, stream: &mut EventStream) -> FollowError {
    loop {
        if let Err(e) = take_frame(indexer, stream) {
            return e;
        }
    }
}

fn take_frame(
    indexer: &mut Indexer<'_, SqliteStorage>,
    stream: &mut EventStream,
) -> Result<(), FollowError> {
    match stream.next_frame()? {
        Frame::Entry { seq, events } => {
            let events = events
                .iter()
                .map(|event| decode_event(event))
                .collect::<Result<Vec<_>, _>>()
                .map_err(|source| IndexerError::Decode { seq, source })?;
            Ok(indexer.apply_batch(seq, &events)?)
        }
        Frame::Final { seq } if seq < indexer.cursor() => {
            tracing::warn!(
                r#final = seq,
                cursor = indexer.cursor(),
                "the host has less final history than the index; waiting for it"
            );
            Ok(())
        }
        Frame::Final { .. } => Ok(()),
        // Only a live stream goes back.
        Frame::Back { .. } => Err(StreamError::Protocol("a final entry taken back").into()),
        Frame::Turn { .. } | Frame::Withdrawal { .. } | Frame::Outlook { .. } => {
            Err(StreamError::Protocol("not for final entries").into())
        }
    }
}
