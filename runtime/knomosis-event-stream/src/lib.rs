// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The event stream of `knomosis-host` (`docs/abi.md` §11): its frames, and
//! the client that reads them.
//!
//! A sequence number is one more than an entry's position on L1's list, so
//! "up to `seq`" and "every position before `seq`" say the same.  A
//! subscriber names the number it has read up to.  It gets the entries after
//! it, each with all of its events, and two marks:
//!
//! - [`Frame::Final`]: everything up to this number has been sent and is
//!   final.
//! - [`Frame::Back`]: forget everything after this number.  What replaces it
//!   follows.  It is never before the last final mark.
//!
//! A live stream also says what an action costs in the open turn
//! ([`Frame::Turn`]), for those who sign one.

use std::io::{BufReader, Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::time::Duration;

/// The longest frame: far more than one entry's events, which come from an
/// action of at most 2 KB.
pub const MAX_FRAME_BYTES: usize = 1024 * 1024;

/// How long the host lets a stream be silent.  With nothing to say it sends
/// the last final mark again.
pub const HEARTBEAT: Duration = Duration::from_secs(5);

/// How long a client waits for a frame before it gives the connection up.
const SILENCE: Duration = Duration::from_secs(20);

/// What a subscriber wants to see.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Scope {
    /// Every entry as soon as it has run.
    Live,
    /// Each entry once it is final, so that nothing is ever taken back.
    Final,
}

/// The one message of a subscriber.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Subscribe {
    /// What it wants to see.
    pub scope: Scope,
    /// The sequence number it has read up to; 0 for nothing.  A live stream
    /// starts at the final mark if this is past it, because the entries after
    /// the mark may have changed.
    pub from: u64,
}

impl Subscribe {
    /// Its bytes: the scope and the number, big-endian.
    #[must_use]
    pub fn bytes(self) -> [u8; 9] {
        let mut out = [0; 9];
        out[0] = self.scope as u8;
        out[1..].copy_from_slice(&self.from.to_be_bytes());
        out
    }

    /// Read a subscription.
    ///
    /// # Errors
    ///
    /// The subscriber is gone, or its first byte is no scope.
    pub fn read(from: &mut impl Read) -> Result<Self, StreamError> {
        let mut scope = [0; 1];
        from.read_exact(&mut scope)?;
        let scope = match scope {
            [0] => Scope::Live,
            [1] => Scope::Final,
            _ => return Err(StreamError::Protocol("unknown scope")),
        };
        let mut seq = [0; 8];
        from.read_exact(&mut seq)?;
        Ok(Self {
            scope,
            from: u64::from_be_bytes(seq),
        })
    }
}

/// A frame of the stream.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Frame {
    /// A log entry's events, in the order the kernel gives them.
    Entry {
        /// The entry's sequence number.
        seq: u64,
        /// The CBE bytes of its events.
        events: Vec<Vec<u8>>,
    },
    /// Everything up to `seq` has been sent and is final.
    Final {
        /// The mark.
        seq: u64,
    },
    /// Forget everything after `seq`.
    Back {
        /// The mark.
        seq: u64,
    },
    /// A turn is open.
    Turn {
        /// The turn.
        turn: u64,
        /// What an action costs its signer if its posting holds nothing else,
        /// in budget units; 0 if nobody can post in the turn.
        charge: u64,
    },
}

/// Why a stream ended.
#[derive(Debug, thiserror::Error)]
pub enum StreamError {
    /// The other end is gone, or silent.
    #[error(transparent)]
    Io(#[from] std::io::Error),
    /// The other end sent something else.
    #[error("not a frame of the event stream: {0}")]
    Protocol(&'static str),
}

/// A list of events as one byte string: each behind its 4-byte big-endian
/// length.
#[must_use]
pub fn join_events(events: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for event in events {
        // An event is shorter than a frame.
        out.extend_from_slice(&u32::try_from(event.len()).unwrap_or(u32::MAX).to_be_bytes());
        out.extend_from_slice(event);
    }
    out
}

/// The events that [`join_events`] joined; `None` if they are not whole.
#[must_use]
pub fn split_events(mut bytes: &[u8]) -> Option<Vec<Vec<u8>>> {
    let mut events = Vec::new();
    while !bytes.is_empty() {
        let (length, rest) = bytes.split_first_chunk::<4>()?;
        let length = usize::try_from(u32::from_be_bytes(*length)).ok()?;
        let (event, rest) = rest.split_at_checked(length)?;
        events.push(event.to_vec());
        bytes = rest;
    }
    Some(events)
}

impl Frame {
    /// Send the frame: the 4-byte length of the rest, the kind, the sequence
    /// number or the turn, and an entry's events or the turn's charge.
    ///
    /// # Errors
    ///
    /// The other end is gone.
    pub fn write(&self, to: &mut impl Write) -> std::io::Result<()> {
        let (kind, number, rest) = match self {
            Self::Entry { seq, events } => (0, seq, join_events(events)),
            Self::Final { seq } => (1, seq, Vec::new()),
            Self::Back { seq } => (2, seq, Vec::new()),
            Self::Turn { turn, charge } => (3, turn, charge.to_be_bytes().to_vec()),
        };
        let length = 9 + rest.len();
        if length > MAX_FRAME_BYTES {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                "frame too long",
            ));
        }
        let mut frame = Vec::with_capacity(4 + length);
        // Checked above.
        frame.extend_from_slice(&u32::try_from(length).unwrap_or(u32::MAX).to_be_bytes());
        frame.push(kind);
        frame.extend_from_slice(&number.to_be_bytes());
        frame.extend_from_slice(&rest);
        to.write_all(&frame)
    }

    /// Read the next frame.
    ///
    /// # Errors
    ///
    /// See [`StreamError`].
    pub fn read(from: &mut impl Read) -> Result<Self, StreamError> {
        let mut length = [0; 4];
        from.read_exact(&mut length)?;
        let length = u32::from_be_bytes(length) as usize;
        if !(9..=MAX_FRAME_BYTES).contains(&length) {
            return Err(StreamError::Protocol("impossible length"));
        }
        let mut frame = vec![0; length];
        from.read_exact(&mut frame)?;
        let Some((&[kind, ref number @ ..], rest)) = frame.split_first_chunk::<9>() else {
            unreachable!("the length is at least 9");
        };
        let seq = u64::from_be_bytes(*number);
        match (kind, rest) {
            (0, events) => Ok(Self::Entry {
                seq,
                events: split_events(events).ok_or(StreamError::Protocol("cut event"))?,
            }),
            (1, []) => Ok(Self::Final { seq }),
            (2, []) => Ok(Self::Back { seq }),
            (3, charge) => Ok(Self::Turn {
                turn: seq,
                charge: u64::from_be_bytes(
                    charge
                        .try_into()
                        .map_err(|_| StreamError::Protocol("cut turn"))?,
                ),
            }),
            _ => Err(StreamError::Protocol("unknown kind")),
        }
    }
}

/// A subscriber's connection.
#[derive(Debug)]
pub struct EventStream(BufReader<TcpStream>);

impl EventStream {
    /// Connect to the host's event listener and subscribe.
    ///
    /// # Errors
    ///
    /// The host cannot be reached.
    pub fn connect(host: SocketAddr, subscribe: Subscribe) -> std::io::Result<Self> {
        let mut stream = TcpStream::connect_timeout(&host, SILENCE)?;
        stream.set_read_timeout(Some(SILENCE))?;
        stream.set_write_timeout(Some(SILENCE))?;
        stream.write_all(&subscribe.bytes())?;
        Ok(Self(BufReader::new(stream)))
    }

    /// Wait for the next frame.
    ///
    /// # Errors
    ///
    /// The stream ended, or nothing came for so long that it must have; see
    /// [`StreamError`].  The connection is of no more use.
    pub fn next_frame(&mut self) -> Result<Frame, StreamError> {
        Frame::read(&mut self.0)
    }
}

#[cfg(test)]
mod tests {
    use super::{Frame, Scope, StreamError, Subscribe, MAX_FRAME_BYTES};

    /// Every message reads back, and its bytes are those of `docs/abi.md`
    /// §11.
    #[test]
    fn messages_read_back() {
        for (scope, byte) in [(Scope::Live, 0), (Scope::Final, 1)] {
            let subscribe = Subscribe {
                scope,
                from: 0x0102,
            };
            assert_eq!(subscribe.bytes(), [byte, 0, 0, 0, 0, 0, 0, 1, 2]);
            assert_eq!(
                Subscribe::read(&mut &subscribe.bytes()[..]).unwrap(),
                subscribe
            );
        }
        for (frame, bytes) in [
            (
                Frame::Entry {
                    seq: 7,
                    events: vec![vec![1, 2], Vec::new()],
                },
                &[
                    0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 2, 1, 2, 0, 0, 0, 0,
                ][..],
            ),
            (
                Frame::Final { seq: 7 },
                &[0, 0, 0, 9, 1, 0, 0, 0, 0, 0, 0, 0, 7],
            ),
            (
                Frame::Back { seq: 7 },
                &[0, 0, 0, 9, 2, 0, 0, 0, 0, 0, 0, 0, 7],
            ),
            (
                Frame::Turn { turn: 7, charge: 9 },
                &[
                    0, 0, 0, 17, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 9,
                ],
            ),
        ] {
            let mut written = Vec::new();
            frame.write(&mut written).unwrap();
            assert_eq!(written, bytes);
            assert_eq!(Frame::read(&mut &written[..]).unwrap(), frame);
        }
    }

    /// Everything else is refused, a long frame before it is read or sent.
    #[test]
    fn other_bytes_are_refused() {
        assert!(matches!(
            Subscribe::read(&mut &[2; 9][..]),
            Err(StreamError::Protocol(_))
        ));
        let too_long = u32::try_from(MAX_FRAME_BYTES + 1).unwrap().to_be_bytes();
        for frame in [
            &too_long[..],
            &[0, 0, 0, 8],
            &[0, 0, 0, 9, 3, 0, 0, 0, 0, 0, 0, 0, 7],
            &[0, 0, 0, 10, 1, 0, 0, 0, 0, 0, 0, 0, 7, 0],
            &[0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 1],
        ] {
            assert!(matches!(
                Frame::read(&mut &frame[..]),
                Err(StreamError::Protocol(_))
            ));
        }
        let long = Frame::Entry {
            seq: 1,
            events: vec![vec![0; MAX_FRAME_BYTES]],
        };
        assert!(long.write(&mut Vec::new()).is_err());
    }
}
