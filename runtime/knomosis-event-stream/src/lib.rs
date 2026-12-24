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

/// The one message of a client.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Opening {
    /// Send me the events.
    Subscribe(Subscribe),
    /// Which call has L1 pay the withdrawal `id`?  The host answers with a
    /// [`Frame::Withdrawal`] and closes the connection.
    Withdrawal {
        /// The withdrawal's number.
        id: u64,
    },
}

impl Opening {
    /// Its bytes: a scope or 2, and the number, big-endian.
    #[must_use]
    pub fn bytes(self) -> [u8; 9] {
        let (kind, number) = match self {
            Self::Subscribe(Subscribe { scope, from }) => (scope as u8, from),
            Self::Withdrawal { id } => (2, id),
        };
        let mut out = [0; 9];
        out[0] = kind;
        out[1..].copy_from_slice(&number.to_be_bytes());
        out
    }

    /// Read a client's message.
    ///
    /// # Errors
    ///
    /// The client is gone, or its first byte is none of the three.
    pub fn read(from: &mut impl Read) -> Result<Self, StreamError> {
        let mut kind = [0; 1];
        from.read_exact(&mut kind)?;
        let mut number = [0; 8];
        let opening = match kind {
            [0] => |from| {
                Self::Subscribe(Subscribe {
                    scope: Scope::Live,
                    from,
                })
            },
            [1] => |from| {
                Self::Subscribe(Subscribe {
                    scope: Scope::Final,
                    from,
                })
            },
            [2] => |id| Self::Withdrawal { id },
            _ => return Err(StreamError::Protocol("unknown opening")),
        };
        from.read_exact(&mut number)?;
        Ok(opening(u64::from_be_bytes(number)))
    }
}

/// What a subscriber says.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Subscribe {
    /// What it wants to see.
    pub scope: Scope,
    /// The sequence number it has read up to; 0 for nothing.  A live stream
    /// starts at the final mark if this is past it, because the entries after
    /// the mark may have changed.
    pub from: u64,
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
    /// The answer about a withdrawal.
    Withdrawal {
        /// The withdrawal's number.
        id: u64,
        /// The call that has L1 pay it; empty while no settled period has it.
        call: Vec<u8>,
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
    /// number, the turn or the withdrawal, and what the kind has besides.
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
            Self::Withdrawal { id, call } => (4, id, call.clone()),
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
            (4, call) => Ok(Self::Withdrawal {
                id: seq,
                call: call.to_vec(),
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
        Self::open(host, Opening::Subscribe(subscribe))
    }

    fn open(host: SocketAddr, opening: Opening) -> std::io::Result<Self> {
        let mut stream = TcpStream::connect_timeout(&host, SILENCE)?;
        stream.set_read_timeout(Some(SILENCE))?;
        stream.set_write_timeout(Some(SILENCE))?;
        stream.write_all(&opening.bytes())?;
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

/// Ask the host's event listener for the call of `withdrawWithProof` that has
/// L1 pay the withdrawal `id`; `None` while no settled period has it.
///
/// # Errors
///
/// The host cannot be reached, or does not know.
pub fn withdrawal_call(host: SocketAddr, id: u64) -> Result<Option<Vec<u8>>, StreamError> {
    match EventStream::open(host, Opening::Withdrawal { id })?.next_frame()? {
        Frame::Withdrawal { id: of, call } if of == id => {
            Ok(Some(call).filter(|call| !call.is_empty()))
        }
        _ => Err(StreamError::Protocol("another answer")),
    }
}

#[cfg(test)]
mod tests {
    use super::{Frame, Opening, Scope, StreamError, Subscribe, MAX_FRAME_BYTES};

    /// Every message reads back, and its bytes are those of `docs/abi.md`
    /// §11.
    #[test]
    fn messages_read_back() {
        let from = 0x0102;
        let subscribe = |scope| Opening::Subscribe(Subscribe { scope, from });
        for (byte, opening) in (0..).zip([
            subscribe(Scope::Live),
            subscribe(Scope::Final),
            Opening::Withdrawal { id: from },
        ]) {
            assert_eq!(opening.bytes(), [byte, 0, 0, 0, 0, 0, 0, 1, 2]);
            assert_eq!(Opening::read(&mut &opening.bytes()[..]).unwrap(), opening);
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
            (
                Frame::Withdrawal {
                    id: 7,
                    call: vec![5, 6],
                },
                &[0, 0, 0, 11, 4, 0, 0, 0, 0, 0, 0, 0, 7, 5, 6],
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
            Opening::read(&mut &[3; 9][..]),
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
