// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The frames of `docs/abi.md` §8.2.
//!
//! They run between a client and `knomosis serve`, and from the program that
//! follows L1 through `knomosis-host` to it.

use std::io::{Read, Write};

/// The longest request frame the kernel reads (Lean `maxRequestBytes`).
pub const MAX_REQUEST_BYTES: usize = 512 * 1024;

/// The longest reply a client accepts: more than a full turn's blobs in hex.
pub const MAX_REPLY_BYTES: usize = 1024 * 1024;

/// What a request came to.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Status {
    /// The action is accepted and logged, or the question answered.
    Ok,
    /// The action is not admissible, or the question has no answer.
    Refused,
    /// The request, or the action in it, does not decode.
    Malformed,
    /// No action can be placed now, whatever it says: no turn is open, or
    /// the open one is full.
    Busy,
}

impl Status {
    /// Every status, at its byte.
    const ALL: [Self; 4] = [Self::Ok, Self::Refused, Self::Malformed, Self::Busy];
}

/// The kernel's reply: a status, and the answer or the reason.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Reply {
    /// What the request came to.
    pub status: Status,
    /// The answer, or the reason there is none.
    pub text: String,
}

/// Why there is no reply.
#[derive(Debug, thiserror::Error)]
pub enum WireError {
    /// The other end closed, or could not be reached.
    #[error(transparent)]
    Io(#[from] std::io::Error),
    /// The other end sent bytes that are not a reply.
    #[error("not a reply: {0}")]
    Protocol(&'static str),
}

/// An entry of L1's inbox in the turn it runs in.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InboxEntry {
    /// Its first slot.
    pub slot: u32,
    /// The account it acts for.
    pub account: u64,
    /// The action in its short form, or whatever else the caller queued.
    pub action: Vec<u8>,
}

/// What the holder of a turn posted in it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PostedSlots {
    /// The first slot.
    pub first: u32,
    /// The slots' field elements, as the blobs have them, from the start of
    /// the first blob on: [`SLOT_BYTES`] for each slot.
    pub elements: Vec<u8>,
}

/// The bytes of a slot's four field elements.
pub const SLOT_BYTES: usize = 4 * 32;

/// What L1 has of a turn, for the log to follow.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FollowRequest {
    /// The turn.
    pub turn: u64,
    /// The first slot this says nothing about.
    pub stop: u32,
    /// How many seconds more actions may be submitted behind it.
    pub lease: u32,
    /// The entries before `stop`, in the order of their slots.
    pub entries: Vec<InboxEntry>,
    /// What was posted behind them.
    pub posted: Option<PostedSlots>,
}

impl FollowRequest {
    /// The kind of request that a payload begins with.
    pub const KIND: u8 = 2;

    /// The request frame's payload.
    #[must_use]
    pub fn payload(&self) -> Vec<u8> {
        let mut out = vec![Self::KIND];
        out.extend_from_slice(&self.turn.to_be_bytes());
        out.extend_from_slice(&self.stop.to_be_bytes());
        out.extend_from_slice(&self.lease.to_be_bytes());
        for entry in &self.entries {
            // An action L1 takes is at most 17 slots long.
            let length = u32::try_from(entry.action.len()).unwrap_or(u32::MAX);
            out.push(1);
            out.extend_from_slice(&u64::from(entry.slot).to_be_bytes());
            out.extend_from_slice(&entry.account.to_be_bytes());
            out.extend_from_slice(&length.to_be_bytes());
            out.extend_from_slice(&entry.action);
        }
        if let Some(posted) = &self.posted {
            // A turn has 3,272 slots.
            let slots = u32::try_from(posted.elements.len() / SLOT_BYTES).unwrap_or(u32::MAX);
            out.push(0);
            out.extend_from_slice(&u64::from(posted.first).to_be_bytes());
            out.extend_from_slice(&slots.to_be_bytes());
            out.extend_from_slice(&posted.elements);
        }
        out
    }
}

/// The word that L1 has finalised what it has of every turn before this one,
/// so that the log never drops an entry of them again.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SettleRequest {
    /// The first turn that may still change.  Turn 0 only asks where the log
    /// stands.
    pub turn: u64,
}

impl SettleRequest {
    /// The kind of request that a payload begins with.
    pub const KIND: u8 = 4;

    /// The request frame's payload.
    #[must_use]
    pub fn payload(&self) -> Vec<u8> {
        let mut out = vec![Self::KIND];
        out.extend_from_slice(&self.turn.to_be_bytes());
        out
    }
}

/// The question what the holder of a turn posts.  The answer's text is the
/// field elements of its blobs, in hex, without the zeros at the end of the
/// last one.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PostingRequest {
    /// The turn, which takes no more actions.
    pub turn: u64,
    /// The holder's first slot: the one after the entries of the inbox.
    pub first: u32,
}

impl PostingRequest {
    /// The kind of request that a payload begins with.
    pub const KIND: u8 = 3;

    /// The request frame's payload.
    #[must_use]
    pub fn payload(&self) -> Vec<u8> {
        let mut out = vec![Self::KIND];
        out.extend_from_slice(&self.turn.to_be_bytes());
        out.extend_from_slice(&self.first.to_be_bytes());
        out
    }
}

/// The kernel's answer to a [`FollowRequest`] or a [`SettleRequest`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Followed {
    /// The turn the kernel wants next.  It is earlier than the one after
    /// the turn sent if the log does not reach that far.
    pub next: u64,
    /// The first turn that is not settled.  Following an earlier one does
    /// nothing.
    pub settled: u64,
    /// How many entries the log has.
    pub entries: u64,
}

impl Followed {
    /// Read the text of an [`Status::Ok`] reply.
    ///
    /// # Errors
    ///
    /// The text is not three numbers.
    pub fn parse(text: &str) -> Result<Self, WireError> {
        let numbers: Option<Vec<u64>> = text.split(' ').map(|n| n.parse().ok()).collect();
        let Some(&[next, settled, entries]) = numbers.as_deref() else {
            return Err(WireError::Protocol("not two turns and a count"));
        };
        Ok(Self {
            next,
            settled,
            entries,
        })
    }
}

/// Write a frame.
fn write_frame(to: &mut impl Write, parts: &[&[u8]]) -> std::io::Result<()> {
    let length: usize = parts.iter().map(|part| part.len()).sum();
    let length = u32::try_from(length)
        .map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "frame too long"))?;
    let mut frame = length.to_be_bytes().to_vec();
    for part in parts {
        frame.extend_from_slice(part);
    }
    to.write_all(&frame)?;
    to.flush()
}

/// Send a request.
///
/// # Errors
///
/// The other end is gone.
pub fn write_request(to: &mut impl Write, payload: &[u8]) -> std::io::Result<()> {
    write_frame(to, &[payload])
}

/// Send a reply.
///
/// # Errors
///
/// The other end is gone.
pub fn write_reply(to: &mut impl Write, reply: &Reply) -> std::io::Result<()> {
    // The bytes are the positions in `ALL`, which the test pins.
    write_frame(to, &[&[reply.status as u8], reply.text.as_bytes()])
}

/// Read a frame's length.
fn read_length(from: &mut impl Read) -> std::io::Result<usize> {
    let mut length = [0; 4];
    from.read_exact(&mut length)?;
    Ok(u32::from_be_bytes(length) as usize)
}

/// Read a request's payload.
///
/// # Errors
///
/// The other end is gone, or claims a frame longer than
/// [`MAX_REQUEST_BYTES`].
pub fn read_request(from: &mut impl Read) -> std::io::Result<Vec<u8>> {
    let length = read_length(from)?;
    if length > MAX_REQUEST_BYTES {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "request too long",
        ));
    }
    let mut payload = vec![0; length];
    from.read_exact(&mut payload)?;
    Ok(payload)
}

/// Read a reply whose body may be anything.
pub(crate) fn read_reply_bytes(from: &mut impl Read) -> Result<(Status, Vec<u8>), WireError> {
    let length = read_length(from)?;
    if length == 0 || length > MAX_REPLY_BYTES {
        return Err(WireError::Protocol("impossible length"));
    }
    let mut body = vec![0; length];
    from.read_exact(&mut body)?;
    let status = *Status::ALL
        .get(usize::from(body.remove(0)))
        .ok_or(WireError::Protocol("unknown status"))?;
    Ok((status, body))
}

/// Read a reply.
///
/// # Errors
///
/// See [`WireError`].
pub fn read_reply(from: &mut impl Read) -> Result<Reply, WireError> {
    let (status, body) = read_reply_bytes(from)?;
    let text = String::from_utf8(body).map_err(|_| WireError::Protocol("not UTF-8"))?;
    Ok(Reply { status, text })
}

#[cfg(test)]
mod tests {
    use super::{
        read_reply, read_request, write_reply, write_request, Followed, Reply, Status, WireError,
        MAX_REQUEST_BYTES,
    };

    /// What is written is read back, and each status has the byte of
    /// `docs/abi.md` §8.2.
    #[test]
    fn frames_read_back() {
        for (byte, status) in (0..).zip(Status::ALL) {
            let reply = Reply {
                status,
                text: "why".to_owned(),
            };
            let mut frame = Vec::new();
            write_reply(&mut frame, &reply).unwrap();
            assert_eq!(frame, [0, 0, 0, 4, byte, b'w', b'h', b'y']);
            assert_eq!(read_reply(&mut &frame[..]).unwrap(), reply);
        }
        let mut frame = Vec::new();
        write_request(&mut frame, b"abc").unwrap();
        assert_eq!(read_request(&mut &frame[..]).unwrap(), b"abc");
    }

    /// A length no frame has, and a status there is not, are refused before
    /// anything is read for them.
    #[test]
    fn impossible_frames_are_refused() {
        let too_long = u32::try_from(MAX_REQUEST_BYTES + 1).unwrap().to_be_bytes();
        assert!(read_request(&mut &too_long[..]).is_err());
        for frame in [&[0, 0, 0, 0][..], &[1, 0, 0, 0], &[0, 0, 0, 1, 4]] {
            assert!(matches!(
                read_reply(&mut &frame[..]),
                Err(WireError::Protocol(_))
            ));
        }
    }

    /// The answer is three numbers and nothing else.
    #[test]
    fn followed_reads_three_numbers() {
        let followed = Followed::parse("7 4 1200").unwrap();
        assert_eq!(
            (followed.next, followed.settled, followed.entries),
            (7, 4, 1200)
        );
        for text in ["", "7", "7 4", "7 4 x", "7 4 1 2"] {
            assert!(Followed::parse(text).is_err(), "{text}");
        }
    }
}
