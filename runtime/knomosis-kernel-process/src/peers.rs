// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! What the nodes of a deployment tell each other (`docs/abi.md` §11B).
//!
//! Whoever holds a turn runs its actions first.  It promises each one its
//! slots, signed with the key of its seat, and the other nodes ask for these
//! promises and run them too.  They go from the holder's `knomosis-l1`, which
//! has the key, through its `knomosis-host` to theirs.  The frames are those
//! of [`crate::wire`].

use std::net::SocketAddr;

use crate::wire::{write_action, SLOT_BYTES};

/// The most slots one action takes (`SlotReader.MAX_ACTION_SLOTS`).
pub const MAX_ACTION_SLOTS: u32 = 10;

/// The most slots that one answer to a [`PromisesRequest`] has.
pub const MAX_PROMISED_SLOTS: u32 = 1024;

/// The signed word of a turn's holder that these slots of it will hold this
/// (`KnomosisSequencerBond.Promise`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Promise {
    /// The hash of the L1 block that opened the turn.
    pub opening: [u8; 32],
    /// The first slot, counted from the turn's.
    pub first: u32,
    /// The holder's signature.
    pub signature: [u8; 65],
    /// The slots' field elements, [`SLOT_BYTES`] for each.
    pub elements: Vec<u8>,
}

impl Promise {
    /// The bytes before the elements: the opening block's hash, the first
    /// slot, the number of slots and the signature.
    const HEAD: usize = 32 + 4 + 4 + 65;

    /// How many slots it is about.
    #[must_use]
    pub fn slots(&self) -> u32 {
        // At most ten, as long as it was read or is of one action.
        u32::try_from(self.elements.len() / SLOT_BYTES).unwrap_or(u32::MAX)
    }

    /// The slot after its last one.
    #[must_use]
    pub fn end(&self) -> u32 {
        self.first.saturating_add(self.slots())
    }

    /// Append its bytes to `out`.
    pub fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.opening);
        out.extend_from_slice(&self.first.to_be_bytes());
        out.extend_from_slice(&self.slots().to_be_bytes());
        out.extend_from_slice(&self.signature);
        out.extend_from_slice(&self.elements);
    }

    /// Read the first of some promises, and what is behind it.
    fn read(bytes: &[u8]) -> Option<(Self, &[u8])> {
        let (head, rest) = bytes.split_at_checked(Self::HEAD)?;
        let slots = u32::from_be_bytes(head[36..40].try_into().ok()?);
        if !(1..=MAX_ACTION_SLOTS).contains(&slots) {
            return None;
        }
        let (elements, rest) = rest.split_at_checked(slots as usize * SLOT_BYTES)?;
        let promise = Self {
            opening: head[..32].try_into().ok()?,
            first: u32::from_be_bytes(head[32..36].try_into().ok()?),
            signature: head[40..].try_into().ok()?,
            elements: elements.to_vec(),
        };
        Some((promise, rest))
    }

    /// Read promises, up to the first that is cut short or is none.  Returns
    /// how many bytes they had as well.
    #[must_use]
    pub fn read_all(bytes: &[u8]) -> (Vec<Self>, usize) {
        let mut promises = Vec::new();
        let mut rest = bytes;
        while let Some((promise, behind)) = Self::read(rest) {
            promises.push(promise);
            rest = behind;
        }
        (promises, bytes.len() - rest.len())
    }

    /// Read bytes that are promises and nothing else.
    #[must_use]
    pub fn read_exact(bytes: &[u8]) -> Option<Vec<Self>> {
        let (promises, length) = Self::read_all(bytes);
        (length == bytes.len()).then_some(promises)
    }
}

/// The question what a turn's holder promised from a slot on.  The answer
/// comes as soon as there is some, or empty after a while.  Its text is the
/// promises' bytes in hex.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PromisesRequest {
    /// The turn.
    pub turn: u64,
    /// The first slot that whoever asks has nothing for.
    pub from: u32,
}

impl PromisesRequest {
    /// The kind of request that a payload begins with.
    pub const KIND: u8 = 6;

    /// The request frame's payload.
    #[must_use]
    pub fn payload(&self) -> Vec<u8> {
        let mut out = vec![Self::KIND];
        out.extend_from_slice(&self.turn.to_be_bytes());
        out.extend_from_slice(&self.from.to_be_bytes());
        out
    }

    /// Read a payload.
    #[must_use]
    pub fn read(payload: &[u8]) -> Option<Self> {
        let (&Self::KIND, body) = payload.split_first()? else {
            return None;
        };
        let (turn, from) = body.split_at_checked(8)?;
        Some(Self {
            turn: u64::from_be_bytes(turn.try_into().ok()?),
            from: u32::from_be_bytes(from.try_into().ok()?),
        })
    }
}

/// Some promises of this node's own seat, for the host to pass on.  They take
/// the place of those it has of the turn from their first slot on.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PublishRequest {
    /// The turn.
    pub turn: u64,
    /// The promises, in the order of their slots.
    pub promises: Vec<Promise>,
}

impl PublishRequest {
    /// The kind of request that a payload begins with.
    pub const KIND: u8 = 7;

    /// The request frame's payload.
    #[must_use]
    pub fn payload(&self) -> Vec<u8> {
        let mut out = vec![Self::KIND];
        out.extend_from_slice(&self.turn.to_be_bytes());
        for promise in &self.promises {
            promise.write(&mut out);
        }
        out
    }

    /// Read a payload.
    #[must_use]
    pub fn read(payload: &[u8]) -> Option<Self> {
        let (&Self::KIND, body) = payload.split_first()? else {
            return None;
        };
        let (turn, promises) = body.split_at_checked(8)?;
        Some(Self {
            turn: u64::from_be_bytes(turn.try_into().ok()?),
            promises: Promise::read_exact(promises)?,
        })
    }
}

/// The word what an action costs in the open turn, and where another node
/// takes actions for it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HolderRequest {
    /// For how many seconds this holds.
    pub lease: u32,
    /// The turn.
    pub turn: u64,
    /// What an action costs that is alone in the turn's posting; 0 if nobody
    /// can post.
    pub charge: u64,
    /// The node, if one is known.
    pub node: Option<SocketAddr>,
}

impl HolderRequest {
    /// The kind of request that a payload begins with.
    pub const KIND: u8 = 8;

    /// The request frame's payload.
    #[must_use]
    pub fn payload(&self) -> Vec<u8> {
        let mut out = vec![Self::KIND];
        out.extend_from_slice(&self.lease.to_be_bytes());
        out.extend_from_slice(&self.turn.to_be_bytes());
        out.extend_from_slice(&self.charge.to_be_bytes());
        if let Some(node) = self.node {
            out.extend_from_slice(node.to_string().as_bytes());
        }
        out
    }

    /// Read a payload.
    #[must_use]
    pub fn read(payload: &[u8]) -> Option<Self> {
        let (&Self::KIND, body) = payload.split_first()? else {
            return None;
        };
        let (lease, body) = body.split_first_chunk()?;
        let (turn, body) = body.split_first_chunk()?;
        let (charge, node) = body.split_first_chunk()?;
        Some(Self {
            lease: u32::from_be_bytes(*lease),
            turn: u64::from_be_bytes(*turn),
            charge: u64::from_be_bytes(*charge),
            node: match node {
                [] => None,
                node => Some(std::str::from_utf8(node).ok()?.parse().ok()?),
            },
        })
    }
}

/// The question which actions have come since the last time that this node's
/// kernel did not run: another node was to, or nobody could.  They wait for a
/// relayer, and the host keeps them only if this is asked every minute.  The
/// answer's text is the actions in hex, each behind its 4-byte length.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WaitingRequest;

impl WaitingRequest {
    /// The one byte of the payload.
    pub const KIND: u8 = 10;

    /// What a host that has these actions answers.
    #[must_use]
    pub fn answer(actions: &[Vec<u8>]) -> String {
        let mut out = Vec::new();
        for action in actions {
            write_action(&mut out, action);
        }
        hex::encode(out)
    }

    /// Read the answer.
    #[must_use]
    pub fn read_answer(text: &str) -> Option<Vec<Vec<u8>>> {
        let bytes = hex::decode(text).ok()?;
        let mut rest = &bytes[..];
        let mut actions = Vec::new();
        while !rest.is_empty() {
            let (length, behind) = rest.split_first_chunk()?;
            let length = usize::try_from(u32::from_be_bytes(*length)).ok()?;
            let (action, behind) = behind.split_at_checked(length)?;
            actions.push(action.to_vec());
            rest = behind;
        }
        Some(actions)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        HolderRequest, Promise, PromisesRequest, PublishRequest, WaitingRequest, SLOT_BYTES,
    };

    fn promise(first: u32, slots: usize) -> Promise {
        Promise {
            opening: [1; 32],
            first,
            signature: [2; 65],
            elements: vec![3; slots * SLOT_BYTES],
        }
    }

    /// What is written is read back, and what is cut short, too long or of
    /// another kind is refused.
    #[test]
    fn requests_read_back() {
        let ask = PromisesRequest { turn: 7, from: 9 };
        assert_eq!(PromisesRequest::read(&ask.payload()), Some(ask));
        let publish = PublishRequest {
            turn: 7,
            promises: vec![promise(9, 1), promise(10, 10)],
        };
        assert_eq!(
            PublishRequest::read(&publish.payload()),
            Some(publish.clone())
        );
        for node in [None, Some("[2001:db8::1]:7656".parse().unwrap())] {
            let holder = HolderRequest {
                lease: 60,
                turn: 7,
                charge: 57_600,
                node,
            };
            assert_eq!(HolderRequest::read(&holder.payload()), Some(holder));
        }
        for payload in [
            &[][..],
            &[9],
            &ask.payload()[..12],
            &publish.payload()[..200],
        ] {
            assert_eq!(PromisesRequest::read(payload), None);
            assert_eq!(PublishRequest::read(payload), None);
            assert_eq!(HolderRequest::read(payload), None);
        }
        assert_eq!(
            HolderRequest::read(&[&[8], &[0; 20][..], &b"localhost:80"[..]].concat()),
            None
        );
    }

    /// Waiting actions are read back, and an answer that is cut short is not.
    #[test]
    fn waiting_actions_read_back() {
        for actions in [vec![], vec![vec![1; 300], vec![], vec![2]]] {
            let text = WaitingRequest::answer(&actions);
            assert_eq!(WaitingRequest::read_answer(&text), Some(actions));
        }
        let text = WaitingRequest::answer(&[vec![1; 3]]);
        for cut in ["0", &text[..6], &text[..12]] {
            assert_eq!(WaitingRequest::read_answer(cut), None, "{cut}");
        }
    }

    /// Promises are read up to the first that is cut short, or is of no slots
    /// or too many.
    #[test]
    fn promises_are_read_as_far_as_they_go() {
        let (one, two) = (promise(0, 2), promise(2, 1));
        assert_eq!((one.slots(), one.end(), two.end()), (2, 2, 3));
        let mut whole = Vec::new();
        one.write(&mut whole);
        let length = whole.len();
        for (next, slots) in [(&two, 1), (&promise(2, 0), 0), (&promise(2, 11), 11)] {
            let mut bytes = whole.clone();
            next.write(&mut bytes);
            assert_eq!(bytes.len(), length + 105 + slots * SLOT_BYTES);
            let cut = &bytes[..bytes.len() - 1];
            assert_eq!(Promise::read_all(cut), (vec![one.clone()], length));
            assert_eq!(Promise::read_exact(cut), None);
            assert_eq!(Promise::read_exact(&bytes).is_some(), slots == 1);
        }
    }
}
