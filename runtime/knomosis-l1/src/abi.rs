// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! As much of Solidity's ABI as the calls of this program need.

use crate::inbox::{word, Word};

/// A member of a tuple.
pub(crate) enum Part {
    /// A word, in its place.
    Word(Word),
    /// Something of any length, behind the tuple, with its offset in its
    /// place.
    Tail(Vec<u8>),
}

fn length(n: usize) -> Word {
    word(n as u64)
}

/// A tuple.
pub(crate) fn tuple(parts: &[Part]) -> Vec<u8> {
    let (mut heads, mut tails) = (Vec::new(), Vec::new());
    for part in parts {
        match part {
            Part::Word(word) => heads.extend_from_slice(word),
            Part::Tail(tail) => {
                heads.extend_from_slice(&length(32 * parts.len() + tails.len()));
                tails.extend_from_slice(tail);
            }
        }
    }
    heads.append(&mut tails);
    heads
}

/// A `bytes`.
pub(crate) fn bytes(bytes: &[u8]) -> Part {
    let mut out = length(bytes.len()).to_vec();
    out.extend_from_slice(bytes);
    out.resize(out.len().next_multiple_of(32), 0);
    Part::Tail(out)
}

/// An array of tuples that have a member of any length.
pub(crate) fn array(items: Vec<Vec<u8>>) -> Part {
    let mut out = length(items.len()).to_vec();
    let items: Vec<Part> = items.into_iter().map(Part::Tail).collect();
    out.extend(tuple(&items));
    Part::Tail(out)
}

/// An array of words.
pub(crate) fn words(items: &[Word]) -> Part {
    Part::Tail([&[length(items.len())], items].concat().concat())
}

#[cfg(test)]
mod tests {
    use super::{array, bytes, tuple, words, Part};
    use crate::inbox::word;

    /// What `cast abi-encode` gives for
    /// `((uint256,bytes,(bytes,bytes)[]))` and
    /// `(7, 0x0102, [(0x03, 0x), (0x, 0x0405)])`.
    #[test]
    fn tuples_are_abi_encoded() {
        let items = [(&[3][..], &[][..]), (&[], &[4, 5])];
        let items = items.map(|(a, b)| tuple(&[bytes(a), bytes(b)]));
        let inner = tuple(&[Part::Word(word(7)), bytes(&[1, 2]), array(items.to_vec())]);
        let left = |bytes: &[u8]| {
            let mut word = [0; 32];
            word[..bytes.len()].copy_from_slice(bytes);
            word
        };
        let expected = [
            word(0x20),
            word(7),
            word(0x60),
            word(0xa0),
            word(2),
            left(&[1, 2]),
            word(2),
            word(0x40),
            word(0xe0),
            // The first item.
            word(0x40),
            word(0x80),
            word(1),
            left(&[3]),
            word(0),
            // The second.
            word(0x40),
            word(0x60),
            word(0),
            word(2),
            left(&[4, 5]),
        ];
        assert_eq!(tuple(&[Part::Tail(inner)]), expected.concat());
    }

    /// An array of words has its length before them.
    #[test]
    fn words_follow_their_number() {
        let Part::Tail(two) = words(&[word(5), word(6)]) else {
            panic!("not of a fixed length");
        };
        assert_eq!(two, [word(2), word(5), word(6)].concat());
    }
}
