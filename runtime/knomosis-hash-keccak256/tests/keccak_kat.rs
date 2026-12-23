// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `keccak256` against the Keccak team's published known answers.
//!
//! `runtime/tests/cross-stack/ShortMsgKAT_256.txt` holds the byte-aligned
//! entries of `ShortMsgKAT_256.txt` from the SHA-3 competition submission,
//! which uses the original Keccak padding, as Ethereum does.  The 256
//! messages are 0 to 255 bytes long, so they cross the 136-byte rate.

use knomosis_hash_keccak256::keccak256;

const KNOWN_ANSWERS: &str = include_str!("../../tests/cross-stack/ShortMsgKAT_256.txt");

#[test]
fn published_answers_match() {
    let mut lines = KNOWN_ANSWERS
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| l.split_once('=').expect("key = value"))
        .map(|(key, value)| (key.trim(), value.trim()));
    let mut count = 0;
    while let Some(len) = lines.next() {
        let (msg, md) = (lines.next().expect("Msg"), lines.next().expect("MD"));
        assert_eq!((len.0, msg.0, md.0), ("Len", "Msg", "MD"));
        let bits: usize = len.1.parse().expect("length");
        let message = hex::decode(msg.1).expect("hex");
        assert_eq!(message.len() * 8, bits);
        assert_eq!(
            hex::encode_upper(keccak256(&message)),
            md.1.to_uppercase(),
            "{bits}-bit message"
        );
        count += 1;
    }
    assert_eq!(count, 256);
}
