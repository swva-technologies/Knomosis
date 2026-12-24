// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Fuzz `knomosis-l1`'s reader of the inbox contract's logs.
//!
//! A node hands it the topics and data of any log.  It must answer for all
//! of them and never panic, and what it reads must be there: an action no
//! longer than the data it came from.  The first topic is mostly one of the
//! two events', which the engine would not find.

#![no_main]

use arbitrary::Arbitrary;
use knomosis_l1::inbox::{Entry, Word, TOPICS};
use libfuzzer_sys::fuzz_target;

#[derive(Arbitrary, Debug)]
struct Log {
    event: Option<bool>,
    topics: Vec<Word>,
    data: Vec<u8>,
}

fuzz_target!(|log: Log| {
    let event = log.event.map(|deposit| TOPICS[usize::from(deposit)]);
    let topics: Vec<Word> = event.into_iter().chain(log.topics).collect();
    if let Some(entry) = Entry::decode(&topics, &log.data) {
        assert!(entry.action.len() < log.data.len());
    }
});
