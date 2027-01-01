// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Fuzz the gateway's event decoder, which reads the kernel's bytes out of
//! the index and off the host's stream.  It must answer `Ok` or `Err` on any
//! input and never panic.
//!
//! The dictionary `event.dict` has the head of an event's tag, so that the
//! engine gets past it sooner than with random bytes.

#![no_main]

use knomosis_gateway::ledger::codec::decode_event;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // Discarded: the property is termination-without-panic on arbitrary
    // bytes, not a specific decode outcome.
    let _ = decode_event(data);
});
