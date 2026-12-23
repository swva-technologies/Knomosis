// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Compare the indexer's event decoder with Lean's on the same bytes: both
//! read the same event, or both refuse.  Lean's runs as a child process; build
//! it first with `lake build event_decode_oracle`.

#![no_main]

#[path = "../../knomosis-indexer/tests/lean_decoder/mod.rs"]
mod lean_decoder;

use std::cell::RefCell;

use lean_decoder::{oracle_path, LeanDecoder};
use libfuzzer_sys::fuzz_target;

thread_local! {
    static LEAN: RefCell<LeanDecoder> = RefCell::new(LeanDecoder::start(&oracle_path()));
}

fuzz_target!(|data: &[u8]| LEAN.with_borrow_mut(|lean| lean.check(data)));
