// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Fuzz the gateway's HTTP/1.1 request reader, the public network boundary.
//!
//! Beyond never panicking, the reader must read the same requests however the
//! bytes arrive, and must accept no head that a proxy in front of it could
//! frame another way (`check_request_reader`).  `http.dict` holds the words
//! the reader looks for.

#![no_main]

use knomosis_gateway::http::conn::check_request_reader;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| check_request_reader(data));
