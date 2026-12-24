// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The events: as JSON ([`decode`]), in pages of the final ones
//! ([`page`], `GET /v1/events`), and as a live Server-Sent-Events stream
//! ([`stream`], `GET /v1/events/stream`).  Both read
//! [`crate::index::Index`].

pub mod decode;
pub mod page;
pub mod stream;
