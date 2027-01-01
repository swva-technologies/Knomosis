// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The Lean event decoder as a child process, and the comparison of the
//! indexer's decoder with it.  Shared by the `lean_decoder_agrees` test and
//! the `event_decode_lean_differential` fuzz target.

use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use knomosis_gateway::ledger::codec::{decode_event, encode_event};
use knomosis_gateway::ledger::event::Event;

/// Where `lake build event_decode_oracle` puts the program.
pub(crate) fn oracle_path() -> PathBuf {
    // Both crates that include this file sit two levels below the root.
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../.lake/build/bin/event_decode_oracle")
}

/// A running `event_decode_oracle`.  It ends when its stdin closes.
pub(crate) struct LeanDecoder {
    _child: Child,
    requests: ChildStdin,
    replies: ChildStdout,
}

impl LeanDecoder {
    /// Start the program at `path`.
    pub(crate) fn start(path: &Path) -> Self {
        let mut child = Command::new(path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap_or_else(|e| panic!("cannot start {}: {e}", path.display()));
        Self {
            requests: child.stdin.take().expect("stdin is piped"),
            replies: child.stdout.take().expect("stdout is piped"),
            _child: child,
        }
    }

    /// Lean's encoding of the event it reads in `payload`, or why it reads
    /// none.
    fn decode(&mut self, payload: &[u8]) -> Result<Vec<u8>, String> {
        let size = u32::try_from(payload.len()).expect("a payload fits a frame");
        let frame = [&size.to_be_bytes(), payload].concat();
        self.requests
            .write_all(&frame)
            .expect("the decoder is running");
        let mut head = [0; 5];
        self.replies
            .read_exact(&mut head)
            .expect("the decoder replies");
        let [a, b, c, d, status] = head;
        let mut body = vec![0; u32::from_be_bytes([a, b, c, d]) as usize - 1];
        self.replies
            .read_exact(&mut body)
            .expect("the reply is whole");
        match status {
            0 => Ok(body),
            2 => Err(String::from_utf8(body).expect("a reason is text")),
            other => panic!("unknown status {other}"),
        }
    }

    /// Check that both decoders read the same event in `payload`, or both
    /// refuse it.
    ///
    /// They differ in one place by design: the indexer keeps a declared
    /// policy as opaque bytes, where Lean also decodes them.
    pub(crate) fn check(&mut self, payload: &[u8]) {
        let lean = self.decode(payload);
        match decode_event(payload) {
            Ok(event) => {
                assert_eq!(encode_event(&event), payload, "one event has two encodings");
                match lean {
                    Ok(encoded) => assert_eq!(encoded, payload, "Lean encodes it otherwise"),
                    Err(why) => assert!(
                        matches!(event, Event::LocalPolicyDeclared { .. }),
                        "Lean refuses {event:?}: {why}"
                    ),
                }
            }
            Err(why) => assert!(lean.is_err(), "only Rust refuses: {why}"),
        }
    }
}
