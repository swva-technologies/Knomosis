// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The socket through which `knomosis-l1` tells this node what L1 has.
//!
//! The frames are those of `docs/abi.md` §8.2.  Requests about turns go to the
//! kernel, and what is about other nodes to [`Peers`].  The socket file has
//! mode `0600`, for whoever can write to it says what the ledger's list is;
//! nothing on the public listeners can.  Whoever watches the claims asks here
//! too, beside the one who follows L1.

use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;
use std::time::Duration;

use knomosis_kernel_process::wire::{read_request, write_reply, MAX_REQUEST_BYTES};
use knomosis_kernel_process::KernelProcess;

use crate::listener::unix::bind_socket;
use crate::peers::Peers;

/// The bound socket.
#[derive(Debug)]
pub struct L1Socket(UnixListener);

impl L1Socket {
    /// Bind the socket at `path`, in place of one that an earlier run left.
    ///
    /// # Errors
    ///
    /// The path holds something else, or cannot be bound.
    pub fn bind(path: &Path) -> std::io::Result<Self> {
        bind_socket(path).map(Self)
    }

    /// Pass requests on to `kernel` and `peers` for as long as the process
    /// lives.
    pub fn serve(&self, kernel: &KernelProcess, peers: &Peers) {
        std::thread::scope(|scope| {
            for client in self.0.incoming() {
                match client {
                    Ok(client) => {
                        scope.spawn(move || serve_client(client, kernel, peers));
                    }
                    Err(e) => {
                        tracing::warn!(error = %e, "accept on the L1 socket failed");
                        std::thread::sleep(Duration::from_secs(1));
                    }
                }
            }
        });
    }
}

/// Answer one client until it leaves.  If the kernel gives no answer the
/// connection ends without one, and the client asks again.
fn serve_client(mut client: UnixStream, kernel: &KernelProcess, peers: &Peers) {
    while let Ok(request) = read_request(&mut client, MAX_REQUEST_BYTES) {
        let reply = peers.tell(&request);
        match reply.map_or_else(|| kernel.follow(&request), Ok) {
            Ok(reply) => {
                if write_reply(&mut client, &reply).is_err() {
                    return;
                }
            }
            Err(e) => {
                tracing::error!(error = %e, "the kernel did not follow L1");
                return;
            }
        }
    }
}
