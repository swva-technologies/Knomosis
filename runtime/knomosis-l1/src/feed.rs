// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! What another node promises in a turn that it holds, as it does.
//!
//! Its address comes from L1, where anybody with a seat can write one, so
//! only a public one is used, and nothing is believed without the holder's
//! signature.

use std::net::{IpAddr, Ipv6Addr, SocketAddr, TcpStream};
use std::sync::mpsc::{Receiver, Sender, TryRecvError};
use std::time::Duration;

use knomosis_action::key::signer;
use knomosis_kernel_process::peers::{Promise, PromisesRequest};
use knomosis_kernel_process::wire::{read_reply, write_request, Status, WireError};

use crate::inbox::{Address, Inbox, Word, TURN_SLOTS};

/// How long a node may take to be reached.
const CONNECT: Duration = Duration::from_secs(5);

/// How long an answer may take: longer than a node waits for a promise.
const ANSWER: Duration = Duration::from_secs(30);

/// The pause after an answer without promises.  A node that waits for one
/// needs none.
const PAUSE: Duration = Duration::from_millis(250);

/// Why nothing more comes from a node.
#[derive(Debug, thiserror::Error)]
enum FeedError {
    /// It cannot be reached, or stopped answering.
    #[error(transparent)]
    Wire(#[from] WireError),
    /// What it sent is not what the turn's holder promised next.
    #[error("not the holder's promises")]
    NotTheHolders,
}

impl From<std::io::Error> for FeedError {
    fn from(e: std::io::Error) -> Self {
        Self::Wire(e.into())
    }
}

/// Whether an address is one of the public network.
fn is_public(node: &SocketAddr) -> bool {
    match node.ip() {
        IpAddr::V4(ip) => {
            let [a, b, ..] = ip.octets();
            !(ip.is_private()
                || ip.is_loopback()
                || ip.is_link_local()
                || ip.is_documentation()
                // This network, shared by carriers, protocols and benchmarks,
                // and what is no single machine's.
                || a == 0
                || (a == 100 && b & 0xC0 == 64)
                || ip.octets()[..3] == [192, 0, 0]
                || (a == 198 && b & 0xFE == 18)
                || a >= 224)
        }
        IpAddr::V6(ip) => is_public_v6(ip),
    }
}

/// The public addresses are `2000::/3`, without those that stand for one of
/// IPv4 or are for documents.
fn is_public_v6(ip: Ipv6Addr) -> bool {
    let [a, b, ..] = ip.segments();
    a & 0xE000 == 0x2000
        && !(a == 0x2001 && (b < 0x200 || b == 0xDB8))
        && a != 0x2002
        && a != 0x3FFF
}

/// Where the holder of a turn has its node, if it says so and the address may
/// be used.
///
/// # Errors
///
/// The L1 node does not answer.
pub(crate) fn node_of(
    inbox: &Inbox,
    holder: &Address,
    any_address: bool,
) -> Result<Option<SocketAddr>, crate::rpc::L1Error> {
    let node = inbox.node(holder)?;
    Ok(node.filter(|node| any_address || is_public(node)))
}

/// The promises of one turn, from another node.
#[derive(Debug)]
pub(crate) struct Feed(Receiver<Vec<Promise>>);

impl Feed {
    /// Ask `node` for what `holder` promises in `turn`, which the block
    /// `opening` opened, from the slot `from` on.
    ///
    /// # Errors
    ///
    /// There is no thread for it.
    pub(crate) fn open(
        inbox: &Inbox,
        node: SocketAddr,
        (turn, opening, holder): (u64, Word, Address),
        from: u32,
    ) -> std::io::Result<Self> {
        let (send, receive) = std::sync::mpsc::channel();
        let reader = Reader {
            inbox: inbox.clone(),
            turn,
            opening,
            holder,
            from,
        };
        std::thread::Builder::new()
            .name("knomosis-feed".to_owned())
            .spawn(move || {
                if let Err(error) = reader.read(node, &send) {
                    tracing::warn!(%error, %node, turn, "no promises from the turn's holder");
                }
            })?;
        Ok(Self(receive))
    }

    /// The promises that came since the last time, or `None` if no more will.
    pub(crate) fn news(&self) -> Option<Vec<Promise>> {
        let mut news = Vec::new();
        loop {
            match self.0.try_recv() {
                Ok(promises) => news.extend(promises),
                Err(TryRecvError::Disconnected) if news.is_empty() => return None,
                Err(_) => return Some(news),
            }
        }
    }
}

/// Whoever asks for a turn's promises.
struct Reader {
    inbox: Inbox,
    turn: u64,
    opening: Word,
    holder: Address,
    from: u32,
}

impl Reader {
    /// Hand on what the node sends for as long as somebody takes it.
    fn read(mut self, node: SocketAddr, to: &Sender<Vec<Promise>>) -> Result<(), FeedError> {
        let mut stream = TcpStream::connect_timeout(&node, CONNECT)?;
        stream.set_read_timeout(Some(ANSWER))?;
        stream.set_write_timeout(Some(ANSWER))?;
        loop {
            let ask = PromisesRequest {
                turn: self.turn,
                from: self.from,
            };
            write_request(&mut stream, &ask.payload())?;
            let reply = read_reply(&mut stream)?;
            let promises = hex::decode(reply.text)
                .ok()
                .filter(|_| reply.status == Status::Ok)
                .and_then(|bytes| Promise::read_exact(&bytes))
                .ok_or(FeedError::NotTheHolders)?;
            for promise in &promises {
                self.check(promise)?;
            }
            let pause = promises.is_empty();
            // An empty answer goes on too, to learn whether anybody listens.
            if to.send(promises).is_err() {
                return Ok(());
            }
            if pause {
                std::thread::sleep(PAUSE);
            }
        }
    }

    /// Whether a promise is the holder's, and goes behind those before it.
    fn check(&mut self, promise: &Promise) -> Result<(), FeedError> {
        let message = self.inbox.promise_message(self.turn, promise);
        if promise.opening != self.opening
            || promise.first < self.from
            || promise.end() > TURN_SLOTS
            || signer(&message, &promise.signature) != Some(self.holder)
        {
            return Err(FeedError::NotTheHolders);
        }
        self.from = promise.end();
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::is_public;

    /// An address that a stranger wrote on L1 leads nowhere inside.
    #[test]
    fn only_public_addresses() {
        for public in ["8.8.8.8", "100.128.0.1", "198.20.0.1", "[2600::1]"] {
            assert!(
                is_public(&format!("{public}:1").parse().unwrap()),
                "{public}"
            );
        }
        for other in [
            "0.0.0.0",
            "10.1.2.3",
            "100.64.0.1",
            "127.0.0.1",
            "169.254.169.254",
            "172.16.0.1",
            "192.0.0.1",
            "192.0.2.1",
            "192.168.1.1",
            "198.18.0.1",
            "224.0.0.1",
            "255.255.255.255",
            "[::]",
            "[::1]",
            "[::ffff:10.0.0.1]",
            "[64:ff9b::a00:1]",
            "[2001::1]",
            "[2001:db8::1]",
            "[2002:a00:1::]",
            "[fc00::1]",
            "[fe80::1]",
            "[ff02::1]",
        ] {
            assert!(
                !is_public(&format!("{other}:1").parse().unwrap()),
                "{other}"
            );
        }
    }
}
