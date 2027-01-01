// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! A stand-in for the event stream of `knomosis-host` (`docs/abi.md` §11),
//! over a log that is filled by hand.  The `--dev` profile and the tests
//! follow it.

use std::collections::BTreeMap;
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread::JoinHandle;
use std::time::Duration;

use crate::ledger::codec::encode_event;
use crate::ledger::event::Event;
use knomosis_event_stream::{Frame, Opening, StreamError};

/// How often a quiet stream repeats its final mark.
const HEARTBEAT: Duration = Duration::from_secs(1);

/// An event, and the cells that changed with it, as the kernel sends them.
pub type Change = (Event, Vec<Vec<u8>>);

/// The bytes of an entry's events, and its cells.
#[must_use]
pub fn bytes_of(changes: &[Change]) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    let events = changes.iter().map(|(event, _)| encode_event(event));
    let cells = changes.iter().flat_map(|(_, cells)| cells.clone());
    (events.collect(), cells.collect())
}

/// An entry's sequence number, its events and its cells.
type Entry = (u64, (Vec<Vec<u8>>, Vec<Vec<u8>>));

#[derive(Debug, Default)]
struct Log {
    entries: Vec<Entry>,
    settled: u64,
    /// The open turn, and what an action costs in it.
    turn: Option<(u64, u64)>,
    /// What L1 pays a withdrawal for, by its number.
    withdrawals: BTreeMap<u64, Vec<u8>>,
    /// What the ledger answers about an action; nothing if it is none.
    outlook: String,
    /// How often entries were taken back.
    backs: u64,
    /// Counts the changes.
    version: u64,
    stopped: bool,
}

#[derive(Debug, Default)]
struct Shared {
    log: Mutex<Log>,
    changed: Condvar,
}

impl Shared {
    fn lock(&self) -> MutexGuard<'_, Log> {
        self.log.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn change(&self, change: impl FnOnce(&mut Log)) {
        let mut log = self.lock();
        change(&mut log);
        log.version += 1;
        self.changed.notify_all();
    }

    fn serve(&self, mut peer: &TcpStream) -> Result<(), StreamError> {
        let mut at = match Opening::read(&mut peer)? {
            Opening::Subscribe(subscribe) => subscribe.from,
            Opening::Withdrawal { id } => {
                let call = self.lock().withdrawals.get(&id).cloned();
                let call = call.unwrap_or_default();
                return Ok(Frame::Withdrawal { id, call }.write(&mut peer)?);
            }
            Opening::Outlook { .. } => {
                let answer = self.lock().outlook.clone();
                return Ok(Frame::Outlook { answer }.write(&mut peer)?);
            }
        };
        let mut log = self.lock();
        // What the peer has past the final mark may not be in this log.
        let mut backs = (at <= log.settled).then_some(log.backs);
        while !log.stopped {
            let seen = log.version;
            let mut frames = Vec::new();
            if backs != Some(log.backs) {
                backs = Some(log.backs);
                at = log.settled;
                frames.push(Frame::Back { seq: at });
            }
            for (seq, (events, cells)) in log.entries.iter().filter(|(seq, _)| at < *seq) {
                frames.push(Frame::Entry {
                    seq: *seq,
                    events: events.clone(),
                    cells: cells.clone(),
                });
            }
            at = log.entries.last().map_or(at, |(seq, _)| at.max(*seq));
            frames.push(Frame::Final { seq: log.settled });
            if let Some((turn, charge)) = log.turn {
                frames.push(Frame::Turn { turn, charge });
            }
            drop(log);
            for frame in frames {
                frame.write(&mut peer)?;
            }
            let unchanged = |log: &mut Log| log.version == seen;
            log = self
                .changed
                .wait_timeout_while(self.lock(), HEARTBEAT, unchanged)
                .unwrap_or_else(PoisonError::into_inner)
                .0;
        }
        Ok(())
    }
}

/// The running stand-in.
#[derive(Debug)]
pub struct MockEvents {
    addr: SocketAddr,
    shared: Arc<Shared>,
    accept: Option<JoinHandle<()>>,
}

impl MockEvents {
    /// Listen on a free loopback port, with an empty log.
    ///
    /// # Errors
    ///
    /// There is no port or no thread.
    pub fn start() -> std::io::Result<Self> {
        let listener = TcpListener::bind("127.0.0.1:0")?;
        let addr = listener.local_addr()?;
        let shared = Arc::new(Shared::default());
        let log = Arc::clone(&shared);
        let accept = std::thread::Builder::new()
            .name("knx-gw-mock-events".to_owned())
            .spawn(move || {
                for peer in listener.incoming().flatten() {
                    if log.lock().stopped {
                        break;
                    }
                    let log = Arc::clone(&log);
                    std::thread::spawn(move || log.serve(&peer));
                }
            })?;
        Ok(Self {
            addr,
            shared,
            accept: Some(accept),
        })
    }

    /// Where it listens.
    #[must_use]
    pub fn addr(&self) -> SocketAddr {
        self.addr
    }

    /// Append entry `seq`.
    pub fn entry(&self, seq: u64, changes: &[Change]) -> &Self {
        let entry = (seq, bytes_of(changes));
        self.shared.change(|log| log.entries.push(entry));
        self
    }

    /// Everything up to `seq` is final.
    pub fn settle(&self, seq: u64) -> &Self {
        self.shared.change(|log| log.settled = seq);
        self
    }

    /// A turn is open, and an action costs `charge` in it.
    pub fn open(&self, turn: u64, charge: u64) -> &Self {
        self.shared.change(|log| log.turn = Some((turn, charge)));
        self
    }

    /// A settled period has the withdrawal `id`, and L1 pays it for `call`.
    pub fn withdrawal(&self, id: u64, call: &[u8]) -> &Self {
        self.shared
            .change(|log| _ = log.withdrawals.insert(id, call.to_vec()));
        self
    }

    /// The ledger answers this about every action.
    pub fn outlook(&self, answer: &str) -> &Self {
        self.shared
            .change(|log| answer.clone_into(&mut log.outlook));
        self
    }

    /// Take back what is not final, and append `entries` instead.
    pub fn replace(&self, entries: &[(u64, &[Change])]) -> &Self {
        self.shared.change(|log| {
            log.entries.retain(|(seq, _)| *seq <= log.settled);
            log.backs += 1;
            let entries = entries
                .iter()
                .map(|(seq, changes)| (*seq, bytes_of(changes)));
            log.entries.extend(entries);
        });
        self
    }
}

impl Drop for MockEvents {
    fn drop(&mut self) {
        self.shared.change(|log| log.stopped = true);
        // Wakes the thread that accepts.
        let _ = TcpStream::connect(self.addr);
        if let Some(accept) = self.accept.take() {
            let _ = accept.join();
        }
    }
}
