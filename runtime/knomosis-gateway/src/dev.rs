// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The `--dev` mock-upstream profile (§9.3).
//!
//! Running with `--dev` stands up **in-process** mock upstreams so a Licio
//! developer can iterate the BFF against a single gateway binary with no full
//! Knomosis stack:
//!
//!   * a **mock host** — a real [`knomosis_host::server::Server`] over a
//!     [`knomosis_host::kernel::mock::MockKernel`] (every submit returns
//!     `Verdict::Ok`) on an ephemeral loopback port, so `POST /v1/actions`
//!     succeeds;
//!   * an **indexer DB** — the real indexer's index of the demo log, opened **read-only** by the gateway exactly as in production (so the
//!     G1.6a read-only open path is exercised even in dev); the writer handle
//!     is held alive for the WAL;
//!   * a **mock event-subscribe** — a real
//!     [`knomosis_event_subscribe::server::Server`] over a
//!     [`knomosis_event_subscribe::extract::mock::MockExtractor`] driven by a
//!     seeded log, emitting real CBE-encoded events (including a multi-event
//!     seq-group — a transfer's sender + receiver `balanceChanged`), so
//!     `GET /v1/events` + `/v1/events/stream` return real data.
//!
//! [`start`] binds the three mocks, **rewrites** the config's
//! `host_addr` / `event_subscribe_addr` / `indexer_db` to point at them, and
//! returns a [`DevProfile`] handle the gateway holds for its lifetime; the
//! handle's `Drop` stops every mock server and removes the temp directory.

use std::net::SocketAddr;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::JoinHandle;

use knomosis_amount::Amount;
use knomosis_event_subscribe::event_cache::EventCache;
use knomosis_event_subscribe::extract::mock::{MockExtractor, MockResponse};
use knomosis_event_subscribe::server::{Server as EventServer, ServerConfig as EventServerConfig};
use knomosis_event_subscribe::subscription::SubscriberRegistry;
use knomosis_event_subscribe::tail::{encode_frame, TailReader};
use knomosis_host::kernel::mock::MockKernel;
use knomosis_host::listener::tcp::TcpListener as HostTcpListener;
use knomosis_host::server::{Server as HostServer, ServerConfigBuilder};
use knomosis_indexer::decoder::encode_event;
use knomosis_indexer::event::Event;
use knomosis_indexer::indexer::Indexer;
use knomosis_indexer::room::{Charter, Effect, RoomAction, VoteRule};
use knomosis_storage::sqlite::SqliteStorage;

use crate::config::Config;

/// The compressed public key of private key 1, the curve's generator.
const DEMO_PUBLIC_KEY: [u8; 33] = [
    0x02, 0x79, 0xbe, 0x66, 0x7e, 0xf9, 0xdc, 0xbb, 0xac, 0x55, 0xa0, 0x62, 0x95, 0xce, 0x87, 0x0b,
    0x07, 0x02, 0x9b, 0xfc, 0xdb, 0x2d, 0xce, 0x28, 0xd9, 0x59, 0xf2, 0x81, 0x5b, 0x16, 0xf8, 0x17,
    0x98,
];

/// The in-memory event cache depth for the mock event-subscribe server.
const DEV_EVENT_CACHE_CAPACITY: usize = 256;

/// A live handle to the `--dev` mock upstreams.  Dropping it stops every mock
/// server (via the shared `stop` flag) and removes the temp directory; the
/// gateway holds it for the whole of [`crate::http::serve`].
pub struct DevProfile {
    /// The shared stop flag every mock server observes.
    stop: Arc<AtomicBool>,
    /// The mock-server threads (host + event-subscribe), joined on drop.
    threads: Vec<JoinHandle<()>>,
    /// The seeded-DB writer handle, held so the WAL stays live for the
    /// gateway's read-only reader (never used directly after seeding).
    _writer: SqliteStorage,
    /// The temp directory holding the seeded DB + event log, removed on drop.
    tempdir: PathBuf,
}

impl std::fmt::Debug for DevProfile {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DevProfile")
            .field("threads", &self.threads.len())
            .field("tempdir", &self.tempdir)
            .finish_non_exhaustive()
    }
}

impl Drop for DevProfile {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        for handle in self.threads.drain(..) {
            let _ = handle.join();
        }
        // Best-effort temp cleanup (the OS reclaims it regardless on reboot).
        let _ = std::fs::remove_dir_all(&self.tempdir);
    }
}

/// Errors standing up the `--dev` mock upstreams.
#[derive(Debug, thiserror::Error)]
pub enum DevError {
    /// A filesystem operation (temp dir / event log) failed.
    #[error("dev profile filesystem error: {0}")]
    Io(#[from] std::io::Error),
    /// Seeding the temp indexer database failed.
    #[error("dev profile indexer seed failed: {0}")]
    Seed(String),
    /// Building the mock event-subscribe server failed.
    #[error("dev profile event-subscribe setup failed: {0}")]
    Events(String),
}

/// Stand up the mock upstreams and **rewrite** `config` to point at them.
///
/// Returns the rewritten config alongside the live [`DevProfile`] the caller
/// must keep alive for the gateway's lifetime (its `Drop` stops the mocks).
///
/// # Errors
///
/// [`DevError`] if a temp file cannot be created, the indexer DB cannot be
/// seeded, or a mock server cannot be bound / built.
pub fn start(mut config: Config) -> Result<(Config, DevProfile), DevError> {
    let stop = Arc::new(AtomicBool::new(false));
    let mut threads = Vec::new();

    // A unique temp directory (pid + a monotonic salt) for this dev run.
    let tempdir =
        std::env::temp_dir().join(format!("knx-gw-dev-{}-{}", std::process::id(), dev_salt()));
    std::fs::create_dir_all(&tempdir)?;

    // 1) Seed a real indexer-shaped DB and keep the writer alive for the WAL.
    let db_path = tempdir.join("index.db");
    let writer = seed_indexer_db(&db_path).map_err(DevError::Seed)?;
    config.indexer_db = Some(db_path);

    // 2) Mock host (submit) — a MockKernel over an ephemeral loopback port.
    let host_addr = spawn_mock_host(&stop, &mut threads)?;
    config.host_addr = Some(host_addr);

    // 3) Mock event-subscribe (events / SSE) over a seeded log.
    let event_log = tempdir.join("events.log");
    let event_addr =
        spawn_mock_event_subscribe(&event_log, &stop, &mut threads).map_err(DevError::Events)?;
    config.event_subscribe_addr = Some(event_addr);

    tracing::warn!(
        host = %host_addr,
        events = %event_addr,
        indexer_db = ?config.indexer_db,
        "running in --dev mode against IN-PROCESS MOCK upstreams (not for production)"
    );
    Ok((
        config,
        DevProfile {
            stop,
            threads,
            _writer: writer,
            tempdir,
        },
    ))
}

/// A process-monotonic salt so repeated dev runs in one process never collide
/// on the temp-directory name.
fn dev_salt() -> u64 {
    use std::sync::atomic::AtomicU64;
    static SALT: AtomicU64 = AtomicU64::new(0);
    SALT.fetch_add(1, Ordering::Relaxed)
}

/// Index the demo log into a fresh database, and return the **writer**
/// handle (kept alive so the gateway's read-only reader sees the
/// committed WAL data).
fn seed_indexer_db(path: &std::path::Path) -> Result<SqliteStorage, String> {
    let writer = SqliteStorage::open(path).map_err(|e| e.to_string())?;
    let mut indexer = Indexer::open(&writer).map_err(|e| e.to_string())?;
    for (seq, events) in (1..).zip(demo_log()) {
        indexer
            .apply_batch(seq, &events)
            .map_err(|e| e.to_string())?;
    }
    Ok(writer)
}

/// Bind an ephemeral loopback `knomosis-host` listener over a `MockKernel`
/// (every submit → `Verdict::Ok`) and run it on a thread.  Returns the bound
/// address for the gateway's submit pool.
fn spawn_mock_host(
    stop: &Arc<AtomicBool>,
    threads: &mut Vec<JoinHandle<()>>,
) -> Result<SocketAddr, DevError> {
    let listener = HostTcpListener::bind("127.0.0.1:0".parse().expect("loopback addr"))?;
    let addr = listener.local_addr()?;
    let config = ServerConfigBuilder::new()
        .tcp(listener)
        .build(Box::new(MockKernel::new()))
        .map_err(|e| DevError::Events(format!("mock host build: {e}")))?;
    let stop = Arc::clone(stop);
    let handle = std::thread::Builder::new()
        .name("knx-gw-dev-host".to_string())
        .spawn(move || HostServer::new(config).run(stop))?;
    threads.push(handle);
    Ok(addr)
}

/// Write the seeded event log, bind an ephemeral loopback
/// `knomosis-event-subscribe` listener over a `MockExtractor` programmed with
/// the demo events, and run it on a thread.  Returns the bound address.
fn spawn_mock_event_subscribe(
    event_log: &std::path::Path,
    stop: &Arc<AtomicBool>,
    threads: &mut Vec<JoinHandle<()>>,
) -> Result<SocketAddr, String> {
    let responses: Vec<_> = demo_log()
        .iter()
        .map(|events| MockResponse::Ok(events.iter().map(encode_event).collect()))
        .collect();
    write_seeded_log(event_log, responses.len()).map_err(|e| e.to_string())?;

    let listener = EventServer::bind("127.0.0.1:0".parse().expect("loopback addr"))
        .map_err(|e| e.to_string())?;
    let addr = listener.local_addr().map_err(|e| e.to_string())?;

    let tail = TailReader::open(event_log).map_err(|e| e.to_string())?;
    let extractor = MockExtractor::new();
    extractor.set_responses(responses);
    let cache = Arc::new(Mutex::new(
        EventCache::new(DEV_EVENT_CACHE_CAPACITY).map_err(|e| e.to_string())?,
    ));
    let registry = Arc::new(SubscriberRegistry::new());
    let config =
        EventServerConfig::with_defaults(listener, tail, Box::new(extractor), registry, cache);
    let stop = Arc::clone(stop);
    let handle = std::thread::Builder::new()
        .name("knx-gw-dev-events".to_string())
        .spawn(move || EventServer::new(config).run(stop))
        .map_err(|e| e.to_string())?;
    threads.push(handle);
    Ok(addr)
}

/// The demo log: the events of each entry, from seq 1.  The first is one
/// transfer's two balance changes.  Account 4 belongs to the address of
/// private key 1, is a member of room 1 and has proposed a payout there.
fn demo_log() -> Vec<Vec<Event>> {
    let balance = |actor, resource, old, new| Event::BalanceChanged {
        resource,
        actor,
        old_value: Amount::from_u64(old),
        new_value: Amount::from_u64(new),
    };
    let room = |signer, action| {
        vec![Event::Room {
            signer,
            room: 1,
            action,
        }]
    };
    let rule = VoteRule {
        quorum_bps: 5000,
        threshold_bps: 5000,
        min_approvals: 1,
        window: 10,
        delay: 5,
        grace: 20,
    };
    vec![
        vec![balance(1, 0, 1000, 900), balance(2, 0, 0, 100)],
        vec![Event::NonceAdvanced {
            actor: 1,
            old_nonce: 0,
            new_nonce: 1,
        }],
        vec![balance(3, 0, 0, 500)],
        vec![balance(1, 1, 0, 25_000)],
        vec![Event::IdentityRegistered {
            actor: 4,
            key: DEMO_PUBLIC_KEY.to_vec(),
        }],
        room(
            2,
            RoomAction::Open {
                registrar: 2,
                steward: 3,
                charter: Charter {
                    charter_hash: [1; 32],
                    exit_address: [2; 20],
                    charter_rule: rule,
                    payout_rule: rule,
                },
            },
        ),
        room(
            2,
            RoomAction::SetRole {
                actor: 4,
                member: true,
            },
        ),
        room(
            4,
            RoomAction::Propose {
                proposal: 0,
                effect: Effect::Payout {
                    resource: 0,
                    recipient: 1,
                    amount: Amount::from_u64(5),
                },
            },
        ),
    ]
}

/// Write `frame_count` valid log frames (each a tiny dummy payload — the mock
/// extractor maps frame *position* to the demo events, ignoring the payload) so
/// the tail reader drives exactly `frame_count` extract calls.
fn write_seeded_log(path: &std::path::Path, frame_count: usize) -> std::io::Result<()> {
    let mut bytes = Vec::new();
    for i in 0..frame_count {
        // A distinct 1-byte payload per frame (content is irrelevant to the mock).
        bytes.extend_from_slice(&encode_frame(&[u8::try_from(i & 0xff).unwrap_or(0)]));
    }
    std::fs::write(path, bytes)
}

#[cfg(test)]
mod tests {
    use knomosis_indexer::account::address_key;
    use knomosis_indexer::balance::balance_key;
    use knomosis_indexer::room_view::{proposal_key, room_key};
    use knomosis_storage::sqlite::SqliteStorage;
    use knomosis_storage::storage::Storage;

    use super::start;
    use crate::config::Config;

    /// The address of private key 1.
    const DEMO_ADDRESS: [u8; 20] = [
        0x7e, 0x5f, 0x45, 0x52, 0x09, 0x1a, 0x69, 0x12, 0x5d, 0x5d, 0xfc, 0xb7, 0xb8, 0xc2, 0x65,
        0x90, 0x29, 0x39, 0x5b, 0xdf,
    ];

    /// `start` stands up all three mocks, rewrites the upstream config, and the
    /// dropped handle stops them cleanly.
    #[test]
    fn start_rewrites_config_and_seeds() {
        let base = Config::parse(&["knomosis-gateway".to_string()]).expect("default config");
        assert!(base.host_addr.is_none());
        let (config, profile) = start(base).expect("dev start");
        assert!(config.host_addr.is_some(), "mock host wired");
        assert!(config.event_subscribe_addr.is_some(), "mock events wired");
        assert!(config.indexer_db.is_some(), "seeded DB wired");
        let db = SqliteStorage::open(config.indexer_db.unwrap()).expect("index opens");
        for key in [
            &balance_key(1, 1)[..],
            &address_key(&DEMO_ADDRESS)[..],
            &room_key(1)[..],
            &proposal_key(1, 0)[..],
        ] {
            assert!(db.get(key).expect("read").is_some(), "{key:?} indexed");
        }
        drop(profile); // stops the mock servers + removes the temp dir
    }
}
