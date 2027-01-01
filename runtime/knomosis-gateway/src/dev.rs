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
//!   * a **mock event stream** ([`crate::mock_events`]) of the same log and
//!     one more entry, which stays live, so that `GET /v1/events/stream`
//!     and the reads show an entry that is not final;
//!   * a **mock L1 node** ([`crate::mock_l1`]) whose inbox has given account 4
//!     to the address of private key 1.
//!
//! [`start`] binds the mocks, **rewrites** the config's `host_addr` /
//! `events_addr` / `indexer_db` / `l1_inbox` to point at them, and
//! returns a [`DevProfile`] handle the gateway holds for its lifetime; the
//! handle's `Drop` stops every mock server and removes the temp directory.

use std::net::SocketAddr;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::thread::JoinHandle;

use knomosis_amount::Amount;
use knomosis_host::kernel::mock::MockKernel;
use knomosis_host::listener::tcp::TcpListener as HostTcpListener;
use knomosis_host::server::{Server as HostServer, ServerConfigBuilder};
use knomosis_indexer::cells::{
    balance_key, deal_count_key, deal_key, encode_amount, encode_count, encode_signer,
    jury_pool_key, kernel_cell, nonce_key, order_key, place_key, proposal_key, room_key, round_key,
    signer_key, SWAP_POOL_KEY,
};
use knomosis_indexer::indexer::Indexer;
use knomosis_storage::sqlite::SqliteStorage;

use crate::config::Config;
use crate::ledger::codec::{
    encode_deal, encode_jury_pool, encode_place, encode_pool, encode_proposal, encode_room,
    encode_round,
};
use crate::ledger::deal::{Deal, DealAction, JuryPool, Place, Terms};
use crate::ledger::event::Event;
use crate::ledger::room::{Charter, Effect, Outcome, Proposal, Room, RoomAction, VoteRule};
use crate::ledger::swap::{Pool, Round, RoundRecord, SwapAction, RESERVE_ACTOR};
use crate::mock_events::{bytes_of, Change, MockEvents};
use crate::mock_l1::MockL1;

/// The compressed public key of private key 1, the curve's generator.
const DEMO_PUBLIC_KEY: [u8; 33] = [
    0x02, 0x79, 0xbe, 0x66, 0x7e, 0xf9, 0xdc, 0xbb, 0xac, 0x55, 0xa0, 0x62, 0x95, 0xce, 0x87, 0x0b,
    0x07, 0x02, 0x9b, 0xfc, 0xdb, 0x2d, 0xce, 0x28, 0xd9, 0x59, 0xf2, 0x81, 0x5b, 0x16, 0xf8, 0x17,
    0x98,
];

/// The address of private key 1.
const DEMO_ADDRESS: [u8; 20] = [
    0x7e, 0x5f, 0x45, 0x52, 0x09, 0x1a, 0x69, 0x12, 0x5d, 0x5d, 0xfc, 0xb7, 0xb8, 0xc2, 0x65, 0x90,
    0x29, 0x39, 0x5b, 0xdf,
];

/// A live handle to the `--dev` mock upstreams.  Dropping it stops every mock
/// server (via the shared `stop` flag) and removes the temp directory; the
/// gateway holds it for the whole of [`crate::http::serve`].
pub struct DevProfile {
    /// The shared stop flag every mock server observes.
    stop: Arc<AtomicBool>,
    /// The mock host's thread, joined on drop.
    host: Option<JoinHandle<()>>,
    /// The mock event stream.
    _events: MockEvents,
    /// The mock L1 node.
    _l1: MockL1,
    /// The seeded-DB writer handle, held so the WAL stays live for the
    /// gateway's read-only reader (never used directly after seeding).
    _writer: SqliteStorage,
    /// The temp directory holding the seeded DB + event log, removed on drop.
    tempdir: PathBuf,
}

impl std::fmt::Debug for DevProfile {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DevProfile")
            .field("tempdir", &self.tempdir)
            .finish_non_exhaustive()
    }
}

impl Drop for DevProfile {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        if let Some(handle) = self.host.take() {
            let _ = handle.join();
        }
        // Best-effort temp cleanup (the OS reclaims it regardless on reboot).
        let _ = std::fs::remove_dir_all(&self.tempdir);
    }
}

/// What the `--dev` ledger says of every action, since its host accepts them all.
const DEMO_OUTLOOK: &str = r#"{"runs":true,"turn":"1","charge":"57600","conditions":[{"name":"paysSomething","text":"The amount must be more than 0.","holds":true,"values":[{"label":"the amount","value":"3"}],"change":[]}]}"#;

/// Errors standing up the `--dev` mock upstreams.
#[derive(Debug, thiserror::Error)]
pub enum DevError {
    /// A filesystem operation (temp dir / event log) failed.
    #[error("dev profile filesystem error: {0}")]
    Io(#[from] std::io::Error),
    /// Seeding the temp indexer database failed.
    #[error("dev profile indexer seed failed: {0}")]
    Seed(String),
    /// Building the mock host failed.
    #[error("dev profile mock host setup failed: {0}")]
    Host(String),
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

    // A unique temp directory (pid + a monotonic salt) for this dev run.
    let tempdir =
        std::env::temp_dir().join(format!("knx-gw-dev-{}-{}", std::process::id(), dev_salt()));
    std::fs::create_dir_all(&tempdir)?;

    // 1) Seed a real indexer-shaped DB and keep the writer alive for the WAL.
    let db_path = tempdir.join("index.db");
    let writer = seed_indexer_db(&db_path).map_err(DevError::Seed)?;
    config.indexer_db = Some(db_path);

    // 2) Mock host (submit) — a MockKernel over an ephemeral loopback port.
    let (host_addr, host) = spawn_mock_host(&stop)?;
    config.host_addr = Some(host_addr);

    // 3) The mock event stream: the seeded log, all of it final, and one
    // entry that never becomes so.
    let events = MockEvents::start()?;
    let log = demo_log();
    for (seq, entry) in (1..).zip(&log) {
        events.entry(seq, entry);
    }
    let last = log.len() as u64;
    events
        .open(1, 57_600)
        .settle(last)
        .entry(last + 1, &demo_live_entry())
        .outlook(DEMO_OUTLOOK);
    config.events_addr = Some(events.addr());

    // 4) The mock L1 node.
    let l1 = MockL1::start(&[(DEMO_ADDRESS, 4)], &[])?;
    config.l1_inbox = Some(l1.reader().clone());

    tracing::warn!(
        host = %host_addr,
        events = %events.addr(),
        indexer_db = ?config.indexer_db,
        "running in --dev mode against IN-PROCESS MOCK upstreams (not for production)"
    );
    Ok((
        config,
        DevProfile {
            stop,
            host: Some(host),
            _events: events,
            _l1: l1,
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
    for (seq, changes) in (1..).zip(demo_log()) {
        let (events, cells) = bytes_of(&changes);
        indexer
            .apply_entry(seq, &events, &cells)
            .map_err(|e| e.to_string())?;
    }
    Ok(writer)
}

/// Bind an ephemeral loopback `knomosis-host` listener over a `MockKernel`
/// (every submit → `Verdict::Ok`) and run it on a thread.  Returns the bound
/// address for the gateway's submit pool, and the thread.
fn spawn_mock_host(stop: &Arc<AtomicBool>) -> Result<(SocketAddr, JoinHandle<()>), DevError> {
    let listener = HostTcpListener::bind("127.0.0.1:0".parse().expect("loopback addr"))?;
    let addr = listener.local_addr()?;
    let config = ServerConfigBuilder::new()
        .tcp(listener)
        .build(Box::new(MockKernel::new()))
        .map_err(|e| DevError::Host(e.to_string()))?;
    let stop = Arc::clone(stop);
    let handle = std::thread::Builder::new()
        .name("knx-gw-dev-host".to_string())
        .spawn(move || HostServer::new(config).run(stop))?;
    Ok((addr, handle))
}

/// An account's balance goes from `old` to `new`.
fn balance(actor: u64, resource: u64, old: u64, new: u64) -> Change {
    let [old_value, new_value] = [old, new].map(Amount::from_u64);
    let changed = Event::BalanceChanged {
        resource,
        actor,
        old_value,
        new_value,
    };
    let cell = kernel_cell(&balance_key(actor, resource), &encode_amount(new_value));
    (changed, vec![cell])
}

/// The demo log, from seq 1.  The first entry is one transfer's two balance
/// changes.  Account 4 belongs to the address of private key 1, is a member of
/// room 1 and has proposed a payout there.  Account 1 has ordered a swap.
/// [`demo_deals`] come last.
fn demo_log() -> Vec<Vec<Change>> {
    let advanced = Event::NonceAdvanced {
        actor: 1,
        old_nonce: 0,
        new_nonce: 1,
    };
    let registered = Event::IdentityRegistered {
        actor: 4,
        key: DEMO_PUBLIC_KEY.to_vec(),
    };
    let mut log = vec![
        vec![balance(1, 0, 1000, 900), balance(2, 0, 0, 100)],
        vec![(advanced, vec![kernel_cell(&nonce_key(1), &encode_count(1))])],
        vec![balance(3, 0, 0, 500)],
        vec![balance(1, 1, 0, 25_000)],
        vec![(
            registered,
            vec![kernel_cell(
                &signer_key(4),
                &encode_signer(&DEMO_PUBLIC_KEY),
            )],
        )],
    ];
    log.extend(demo_room());
    log.extend([
        vec![
            balance(RESERVE_ACTOR, 0, 0, 10_000),
            balance(RESERVE_ACTOR, 1, 0, 20_000),
        ],
        vec![
            balance(1, 1, 25_000, 24_900),
            balance(RESERVE_ACTOR, 1, 20_000, 20_100),
            demo_order(),
        ],
    ]);
    log.extend(demo_deals());
    log
}

/// Account 2 opens room 1 and admits account 4, which proposes a payout.
fn demo_room() -> impl Iterator<Item = Vec<Change>> {
    let rule = VoteRule {
        quorum_bps: 5000,
        threshold_bps: 5000,
        min_approvals: 1,
        window: 10,
        delay: 5,
        grace: 20,
    };
    let charter = Charter {
        charter_hash: [1; 32],
        exit_address: [2; 20],
        charter_rule: rule,
        payout_rule: rule,
    };
    let room = |members| {
        let room = Room {
            registrar: 2,
            steward: 3,
            charter,
            members,
        };
        kernel_cell(&room_key(1), &encode_room(&room))
    };
    let effect = Effect::Payout {
        resource: 0,
        recipient: 1,
        amount: Amount::from_u64(5),
    };
    let proposal = Proposal {
        effect,
        rule,
        opened: 0,
        electorate: 1,
        approve: 0,
        reject: 0,
        abstain: 0,
        outcome: Outcome::Pending,
    };
    let open = RoomAction::Open {
        registrar: 2,
        steward: 3,
        charter,
    };
    let admit = RoomAction::SetRole {
        actor: 4,
        member: true,
    };
    let propose = RoomAction::Propose {
        proposal: 0,
        effect,
    };
    let proposed = kernel_cell(&proposal_key(1, 0), &encode_proposal(&proposal));
    [
        (2, open, room(0)),
        (2, admit, room(1)),
        (4, propose, proposed),
    ]
    .into_iter()
    .map(|(signer, action, cell)| {
        let done = Event::Room {
            signer,
            room: 1,
            action,
        };
        vec![(done, vec![cell])]
    })
}

/// Account 1 orders 100 BOLD's worth of ETH in round 0.
fn demo_order() -> Change {
    let amount = Amount::from_u64(100);
    let round = Round {
        eth_reserve: Amount::from_u64(10_000),
        bold_reserve: Amount::from_u64(20_000),
        bold_in: amount,
        ..Round::default()
    };
    let pool = Pool {
        round,
        ..Pool::default()
    };
    let record = RoundRecord { round, orders: 1 };
    let ordered = Event::Swap {
        signer: 1,
        action: SwapAction::Order {
            round: 0,
            from_resource: 1,
            amount,
            min_amount_out: Amount::from_u64(48),
        },
    };
    let cells = vec![
        kernel_cell(&SWAP_POOL_KEY, &encode_pool(&pool)),
        kernel_cell(&round_key(0), &encode_round(&record)),
        kernel_cell(&order_key(1, 0, 1), &encode_amount(amount)),
    ];
    (ordered, cells)
}

/// Account 2 opens jury pool 1, gives account 4 a place, and opens a deal with
/// it.
fn demo_deals() -> impl Iterator<Item = Vec<Change>> {
    let terms = Terms {
        agreement: [3; 32],
        resource: 0,
        payer: 2,
        agent: 2,
        payee: 4,
        pool: 1,
        amount: 60,
        fallback: 60,
        last: 480,
        min_pay: 1,
    };
    let pool = |places| {
        let pool = JuryPool {
            keeper: 2,
            places,
            resource: 0,
            max_deal: 1000,
        };
        kernel_cell(&jury_pool_key(1), &encode_jury_pool(&pool))
    };
    let place = Place {
        actor: 4,
        since: 0,
        left: None,
        removed: None,
    };
    let open_pool = DealAction::OpenPool {
        pool: 1,
        resource: 0,
        max_deal: 1000,
    };
    let set_place = DealAction::SetPlace {
        pool: 1,
        place: 0,
        juror: 4,
    };
    let placed = kernel_cell(&place_key(1, 0), &encode_place(&place));
    let opened = kernel_cell(&deal_key((2, 0)), &encode_deal(&Deal::open(terms, 0, 1)));
    let count = kernel_cell(&deal_count_key(2), &encode_count(1));
    [
        (open_pool, vec![pool(0)]),
        (set_place, vec![pool(1), placed]),
        (DealAction::Open { number: 0, terms }, vec![opened, count]),
    ]
    .into_iter()
    .map(|(action, cells)| vec![(Event::Deal { signer: 2, action }, cells)])
}

/// The entry behind the demo log: account 3 pays account 1.
fn demo_live_entry() -> Vec<Change> {
    vec![balance(3, 0, 500, 480), balance(1, 0, 900, 920)]
}

#[cfg(test)]
mod tests {
    use knomosis_indexer::cells::{balance_key, deal_key, order_key, proposal_key, room_key};
    use knomosis_storage::sqlite::SqliteStorage;
    use knomosis_storage::storage::Storage;

    use super::{start, DEMO_ADDRESS};
    use crate::config::Config;

    /// `start` stands up the mocks, rewrites the upstream config, and the
    /// dropped handle stops them cleanly.
    #[test]
    fn start_rewrites_config_and_seeds() {
        let base = Config::parse(&["knomosis-gateway".to_string()]).expect("default config");
        assert!(base.host_addr.is_none());
        let (config, profile) = start(base).expect("dev start");
        assert!(config.host_addr.is_some(), "mock host wired");
        assert!(config.events_addr.is_some(), "mock events wired");
        assert!(config.indexer_db.is_some(), "seeded DB wired");
        let db = SqliteStorage::open(config.indexer_db.unwrap()).expect("index opens");
        for key in [
            &balance_key(1, 1)[..],
            &room_key(1)[..],
            &proposal_key(1, 0)[..],
            &order_key(1, 0, 1)[..],
            &deal_key((2, 0))[..],
        ] {
            assert!(db.get(key).expect("read").is_some(), "{key:?} indexed");
        }
        let reader = config.l1_inbox.expect("mock L1 wired");
        assert_eq!(reader.of(&DEMO_ADDRESS).expect("it answers"), Some(4));
        assert_eq!(reader.of(&[0xaa; 20]).expect("it answers"), None);
        drop(profile); // stops the mock servers + removes the temp dir
    }
}
