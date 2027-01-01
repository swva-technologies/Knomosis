// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The system endpoints (G1.8): `GET /v1/info` (deployment + protocol
//! metadata) and `GET /readyz` (the upstream readiness probe).
//!
//! `/v1/info` reports the operator-configured deployment id, the host's wire `PROTOCOL_VERSION` constant (a single
//! source of truth — no hardcoded version), and the current indexer cursor.
//!
//! `/readyz` probes each configured upstream — the indexer (a fresh
//! cursor read over the read-only handle), the host (a bare TCP connect
//! within [`READINESS_PROBE_TIMEOUT`]) and its live event stream — and
//! answers `200` iff every probe is satisfied, else `503`.  An
//! **unconfigured** upstream is treated as satisfied (not blocking): a
//! read-only deployment configures only `--indexer-db`, so its readiness
//! gates on the indexer alone; the submit (G2) / SSE (G3) upstreams
//! activate when their addresses are configured.  `/healthz` (liveness)
//! stays a static `200` in the dispatcher — it asserts only that the
//! process is up.

use std::net::{SocketAddr, TcpStream};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use knomosis_indexer::cursor::read_cursor;
use serde::Serialize;

use crate::http::RouteOutcome;
use crate::problem::Problem;
use crate::state::AppState;

/// The TCP-connect deadline for an upstream readiness probe.  Kept short
/// so an orchestrator's readiness polling is not slowed by a dead
/// upstream; a configurable timeout lands with the full governor surface
/// (G1.3).
const READINESS_PROBE_TIMEOUT: Duration = Duration::from_secs(2);

/// How long a readiness result is served from cache before the probes
/// are run again.
///
/// **Why a cache is required rather than an optimisation.**  `/readyz`
/// is exempt from BOTH the auth gate ([`crate::auth::is_exempt_path`])
/// and the rate limiter (which returns early on the same exempt set),
/// so it is reachable by anyone who can open a socket, without a
/// credential and without a budget.  Each uncached call opens a TCP
/// connection to an internal upstream and reads the indexer — so an
/// unauthenticated caller could turn a cheap request stream into a
/// connection flood pointed at `knomosis-host`.
///
/// It is worse than the connection count alone suggests, because
/// [`probe_tcp`] BLOCKS for up to [`READINESS_PROBE_TIMEOUT`] and the
/// server is thread-per-connection: probing a DEAD upstream pins a
/// thread for two seconds per request, so the flood costs threads as
/// well as sockets, and costs most exactly when the system is already
/// unhealthy.
///
/// One second is chosen against the consumer rather than the
/// attacker: orchestrators poll readiness on a 1–10 s period, so a
/// result at most this stale changes no scheduling decision, while the
/// probe rate becomes independent of the request rate.
const READINESS_CACHE_TTL: Duration = Duration::from_secs(1);

/// The version of the gateway contract (`docs/api/gateway.openapi.yaml`
/// `info.version`) this build serves.  The contract is published with
/// each Knomosis release, so it is the release version itself: the
/// workspace version, kept in lockstep with `lakefile.lean`.  The test
/// `contract_version_matches_openapi_document` fails if the document
/// and the build disagree, and Licio pins this value
/// (`gateway_contract_version` in its `pin.config.json`).
pub const CONTRACT_VERSION: &str = env!("CARGO_PKG_VERSION");

/// The OpenAPI `Info` schema.  `submitProtocolVersion` /
/// `indexerSchemaVersion` are integers;
/// `indexerSeq` is a decimal string (the §2 bigint-as-string
/// discipline).  `indexerSchemaVersion` is `null` when reads are
/// disabled (no indexer to report).  `contractVersion` is the version
/// of `docs/api/gateway.openapi.yaml` this build serves, which is the
/// Knomosis release version (`CONTRACT_VERSION`); a consumer pins it.
#[derive(Serialize)]
struct InfoDto {
    #[serde(rename = "contractVersion")]
    contract_version: &'static str,
    #[serde(rename = "deploymentId")]
    deployment_id: String,
    #[serde(rename = "submitProtocolVersion")]
    submit_protocol_version: u32,
    #[serde(rename = "indexerSeq")]
    indexer_seq: String,
    #[serde(rename = "indexerSchemaVersion")]
    indexer_schema_version: Option<u32>,
    #[serde(rename = "depositsEnd")]
    deposits_end: Option<String>,
}

/// When L1 takes the deployment's last deposit, or `None` if the gateway has
/// no L1 node to ask or that one does not answer.
fn deposits_end(state: &AppState) -> Option<u64> {
    if let Some(end) = state.deposits_end.get() {
        return Some(*end);
    }
    match state.config.l1_inbox.as_ref()?.deposits_end() {
        Ok(end) => Some(*state.deposits_end.get_or_init(|| end)),
        Err(e) => {
            tracing::warn!(error = %e, "L1 did not say when deposits end");
            None
        }
    }
}

/// `GET /v1/info` — deployment + protocol metadata.
#[must_use]
pub fn info_view(state: &AppState) -> RouteOutcome {
    // The indexer cursor + schema version the gateway currently reflects:
    // live reads when reads are enabled, else "0" / null (no --indexer-db;
    // a submit-only deployment has no indexer).  An absent cursor cell
    // reads as 0; only a genuine backend error surfaces as a 500.
    let (indexer_seq, indexer_schema_version) = match &state.index {
        Some(index) => {
            let seq = match read_cursor(index.storage()) {
                Ok(seq) => seq,
                Err(e) => return read_failed("indexer cursor read failed", &e.to_string()),
            };
            let schema = match index.storage().schema_version() {
                Ok(v) => v,
                Err(e) => return read_failed("indexer schema version read failed", &e.to_string()),
            };
            (seq, Some(schema))
        }
        None => (0, None),
    };
    let dto = InfoDto {
        contract_version: CONTRACT_VERSION,
        deployment_id: state.config.deployment_id.clone(),
        submit_protocol_version: knomosis_host::PROTOCOL_VERSION,
        indexer_seq: indexer_seq.to_string(),
        indexer_schema_version,
        deposits_end: deposits_end(state).map(|end| end.to_string()),
    };
    let body = serde_json::to_string(&dto).unwrap_or_else(|_| "{}".to_string());
    RouteOutcome::json(200, body)
}

/// How many slots the longest action has.  Each slot's price is rounded up.
const MAX_ACTION_SLOTS: u64 = 10;

/// How many turns behind the open one an action may still run in: about an
/// hour.
const TURNS_AHEAD: u64 = 10;

/// The OpenAPI `Limits` schema.
#[derive(Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "camelCase")]
struct LimitsDto {
    turn: String,
    max_charge: String,
    last_turn: String,
}

impl LimitsDto {
    /// Twice what an action costs that has a posting to itself, so that it
    /// runs even if fees double before its turn is posted.
    fn new(turn: u64, charge: u64) -> Self {
        let max_charge = charge.saturating_add(MAX_ACTION_SLOTS).saturating_mul(2);
        Self {
            turn: turn.to_string(),
            max_charge: max_charge.to_string(),
            last_turn: turn.saturating_add(TURNS_AHEAD).to_string(),
        }
    }
}

/// `GET /v1/limits` — limits to propose to whoever signs an action now.
#[must_use]
pub fn limits_view(state: &AppState) -> RouteOutcome {
    let open = state.index.as_ref().and_then(|index| index.open_turn());
    let Some((turn, charge)) = open.filter(|(_, charge)| *charge != 0) else {
        return Problem::new("limits-unavailable", "Limits Unavailable", 503)
            .with_detail("no turn is open that this gateway knows the price of")
            .into_outcome();
    };
    let limits = LimitsDto::new(turn, charge);
    let body = serde_json::to_string(&limits).unwrap_or_else(|_| "{}".to_string());
    RouteOutcome::json(200, body)
}

/// The cached readiness result and when it was taken.
///
/// Lives in [`crate::state::AppState`] so every connection thread
/// shares one.  See [`READINESS_CACHE_TTL`] for why this exists.
///
/// Two locks, deliberately: the SAMPLE lock is held only for the
/// microseconds a read or write takes and NEVER across a probe, so a
/// caller can always read the last sample immediately; the PROBE
/// permit is what one thread holds for the duration of a probe round,
/// so at most one probe is in flight.  A single mutex protecting both
/// cannot provide "serve the stale sample while a probe runs" — the
/// prober would hold the only lock for up to the 2 s connect timeout
/// per dead upstream, and every reader would queue behind it, which is
/// the thread-pinning this cache exists to remove.
#[derive(Debug, Default)]
pub struct ReadinessCache {
    /// The last taken sample.  `None` until the first probe completes.
    sample: Mutex<Option<CachedReadiness>>,
    /// The probe permit.  Held across a probe; acquired with
    /// `try_lock` so a caller that loses the race serves the stale
    /// sample instead of waiting.
    probing: Mutex<()>,
}

/// One taken readiness sample.
#[derive(Clone, Copy, Debug)]
struct CachedReadiness {
    taken_at: Instant,
    host: bool,
    events: bool,
    indexer: bool,
}

impl ReadinessCache {
    /// Read the last sample, if any.  The lock is held only for the
    /// copy; a poisoned lock (a panic while writing) still yields the
    /// value, because readiness must keep answering.
    fn read(&self) -> Option<CachedReadiness> {
        match self.sample.lock() {
            Ok(guard) => *guard,
            Err(poisoned) => *poisoned.into_inner(),
        }
    }

    /// Publish a fresh sample.  Same momentary-lock discipline.
    fn write(&self, value: CachedReadiness) {
        match self.sample.lock() {
            Ok(mut guard) => *guard = Some(value),
            Err(poisoned) => *poisoned.into_inner() = Some(value),
        }
    }

    /// Serve a readiness sample, probing only if the cache is cold or
    /// stale.
    ///
    /// Concurrency contract, pinned by
    /// `a_probe_in_flight_does_not_block_other_callers`:
    ///
    ///   * at most ONE probe is in flight at a time (the permit);
    ///   * while it is, every other caller is served the previous
    ///     sample IMMEDIATELY — it does not queue behind the probe,
    ///     because queueing would reintroduce the thread-pinning this
    ///     cache exists to remove, just on a mutex instead of a
    ///     socket.  A slightly older sample is the right trade: those
    ///     callers were going to receive a sample from within the TTL
    ///     regardless;
    ///   * the single case that waits is a COLD cache (no sample ever
    ///     taken), where there is nothing to serve.  That happens once
    ///     per process.
    fn sample<F: FnOnce() -> CachedReadiness>(&self, probe: F) -> CachedReadiness {
        // Fast path: a fresh sample.
        if let Some(cached) = self.read() {
            if cached.taken_at.elapsed() < READINESS_CACHE_TTL {
                return cached;
            }
        }
        // Stale or cold: try to become the prober.
        match self.probing.try_lock() {
            Ok(_permit) => {
                // Re-check under the permit: another prober may have
                // refreshed between the fast path and here.
                if let Some(cached) = self.read() {
                    if cached.taken_at.elapsed() < READINESS_CACHE_TTL {
                        return cached;
                    }
                }
                let fresh = probe();
                self.write(fresh);
                fresh
            }
            Err(std::sync::TryLockError::Poisoned(poisoned)) => {
                // A prior prober panicked while holding the permit.
                // Take it over and probe afresh.
                let _permit = poisoned.into_inner();
                let fresh = probe();
                self.write(fresh);
                fresh
            }
            Err(std::sync::TryLockError::WouldBlock) => {
                // A probe is in flight on another thread.  Serve the
                // stale sample immediately.
                if let Some(cached) = self.read() {
                    return cached;
                }
                // Cold cache: nothing to serve, so wait for the
                // in-flight probe and read its result.
                let _permit = match self.probing.lock() {
                    Ok(guard) => guard,
                    Err(poisoned) => poisoned.into_inner(),
                };
                if let Some(cached) = self.read() {
                    return cached;
                }
                // The prober died before publishing; probe ourselves
                // (still holding the permit, so no stampede).
                let fresh = probe();
                self.write(fresh);
                fresh
            }
        }
    }
}

/// The OpenAPI `Readiness` schema: the overall `ready` flag plus the
/// per-upstream booleans.  The four-boolean shape is fixed by the
/// contract (`{ready, host, events, indexer}`), so the
/// `struct_excessive_bools` heuristic (which suggests a state machine)
/// does not apply — this is a wire DTO, not control flow.
#[allow(clippy::struct_excessive_bools)]
#[derive(Serialize)]
struct ReadinessDto {
    ready: bool,
    host: bool,
    events: bool,
    indexer: bool,
}

/// `GET /readyz` — probe every configured upstream.  Answers `200` when
/// all probes are satisfied, else `503`; the `Readiness` body carries
/// the per-probe booleans in both cases (per the contract).
#[must_use]
pub fn readyz(state: &AppState) -> RouteOutcome {
    let sample = state.readiness.sample(|| CachedReadiness {
        taken_at: Instant::now(),
        indexer: probe_indexer(state),
        host: probe_tcp(state.config.host_addr),
        events: probe_events(state),
    });
    let (indexer, host, events) = (sample.indexer, sample.host, sample.events);
    let ready = indexer && host && events;
    let dto = ReadinessDto {
        ready,
        host,
        events,
        indexer,
    };
    let body = serde_json::to_string(&dto).unwrap_or_else(|_| "{}".to_string());
    let status = if ready { 200 } else { 503 };
    RouteOutcome::json(status, body)
}

/// Probe the indexer: a fresh cursor read over the held read-only
/// handle confirms the database is still queryable.  An unconfigured
/// indexer (no `--indexer-db`) is satisfied (not blocking).
fn probe_indexer(state: &AppState) -> bool {
    match &state.index {
        Some(index) => read_cursor(index.storage()).is_ok(),
        None => true,
    }
}

/// Whether the host's live event stream is up.  Without `--events-addr`
/// there is none to wait for.
fn probe_events(state: &AppState) -> bool {
    let connected = || state.index.as_ref().is_some_and(|index| index.connected());
    state.config.events_addr.is_none() || connected()
}

/// Probe an upstream by a bare TCP connect within
/// [`READINESS_PROBE_TIMEOUT`].  An unconfigured address (`None`) is
/// satisfied (not blocking).
fn probe_tcp(addr: Option<SocketAddr>) -> bool {
    match addr {
        None => true,
        Some(a) => TcpStream::connect_timeout(&a, READINESS_PROBE_TIMEOUT).is_ok(),
    }
}

/// A `500` problem for an unexpected read-backend failure.
fn read_failed(title: &str, detail: &str) -> RouteOutcome {
    Problem::new("read-failed", title, 500)
        .with_detail(detail.to_string())
        .into_outcome()
}

#[cfg(test)]
mod tests {
    use super::{info_view, readyz, CONTRACT_VERSION, READINESS_CACHE_TTL};
    use crate::config::Config;
    use crate::mock_l1::{MockL1, DEPOSITS_END};
    use crate::state::AppState;
    use knomosis_indexer::cursor::{ensure_identifier, CURSOR_KEY};
    use knomosis_indexer::INDEXER_IDENTIFIER;
    use knomosis_storage::sqlite::SqliteStorage;
    use knomosis_storage::storage::Storage;
    use std::net::{SocketAddr, TcpListener};
    use std::time::{Duration, Instant};

    /// Seed an indexer DB with the given cursor; return the tempdir, the
    /// LIVE writer, and the on-disk path (opened read-only by `AppState`).
    fn seeded_indexer(cursor: u64) -> (tempfile::TempDir, SqliteStorage, std::path::PathBuf) {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("index.db");
        let writer = SqliteStorage::open(&path).unwrap();
        ensure_identifier(&writer, INDEXER_IDENTIFIER).expect("seed indexer identity");
        writer.put(CURSOR_KEY, &cursor.to_be_bytes()).unwrap();
        (dir, writer, path)
    }

    #[test]
    fn info_reports_config_and_protocol_versions() {
        let (_dir, writer, path) = seeded_indexer(4242);
        let mut cfg = Config::test_default();
        cfg.indexer_db = Some(path);
        cfg.deployment_id = "knx-devnet".to_string();
        let state = AppState::new(cfg).expect("open state");

        let o = info_view(&state);
        assert_eq!(o.status, 200);
        assert_eq!(o.content_type, "application/json");
        let v: serde_json::Value = serde_json::from_str(&o.body).unwrap();
        assert_eq!(v["contractVersion"], CONTRACT_VERSION);
        assert_eq!(v["deploymentId"], "knx-devnet");
        assert_eq!(v["submitProtocolVersion"], knomosis_host::PROTOCOL_VERSION);
        assert_eq!(v["indexerSeq"], "4242");
        // The indexer schema version is reported when reads are enabled.
        assert_eq!(
            v["indexerSchemaVersion"],
            knomosis_storage::schema::SCHEMA_VERSION
        );
        drop(writer);
    }

    #[test]
    fn info_without_indexer_reports_zero_seq_and_finalized_default() {
        let state = AppState::new(Config::test_default()).expect("open state");
        let o = info_view(&state);
        let v: serde_json::Value = serde_json::from_str(&o.body).unwrap();
        assert_eq!(v["indexerSeq"], "0");
        assert_eq!(v["deploymentId"], "");
        // No indexer → null schema version.
        assert!(v["indexerSchemaVersion"].is_null());
        // No L1 node → nobody to ask.
        assert!(v["depositsEnd"].is_null());
        drop(state);
    }

    #[test]
    fn info_says_until_when_l1_takes_deposits() {
        let l1 = MockL1::start(&[], &[]).expect("a port");
        let mut cfg = Config::test_default();
        cfg.l1_inbox = Some(l1.reader().clone());
        let state = AppState::new(cfg).expect("open state");
        let end = || -> serde_json::Value {
            let info: serde_json::Value =
                serde_json::from_str(&info_view(&state).body).expect("JSON");
            info["depositsEnd"].clone()
        };
        assert_eq!(end(), DEPOSITS_END.to_string());
        // It is asked once.
        drop(l1);
        assert_eq!(end(), DEPOSITS_END.to_string());
    }

    #[test]
    fn readyz_with_no_upstreams_is_ready() {
        // No indexer, no host, no events → every probe is "not
        // blocking" → ready.
        let state = AppState::new(Config::test_default()).expect("open state");
        let o = readyz(&state);
        assert_eq!(o.status, 200);
        let v: serde_json::Value = serde_json::from_str(&o.body).unwrap();
        assert_eq!(v["ready"], true);
        assert_eq!(v["host"], true);
        assert_eq!(v["events"], true);
        assert_eq!(v["indexer"], true);
        drop(state);
    }

    #[test]
    fn readyz_probes_configured_indexer() {
        let (_dir, writer, path) = seeded_indexer(7);
        let mut cfg = Config::test_default();
        cfg.indexer_db = Some(path);
        let state = AppState::new(cfg).expect("open state");
        let o = readyz(&state);
        assert_eq!(o.status, 200);
        let v: serde_json::Value = serde_json::from_str(&o.body).unwrap();
        assert_eq!(v["indexer"], true);
        assert_eq!(v["ready"], true);
        drop(writer);
    }

    /// **The non-blocking contract.**  A caller arriving while a
    /// probe is in flight is served the previous sample immediately —
    /// it does not queue behind the probe.
    ///
    /// This is the property the two-lock design exists for, and the
    /// one a single-mutex cache cannot provide: there, the prober
    /// holds the only lock for up to the 2 s connect timeout per dead
    /// upstream, and every concurrent `/readyz` pins a thread behind
    /// it — worst exactly when an upstream is down and readiness is
    /// being polled hardest.  The probe here blocks on a channel until
    /// the test releases it, so "in flight" is a certainty rather than
    /// a race; the reader's result arrives through a watchdog channel
    /// so a regression fails with a message instead of deadlocking the
    /// suite.
    #[test]
    fn a_probe_in_flight_does_not_block_other_callers() {
        use std::sync::mpsc;
        use std::sync::Arc;

        let cache = Arc::new(super::ReadinessCache::default());
        // Seed a STALE sample (twice the TTL old) so the next caller
        // must probe rather than hit the fast path.
        cache.write(super::CachedReadiness {
            taken_at: Instant::now()
                .checked_sub(READINESS_CACHE_TTL * 2)
                .expect("the monotonic clock has more than 2s of history"),
            host: true,
            events: true,
            indexer: true,
        });

        let (started_tx, started_rx) = mpsc::channel::<()>();
        let (release_tx, release_rx) = mpsc::channel::<()>();
        let prober = {
            let cache = Arc::clone(&cache);
            std::thread::spawn(move || {
                cache.sample(|| {
                    started_tx.send(()).expect("test alive");
                    release_rx.recv().expect("released");
                    super::CachedReadiness {
                        taken_at: Instant::now(),
                        host: false,
                        events: true,
                        indexer: true,
                    }
                })
            })
        };
        started_rx.recv().expect("the probe is in flight");

        // A second caller must be served the STALE sample now, without
        // waiting for the probe.  Its own probe closure must never run
        // -- one probe at a time is the other half of the contract.
        let (served_tx, served_rx) = mpsc::channel();
        let reader = {
            let cache = Arc::clone(&cache);
            std::thread::spawn(move || {
                let served = cache.sample(|| panic!("a second probe ran while one was in flight"));
                served_tx.send(served).expect("test alive");
            })
        };
        if let Ok(served) = served_rx.recv_timeout(Duration::from_secs(2)) {
            assert!(served.host, "the STALE sample is what gets served");
        } else {
            let _ = release_tx.send(());
            panic!(
                "the caller queued behind the in-flight probe instead of \
                 being served the stale sample"
            );
        }
        reader.join().expect("reader exits");

        release_tx.send(()).expect("prober alive");
        let fresh = prober.join().expect("prober exits");
        assert!(!fresh.host, "the prober received its own fresh sample");
        assert!(
            !cache.read().expect("published").host,
            "...and published it for the next caller"
        );
    }

    /// **The amplification bound.**  Repeated `/readyz` calls inside
    /// the TTL probe the upstream ONCE.
    ///
    /// `/readyz` is exempt from auth and from the rate limiter, so
    /// without the cache each call opens a fresh TCP connection to
    /// every configured upstream and an unauthenticated caller turns
    /// one request into three.  Counted at the LISTENER — the number
    /// of accepted connections is the amplification factor, so this
    /// measures the property directly rather than asserting the cache
    /// was consulted.
    #[test]
    fn readyz_probes_are_coalesced_within_the_ttl() {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
        let live: SocketAddr = listener.local_addr().expect("addr");
        listener.set_nonblocking(true).expect("nonblocking");

        let mut cfg = Config::test_default();
        cfg.host_addr = Some(live);
        let state = AppState::new(cfg).expect("open state");

        for _ in 0..25 {
            let o = readyz(&state);
            assert_eq!(o.status, 200, "every call still answers");
        }

        let mut accepted = 0;
        while listener.accept().is_ok() {
            accepted += 1;
        }
        assert_eq!(
            accepted, 1,
            "25 calls must cost ONE upstream connection, not 25"
        );
    }

    /// ...and the cache expires, so readiness is not frozen.
    ///
    /// The negative control for the case above: a cache that never
    /// re-probed would pass it while reporting a dead upstream as
    /// healthy forever, which is worse than the amplification it
    /// fixes.
    #[test]
    fn readyz_reprobes_after_the_ttl_expires() {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
        let live: SocketAddr = listener.local_addr().expect("addr");
        listener.set_nonblocking(true).expect("nonblocking");

        let mut cfg = Config::test_default();
        cfg.host_addr = Some(live);
        let state = AppState::new(cfg).expect("open state");

        let _ = readyz(&state);
        std::thread::sleep(READINESS_CACHE_TTL + Duration::from_millis(50));
        let _ = readyz(&state);

        let mut accepted = 0;
        while listener.accept().is_ok() {
            accepted += 1;
        }
        assert_eq!(accepted, 2, "a call after the TTL probes again");
    }

    #[test]
    fn readyz_live_host_probe_succeeds_dead_one_fails() {
        // A bound listener accepts the probe's connect → host = true.
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
        let live: SocketAddr = listener.local_addr().expect("addr");
        let mut cfg = Config::test_default();
        cfg.host_addr = Some(live);
        let state = AppState::new(cfg).expect("open state");
        let o = readyz(&state);
        let v: serde_json::Value = serde_json::from_str(&o.body).unwrap();
        assert_eq!(v["host"], true);
        assert_eq!(v["ready"], true);
        drop(state);

        // Bind then drop a listener to obtain an address nothing listens
        // on → the connect fails → host = false → 503.
        let probe = TcpListener::bind("127.0.0.1:0").expect("bind");
        let dead: SocketAddr = probe.local_addr().expect("addr");
        drop(probe);
        let mut cfg = Config::test_default();
        cfg.host_addr = Some(dead);
        let state = AppState::new(cfg).expect("open state");
        let o = readyz(&state);
        assert_eq!(o.status, 503);
        let v: serde_json::Value = serde_json::from_str(&o.body).unwrap();
        assert_eq!(v["host"], false);
        assert_eq!(v["ready"], false);
        // The other probes remain satisfied.
        assert_eq!(v["events"], true);
        assert_eq!(v["indexer"], true);
        drop(state);

        // Keep the live listener alive until the end so its port is not
        // reused by the "dead" bind above.
        drop(listener);
    }

    /// The OpenAPI document's `info.version` is the version this build
    /// reports as `contractVersion` (LI.5): a release that changes one
    /// without the other fails here, so Licio's pin names exactly the
    /// contract the gateway serves.
    #[test]
    fn contract_version_matches_openapi_document() {
        let doc = include_str!("../../../docs/api/gateway.openapi.yaml");
        let mut in_info = false;
        let mut version = None;
        for line in doc.lines() {
            if line == "info:" {
                in_info = true;
                continue;
            }
            if in_info {
                if !line.starts_with(' ') && !line.is_empty() {
                    break;
                }
                if let Some(rest) = line.strip_prefix("  version:") {
                    version = Some(rest.trim().trim_matches('"').to_string());
                    break;
                }
            }
        }
        assert_eq!(version.as_deref(), Some(CONTRACT_VERSION));
    }
}
