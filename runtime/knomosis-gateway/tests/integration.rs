// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Gateway integration tests: the read **and** submit paths served
//! end-to-end over the gateway's **own** HTTP listener
//! (`spawn_plain_listener`, thread-per-connection, no `tiny_http`), against a
//! seeded read-only indexer SQLite database (reads) and a `MockHost`
//! (submit), through the full pipeline (auth → rate-limit → route →
//! dispatch → read / host round-trip).
//!
//! Covers: the `Balance` / `BalanceList` / `BudgetView` / `PoolView`
//! contract shapes over HTTP; `ETag` + `If-None-Match` → `304`; the
//! fail-closed auth gate (401 / 403) + rate-limit (429) on reads; a
//! concurrent-write chaos case (reads stay available, well-formed, and
//! cursor-monotonic — §3.6 eventual consistency); `POST /v1/actions`
//! (octet-stream / json+base64 intake, §5 verdict mapping, 503/415/413
//! backpressure); and the `Idempotency-Key` replay cache (a duplicate key
//! returns the cached response with no second host round-trip).

use knomosis_amount::Amount;
use std::fmt::Write as _;
use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use knomosis_gateway::config::{Config, LogFormat, SseConfig};
use knomosis_gateway::http::spawn_plain_listener;
use knomosis_gateway::ledger::event::Event;
use knomosis_gateway::mock_events::MockEvents;
use knomosis_gateway::state::AppState;
use knomosis_host::frame::read_frame;
use knomosis_host::verdict::{Verdict, VerdictResponse};
use knomosis_indexer::cells::{
    balance_key, budget_key, encode_amount, encode_count, kernel_cell,
};
use knomosis_indexer::cursor::{ensure_identifier, CURSOR_KEY};
use knomosis_indexer::indexer::Indexer;
use knomosis_indexer::INDEXER_IDENTIFIER;
use knomosis_storage::sqlite::SqliteStorage;
use knomosis_storage::storage::Storage;

/// The bearer token the harness accepts.
const TOKEN: &str = "integration-token";

/// A running gateway over a seeded read-only indexer, with the live
/// writer kept open (WAL) so the chaos test can mutate concurrently.
struct Harness {
    _dir: tempfile::TempDir,
    writer: Arc<SqliteStorage>,
    state: Arc<AppState>,
    // The accept thread's join handle; the `Drop` sets the shutdown flag and
    // joins it (the own-stack listener has a graceful drain, unlike the old
    // detached `tiny_http` pool).
    accept: Option<JoinHandle<()>>,
    addr: SocketAddr,
}

impl Drop for Harness {
    fn drop(&mut self) {
        self.state.shutdown.store(true, Ordering::SeqCst);
        if let Some(handle) = self.accept.take() {
            let _ = handle.join();
        }
    }
}

/// Start the gateway with rate limiting disabled and no submit host (the
/// common case for the read-path assertions).
fn start_harness() -> Harness {
    start_harness_full(0, None)
}

/// Start the gateway with the given rate cap and no submit host.
fn start_harness_rps(rate_limit_rps: u32) -> Harness {
    start_harness_full(rate_limit_rps, None)
}

/// Seed the indexer DB (balances, budget, pool, cursor) and start the
/// gateway over it (read-only) with a 4-thread handler pool, the given
/// per-credential rate cap (`0` = disabled), and an optional submit host
/// upstream (`--host-addr`).
fn start_harness_full(rate_limit_rps: u32, host_addr: Option<SocketAddr>) -> Harness {
    start_harness_cfg(rate_limit_rps, host_addr, None, SseConfig::default())
}

/// Start the gateway over the event stream of `host`, and follow it.
fn start_harness_events(host: &MockEvents, sse: SseConfig) -> Harness {
    let h = start_harness_cfg(0, None, Some(host.addr()), sse);
    let index = Arc::clone(h.state.index.as_ref().expect("index present"));
    let follower = Arc::clone(&index);
    let (addr, shutdown) = (host.addr(), Arc::clone(&h.state.shutdown));
    thread::spawn(move || follower.follow(addr, &shutdown));
    assert!(wait(|| index.connected()), "the index follows the host");
    h
}

/// Poll `done` for some seconds.
fn wait(done: impl Fn() -> bool) -> bool {
    let end = std::time::Instant::now() + Duration::from_secs(5);
    while std::time::Instant::now() < end {
        if done() {
            return true;
        }
        thread::sleep(Duration::from_millis(10));
    }
    done()
}

/// The full harness builder: a seeded read-only indexer + a 4-thread pool,
/// with optional submit-host and events upstreams.
fn start_harness_cfg(
    rate_limit_rps: u32,
    host_addr: Option<SocketAddr>,
    events_addr: Option<SocketAddr>,
    sse: SseConfig,
) -> Harness {
    let dir = tempfile::tempdir().expect("tempdir");
    let db_path = dir.path().join("index.db");
    let token_path = dir.path().join("tokens");
    std::fs::write(&token_path, TOKEN).expect("write token file");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&token_path, std::fs::Permissions::from_mode(0o600))
            .expect("chmod token file");
    }

    let writer = SqliteStorage::open(&db_path).expect("open writer");
    ensure_identifier(&writer, INDEXER_IDENTIFIER).expect("seed indexer identity");
    // Balances: actor 7 holds resources 0 (1000) and 1 (250); actor 9 a
    // distinct balance (must be excluded from actor 7's list).
    writer
        .put(&balance_key(7, 0), &encode_amount(Amount::from_u64(1000)))
        .unwrap();
    writer
        .put(&balance_key(7, 1), &encode_amount(Amount::from_u64(250)))
        .unwrap();
    writer
        .put(&balance_key(9, 0), &encode_amount(Amount::from_u64(5)))
        .unwrap();
    // Budget: 70 units left.
    writer
        .put(&budget_key(7), &encode_count(70))
        .unwrap();
    // Gas pool: 640 wei of ETH.
    writer
        .put(&balance_key(1, 0), &encode_amount(Amount::from_u64(640)))
        .unwrap();
    // Cursor.
    writer.put(CURSOR_KEY, &42u64.to_be_bytes()).unwrap();

    let config = Config {
        listen: "127.0.0.1:0".parse().unwrap(),
        max_connections: 4,
        indexer_db: Some(db_path),
        deployment_id: "knx-integration".to_string(),
        host_addr,
        events_addr,
        l1_inbox: None,
        auth_token_file: Some(token_path),
        rate_limit_rps,
        host_pool_size: 8,
        host_max_inflight: 8,
        request_deadline_ms: 5000,
        idempotency_ttl_secs: 60,
        sse,
        tls: None,
        cors_origin: None,
        log_format: LogFormat::Json,
        dev: false,
    };
    let state = Arc::new(AppState::new(config).expect("open read-only state + load tokens"));
    let (addr, accept) =
        spawn_plain_listener(&state.config, &state).expect("spawn plaintext listener");

    Harness {
        _dir: dir,
        writer: Arc::new(writer),
        state,
        accept: Some(accept),
        addr,
    }
}

/// A parsed HTTP response.
struct Resp {
    status: u16,
    headers: Vec<(String, String)>,
    body: String,
}

impl Resp {
    /// The first header value matching `name` (case-insensitive).
    fn header(&self, name: &str) -> Option<&str> {
        self.headers
            .iter()
            .find(|(n, _)| n.eq_ignore_ascii_case(name))
            .map(|(_, v)| v.as_str())
    }

    /// The body parsed as JSON.
    fn json(&self) -> serde_json::Value {
        serde_json::from_str(&self.body).expect("response body is JSON")
    }
}

/// `GET path` against the harness with optional bearer token + optional
/// `If-None-Match`, returning the parsed response.
///
/// Reads the response by its `Content-Length` rather than waiting for the
/// socket to close, so it is correct whether or not the (persistent)
/// server keeps the connection alive.  A `304` (no body) is recognised by
/// an absent / zero `Content-Length`.
fn http_get(addr: SocketAddr, path: &str, token: Option<&str>, inm: Option<&str>) -> Resp {
    let mut stream = TcpStream::connect(addr).expect("connect");
    stream
        .set_read_timeout(Some(std::time::Duration::from_secs(10)))
        .ok();
    let mut req = format!("GET {path} HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n");
    if let Some(t) = token {
        let _ = write!(req, "Authorization: Bearer {t}\r\n");
    }
    if let Some(m) = inm {
        let _ = write!(req, "If-None-Match: {m}\r\n");
    }
    req.push_str("\r\n");
    stream.write_all(req.as_bytes()).expect("write request");
    read_http_response(&mut stream)
}

/// `POST path` with a `Content-Type` + body and an optional bearer token.
fn http_post(
    addr: SocketAddr,
    path: &str,
    content_type: &str,
    body: &[u8],
    token: Option<&str>,
) -> Resp {
    http_post_full(addr, path, content_type, body, token, None)
}

/// `POST path` with an `Idempotency-Key` header.
fn http_post_idem(
    addr: SocketAddr,
    path: &str,
    content_type: &str,
    body: &[u8],
    token: Option<&str>,
    idem: &str,
) -> Resp {
    http_post_full(addr, path, content_type, body, token, Some(idem))
}

/// The shared POST core: `Content-Type` + body + optional bearer token +
/// optional `Idempotency-Key`.
fn http_post_full(
    addr: SocketAddr,
    path: &str,
    content_type: &str,
    body: &[u8],
    token: Option<&str>,
    idem: Option<&str>,
) -> Resp {
    let mut stream = TcpStream::connect(addr).expect("connect");
    stream
        .set_read_timeout(Some(std::time::Duration::from_secs(10)))
        .ok();
    let mut head = format!(
        "POST {path} HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\
         Content-Type: {content_type}\r\nContent-Length: {}\r\n",
        body.len()
    );
    if let Some(t) = token {
        let _ = write!(head, "Authorization: Bearer {t}\r\n");
    }
    if let Some(k) = idem {
        let _ = write!(head, "Idempotency-Key: {k}\r\n");
    }
    head.push_str("\r\n");
    let mut bytes = head.into_bytes();
    bytes.extend_from_slice(body);
    stream.write_all(&bytes).expect("write request");
    read_http_response(&mut stream)
}

/// Read a `Content-Length`-framed HTTP response (correct whether or not
/// the persistent server keeps the connection alive).
fn read_http_response(stream: &mut TcpStream) -> Resp {
    let mut buf: Vec<u8> = Vec::new();
    let mut chunk = [0u8; 4096];
    loop {
        if let Some(resp) = try_parse(&buf) {
            return resp;
        }
        match stream.read(&mut chunk) {
            // EOF, or a read timeout — stop and parse what we have.
            Ok(0) | Err(_) => break,
            Ok(n) => buf.extend_from_slice(&chunk[..n]),
        }
    }
    try_parse(&buf).expect("a complete HTTP response")
}

/// Parse a raw response buffer iff it holds the full header block plus
/// `Content-Length` body bytes; otherwise `None` (read more).
fn try_parse(buf: &[u8]) -> Option<Resp> {
    let raw = String::from_utf8_lossy(buf);
    let (head, rest) = raw.split_once("\r\n\r\n")?;
    let mut lines = head.lines();
    let status = lines
        .next()
        .and_then(|l| l.split_whitespace().nth(1))
        .and_then(|s| s.parse::<u16>().ok())?;
    let headers: Vec<(String, String)> = lines
        .filter_map(|l| {
            l.split_once(": ")
                .map(|(n, v)| (n.to_string(), v.to_string()))
        })
        .collect();
    let content_length: usize = headers
        .iter()
        .find(|(n, _)| n.eq_ignore_ascii_case("content-length"))
        .and_then(|(_, v)| v.trim().parse().ok())
        .unwrap_or(0);
    // Only complete once the body has fully arrived.
    if rest.len() < content_length {
        return None;
    }
    Some(Resp {
        status,
        headers,
        body: rest[..content_length].to_string(),
    })
}

/// An authenticated GET (the common case).
fn get(addr: SocketAddr, path: &str) -> Resp {
    http_get(addr, path, Some(TOKEN), None)
}

#[test]
fn balance_list_endpoint_serves_contract_json() {
    let h = start_harness();
    let r = get(h.addr, "/v1/actors/7/balances");
    assert_eq!(r.status, 200);
    assert_eq!(r.header("Content-Type"), Some("application/json"));
    assert_eq!(r.header("X-Knomosis-Seq"), Some("42"));
    let v = r.json();
    assert_eq!(v["actorId"], "7");
    assert_eq!(v["seq"], "42");
    let balances = v["balances"].as_array().unwrap();
    assert_eq!(balances.len(), 2); // actor 9 excluded
    let amounts: Vec<&str> = balances
        .iter()
        .map(|b| b["amount"].as_str().unwrap())
        .collect();
    assert!(amounts.contains(&"1000"));
    assert!(amounts.contains(&"250"));
}

#[test]
fn single_balance_and_budget_and_pool_endpoints() {
    let h = start_harness();

    let r = get(h.addr, "/v1/actors/7/balances/0");
    assert_eq!(r.status, 200);
    assert_eq!(r.json()["amount"], "1000");

    let r = get(h.addr, "/v1/actors/7/budget");
    assert_eq!(r.status, 200);
    let v = r.json();
    assert_eq!(v["remaining"], "70");
    assert_eq!(v["seq"], "42");

    let r = get(h.addr, "/v1/pools/1?resource=0");
    assert_eq!(r.status, 200);
    let v = r.json();
    assert_eq!(v["poolId"], "1");
    assert_eq!(v["balance"], "640");
}

#[test]
fn etag_revalidation_returns_304() {
    let h = start_harness();
    // First read: capture the weak ETag.
    let first = get(h.addr, "/v1/actors/7/balances");
    assert_eq!(first.status, 200);
    let etag = first.header("ETag").expect("ETag present").to_string();
    assert!(etag.starts_with("W/\"7-42.42."), "{etag}");

    // Re-request with If-None-Match → 304 Not Modified, empty body, ETag
    // preserved.
    let second = http_get(h.addr, "/v1/actors/7/balances", Some(TOKEN), Some(&etag));
    assert_eq!(second.status, 304);
    assert!(second.body.is_empty());
    assert_eq!(second.header("ETag"), Some(etag.as_str()));

    // A stale validator does NOT 304.
    let stale = http_get(
        h.addr,
        "/v1/actors/7/balances",
        Some(TOKEN),
        Some("W/\"7-1\""),
    );
    assert_eq!(stale.status, 200);
}

#[test]
fn auth_gate_enforced_on_reads() {
    let h = start_harness();
    // No credential → 401.
    let unauth = http_get(h.addr, "/v1/actors/7/balances", None, None);
    assert_eq!(unauth.status, 401);
    // Wrong credential → 403.
    let wrong = http_get(h.addr, "/v1/actors/7/balances", Some("nope"), None);
    assert_eq!(wrong.status, 403);
    // An unknown path is gated too (401, not 404 — no enumeration).
    let unknown = http_get(h.addr, "/v1/actors/7/nope", None, None);
    assert_eq!(unknown.status, 401);
}

/// The balance list endpoint stays **available, well-formed, and
/// cursor-monotonic** while the indexer writes concurrently.
///
/// The indexer-backed reads are **eventually-consistent** (§3.6): a
/// read-only SQLite connection cannot participate in WAL checkpointing,
/// so under heavy concurrent writes a `BEGIN DEFERRED` snapshot can lag
/// (and, at pathological checkpoint rates, briefly tear) the writer — a
/// momentarily-stale balance that self-corrects on the next read, which
/// the contract accepts (the kernel, not the indexer view, is
/// authoritative).  This test therefore asserts what the read endpoint
/// *guarantees* under concurrency — every read succeeds, returns a
/// well-formed `BalanceList` (no corruption / missing rows), and never
/// advertises a `seq` that goes backwards (the cursor is monotonic) —
/// rather than strict intra-snapshot atomicity (a storage-layer
/// hardening item tracked separately, outside the gateway).
#[test]
fn concurrent_writer_keeps_reads_well_formed_and_monotonic() {
    let h = start_harness();
    let writer = Arc::clone(&h.writer);
    let stop = Arc::new(AtomicBool::new(false));

    // Writer thread: advance both balances + the cursor at an
    // indexer-like rate while the reader hammers the list.
    let w_stop = Arc::clone(&stop);
    let writer_thread = thread::spawn(move || {
        let mut v: u128 = 1000;
        while !w_stop.load(Ordering::Relaxed) {
            let mut tx = writer.transaction().unwrap();
            // Written through `Amount::to_be_bytes`, so the concurrent
            // writer produces cells at exactly the width the reader
            // expects rather than at whatever a raw integer happens to
            // be.
            tx.put(&balance_key(7, 0), &encode_amount(Amount::from(v)))
                .unwrap();
            tx.put(&balance_key(7, 1), &encode_amount(Amount::from(v + 1)))
                .unwrap();
            #[allow(clippy::cast_possible_truncation)]
            tx.put(CURSOR_KEY, &(v as u64).to_be_bytes()).unwrap();
            tx.commit().unwrap();
            v += 1;
            thread::sleep(Duration::from_millis(1));
        }
    });

    let mut last_seq: u64 = 0;
    for _ in 0..300 {
        let r = get(h.addr, "/v1/actors/7/balances");
        assert_eq!(r.status, 200, "read failed under concurrent writes");
        let v = r.json();
        // The cursor (advertised seq) never goes backwards.
        let seq: u64 = v["seq"].as_str().unwrap().parse().unwrap();
        assert!(seq >= last_seq, "seq went backwards: {seq} < {last_seq}");
        last_seq = seq;
        // Well-formed: actor 7 always has both resources, valid amounts
        // (no corruption / dropped rows mid-write).
        let balances = v["balances"].as_array().unwrap();
        assert_eq!(balances.len(), 2, "actor 7 must always show both resources");
        for b in balances {
            let _amount: u128 = b["amount"].as_str().unwrap().parse().unwrap();
        }
    }

    stop.store(true, Ordering::Relaxed);
    writer_thread.join().unwrap();
}

/// A minimal submit-host stand-in: serves every framed request on every
/// connection with a fixed verdict (counting the frames it serves), until
/// dropped.
struct MockHost {
    addr: SocketAddr,
    served: Arc<AtomicUsize>,
    stop: Arc<AtomicBool>,
    handle: Option<JoinHandle<()>>,
}

impl MockHost {
    fn start(verdict: Verdict, reason: &'static str) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        listener.set_nonblocking(true).unwrap();
        let addr = listener.local_addr().unwrap();
        let served = Arc::new(AtomicUsize::new(0));
        let stop = Arc::new(AtomicBool::new(false));
        let halt = Arc::clone(&stop);
        let frames = Arc::clone(&served);
        let handle = thread::spawn(move || {
            let mut conns = Vec::new();
            while !halt.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((mut stream, _)) => {
                        stream.set_nonblocking(false).unwrap();
                        stream
                            .set_read_timeout(Some(Duration::from_millis(200)))
                            .ok();
                        let conn_frames = Arc::clone(&frames);
                        conns.push(thread::spawn(move || loop {
                            match read_frame(&mut stream) {
                                Ok(_payload) => {
                                    conn_frames.fetch_add(1, Ordering::Relaxed);
                                    let resp =
                                        VerdictResponse::with_reason(verdict, reason).encode();
                                    if stream
                                        .write_all(&resp)
                                        .and_then(|()| stream.flush())
                                        .is_err()
                                    {
                                        return;
                                    }
                                }
                                Err(_) => return,
                            }
                        }));
                    }
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
        });
        Self {
            addr,
            served,
            stop,
            handle: Some(handle),
        }
    }
}

impl Drop for MockHost {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

#[test]
fn submit_octet_stream_round_trips_to_host() {
    let mock = MockHost::start(Verdict::Ok, "9");
    let h = start_harness_full(0, Some(mock.addr));
    // The canonical octet-stream path: the body is the opaque CBE bytes.
    let resp = http_post(
        h.addr,
        "/v1/actions",
        "application/octet-stream",
        b"opaque-signed-action",
        Some(TOKEN),
    );
    assert_eq!(resp.status, 200);
    let v = resp.json();
    assert_eq!(v["accepted"], true);
    assert_eq!(v["verdict"], "Ok");
    assert_eq!(v["seq"], "9");
}

#[test]
fn submit_json_base64_round_trips_and_maps_not_admissible() {
    let mock = MockHost::start(Verdict::NotAdmissible, "InsufficientBudget");
    let h = start_harness_full(0, Some(mock.addr));
    // The JSON convenience path: signedAction is base64("foobar").
    let body = br#"{"signedAction":"Zm9vYmFy","encoding":"cbe"}"#;
    let resp = http_post(h.addr, "/v1/actions", "application/json", body, Some(TOKEN));
    // A kernel decline is still 200 (processing succeeded).
    assert_eq!(resp.status, 200);
    let v = resp.json();
    assert_eq!(v["accepted"], false);
    assert_eq!(v["verdict"], "NotAdmissible");
    assert_eq!(v["reason"], "InsufficientBudget");
}

#[test]
fn submit_without_host_is_503() {
    // No --host-addr configured → submit disabled.
    let h = start_harness();
    let resp = http_post(
        h.addr,
        "/v1/actions",
        "application/octet-stream",
        b"x",
        Some(TOKEN),
    );
    assert_eq!(resp.status, 503);
}

#[test]
fn submit_unsupported_content_type_is_415() {
    let mock = MockHost::start(Verdict::Ok, "9");
    let h = start_harness_full(0, Some(mock.addr));
    let resp = http_post(h.addr, "/v1/actions", "text/plain", b"x", Some(TOKEN));
    assert_eq!(resp.status, 415);
}

#[test]
fn submit_oversize_body_is_413() {
    let mock = MockHost::start(Verdict::Ok, "9");
    let h = start_harness_full(0, Some(mock.addr));
    // One byte over the signed-action limit, and one over the HTTP body
    // limit: refused without contacting the host.
    for len in [
        knomosis_host::frame::MAX_SIGNED_ACTION_BYTES + 1,
        64 * 1024 + 1,
    ] {
        let body = vec![0u8; len];
        let resp = http_post(
            h.addr,
            "/v1/actions",
            "application/octet-stream",
            &body,
            Some(TOKEN),
        );
        assert_eq!(resp.status, 413, "{len} bytes");
    }
}

#[test]
fn submit_requires_auth() {
    let mock = MockHost::start(Verdict::Ok, "9");
    let h = start_harness_full(0, Some(mock.addr));
    // No credential → 401 (the submit path is not auth-exempt).
    let resp = http_post(
        h.addr,
        "/v1/actions",
        "application/octet-stream",
        b"x",
        None,
    );
    assert_eq!(resp.status, 401);
}

#[test]
fn idempotency_key_replays_cached_response_without_resubmit() {
    let mock = MockHost::start(Verdict::Ok, "9");
    let h = start_harness_full(0, Some(mock.addr)); // ttl=60 (enabled)
    let ct = "application/octet-stream";

    // First submit with Idempotency-Key "abc" reaches the host.
    let r1 = http_post_idem(h.addr, "/v1/actions", ct, b"action", Some(TOKEN), "abc");
    assert_eq!(r1.status, 200);
    assert_eq!(r1.json()["accepted"], true);
    assert_eq!(mock.served.load(Ordering::Relaxed), 1);

    // A duplicate key returns the byte-identical CACHED response with NO
    // second host round-trip (the served-frame count stays 1).
    let r2 = http_post_idem(h.addr, "/v1/actions", ct, b"action", Some(TOKEN), "abc");
    assert_eq!(r2.status, 200);
    assert_eq!(
        r2.body, r1.body,
        "duplicate key returns the cached response"
    );
    assert_eq!(
        mock.served.load(Ordering::Relaxed),
        1,
        "the cached retry did NOT re-submit"
    );

    // A DIFFERENT key is a fresh request → a second host round-trip.
    let r3 = http_post_idem(h.addr, "/v1/actions", ct, b"action", Some(TOKEN), "xyz");
    assert_eq!(r3.status, 200);
    assert_eq!(mock.served.load(Ordering::Relaxed), 2);
}

/// **The reused-key case, end to end.**  Presenting a key that was
/// already used for a DIFFERENT body must not replay the earlier
/// verdict.
///
/// The client would read `Ok` and its second action would never have
/// reached the host — a silent loss it has no way to detect.  That is
/// not exotic misuse: a retry wrapper keyed on a form id, a nonce
/// counter reset by a restart, or an ordinary bug all produce it.  `422`
/// says exactly what happened and leaves the client able to fix it.
#[test]
fn a_reused_idempotency_key_with_a_different_body_is_refused() {
    let mock = MockHost::start(Verdict::Ok, "9");
    let h = start_harness_full(0, Some(mock.addr));
    let ct = "application/octet-stream";

    let first = http_post_idem(h.addr, "/v1/actions", ct, b"action-one", Some(TOKEN), "k");
    assert_eq!(first.status, 200);
    assert_eq!(mock.served.load(Ordering::Relaxed), 1);

    // Same key, different action.
    let reused = http_post_idem(h.addr, "/v1/actions", ct, b"action-two", Some(TOKEN), "k");
    assert_eq!(
        reused.status, 422,
        "key reuse must be reported, not replayed"
    );
    assert_eq!(
        reused.header("Content-Type"),
        Some("application/problem+json")
    );
    assert!(
        reused.body.contains("idempotency-key-reuse"),
        "the problem type should name the cause: {}",
        reused.body
    );
    assert_ne!(
        reused.body, first.body,
        "the earlier verdict must not be replayed"
    );
    assert_eq!(
        mock.served.load(Ordering::Relaxed),
        1,
        "the conflicting action is refused, not submitted twice"
    );

    // The genuine retry of the FIRST action still replays, so the
    // conflict did not evict or poison the entry.
    let retry = http_post_idem(h.addr, "/v1/actions", ct, b"action-one", Some(TOKEN), "k");
    assert_eq!(retry.status, 200);
    assert_eq!(retry.body, first.body);
    assert_eq!(mock.served.load(Ordering::Relaxed), 1);
}

#[test]
fn rate_limit_returns_429_with_retry_after() {
    // A 1-rps cap: the first authed read is admitted, but a rapid burst
    // exhausts the credential's bucket and yields a 429 with Retry-After.
    let h = start_harness_rps(1);
    let first = get(h.addr, "/v1/actors/7/balances");
    assert_eq!(first.status, 200);

    // Hammer until a 429 appears (the burst is one token at 1 rps).
    let mut saw_429 = false;
    for _ in 0..10 {
        let r = get(h.addr, "/v1/actors/7/balances");
        if r.status == 429 {
            assert_eq!(r.header("Content-Type"), Some("application/problem+json"));
            assert!(r.header("Retry-After").is_some(), "expected a Retry-After");
            assert!(
                r.body.contains("retryAfterMs"),
                "expected the retry extension"
            );
            saw_429 = true;
            break;
        }
    }
    assert!(saw_429, "a rapid burst over a 1-rps cap must yield a 429");

    // The exempt probes are never rate-limited.
    let ready = http_get(h.addr, "/readyz", None, None);
    assert_eq!(ready.status, 200);
}

/// One balance change of `actor`.
fn balance(actor: u64, amount: u64) -> [Event; 1] {
    [Event::BalanceChanged {
        resource: 0,
        actor,
        old_value: Amount::from_u64(0),
        new_value: Amount::from_u64(amount),
    }]
}

/// Whoever signs is proposed limits that leave room for the fees to double,
/// once a turn is open.
#[test]
fn limits_follow_the_open_turn() {
    let host = MockEvents::start().unwrap();
    let h = start_harness_events(&host, SseConfig::default());
    let none = get(h.addr, "/v1/limits");
    assert_eq!(none.status, 503);
    assert_eq!(none.json()["title"], "Limits Unavailable");
    host.open(120, 57_600);
    let deadline = Instant::now() + Duration::from_secs(10);
    let limits = loop {
        let answer = get(h.addr, "/v1/limits");
        if answer.status == 200 || deadline < Instant::now() {
            break answer.json();
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    assert_eq!(limits["turn"], "120");
    assert_eq!(limits["maxCharge"], "115220");
    assert_eq!(limits["lastTurn"], "130");
    // Nobody can post in the next turn.
    host.open(121, 0);
    while get(h.addr, "/v1/limits").status == 200 {
        assert!(Instant::now() < deadline, "the old price is still there");
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// The final entries come in pages, and what is live is on the stream and in
/// the reads alone.
#[test]
fn final_events_are_paged_and_live_ones_read() {
    let host = MockEvents::start().unwrap();
    host.settle(44).entry(45, &balance(7, 900));
    let h = start_harness_events(&host, SseConfig::default());
    let mut indexer = Indexer::open(&*h.writer).unwrap();
    indexer.apply_batch(43, &balance(7, 1)).unwrap();
    indexer.apply_batch(44, &balance(9, 2)).unwrap();

    let page = get(h.addr, "/v1/events?since=42&limit=1");
    assert_eq!(page.status, 200);
    assert_eq!(page.header("Content-Type"), Some("application/json"));
    let page = page.json();
    assert_eq!(page["events"][0]["seq"], "43");
    assert_eq!(page["events"][0]["type"], "balanceChanged");
    assert_eq!(page["events"][0]["actor"], "7");
    assert_eq!(page["nextCursor"], "43");
    assert_eq!(page["hasMore"], true);
    let page = get(h.addr, "/v1/events?since=43").json();
    assert_eq!(page["events"].as_array().unwrap().len(), 1);
    assert_eq!(page["nextCursor"], "44");
    assert_eq!(page["hasMore"], false);

    let read = get(h.addr, "/v1/actors/7/balances/0").json();
    assert_eq!(read["amount"], "900");
    assert_eq!(read["seq"], "45");
    assert_eq!(read["finalSeq"], "44");
    assert_eq!(read["confirming"], true);
    let read = get(h.addr, "/v1/actors/9/balances/0").json();
    assert_eq!(read["confirming"], false);
}

#[test]
fn events_require_auth_and_validate_the_query() {
    let h = start_harness();
    let unauth = http_get(h.addr, "/v1/events", None, None);
    assert_eq!(unauth.status, 401);
    let bad = get(h.addr, "/v1/events?limit=0");
    assert_eq!(bad.status, 400);
    assert_eq!(bad.header("Content-Type"), Some("application/problem+json"));
}

/// A client sees an entry as it runs, that it is final, and that others are
/// taken back; and one that comes back is told what changed meanwhile.
#[test]
fn event_stream_follows_the_log() {
    let host = MockEvents::start().unwrap();
    host.entry(43, &balance(7, 1)).settle(42);
    let h = start_harness_events(&host, SseConfig::default());

    let mut stream = open_sse_stream(h.addr, "?since=42", "");
    let out = read_until(&mut stream, "event: final\ndata: {\"seq\":\"42\"}\n\n");
    assert!(out.contains("HTTP/1.1 200 OK"), "{out}");
    assert!(out.contains("Content-Type: text/event-stream"));
    assert!(out.contains("Cache-Control: no-store"));
    assert!(out.contains("\nid: 43.42."), "{out}");
    assert!(out.contains("event: entry\ndata: {\"events\":[{"), "{out}");
    assert!(out.contains("\"actor\":\"7\""));

    host.settle(43);
    read_until(&mut stream, "event: final\ndata: {\"seq\":\"43\"}\n\n");
    host.entry(44, &balance(8, 1)).entry(45, &balance(8, 2));
    let out = read_until(&mut stream, "\"seq\":\"45\"}\n\n");
    let id = out.lines().rev().find_map(|line| line.strip_prefix("id: "));
    let id = id.expect("an id").to_owned();
    assert!(id.starts_with("45.43."), "{id}");

    host.replace(&[(44, &balance(9, 5))]);
    let back = "event: back\ndata: {\"seq\":\"43\"}\n\n";
    let out = read_until(&mut stream, "\"actor\":\"9\"");
    assert!(out.contains(back), "{out}");

    // Whoever left before the change, or does not say what it has.
    for (query, header) in [
        ("", format!("Last-Event-ID: {id}\r\n")),
        ("?since=45", String::new()),
    ] {
        let mut stream = open_sse_stream(h.addr, query, &header);
        let out = read_until(&mut stream, "\"actor\":\"9\"");
        assert!(out.contains(back), "{out}");
    }
    // A type that nothing has: the marks alone.
    let mut stream = open_sse_stream(h.addr, "?since=42&type=voteCast", "");
    let out = read_until(&mut stream, "event: final");
    assert!(!out.contains("event: entry"), "{out}");
}

#[test]
fn event_stream_without_upstream_is_503() {
    // The default harness configures no --events-addr → the stream endpoint answers 503 (events disabled), not a hijack.
    let h = start_harness();
    let r = get(h.addr, "/v1/events/stream");
    assert_eq!(r.status, 503);
    assert_eq!(r.header("Content-Type"), Some("application/problem+json"));
    assert!(r.body.contains("events-unavailable"));
}

#[test]
fn responses_carry_a_request_id_and_problem_instance() {
    let h = start_harness();
    // A 200 read carries the X-Request-Id correlation header (§G4.3).
    let ok = get(h.addr, "/v1/actors/7/balances");
    assert_eq!(ok.status, 200);
    let ok_id = ok.header("X-Request-Id").expect("X-Request-Id on the 200");
    assert!(ok_id.starts_with("req-"), "id {ok_id} has the req- prefix");

    // A 404 problem carries the header AND the RFC 9457 `instance` member
    // (the same correlation token), so a client error maps to a server log.
    let nf = get(h.addr, "/v1/nope");
    assert_eq!(nf.status, 404);
    let nf_id = nf.header("X-Request-Id").expect("X-Request-Id on the 404");
    assert_eq!(nf.json()["instance"], nf_id);

    // Distinct requests get distinct ids.
    assert_ne!(ok_id, nf_id);
}

// ---- G4.6 soak (no leak) -------------------------------------------------

/// Open an authenticated SSE stream (send the request; do not read yet).
fn open_sse_stream(addr: SocketAddr, query: &str, header: &str) -> TcpStream {
    let mut s = TcpStream::connect(addr).expect("connect");
    s.set_read_timeout(Some(Duration::from_secs(3))).ok();
    s.write_all(
        format!(
            "GET /v1/events/stream{query} HTTP/1.1\r\nHost: localhost\r\n\
             Authorization: Bearer {TOKEN}\r\n{header}\r\n"
        )
        .as_bytes(),
    )
    .expect("write request");
    s
}

/// Read from `stream` until `needle` appears, or for some seconds.
fn read_until(stream: &mut TcpStream, needle: &str) -> String {
    let mut buf = Vec::new();
    let mut chunk = [0u8; 4096];
    let end = std::time::Instant::now() + Duration::from_secs(5);
    while std::time::Instant::now() < end {
        match stream.read(&mut chunk) {
            Ok(0) | Err(_) => break,
            Ok(n) => {
                buf.extend_from_slice(&chunk[..n]);
                if String::from_utf8_lossy(&buf).contains(needle) {
                    break;
                }
            }
        }
    }
    String::from_utf8_lossy(&buf).into_owned()
}

/// The harness's live SSE-stream count.
fn active_streams(h: &Harness) -> usize {
    h.state.active_streams.load(Ordering::SeqCst)
}

#[test]
fn repeated_stream_open_close_releases_every_slot_no_leak() {
    // The no-leak soak for the per-stream-thread model: across many
    // open→close cycles the live-stream count always returns to 0 — slots
    // are never leaked.  A short heartbeat makes a disconnected idle stream's
    // next write fail promptly, so the thread exits + decrements the counter.
    let host = MockEvents::start().unwrap();
    let sse = SseConfig {
        heartbeat_secs: 1,
        ..SseConfig::default()
    };
    let h = start_harness_events(&host, sse);

    for cycle in 0..8 {
        let per_cycle = 3;
        let clients: Vec<TcpStream> = (0..per_cycle)
            .map(|_| open_sse_stream(h.addr, "", ""))
            .collect();
        assert!(
            wait(|| active_streams(&h) == per_cycle),
            "cycle {cycle}: all {per_cycle} streams admitted"
        );
        // Disconnect every client; each stream's next heartbeat write fails,
        // so it releases its slot.
        drop(clients);
        assert!(
            wait(|| active_streams(&h) == 0),
            "cycle {cycle}: every slot released after disconnect (no leak)"
        );
    }
}
