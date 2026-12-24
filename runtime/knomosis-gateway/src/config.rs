// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Gateway CLI / environment configuration.
//!
//! [`HELP_TEXT`] names every flag.  A value it cannot use stops the gateway at
//! once, with a typed [`ConfigError`] naming the flag.

use std::net::SocketAddr;
use std::path::PathBuf;

use knomosis_l1::inbox::{read_address, Accounts};
use knomosis_l1::rpc::Rpc;

/// Default HTTP listen address — loopback-safe per §9.2 (the gateway
/// sits behind the BFF / an L7 edge; it is not bound to `0.0.0.0` by
/// default).
pub const DEFAULT_LISTEN: &str = "127.0.0.1:8080";

/// Environment variable mirroring `--listen` (§9.2).  The CLI flag
/// takes precedence over the environment.
pub const LISTEN_ENV: &str = "KNX_GW_LISTEN";

/// Default cap on simultaneously-active **plaintext** connections.  The
/// gateway serves each connection on its own thread (the same model as the
/// TLS listener + `knomosis-host`), so this is the spawn-storm DoS bound — the
/// practical concurrency governor.
pub const DEFAULT_MAX_CONNECTIONS: usize = 1024;

/// Sanity ceiling on `--max-connections` (far above any reasonable
/// single-host deployment; rejects a fat-finger that would exhaust
/// the thread / fd table).
pub const MAX_CONNECTIONS_CEILING: usize = 65_536;

/// Environment variable mirroring `--max-connections`.  The CLI flag
/// takes precedence over the environment.
pub const MAX_CONNECTIONS_ENV: &str = "KNX_GW_MAX_CONNECTIONS";

/// Environment variable mirroring `--indexer-db`.  The CLI flag takes
/// precedence over the environment.
pub const INDEXER_DB_ENV: &str = "KNX_GW_INDEXER_DB";

/// Environment variable mirroring `--action-cost`.
pub const ACTION_COST_ENV: &str = "KNX_GW_ACTION_COST";

/// Environment variable mirroring `--deployment-id`.
pub const DEPLOYMENT_ID_ENV: &str = "KNX_GW_DEPLOYMENT_ID";

/// Environment variable mirroring `--host-addr`.
pub const HOST_ADDR_ENV: &str = "KNX_GW_HOST_ADDR";

/// Environment variable mirroring `--events-addr`.
pub const EVENTS_ADDR_ENV: &str = "KNX_GW_EVENTS_ADDR";

/// Environment variable mirroring `--l1-rpc`.
pub const L1_RPC_ENV: &str = "KNX_GW_L1_RPC";

/// Environment variable mirroring `--inbox`.
pub const INBOX_ENV: &str = "KNX_GW_INBOX";

/// Environment variable mirroring `--auth-token-file`.  Only the file
/// *path* comes from the flag / env; the token *values* live in the file
/// (never in argv / an env value), per §9.2.
pub const AUTH_TOKEN_FILE_ENV: &str = "KNX_GW_AUTH_TOKEN_FILE";

/// Environment variable mirroring `--rate-limit-rps`.
pub const RATE_LIMIT_RPS_ENV: &str = "KNX_GW_RATE_LIMIT_RPS";

/// Default per-credential request-rate cap (requests/second).  A
/// conservative default (§9.2); tune it up for a high-throughput BFF.
pub const DEFAULT_RATE_LIMIT_RPS: u32 = 100;

/// Environment variable mirroring `--host-pool-size`.
pub const HOST_POOL_SIZE_ENV: &str = "KNX_GW_HOST_POOL_SIZE";

/// Default number of persistent host connections (§9.2 / G2.1b).
pub const DEFAULT_HOST_POOL_SIZE: usize = 8;

/// Ceiling on `--host-pool-size` (rejects a fat-finger that would
/// exhaust the fd table; far above any single-host deployment).
pub const MAX_HOST_POOL_SIZE: usize = 4096;

/// Environment variable mirroring `--host-max-inflight`.
pub const HOST_MAX_INFLIGHT_ENV: &str = "KNX_GW_HOST_MAX_INFLIGHT";

/// Environment variable mirroring `--request-deadline-ms`.
pub const REQUEST_DEADLINE_MS_ENV: &str = "KNX_GW_REQUEST_DEADLINE_MS";

/// Default end-to-end submit deadline in milliseconds (§9.2 / G2.1b).
pub const DEFAULT_REQUEST_DEADLINE_MS: u64 = 5000;

/// Environment variable mirroring `--idempotency-ttl-secs`.
pub const IDEMPOTENCY_TTL_SECS_ENV: &str = "KNX_GW_IDEMPOTENCY_TTL_SECS";

/// Default `Idempotency-Key` response-cache TTL in seconds (§9.2); `0`
/// disables the cache.
pub const DEFAULT_IDEMPOTENCY_TTL_SECS: u64 = 120;

/// Maximum retained idempotency entries (LRU-evicted at capacity) — a
/// fixed bound on the cache's memory; not separately configurable.
pub const IDEMPOTENCY_MAX_ENTRIES: usize = 8192;

/// Environment variable mirroring `--tls-listen` (G4.2).  Setting it (or the
/// flag) enables the native in-process HTTPS listener; cert + key are then
/// required.
pub const TLS_LISTEN_ENV: &str = "KNX_GW_TLS_LISTEN";

/// Environment variable mirroring `--tls-cert`.  Only the file *path* comes
/// from the flag / env; the certificate bytes live in the file.
pub const TLS_CERT_ENV: &str = "KNX_GW_TLS_CERT";

/// Environment variable mirroring `--tls-key`.  Only the file *path* comes
/// from the flag / env; the private-key bytes live in the file (never argv /
/// an env value), per §8.1.
pub const TLS_KEY_ENV: &str = "KNX_GW_TLS_KEY";

/// Environment variable mirroring `--mtls-client-ca`.  Presence enables mTLS:
/// the TLS listener then *requires* a client certificate chaining to this CA.
pub const MTLS_CLIENT_CA_ENV: &str = "KNX_GW_MTLS_CLIENT_CA";

/// Environment variable mirroring `--mtls-crl`.  Presence makes the mTLS
/// verifier *check revocation* against the PEM CRL bundle: an otherwise-valid
/// but revoked client certificate is rejected at the handshake.  Requires mTLS
/// (`--mtls-client-ca`) — a CRL with no client-CA is meaningless.
pub const MTLS_CRL_ENV: &str = "KNX_GW_MTLS_CRL";

/// Environment variable mirroring `--tls-max-connections`.
pub const TLS_MAX_CONNECTIONS_ENV: &str = "KNX_GW_TLS_MAX_CONNECTIONS";

/// Default cap on simultaneously-active TLS connections (G4.2) — each runs on
/// its own thread, so this is the native-TLS spawn-storm DoS bound (the peer
/// of `knomosis-host`'s `DEFAULT_MAX_CONCURRENT_CONNECTIONS`).
pub const DEFAULT_TLS_MAX_CONNECTIONS: usize = 1024;

/// Hard ceiling on `--tls-max-connections` (rejects a fat-finger that would
/// exhaust the thread / fd table).
pub const MAX_TLS_MAX_CONNECTIONS: usize = 65_536;

/// Environment variable mirroring `--sse-max-streams`.
pub const SSE_MAX_STREAMS_ENV: &str = "KNX_GW_SSE_MAX_STREAMS";

/// Environment variable mirroring `--sse-heartbeat-secs`.
pub const SSE_HEARTBEAT_SECS_ENV: &str = "KNX_GW_SSE_HEARTBEAT_SECS";

/// Environment variable mirroring `--sse-write-timeout-ms`.
pub const SSE_WRITE_TIMEOUT_MS_ENV: &str = "KNX_GW_SSE_WRITE_TIMEOUT_MS";

/// Default per-record SSE write deadline (milliseconds): a single record /
/// heartbeat write that blocks longer than this (a stalled browser that has
/// stopped reading) drops the stream rather than pinning the writer thread.
/// Now honoured on **both** the plaintext and native-TLS paths (each owns its
/// socket, so the timeout is a real `SO_SNDTIMEO`).
pub const DEFAULT_SSE_WRITE_TIMEOUT_MS: u64 = 30_000;

/// Hard ceiling on `--sse-max-streams` (each live stream is a thread; the peer
/// of `MAX_TLS_MAX_CONNECTIONS`).
pub const MAX_SSE_MAX_STREAMS: usize = 65_536;

/// Hard ceiling (in seconds) on `--sse-heartbeat-secs` (one day — far above
/// any sane keepalive interval).
pub const MAX_SSE_SECS: u64 = 86_400;

/// Hard ceiling (in milliseconds) on `--sse-write-timeout-ms` (one day).
pub const MAX_SSE_WRITE_TIMEOUT_MS: u64 = 86_400_000;

/// Environment variable mirroring `--cors-origin`.
pub const CORS_ORIGIN_ENV: &str = "KNX_GW_CORS_ORIGIN";

/// Environment variable mirroring `--log-format`.
pub const LOG_FORMAT_ENV: &str = "KNX_GW_LOG_FORMAT";

/// Environment variable mirroring `--dev` (any non-empty value other than
/// `0` / `false` enables it).
pub const DEV_ENV: &str = "KNX_GW_DEV";

/// `--help` text for the scaffold surface (expanded in G1.3).
pub const HELP_TEXT: &str = "\
knomosis-gateway — HTTP/JSON + SSE gateway for the Knomosis runtime

USAGE:
    knomosis-gateway [OPTIONS]

OPTIONS:
    --listen <ADDR>    HTTP listen address (env KNX_GW_LISTEN)
                       [default: 127.0.0.1:8080]
    --max-connections <N>
                       Cap on simultaneously-active plaintext connections
                       (each served on its own thread); the concurrency
                       governor (env KNX_GW_MAX_CONNECTIONS) [default: 1024]
    --indexer-db <PATH>
                       Path to the knomosis-indexer SQLite database,
                       opened READ-ONLY for balance/budget/pool reads
                       (env KNX_GW_INDEXER_DB) [default: reads disabled]
    --action-cost <N>  Budget units one action costs, echoed in /v1/info;
                       MUST match the kernel's --action-cost
                       (env KNX_GW_ACTION_COST) [default: 1]
    --deployment-id <ID>
                       Deployment identifier echoed in /v1/info
                       (env KNX_GW_DEPLOYMENT_ID) [default: empty]
    --host-addr <ADDR> Binary host upstream address, probed by /readyz
                       (env KNX_GW_HOST_ADDR) [default: unset]
    --events-addr <ADDR>
                       The host's event listener (its --events-listen).
                       With it the reads and the event stream show each
                       entry as soon as it has run; without it they show
                       only what is final.  Requires --indexer-db
                       (env KNX_GW_EVENTS_ADDR) [default: unset]
    --l1-rpc <URL>     An L1 node's JSON-RPC, http:// only.  It says which
                       account an address has.  Requires --inbox
                       (env KNX_GW_L1_RPC) [default: unset]
    --inbox <ADDRESS>  The KnomosisInbox contract.  Requires --l1-rpc
                       (env KNX_GW_INBOX) [default: unset]
    --auth-token-file <PATH>
                       File of bearer service tokens (one per line) for
                       the fail-closed auth gate; when unset, every
                       non-exempt request is denied (/healthz and
                       /readyz stay open).  MUST NOT be readable by 'other'
                       (the gateway refuses a world-accessible token file)
                       (env KNX_GW_AUTH_TOKEN_FILE) [default: unset]
    --rate-limit-rps <N>
                       Per-credential request-rate cap (requests/second);
                       an exhausted token bucket returns 429.  0 disables
                       rate limiting
                       (env KNX_GW_RATE_LIMIT_RPS) [default: 100]
    --host-pool-size <N>
                       Persistent host connections for the submit pool
                       (env KNX_GW_HOST_POOL_SIZE) [default: 8]
    --host-max-inflight <N>
                       Cap on concurrent in-flight host checkouts (clamped
                       to the pool size); over-cap submits return 503
                       (env KNX_GW_HOST_MAX_INFLIGHT) [default: pool size]
    --request-deadline-ms <N>
                       Per-operation host connect/read/write timeout (ms)
                       (env KNX_GW_REQUEST_DEADLINE_MS) [default: 5000]
    --idempotency-ttl-secs <N>
                       Idempotency-Key response-cache TTL in seconds; a
                       duplicate key within the TTL returns the cached
                       response.  0 disables the cache
                       (env KNX_GW_IDEMPOTENCY_TTL_SECS) [default: 120]
    --tls-listen <ADDR>
                       Enable the native in-process HTTPS listener on ADDR
                       (rustls 0.23, TLS 1.3); requires --tls-cert + --tls-key.
                       Runs ALONGSIDE the plaintext --listen socket
                       (env KNX_GW_TLS_LISTEN) [default: disabled]
    --tls-cert <PATH>  PEM certificate chain (leaf first) for --tls-listen
                       (env KNX_GW_TLS_CERT) [required with --tls-listen]
    --tls-key <PATH>   PEM private key (PKCS#8 / RSA / SEC1) for --tls-listen
                       (env KNX_GW_TLS_KEY) [required with --tls-listen]
    --mtls-client-ca <PATH>
                       PEM CA bundle that client certificates must chain to;
                       presence enables mTLS (the TLS listener then REQUIRES a
                       valid client certificate)
                       (env KNX_GW_MTLS_CLIENT_CA) [default: no client auth]
    --mtls-crl <PATH>  PEM certificate-revocation-list bundle; with it the mTLS
                       verifier rejects a revoked (but unexpired) client
                       certificate.  Requires --mtls-client-ca
                       (env KNX_GW_MTLS_CRL) [default: no revocation check]
    --tls-max-connections <N>
                       Cap on simultaneously-active TLS connections (each on
                       its own thread); over-cap connects are closed
                       (env KNX_GW_TLS_MAX_CONNECTIONS) [default: 1024]
    --sse-max-streams <N>
                       Max concurrent SSE streams; an over-cap connect is 503
                       (env KNX_GW_SSE_MAX_STREAMS) [default: 256]
    --sse-heartbeat-secs <N>
                       SSE heartbeat-comment interval when a stream is idle
                       (env KNX_GW_SSE_HEARTBEAT_SECS) [default: 15]
    --sse-write-timeout-ms <N>
                       Per-record SSE write deadline; a record/heartbeat write
                       that blocks longer (a stalled browser) drops the stream
                       (env KNX_GW_SSE_WRITE_TIMEOUT_MS) [default: 30000]
    --cors-origin <ORIGIN>
                       Allowed browser CORS origin(s): an exact origin, a
                       comma-separated allowlist, or '*' (any).  Enables the
                       OPTIONS preflight + Access-Control-* response headers.
                       Unset emits no CORS headers (server-side BFF callers)
                       (env KNX_GW_CORS_ORIGIN) [default: off]
    --log-format <FMT> Structured-log format: one of json|text
                       (env KNX_GW_LOG_FORMAT) [default: json]
    --dev              Run against in-process MOCK upstreams (a mock host with
                       an event stream, a seeded temp indexer DB and an L1 node)
                       so the BFF can iterate with no full Knomosis stack.
                       Overrides --host-addr/--events-addr/--indexer-db/
                       --l1-rpc/--inbox
                       (env KNX_GW_DEV) [default: off]
    -h, --help         Print this help and exit
    -V, --version      Print version and exit

NOTE: native HTTPS (--tls-listen) terminates TLS in-process with the
workspace's rustls 0.23 (TLS 1.3, ring), reusing the exact gate -> route ->
dispatch core as the plaintext path.  TLS may also be terminated at a
co-located edge (the gateway then stays plaintext behind it); see the runbook.
";

/// Errors from parsing the gateway's CLI / environment configuration.
#[derive(Debug, thiserror::Error)]
pub enum ConfigError {
    /// `-h` / `--help` was requested.  Not a failure: `main` prints
    /// [`HELP_TEXT`] and exits `Success`.
    #[error("help requested")]
    HelpRequested,
    /// `-V` / `--version` was requested.
    #[error("version requested")]
    VersionRequested,
    /// A flag that requires a value was given none.
    #[error("flag {flag} requires a value")]
    MissingValue {
        /// The flag missing its argument.
        flag: String,
    },
    /// A flag value failed to parse.
    #[error("invalid value for {flag}: {value:?} ({reason})")]
    InvalidValue {
        /// The flag whose value was invalid.
        flag: String,
        /// The offending value.
        value: String,
        /// The parser's diagnostic.
        reason: String,
    },
    /// An unrecognised argument was supplied.
    #[error("unknown argument: {0:?}")]
    UnknownArgument(String),
}

/// Structured-log output format (`--log-format`).  Selects the
/// `tracing-subscriber` formatter `main` installs at startup.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum LogFormat {
    /// Machine-readable JSON lines (the default; what the log-based metrics
    /// surface and a log aggregator consume).
    #[default]
    Json,
    /// Human-readable single-line text (handy for local `--dev` runs).
    Text,
}

impl std::str::FromStr for LogFormat {
    type Err = ();

    /// Parse `json` / `text` (case-insensitive); any other string is rejected.
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.to_ascii_lowercase().as_str() {
            "json" => Ok(LogFormat::Json),
            "text" => Ok(LogFormat::Text),
            _ => Err(()),
        }
    }
}

/// SSE stream tunables (G3.5).  Each field is overridable via its `--sse-*`
/// flag (§9.2).  Honoured identically on both the plaintext and native-TLS
/// stream paths (they share this config through [`crate::state::AppState`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SseConfig {
    /// Maximum concurrent SSE streams; an over-cap connect is `503`.
    pub max_streams: usize,
    /// SSE heartbeat-comment interval (seconds) when a stream is idle.
    pub heartbeat_secs: u64,
    /// Per-record SSE write deadline (milliseconds): a single record /
    /// heartbeat write that blocks longer than this drops the stream (a
    /// stalled browser).  Honoured on both transports (each owns its socket).
    pub write_timeout_ms: u64,
}

impl Default for SseConfig {
    fn default() -> Self {
        Self {
            max_streams: 256,
            heartbeat_secs: 15,
            write_timeout_ms: 30_000,
        }
    }
}

/// Native in-process HTTPS configuration (G4.2), present iff `--tls-listen`
/// is set.  The TLS listener runs **alongside** the plaintext `--listen`
/// socket, sharing the same [`crate::state::AppState`] and the exact same
/// gate → route → dispatch core; only the wire transport (rustls 0.23, TLS
/// 1.3, the `ring` backend) differs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TlsConfig {
    /// The HTTPS listen address (`--tls-listen`).
    pub listen: SocketAddr,
    /// PEM certificate-chain path (`--tls-cert`), leaf first.
    pub cert: PathBuf,
    /// PEM private-key path (`--tls-key`): PKCS#8, RSA, or SEC1.
    pub key: PathBuf,
    /// PEM client-CA bundle path (`--mtls-client-ca`).  `Some` enables mTLS:
    /// the listener requires a client certificate chaining to this CA;
    /// `None` (the default) is server-auth only.
    pub client_ca: Option<PathBuf>,
    /// PEM certificate-revocation-list bundle path (`--mtls-crl`).  `Some`
    /// makes the mTLS verifier check revocation (a revoked-but-unexpired client
    /// certificate is rejected); requires `client_ca` to be `Some` (enforced at
    /// parse time).  `None` (the default) performs no revocation check.
    pub mtls_crl: Option<PathBuf>,
    /// Cap on simultaneously-active TLS connections (`--tls-max-connections`),
    /// the native-TLS spawn-storm DoS bound.  Always in
    /// `1..=MAX_TLS_MAX_CONNECTIONS`.  Default [`DEFAULT_TLS_MAX_CONNECTIONS`].
    pub max_connections: usize,
}

/// Validated gateway configuration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Config {
    /// HTTP listen address.
    pub listen: SocketAddr,
    /// Cap on simultaneously-active **plaintext** connections (`--listen`):
    /// the gateway serves each connection on its own thread, so this bounds
    /// concurrency (the spawn-storm guard).  Always in
    /// `1..=MAX_CONNECTIONS_CEILING`.  The TLS listener has its own
    /// [`TlsConfig::max_connections`].
    pub max_connections: usize,
    /// Path to the indexer SQLite database, opened READ-ONLY for the
    /// balance / budget / pool reads (G1.6b).  `None` disables the read
    /// endpoints (they answer `503`); set via `--indexer-db`.
    pub indexer_db: Option<PathBuf>,
    /// Budget units one action costs, echoed in `/v1/info` so a client can
    /// turn a remaining budget into a number of actions.  MUST match the
    /// kernel's `--action-cost` (an operator obligation, §9.2).  At
    /// least 1, and 1 by default, as in the kernel.
    pub action_cost: u64,
    /// The deployment identifier echoed in `/v1/info` (`--deployment-id`).
    /// Operator-supplied metadata; defaults to the empty string.
    pub deployment_id: String,
    /// The binary host upstream address (`--host-addr`), probed by
    /// `/readyz` (a bare TCP connect) and used by the submit path (G2).
    /// `None` (the default) means "not configured": `/readyz` treats the
    /// host as not-blocking and the submit path is unavailable.
    pub host_addr: Option<SocketAddr>,
    /// The host's event listener (`--events-addr`), which the live entries
    /// over the indexer's database come from.  `None` (the default) serves
    /// what is final alone.  Requires `indexer_db`.
    pub events_addr: Option<SocketAddr>,
    /// Where L1 says which account an address has (`--l1-rpc`, `--inbox`).
    /// `None` (the default) answers `/v1/addresses/{address}` with `503`.
    pub accounts: Option<Accounts>,
    /// Path to the bearer-token file (`--auth-token-file`), one service
    /// token per line.  `None` (the default) configures **no** tokens,
    /// which is **fail-closed**: every non-exempt request is then denied
    /// (`auth::EXEMPT_PATHS`: `/healthz` and `/readyz` stay open).  The token *values* are never
    /// read from argv / an env value, only from this file (§8.1 / §9.2).
    pub auth_token_file: Option<PathBuf>,
    /// Per-credential request-rate cap in requests/second
    /// (`--rate-limit-rps`).  A token bucket of this capacity, refilling
    /// at this rate, governs each authenticated credential; an exhausted
    /// bucket is a `429`.  `0` disables rate limiting.  Default
    /// [`DEFAULT_RATE_LIMIT_RPS`].
    pub rate_limit_rps: u32,
    /// Number of persistent host connections in the submit pool
    /// (`--host-pool-size`, G2.1b).  Always in
    /// `1..=MAX_HOST_POOL_SIZE`.  Default [`DEFAULT_HOST_POOL_SIZE`].
    pub host_pool_size: usize,
    /// Cap on concurrent in-flight host checkouts (`--host-max-inflight`);
    /// a request over the cap is a `503`.  Defaults to `host_pool_size`
    /// and is clamped to it (more in-flight than connections is
    /// meaningless — one in-flight per connection).
    pub host_max_inflight: usize,
    /// End-to-end submit deadline in milliseconds (`--request-deadline-ms`,
    /// G2.1b): the per-operation connect / write / read timeout for a host
    /// round-trip.  Default [`DEFAULT_REQUEST_DEADLINE_MS`].
    pub request_deadline_ms: u64,
    /// `Idempotency-Key` response-cache TTL in seconds
    /// (`--idempotency-ttl-secs`, G2.4); `0` disables the cache.  Default
    /// [`DEFAULT_IDEMPOTENCY_TTL_SECS`].
    pub idempotency_ttl_secs: u64,
    /// SSE stream tunables (G3.5); see [`SseConfig`].  Each field is
    /// overridable via its `--sse-*` flag.
    pub sse: SseConfig,
    /// Native in-process HTTPS configuration (G4.2), present iff
    /// `--tls-listen` is set; see [`TlsConfig`].  `None` (the default) runs
    /// the plaintext `--listen` socket only (TLS terminated at an edge).
    pub tls: Option<TlsConfig>,
    /// Browser CORS allowlist (`--cors-origin`): an exact origin, a
    /// comma-separated list, or `*` (any).  `Some` enables the `OPTIONS`
    /// preflight + `Access-Control-*` response headers (see
    /// [`crate::http::cors`]); `None` (the default) emits no CORS headers — the
    /// gateway then serves server-side BFF callers only.  Validated at parse
    /// time (each entry a syntactically well-formed origin).
    pub cors_origin: Option<String>,
    /// Structured-log output format (`--log-format`), installed by `main` at
    /// startup.  Default [`LogFormat::Json`].
    pub log_format: LogFormat,
    /// Run against in-process **mock** upstreams (`--dev`, §9.3): a mock host,
    /// an in-memory event generator, and a seeded temp indexer database, so the
    /// BFF can iterate with no full Knomosis stack.  When `true`,
    /// [`crate::dev`] stands the mocks up at startup and overrides
    /// `host_addr` / `events_addr` / `indexer_db`.  Default `false`.
    pub dev: bool,
}

impl Config {
    /// Parse configuration from the full process argument vector
    /// (`args[0]` is the program name, parsing starts at `args[1]`),
    /// with an environment-variable fallback for `--listen`.
    ///
    /// # Errors
    ///
    /// Returns [`ConfigError::HelpRequested`] /
    /// [`ConfigError::VersionRequested`] for the respective flags (the
    /// caller treats these as a clean exit), or a parse error
    /// ([`ConfigError::MissingValue`] / [`ConfigError::InvalidValue`] /
    /// [`ConfigError::UnknownArgument`]) the caller surfaces as
    /// `OperatorAction`.
    pub fn parse(args: &[String]) -> Result<Self, ConfigError> {
        let raw = RawArgs::scan(args)?;

        // Precedence (applied here): CLI flag > environment > default.
        let listen_str = raw
            .listen
            .or_else(|| std::env::var(LISTEN_ENV).ok())
            .unwrap_or_else(|| DEFAULT_LISTEN.to_string());
        let listen = listen_str
            .parse::<SocketAddr>()
            .map_err(|e| ConfigError::InvalidValue {
                flag: "--listen".to_string(),
                value: listen_str.clone(),
                reason: e.to_string(),
            })?;

        let max_connections = resolve_max_connections(raw.max_connections)?;

        let indexer_db = raw
            .indexer_db
            .or_else(|| std::env::var(INDEXER_DB_ENV).ok())
            .map(PathBuf::from);

        let action_cost = resolve_action_cost(raw.action_cost)?;

        let deployment_id = raw
            .deployment_id
            .or_else(|| std::env::var(DEPLOYMENT_ID_ENV).ok())
            .unwrap_or_default();
        let host_addr =
            parse_optional_socket_addr_flag("--host-addr", raw.host_addr, HOST_ADDR_ENV)?;
        let events_addr =
            parse_optional_socket_addr_flag("--events-addr", raw.events_addr, EVENTS_ADDR_ENV)?;
        if let (Some(addr), None) = (events_addr, &indexer_db) {
            return Err(ConfigError::InvalidValue {
                flag: "--events-addr".to_string(),
                value: addr.to_string(),
                reason: "requires --indexer-db, which the live entries are shown over".to_string(),
            });
        }
        let accounts = resolve_accounts(raw.l1_rpc, raw.inbox)?;
        let auth_token_file = raw
            .auth_token_file
            .or_else(|| std::env::var(AUTH_TOKEN_FILE_ENV).ok())
            .map(PathBuf::from);
        let rate_limit_rps = resolve_rate_limit_rps(raw.rate_limit_rps)?;
        let host_pool_size = resolve_host_pool_size(raw.host_pool_size)?;
        let host_max_inflight = resolve_host_max_inflight(raw.host_max_inflight, host_pool_size)?;
        let request_deadline_ms = resolve_request_deadline_ms(raw.request_deadline_ms)?;
        // `--idempotency-ttl-secs` defaults to 120; `0` is valid (disables
        // the cache).
        let idempotency_ttl_secs = parse_optional_u64_flag(
            "--idempotency-ttl-secs",
            raw.idempotency_ttl_secs,
            IDEMPOTENCY_TTL_SECS_ENV,
        )?
        .unwrap_or(DEFAULT_IDEMPOTENCY_TTL_SECS);
        let tls = resolve_tls(
            raw.tls_listen,
            raw.tls_cert,
            raw.tls_key,
            raw.mtls_client_ca,
            raw.mtls_crl,
            raw.tls_max_connections,
        )?;
        let sse = resolve_sse(
            raw.sse_max_streams,
            raw.sse_heartbeat_secs,
            raw.sse_write_timeout_ms,
        )?;
        let cors_origin = resolve_cors_origin(raw.cors_origin)?;
        let log_format = resolve_log_format(raw.log_format)?;
        let dev = resolve_dev(raw.dev);

        Ok(Self {
            listen,
            max_connections,
            indexer_db,
            action_cost,
            deployment_id,
            host_addr,
            events_addr,
            accounts,
            auth_token_file,
            rate_limit_rps,
            host_pool_size,
            host_max_inflight,
            request_deadline_ms,
            idempotency_ttl_secs,
            sse,
            tls,
            cors_origin,
            log_format,
            dev,
        })
    }
}

#[cfg(test)]
impl Config {
    /// A minimal, valid [`Config`] for unit tests: loopback listen, reads +
    /// upstreams disabled, and auth off.  Tests
    /// mutate individual fields on the returned value rather than repeating
    /// the full literal.
    #[must_use]
    pub fn test_default() -> Self {
        Self {
            listen: "127.0.0.1:0".parse().expect("loopback addr"),
            max_connections: 1,
            indexer_db: None,
            action_cost: 1,
            deployment_id: String::new(),
            host_addr: None,
            events_addr: None,
            accounts: None,
            auth_token_file: None,
            rate_limit_rps: 0,
            host_pool_size: 8,
            host_max_inflight: 8,
            request_deadline_ms: 5000,
            idempotency_ttl_secs: 0,
            sse: SseConfig::default(),
            tls: None,
            cors_origin: None,
            log_format: LogFormat::Json,
            dev: false,
        }
    }
}

/// Resolve the optional native-TLS configuration (G4.2): CLI value > env var.
///
/// TLS is enabled iff `--tls-listen` (or its env var) is present, in which
/// case `--tls-cert` + `--tls-key` are **required** (fail-fast otherwise) and
/// `--mtls-client-ca` / `--mtls-crl` / `--tls-max-connections` are optional.
/// Supplying any `--tls-*` / `--mtls-*` knob *without* `--tls-listen` is a hard
/// error rather than a silently-ignored flag — a cert with no listener is a
/// misconfig; likewise `--mtls-crl` without `--mtls-client-ca` (a revocation
/// list with no client-cert verification can never fire).
fn resolve_tls(
    listen_raw: Option<String>,
    cert_raw: Option<String>,
    key_raw: Option<String>,
    client_ca_raw: Option<String>,
    crl_raw: Option<String>,
    max_connections_raw: Option<String>,
) -> Result<Option<TlsConfig>, ConfigError> {
    let listen_str = listen_raw.or_else(|| std::env::var(TLS_LISTEN_ENV).ok());
    let cert = cert_raw.or_else(|| std::env::var(TLS_CERT_ENV).ok());
    let key = key_raw.or_else(|| std::env::var(TLS_KEY_ENV).ok());
    let client_ca = client_ca_raw.or_else(|| std::env::var(MTLS_CLIENT_CA_ENV).ok());
    let crl = crl_raw.or_else(|| std::env::var(MTLS_CRL_ENV).ok());
    let max_connections_raw =
        max_connections_raw.or_else(|| std::env::var(TLS_MAX_CONNECTIONS_ENV).ok());

    let Some(listen_str) = listen_str else {
        // TLS disabled: reject any dependent knob supplied without a listener
        // (fail-fast, never a silent no-op).
        for (value, flag) in [
            (&cert, "--tls-cert"),
            (&key, "--tls-key"),
            (&client_ca, "--mtls-client-ca"),
            (&crl, "--mtls-crl"),
            (&max_connections_raw, "--tls-max-connections"),
        ] {
            if let Some(value) = value {
                return Err(ConfigError::InvalidValue {
                    flag: flag.to_string(),
                    value: value.clone(),
                    reason: "requires --tls-listen (native TLS is enabled only by --tls-listen)"
                        .to_string(),
                });
            }
        }
        return Ok(None);
    };

    // A CRL with no client-CA can never fire — reject it rather than silently
    // ignore the revocation list.
    if let (Some(crl_value), None) = (&crl, &client_ca) {
        return Err(ConfigError::InvalidValue {
            flag: "--mtls-crl".to_string(),
            value: crl_value.clone(),
            reason: "requires --mtls-client-ca (a CRL is only checked against client certificates)"
                .to_string(),
        });
    }

    let listen = listen_str
        .parse::<SocketAddr>()
        .map_err(|e| ConfigError::InvalidValue {
            flag: "--tls-listen".to_string(),
            value: listen_str.clone(),
            reason: e.to_string(),
        })?;
    let cert = cert.ok_or_else(|| ConfigError::InvalidValue {
        flag: "--tls-cert".to_string(),
        value: "(unset)".to_string(),
        reason: "--tls-listen requires both --tls-cert and --tls-key".to_string(),
    })?;
    let key = key.ok_or_else(|| ConfigError::InvalidValue {
        flag: "--tls-key".to_string(),
        value: "(unset)".to_string(),
        reason: "--tls-listen requires both --tls-cert and --tls-key".to_string(),
    })?;
    let max_connections = resolve_tls_max_connections(max_connections_raw)?;
    Ok(Some(TlsConfig {
        listen,
        cert: PathBuf::from(cert),
        key: PathBuf::from(key),
        client_ca: client_ca.map(PathBuf::from),
        mtls_crl: crl.map(PathBuf::from),
        max_connections,
    }))
}

/// Resolve `--host-max-inflight`: it defaults to (and is clamped down to) the
/// pool size — one in-flight request per persistent connection — and rejects an
/// explicit `0`.
fn resolve_host_max_inflight(
    raw: Option<String>,
    host_pool_size: usize,
) -> Result<usize, ConfigError> {
    match parse_optional_usize_flag("--host-max-inflight", raw, HOST_MAX_INFLIGHT_ENV)? {
        None => Ok(host_pool_size),
        Some(0) => Err(ConfigError::InvalidValue {
            flag: "--host-max-inflight".to_string(),
            value: "0".to_string(),
            reason: "must be at least 1".to_string(),
        }),
        Some(n) => Ok(n.min(host_pool_size)),
    }
}

/// Resolve `--request-deadline-ms`: the default, or a value rejecting `0`
/// (a zero end-to-end submit deadline never completes).
fn resolve_request_deadline_ms(raw: Option<String>) -> Result<u64, ConfigError> {
    match parse_optional_u64_flag("--request-deadline-ms", raw, REQUEST_DEADLINE_MS_ENV)? {
        None => Ok(DEFAULT_REQUEST_DEADLINE_MS),
        Some(0) => Err(ConfigError::InvalidValue {
            flag: "--request-deadline-ms".to_string(),
            value: "0".to_string(),
            reason: "must be at least 1 (a zero deadline never completes)".to_string(),
        }),
        Some(n) => Ok(n),
    }
}

/// Resolve the SSE stream tunables (the `--sse-*` flags), each CLI > env >
/// the [`SseConfig::default`] value, with range validation.
fn resolve_sse(
    streams_raw: Option<String>,
    heartbeat_raw: Option<String>,
    write_timeout_raw: Option<String>,
) -> Result<SseConfig, ConfigError> {
    let d = SseConfig::default();
    Ok(SseConfig {
        max_streams: resolve_bounded_usize(
            "--sse-max-streams",
            streams_raw,
            SSE_MAX_STREAMS_ENV,
            d.max_streams,
            1,
            MAX_SSE_MAX_STREAMS,
        )?,
        heartbeat_secs: resolve_bounded_u64(
            "--sse-heartbeat-secs",
            heartbeat_raw,
            SSE_HEARTBEAT_SECS_ENV,
            d.heartbeat_secs,
            1,
            MAX_SSE_SECS,
        )?,
        write_timeout_ms: resolve_bounded_u64(
            "--sse-write-timeout-ms",
            write_timeout_raw,
            SSE_WRITE_TIMEOUT_MS_ENV,
            d.write_timeout_ms,
            1,
            MAX_SSE_WRITE_TIMEOUT_MS,
        )?,
    })
}

/// Resolve a bounded `usize` flag: CLI value > env var > `default`, validating
/// the inclusive `min..=max` range.
fn resolve_bounded_usize(
    flag: &str,
    cli_raw: Option<String>,
    env_var: &str,
    default: usize,
    min: usize,
    max: usize,
) -> Result<usize, ConfigError> {
    let Some(raw) = cli_raw.or_else(|| std::env::var(env_var).ok()) else {
        return Ok(default);
    };
    let n = raw
        .parse::<usize>()
        .map_err(|e| ConfigError::InvalidValue {
            flag: flag.to_string(),
            value: raw.clone(),
            reason: e.to_string(),
        })?;
    if n < min || n > max {
        return Err(ConfigError::InvalidValue {
            flag: flag.to_string(),
            value: raw,
            reason: format!("must be in {min}..={max}"),
        });
    }
    Ok(n)
}

/// Resolve a bounded `u64` flag: CLI value > env var > `default`, validating
/// the inclusive `min..=max` range.
fn resolve_bounded_u64(
    flag: &str,
    cli_raw: Option<String>,
    env_var: &str,
    default: u64,
    min: u64,
    max: u64,
) -> Result<u64, ConfigError> {
    let Some(raw) = cli_raw.or_else(|| std::env::var(env_var).ok()) else {
        return Ok(default);
    };
    let n = raw.parse::<u64>().map_err(|e| ConfigError::InvalidValue {
        flag: flag.to_string(),
        value: raw.clone(),
        reason: e.to_string(),
    })?;
    if n < min || n > max {
        return Err(ConfigError::InvalidValue {
            flag: flag.to_string(),
            value: raw,
            reason: format!("must be in {min}..={max}"),
        });
    }
    Ok(n)
}

/// Resolve `--tls-max-connections`: the default, or a value validated against
/// the `1..=MAX_TLS_MAX_CONNECTIONS` range.
fn resolve_tls_max_connections(raw: Option<String>) -> Result<usize, ConfigError> {
    let Some(raw) = raw else {
        return Ok(DEFAULT_TLS_MAX_CONNECTIONS);
    };
    let n = raw
        .parse::<usize>()
        .map_err(|e| ConfigError::InvalidValue {
            flag: "--tls-max-connections".to_string(),
            value: raw.clone(),
            reason: e.to_string(),
        })?;
    if n == 0 || n > MAX_TLS_MAX_CONNECTIONS {
        return Err(ConfigError::InvalidValue {
            flag: "--tls-max-connections".to_string(),
            value: raw,
            reason: format!("must be in 1..={MAX_TLS_MAX_CONNECTIONS}"),
        });
    }
    Ok(n)
}

/// Resolve `--host-pool-size`: CLI value > env var > the default,
/// validating the `1..=MAX_HOST_POOL_SIZE` range.
fn resolve_host_pool_size(cli_raw: Option<String>) -> Result<usize, ConfigError> {
    match cli_raw.or_else(|| std::env::var(HOST_POOL_SIZE_ENV).ok()) {
        None => Ok(DEFAULT_HOST_POOL_SIZE),
        Some(raw) => {
            let n = raw
                .parse::<usize>()
                .map_err(|e| ConfigError::InvalidValue {
                    flag: "--host-pool-size".to_string(),
                    value: raw.clone(),
                    reason: e.to_string(),
                })?;
            if n == 0 || n > MAX_HOST_POOL_SIZE {
                return Err(ConfigError::InvalidValue {
                    flag: "--host-pool-size".to_string(),
                    value: raw,
                    reason: format!("must be in 1..={MAX_HOST_POOL_SIZE}"),
                });
            }
            Ok(n)
        }
    }
}

/// Resolve an OPTIONAL `usize` flag: CLI value > env var > `None`.  A
/// present-but-non-numeric value is a hard [`ConfigError::InvalidValue`].
fn parse_optional_usize_flag(
    flag: &str,
    cli_raw: Option<String>,
    env_var: &str,
) -> Result<Option<usize>, ConfigError> {
    match cli_raw.or_else(|| std::env::var(env_var).ok()) {
        None => Ok(None),
        Some(raw) => raw
            .parse::<usize>()
            .map(Some)
            .map_err(|e| ConfigError::InvalidValue {
                flag: flag.to_string(),
                value: raw,
                reason: e.to_string(),
            }),
    }
}

/// Resolve `--rate-limit-rps`: CLI value > env var > the default
/// [`DEFAULT_RATE_LIMIT_RPS`].  A non-numeric value is a typed
/// [`ConfigError::InvalidValue`]; `0` is valid (disables the limiter).
fn resolve_rate_limit_rps(cli_raw: Option<String>) -> Result<u32, ConfigError> {
    match cli_raw.or_else(|| std::env::var(RATE_LIMIT_RPS_ENV).ok()) {
        None => Ok(DEFAULT_RATE_LIMIT_RPS),
        Some(raw) => raw.parse::<u32>().map_err(|e| ConfigError::InvalidValue {
            flag: "--rate-limit-rps".to_string(),
            value: raw,
            reason: e.to_string(),
        }),
    }
}

/// Resolve `--cors-origin`: CLI value > env var > `None` (no CORS).  Validates
/// that the value is `*` (any origin), or a comma-separated allowlist in which
/// every entry is a well-formed origin (`scheme://host[:port]`, no path).  The
/// stored value is the trimmed, re-joined canonical form.
fn resolve_cors_origin(cli_raw: Option<String>) -> Result<Option<String>, ConfigError> {
    let Some(raw) = cli_raw.or_else(|| std::env::var(CORS_ORIGIN_ENV).ok()) else {
        return Ok(None);
    };
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(ConfigError::InvalidValue {
            flag: "--cors-origin".to_string(),
            value: raw,
            reason: "must not be empty (omit the flag to disable CORS)".to_string(),
        });
    }
    if trimmed == "*" {
        return Ok(Some("*".to_string()));
    }
    let mut origins = Vec::new();
    for entry in trimmed.split(',') {
        let origin = entry.trim();
        if !is_valid_origin(origin) {
            return Err(ConfigError::InvalidValue {
                flag: "--cors-origin".to_string(),
                value: origin.to_string(),
                reason: "expected an origin like https://app.example.com, a comma-separated \
                         list of them, or '*'"
                    .to_string(),
            });
        }
        origins.push(origin.to_string());
    }
    Ok(Some(origins.join(",")))
}

/// Whether `origin` is a syntactically well-formed Web origin (RFC 6454): the
/// literal `null`, or `scheme://host[:port]` with `scheme` ∈ {`http`,`https`},
/// a non-empty host, an optional numeric port, and **no** path / query /
/// fragment (a trailing slash is the most common fat-finger and is rejected).
fn is_valid_origin(origin: &str) -> bool {
    if origin == "null" {
        return true;
    }
    let Some(authority) = origin
        .strip_prefix("https://")
        .or_else(|| origin.strip_prefix("http://"))
    else {
        return false;
    };
    if authority.is_empty()
        || authority.contains('/')
        || authority.contains('?')
        || authority.contains('#')
    {
        return false;
    }
    // Split an optional `:port` off, honouring a bracketed IPv6 host literal
    // (`[::1]`) whose host part itself contains colons.
    let (host, port) = if authority.starts_with('[') {
        match authority.find(']') {
            Some(close) => {
                let host = &authority[..=close];
                match authority[close + 1..].strip_prefix(':') {
                    Some(port) => (host, Some(port)),
                    None if close + 1 == authority.len() => (host, None),
                    None => return false, // junk after the IPv6 bracket
                }
            }
            None => return false, // unterminated IPv6 bracket
        }
    } else {
        match authority.rsplit_once(':') {
            Some((host, port)) => (host, Some(port)),
            None => (authority, None),
        }
    };
    !host.is_empty() && port.is_none_or(|p| !p.is_empty() && p.parse::<u16>().is_ok())
}

/// Resolve `--log-format`: CLI value > env var > [`LogFormat::Json`].  An
/// unrecognised format is a typed [`ConfigError::InvalidValue`].
fn resolve_log_format(cli_raw: Option<String>) -> Result<LogFormat, ConfigError> {
    match cli_raw.or_else(|| std::env::var(LOG_FORMAT_ENV).ok()) {
        None => Ok(LogFormat::default()),
        Some(raw) => raw
            .parse::<LogFormat>()
            .map_err(|()| ConfigError::InvalidValue {
                flag: "--log-format".to_string(),
                value: raw,
                reason: "expected one of json|text".to_string(),
            }),
    }
}

/// Resolve `--dev`: the boolean flag (presence) OR the `KNX_GW_DEV` env var set
/// to any value other than `` / `0` / `false`.
fn resolve_dev(cli_flag: bool) -> bool {
    if cli_flag {
        return true;
    }
    match std::env::var(DEV_ENV) {
        Ok(value) => {
            let value = value.trim();
            !(value.is_empty() || value == "0" || value.eq_ignore_ascii_case("false"))
        }
        Err(_) => false,
    }
}

/// Resolve an OPTIONAL `SocketAddr` flag: CLI value > env var > `None`.
/// A present-but-malformed address is a hard [`ConfigError::InvalidValue`].
fn parse_optional_socket_addr_flag(
    flag: &str,
    cli_raw: Option<String>,
    env_var: &str,
) -> Result<Option<SocketAddr>, ConfigError> {
    match cli_raw.or_else(|| std::env::var(env_var).ok()) {
        None => Ok(None),
        Some(raw) => raw
            .parse::<SocketAddr>()
            .map(Some)
            .map_err(|e| ConfigError::InvalidValue {
                flag: flag.to_string(),
                value: raw,
                reason: e.to_string(),
            }),
    }
}

/// Resolve `--l1-rpc` and `--inbox`, which go together: CLI value > env var.
fn resolve_accounts(
    l1_rpc: Option<String>,
    inbox: Option<String>,
) -> Result<Option<Accounts>, ConfigError> {
    let invalid = |flag: &str, value: &str, reason: &str| ConfigError::InvalidValue {
        flag: flag.to_string(),
        value: value.to_string(),
        reason: reason.to_string(),
    };
    let l1_rpc = l1_rpc.or_else(|| std::env::var(L1_RPC_ENV).ok());
    let inbox = inbox.or_else(|| std::env::var(INBOX_ENV).ok());
    match (l1_rpc, inbox) {
        (None, None) => Ok(None),
        (Some(url), None) => Err(invalid("--l1-rpc", &url, "requires --inbox")),
        (None, Some(inbox)) => Err(invalid("--inbox", &inbox, "requires --l1-rpc")),
        (Some(url), Some(address)) => Ok(Some(Accounts {
            rpc: Rpc::new(&url).map_err(|e| invalid("--l1-rpc", &url, &e.to_string()))?,
            inbox: read_address(&address)
                .ok_or_else(|| invalid("--inbox", &address, "not an address"))?,
        })),
    }
}

/// The raw, unresolved CLI strings collected from argv, before the
/// environment fallback + type validation that [`Config::parse`]
/// applies.  Splitting the argv scan out of `parse` keeps each step a
/// single, reviewable concern (and each function within the linter's
/// length budget).
#[derive(Default)]
struct RawArgs {
    listen: Option<String>,
    max_connections: Option<String>,
    indexer_db: Option<String>,
    action_cost: Option<String>,
    deployment_id: Option<String>,
    host_addr: Option<String>,
    events_addr: Option<String>,
    l1_rpc: Option<String>,
    inbox: Option<String>,
    auth_token_file: Option<String>,
    rate_limit_rps: Option<String>,
    host_pool_size: Option<String>,
    host_max_inflight: Option<String>,
    request_deadline_ms: Option<String>,
    idempotency_ttl_secs: Option<String>,
    tls_listen: Option<String>,
    tls_cert: Option<String>,
    tls_key: Option<String>,
    mtls_client_ca: Option<String>,
    mtls_crl: Option<String>,
    tls_max_connections: Option<String>,
    sse_max_streams: Option<String>,
    sse_heartbeat_secs: Option<String>,
    sse_write_timeout_ms: Option<String>,
    cors_origin: Option<String>,
    log_format: Option<String>,
    dev: bool,
}

impl RawArgs {
    /// Scan argv (`args[0]` is the program name; parsing starts at
    /// `args[1]`) into the raw option strings.  `-h`/`--help` and
    /// `-V`/`--version` short-circuit as their typed sentinels.
    // A flat one-arm-per-flag dispatch; splitting it would only scatter the
    // single source of truth for the flag set.
    #[allow(clippy::too_many_lines)]
    fn scan(args: &[String]) -> Result<Self, ConfigError> {
        let mut raw = RawArgs::default();
        let mut i = 1;
        while let Some(arg) = args.get(i) {
            match arg.as_str() {
                "-h" | "--help" => return Err(ConfigError::HelpRequested),
                "-V" | "--version" => return Err(ConfigError::VersionRequested),
                "--listen" => raw.listen = Some(take_value(args, &mut i, "--listen")?),
                "--max-connections" => {
                    raw.max_connections = Some(take_value(args, &mut i, "--max-connections")?);
                }
                "--indexer-db" => raw.indexer_db = Some(take_value(args, &mut i, "--indexer-db")?),
                "--action-cost" => {
                    raw.action_cost = Some(take_value(args, &mut i, "--action-cost")?);
                }
                "--deployment-id" => {
                    raw.deployment_id = Some(take_value(args, &mut i, "--deployment-id")?);
                }
                "--host-addr" => raw.host_addr = Some(take_value(args, &mut i, "--host-addr")?),
                "--events-addr" => {
                    raw.events_addr = Some(take_value(args, &mut i, "--events-addr")?);
                }
                "--l1-rpc" => raw.l1_rpc = Some(take_value(args, &mut i, "--l1-rpc")?),
                "--inbox" => raw.inbox = Some(take_value(args, &mut i, "--inbox")?),
                "--auth-token-file" => {
                    raw.auth_token_file = Some(take_value(args, &mut i, "--auth-token-file")?);
                }
                "--rate-limit-rps" => {
                    raw.rate_limit_rps = Some(take_value(args, &mut i, "--rate-limit-rps")?);
                }
                "--host-pool-size" => {
                    raw.host_pool_size = Some(take_value(args, &mut i, "--host-pool-size")?);
                }
                "--host-max-inflight" => {
                    raw.host_max_inflight = Some(take_value(args, &mut i, "--host-max-inflight")?);
                }
                "--request-deadline-ms" => {
                    raw.request_deadline_ms =
                        Some(take_value(args, &mut i, "--request-deadline-ms")?);
                }
                "--idempotency-ttl-secs" => {
                    raw.idempotency_ttl_secs =
                        Some(take_value(args, &mut i, "--idempotency-ttl-secs")?);
                }
                "--tls-listen" => raw.tls_listen = Some(take_value(args, &mut i, "--tls-listen")?),
                "--tls-cert" => raw.tls_cert = Some(take_value(args, &mut i, "--tls-cert")?),
                "--tls-key" => raw.tls_key = Some(take_value(args, &mut i, "--tls-key")?),
                "--mtls-client-ca" => {
                    raw.mtls_client_ca = Some(take_value(args, &mut i, "--mtls-client-ca")?);
                }
                "--mtls-crl" => raw.mtls_crl = Some(take_value(args, &mut i, "--mtls-crl")?),
                "--tls-max-connections" => {
                    raw.tls_max_connections =
                        Some(take_value(args, &mut i, "--tls-max-connections")?);
                }
                "--sse-max-streams" => {
                    raw.sse_max_streams = Some(take_value(args, &mut i, "--sse-max-streams")?);
                }
                "--sse-heartbeat-secs" => {
                    raw.sse_heartbeat_secs =
                        Some(take_value(args, &mut i, "--sse-heartbeat-secs")?);
                }
                "--sse-write-timeout-ms" => {
                    raw.sse_write_timeout_ms =
                        Some(take_value(args, &mut i, "--sse-write-timeout-ms")?);
                }
                "--cors-origin" => {
                    raw.cors_origin = Some(take_value(args, &mut i, "--cors-origin")?);
                }
                "--log-format" => raw.log_format = Some(take_value(args, &mut i, "--log-format")?),
                "--dev" => raw.dev = true,
                other => return Err(ConfigError::UnknownArgument(other.to_string())),
            }
            i += 1;
        }
        Ok(raw)
    }
}

/// Take the value argument that follows the flag at index `*i`,
/// advancing `*i` past it.  Returns [`ConfigError::MissingValue`] if the
/// flag is the last token.
fn take_value(args: &[String], i: &mut usize, flag: &str) -> Result<String, ConfigError> {
    let value = args.get(*i + 1).ok_or_else(|| ConfigError::MissingValue {
        flag: flag.to_string(),
    })?;
    *i += 1;
    Ok(value.clone())
}

/// Resolve `--max-connections`: CLI value > env var > the compiled
/// default, validating the `1..=MAX_CONNECTIONS_CEILING` range.
fn resolve_max_connections(cli_raw: Option<String>) -> Result<usize, ConfigError> {
    match cli_raw.or_else(|| std::env::var(MAX_CONNECTIONS_ENV).ok()) {
        None => Ok(DEFAULT_MAX_CONNECTIONS),
        Some(raw) => {
            let n = raw
                .parse::<usize>()
                .map_err(|e| ConfigError::InvalidValue {
                    flag: "--max-connections".to_string(),
                    value: raw.clone(),
                    reason: e.to_string(),
                })?;
            if n == 0 || n > MAX_CONNECTIONS_CEILING {
                return Err(ConfigError::InvalidValue {
                    flag: "--max-connections".to_string(),
                    value: raw,
                    reason: format!("must be in 1..={MAX_CONNECTIONS_CEILING}"),
                });
            }
            Ok(n)
        }
    }
}

/// Resolve an OPTIONAL `u64` flag: CLI value > env var > `None`
/// (absent).  A present-but-non-numeric value is a hard
/// [`ConfigError::InvalidValue`] rather than a silent `None`, so a
/// fat-fingered id is never mistaken for "feature disabled".
fn parse_optional_u64_flag(
    flag: &str,
    cli_raw: Option<String>,
    env_var: &str,
) -> Result<Option<u64>, ConfigError> {
    match cli_raw.or_else(|| std::env::var(env_var).ok()) {
        None => Ok(None),
        Some(raw) => raw
            .parse::<u64>()
            .map(Some)
            .map_err(|e| ConfigError::InvalidValue {
                flag: flag.to_string(),
                value: raw,
                reason: e.to_string(),
            }),
    }
}

/// Resolve `--action-cost`: CLI value > env var > `1`.  Zero is refused,
/// as the kernel refuses it.
fn resolve_action_cost(cli_raw: Option<String>) -> Result<u64, ConfigError> {
    match parse_optional_u64_flag("--action-cost", cli_raw, ACTION_COST_ENV)? {
        Some(0) => Err(ConfigError::InvalidValue {
            flag: "--action-cost".to_string(),
            value: "0".to_string(),
            reason: "must be at least 1".to_string(),
        }),
        cost => Ok(cost.unwrap_or(1)),
    }
}

#[cfg(test)]
mod tests {
    use super::{Config, ConfigError, DEFAULT_LISTEN};

    fn argv(extra: &[&str]) -> Vec<String> {
        let mut v = vec!["knomosis-gateway".to_string()];
        v.extend(extra.iter().map(|s| (*s).to_string()));
        v
    }

    /// No args → the loopback default listen address.
    #[test]
    fn defaults_to_loopback() {
        // Ensure the env override is absent for a deterministic test.
        std::env::remove_var(super::LISTEN_ENV);
        let cfg = Config::parse(&argv(&[])).unwrap();
        assert_eq!(cfg.listen.to_string(), DEFAULT_LISTEN);
    }

    /// `--listen` overrides the default and parses a SocketAddr.
    #[test]
    fn listen_flag_parsed() {
        let cfg = Config::parse(&argv(&["--listen", "127.0.0.1:9999"])).unwrap();
        assert_eq!(cfg.listen.to_string(), "127.0.0.1:9999");
    }

    /// `--help` / `--version` surface as their typed sentinels.
    #[test]
    fn help_and_version_sentinels() {
        assert!(matches!(
            Config::parse(&argv(&["--help"])),
            Err(ConfigError::HelpRequested)
        ));
        assert!(matches!(
            Config::parse(&argv(&["-h"])),
            Err(ConfigError::HelpRequested)
        ));
        assert!(matches!(
            Config::parse(&argv(&["--version"])),
            Err(ConfigError::VersionRequested)
        ));
        assert!(matches!(
            Config::parse(&argv(&["-V"])),
            Err(ConfigError::VersionRequested)
        ));
    }

    /// `--listen` with no value → `MissingValue`.
    #[test]
    fn listen_missing_value() {
        assert!(matches!(
            Config::parse(&argv(&["--listen"])),
            Err(ConfigError::MissingValue { .. })
        ));
    }

    /// A malformed listen address → `InvalidValue`.
    #[test]
    fn listen_invalid_value() {
        assert!(matches!(
            Config::parse(&argv(&["--listen", "not-an-addr"])),
            Err(ConfigError::InvalidValue { .. })
        ));
    }

    /// An unknown flag → `UnknownArgument`.
    #[test]
    fn unknown_argument_rejected() {
        assert!(matches!(
            Config::parse(&argv(&["--nope"])),
            Err(ConfigError::UnknownArgument(_))
        ));
    }

    /// `--max-connections` defaults to [`super::DEFAULT_MAX_CONNECTIONS`]
    /// and is overridable on the CLI.
    #[test]
    fn max_connections_default_and_override() {
        std::env::remove_var(super::MAX_CONNECTIONS_ENV);
        let cfg = Config::parse(&argv(&[])).unwrap();
        assert_eq!(cfg.max_connections, super::DEFAULT_MAX_CONNECTIONS);
        let cfg = Config::parse(&argv(&["--max-connections", "4"])).unwrap();
        assert_eq!(cfg.max_connections, 4);
    }

    /// `--max-connections 0` is rejected (the pool must be non-empty).
    #[test]
    fn max_connections_zero_rejected() {
        assert!(matches!(
            Config::parse(&argv(&["--max-connections", "0"])),
            Err(ConfigError::InvalidValue { .. })
        ));
    }

    /// `--max-connections` above the ceiling is rejected.
    #[test]
    fn max_connections_above_ceiling_rejected() {
        let too_many = (super::MAX_CONNECTIONS_CEILING + 1).to_string();
        assert!(matches!(
            Config::parse(&argv(&["--max-connections", &too_many])),
            Err(ConfigError::InvalidValue { .. })
        ));
    }

    /// A non-numeric `--max-connections` value is rejected.
    #[test]
    fn max_connections_non_numeric_rejected() {
        assert!(matches!(
            Config::parse(&argv(&["--max-connections", "lots"])),
            Err(ConfigError::InvalidValue { .. })
        ));
    }

    /// `--indexer-db` is parsed to a path; absent → `None`.
    #[test]
    fn indexer_db_optional() {
        std::env::remove_var(super::INDEXER_DB_ENV);
        assert_eq!(Config::parse(&argv(&[])).unwrap().indexer_db, None);
        let cfg = Config::parse(&argv(&["--indexer-db", "/var/lib/knomosis/index.db"])).unwrap();
        assert_eq!(
            cfg.indexer_db,
            Some(std::path::PathBuf::from("/var/lib/knomosis/index.db"))
        );
    }

    /// `--action-cost` defaults to the kernel's 1, parses, and refuses
    /// zero and non-numbers.
    #[test]
    fn action_cost_parses() {
        std::env::remove_var(super::ACTION_COST_ENV);
        assert_eq!(Config::parse(&argv(&[])).unwrap().action_cost, 1);
        let cfg = Config::parse(&argv(&["--action-cost", "5"])).unwrap();
        assert_eq!(cfg.action_cost, 5);
        for bad in ["0", "lots"] {
            assert!(matches!(
                Config::parse(&argv(&["--action-cost", bad])),
                Err(ConfigError::InvalidValue { .. })
            ));
        }
    }

    /// `--deployment-id` defaults to empty and is overridable.
    #[test]
    fn deployment_id_default_and_override() {
        std::env::remove_var(super::DEPLOYMENT_ID_ENV);
        assert_eq!(Config::parse(&argv(&[])).unwrap().deployment_id, "");
        let cfg = Config::parse(&argv(&["--deployment-id", "knx-devnet-1"])).unwrap();
        assert_eq!(cfg.deployment_id, "knx-devnet-1");
    }

    /// `--host-addr` / `--events-addr` are optional `SocketAddr`s; a
    /// malformed address is rejected, and live entries need the index.
    #[test]
    fn upstream_addrs_optional_and_validated() {
        std::env::remove_var(super::HOST_ADDR_ENV);
        std::env::remove_var(super::EVENTS_ADDR_ENV);
        std::env::remove_var(super::INDEXER_DB_ENV);
        let cfg = Config::parse(&argv(&[])).unwrap();
        assert_eq!(cfg.host_addr, None);
        assert_eq!(cfg.events_addr, None);
        let addrs = [
            "--host-addr",
            "127.0.0.1:9101",
            "--events-addr",
            "127.0.0.1:9102",
        ];
        let cfg = Config::parse(&argv(&[&addrs[..], &["--indexer-db", "index.db"]].concat()));
        let cfg = cfg.unwrap();
        assert_eq!(cfg.host_addr.unwrap().to_string(), "127.0.0.1:9101");
        assert_eq!(cfg.events_addr.unwrap().to_string(), "127.0.0.1:9102");
        for bad in [&addrs[..], &["--host-addr", "not-an-addr"]] {
            assert!(matches!(
                Config::parse(&argv(bad)),
                Err(ConfigError::InvalidValue { .. })
            ));
        }
    }

    /// `--l1-rpc` and `--inbox` come together, and are a URL and an address.
    #[test]
    fn accounts_need_a_node_and_the_inbox() {
        std::env::remove_var(super::L1_RPC_ENV);
        std::env::remove_var(super::INBOX_ENV);
        let parse = |args: &[&str]| Config::parse(&argv(args)).map(|config| config.accounts);
        let (node, inbox) = ("http://127.0.0.1:8545", "ab".repeat(20));
        assert_eq!(parse(&[]).unwrap(), None);
        let accounts = parse(&["--l1-rpc", node, "--inbox", &inbox])
            .unwrap()
            .unwrap();
        assert_eq!(accounts.inbox, [0xab; 20]);
        for bad in [
            &["--l1-rpc", node][..],
            &["--inbox", &inbox],
            &["--l1-rpc", "https://a", "--inbox", &inbox],
            &["--l1-rpc", node, "--inbox", "0xab"],
        ] {
            assert!(matches!(parse(bad), Err(ConfigError::InvalidValue { .. })));
        }
    }

    /// `--rate-limit-rps` defaults to [`super::DEFAULT_RATE_LIMIT_RPS`],
    /// accepts `0` (disabled), and rejects a non-numeric value.
    #[test]
    fn rate_limit_rps_default_parse_and_reject() {
        std::env::remove_var(super::RATE_LIMIT_RPS_ENV);
        assert_eq!(
            Config::parse(&argv(&[])).unwrap().rate_limit_rps,
            super::DEFAULT_RATE_LIMIT_RPS
        );
        assert_eq!(
            Config::parse(&argv(&["--rate-limit-rps", "0"]))
                .unwrap()
                .rate_limit_rps,
            0
        );
        assert_eq!(
            Config::parse(&argv(&["--rate-limit-rps", "250"]))
                .unwrap()
                .rate_limit_rps,
            250
        );
        assert!(matches!(
            Config::parse(&argv(&["--rate-limit-rps", "fast"])),
            Err(ConfigError::InvalidValue { .. })
        ));
    }

    /// The submit-pool knobs default sensibly, clamp `--host-max-inflight`
    /// to the pool size, and reject out-of-range / zero values.
    #[test]
    fn host_pool_knobs() {
        for var in [
            super::HOST_POOL_SIZE_ENV,
            super::HOST_MAX_INFLIGHT_ENV,
            super::REQUEST_DEADLINE_MS_ENV,
        ] {
            std::env::remove_var(var);
        }
        let cfg = Config::parse(&argv(&[])).unwrap();
        assert_eq!(cfg.host_pool_size, super::DEFAULT_HOST_POOL_SIZE);
        assert_eq!(cfg.host_max_inflight, super::DEFAULT_HOST_POOL_SIZE); // defaults to pool size
        assert_eq!(cfg.request_deadline_ms, super::DEFAULT_REQUEST_DEADLINE_MS);
        // `--host-max-inflight` is clamped down to the pool size.
        let cfg = Config::parse(&argv(&[
            "--host-pool-size",
            "4",
            "--host-max-inflight",
            "100",
        ]))
        .unwrap();
        assert_eq!(cfg.host_pool_size, 4);
        assert_eq!(cfg.host_max_inflight, 4);
        // Zero / out-of-range are rejected.
        assert!(matches!(
            Config::parse(&argv(&["--host-pool-size", "0"])),
            Err(ConfigError::InvalidValue { .. })
        ));
        assert!(matches!(
            Config::parse(&argv(&["--host-max-inflight", "0"])),
            Err(ConfigError::InvalidValue { .. })
        ));
        assert!(matches!(
            Config::parse(&argv(&["--request-deadline-ms", "0"])),
            Err(ConfigError::InvalidValue { .. })
        ));
    }

    /// `--idempotency-ttl-secs` defaults to 120, accepts `0` (disabled),
    /// and rejects a non-numeric value.
    #[test]
    fn idempotency_ttl_default_and_parse() {
        std::env::remove_var(super::IDEMPOTENCY_TTL_SECS_ENV);
        assert_eq!(
            Config::parse(&argv(&[])).unwrap().idempotency_ttl_secs,
            super::DEFAULT_IDEMPOTENCY_TTL_SECS
        );
        assert_eq!(
            Config::parse(&argv(&["--idempotency-ttl-secs", "0"]))
                .unwrap()
                .idempotency_ttl_secs,
            0
        );
        assert!(matches!(
            Config::parse(&argv(&["--idempotency-ttl-secs", "soon"])),
            Err(ConfigError::InvalidValue { .. })
        ));
    }

    /// `--auth-token-file` is an optional path; absent → `None`.
    #[test]
    fn auth_token_file_optional() {
        std::env::remove_var(super::AUTH_TOKEN_FILE_ENV);
        assert_eq!(Config::parse(&argv(&[])).unwrap().auth_token_file, None);
        let cfg = Config::parse(&argv(&["--auth-token-file", "/etc/knomosis/tokens"])).unwrap();
        assert_eq!(
            cfg.auth_token_file,
            Some(std::path::PathBuf::from("/etc/knomosis/tokens"))
        );
    }

    /// Clear every TLS-related env var so the TLS-parsing tests are
    /// deterministic regardless of the ambient environment.
    fn clear_tls_env() {
        for var in [
            super::TLS_LISTEN_ENV,
            super::TLS_CERT_ENV,
            super::TLS_KEY_ENV,
            super::MTLS_CLIENT_CA_ENV,
            super::MTLS_CRL_ENV,
            super::TLS_MAX_CONNECTIONS_ENV,
        ] {
            std::env::remove_var(var);
        }
    }

    /// No `--tls-listen` → native TLS disabled (`tls` is `None`).
    #[test]
    fn tls_disabled_by_default() {
        clear_tls_env();
        assert!(Config::parse(&argv(&[])).unwrap().tls.is_none());
    }

    /// `--tls-listen` with cert + key parses into a full [`super::TlsConfig`]
    /// (no mTLS, the default connection cap).
    #[test]
    fn tls_full_config_parsed() {
        clear_tls_env();
        let cfg = Config::parse(&argv(&[
            "--tls-listen",
            "127.0.0.1:8443",
            "--tls-cert",
            "/etc/knomosis/tls/cert.pem",
            "--tls-key",
            "/etc/knomosis/tls/key.pem",
        ]))
        .unwrap();
        let tls = cfg.tls.expect("TLS enabled");
        assert_eq!(tls.listen.to_string(), "127.0.0.1:8443");
        assert_eq!(
            tls.cert,
            std::path::PathBuf::from("/etc/knomosis/tls/cert.pem")
        );
        assert_eq!(
            tls.key,
            std::path::PathBuf::from("/etc/knomosis/tls/key.pem")
        );
        assert_eq!(tls.client_ca, None);
        assert_eq!(tls.mtls_crl, None);
        assert_eq!(tls.max_connections, super::DEFAULT_TLS_MAX_CONNECTIONS);
    }

    /// `--mtls-client-ca` enables mTLS; `--mtls-crl` adds a revocation list;
    /// `--tls-max-connections` is honoured.
    #[test]
    fn tls_mtls_and_max_connections_parsed() {
        clear_tls_env();
        let cfg = Config::parse(&argv(&[
            "--tls-listen",
            "0.0.0.0:8443",
            "--tls-cert",
            "/c.pem",
            "--tls-key",
            "/k.pem",
            "--mtls-client-ca",
            "/ca.pem",
            "--mtls-crl",
            "/crl.pem",
            "--tls-max-connections",
            "32",
        ]))
        .unwrap();
        let tls = cfg.tls.expect("TLS enabled");
        assert_eq!(tls.client_ca, Some(std::path::PathBuf::from("/ca.pem")));
        assert_eq!(tls.mtls_crl, Some(std::path::PathBuf::from("/crl.pem")));
        assert_eq!(tls.max_connections, 32);
    }

    /// `--mtls-crl` without `--mtls-client-ca` is rejected (a revocation list
    /// with no client-cert verification can never fire).
    #[test]
    fn mtls_crl_requires_client_ca() {
        clear_tls_env();
        assert!(matches!(
            Config::parse(&argv(&[
                "--tls-listen",
                "127.0.0.1:8443",
                "--tls-cert",
                "/c.pem",
                "--tls-key",
                "/k.pem",
                "--mtls-crl",
                "/crl.pem",
            ])),
            Err(ConfigError::InvalidValue { .. })
        ));
    }

    /// `--tls-listen` without cert/key fails fast.
    #[test]
    fn tls_listen_requires_cert_and_key() {
        clear_tls_env();
        assert!(matches!(
            Config::parse(&argv(&["--tls-listen", "127.0.0.1:8443"])),
            Err(ConfigError::InvalidValue { .. })
        ));
        // Cert without key is still incomplete.
        assert!(matches!(
            Config::parse(&argv(&[
                "--tls-listen",
                "127.0.0.1:8443",
                "--tls-cert",
                "/c.pem"
            ])),
            Err(ConfigError::InvalidValue { .. })
        ));
    }

    /// A TLS knob supplied *without* `--tls-listen` is a hard error (never a
    /// silently-ignored flag).
    #[test]
    fn tls_knob_without_listen_rejected() {
        clear_tls_env();
        for extra in [
            vec!["--tls-cert", "/c.pem"],
            vec!["--tls-key", "/k.pem"],
            vec!["--mtls-client-ca", "/ca.pem"],
            vec!["--mtls-crl", "/crl.pem"],
            vec!["--tls-max-connections", "10"],
        ] {
            assert!(
                matches!(
                    Config::parse(&argv(&extra)),
                    Err(ConfigError::InvalidValue { .. })
                ),
                "a {extra:?} without --tls-listen must be rejected"
            );
        }
    }

    /// Clear every SSE-flag env var so the SSE-parsing tests are deterministic.
    fn clear_sse_env() {
        for var in [
            super::SSE_MAX_STREAMS_ENV,
            super::SSE_HEARTBEAT_SECS_ENV,
            super::SSE_WRITE_TIMEOUT_MS_ENV,
        ] {
            std::env::remove_var(var);
        }
    }

    /// With no `--sse-*` flags the config matches [`super::SseConfig::default`].
    #[test]
    fn sse_defaults_match_struct_default() {
        clear_sse_env();
        assert_eq!(
            Config::parse(&argv(&[])).unwrap().sse,
            super::SseConfig::default()
        );
    }

    /// Each `--sse-*` flag overrides its field.
    #[test]
    fn sse_flags_override_each_field() {
        clear_sse_env();
        let cfg = Config::parse(&argv(&[
            "--sse-max-streams",
            "64",
            "--sse-heartbeat-secs",
            "30",
        ]))
        .unwrap();
        assert_eq!(cfg.sse.max_streams, 64);
        assert_eq!(cfg.sse.heartbeat_secs, 30);
    }

    /// SSE-flag ranges are validated.
    #[test]
    fn sse_ranges_validated() {
        clear_sse_env();
        for bad in [
            vec!["--sse-max-streams", "0"],
            vec!["--sse-heartbeat-secs", "0"],
            vec!["--sse-max-streams", "lots"],
        ] {
            assert!(
                matches!(
                    Config::parse(&argv(&bad)),
                    Err(ConfigError::InvalidValue { .. })
                ),
                "{bad:?} must be rejected"
            );
        }
    }

    /// A malformed TLS listen address / out-of-range connection cap is
    /// rejected.
    #[test]
    fn tls_invalid_values_rejected() {
        clear_tls_env();
        assert!(matches!(
            Config::parse(&argv(&[
                "--tls-listen",
                "not-an-addr",
                "--tls-cert",
                "/c.pem",
                "--tls-key",
                "/k.pem"
            ])),
            Err(ConfigError::InvalidValue { .. })
        ));
        let over = (super::MAX_TLS_MAX_CONNECTIONS + 1).to_string();
        for bad in ["0", over.as_str()] {
            assert!(matches!(
                Config::parse(&argv(&[
                    "--tls-listen",
                    "127.0.0.1:8443",
                    "--tls-cert",
                    "/c.pem",
                    "--tls-key",
                    "/k.pem",
                    "--tls-max-connections",
                    bad,
                ])),
                Err(ConfigError::InvalidValue { .. })
            ));
        }
    }

    /// `--sse-write-timeout-ms` defaults to 30000, overrides, and rejects `0`.
    #[test]
    fn sse_write_timeout_default_override_and_reject() {
        clear_sse_env();
        assert_eq!(
            Config::parse(&argv(&[])).unwrap().sse.write_timeout_ms,
            super::DEFAULT_SSE_WRITE_TIMEOUT_MS
        );
        assert_eq!(
            Config::parse(&argv(&["--sse-write-timeout-ms", "5000"]))
                .unwrap()
                .sse
                .write_timeout_ms,
            5000
        );
        assert!(matches!(
            Config::parse(&argv(&["--sse-write-timeout-ms", "0"])),
            Err(ConfigError::InvalidValue { .. })
        ));
    }

    /// `--cors-origin` is off by default, accepts an exact origin / allowlist /
    /// `*`, normalises whitespace, and rejects a malformed origin (a trailing
    /// path is the common fat-finger) and an empty value.
    #[test]
    fn cors_origin_parsing() {
        std::env::remove_var(super::CORS_ORIGIN_ENV);
        assert_eq!(Config::parse(&argv(&[])).unwrap().cors_origin, None);
        assert_eq!(
            Config::parse(&argv(&["--cors-origin", "*"]))
                .unwrap()
                .cors_origin,
            Some("*".to_string())
        );
        assert_eq!(
            Config::parse(&argv(&["--cors-origin", "https://app.example.com"]))
                .unwrap()
                .cors_origin,
            Some("https://app.example.com".to_string())
        );
        // A comma-separated allowlist is trimmed + re-joined canonically.
        assert_eq!(
            Config::parse(&argv(&[
                "--cors-origin",
                " https://a.example.com , http://localhost:3000 ",
            ]))
            .unwrap()
            .cors_origin,
            Some("https://a.example.com,http://localhost:3000".to_string())
        );
        for bad in [
            "app.example.com",               // no scheme
            "https://app.example.com/",      // trailing path
            "https://app.example.com/foo",   // path
            "ftp://app.example.com",         // wrong scheme
            "",                              // empty
            "https://a.example.com,not-url", // one bad entry in the list
        ] {
            assert!(
                matches!(
                    Config::parse(&argv(&["--cors-origin", bad])),
                    Err(ConfigError::InvalidValue { .. })
                ),
                "--cors-origin {bad:?} must be rejected"
            );
        }
    }

    /// `is_valid_origin` accepts host-only, port, IPv6-literal, and `null`
    /// origins, and rejects path/query/fragment-bearing or schemeless input.
    #[test]
    fn valid_origin_predicate() {
        for ok in [
            "http://localhost",
            "https://app.example.com",
            "http://127.0.0.1:8080",
            "https://[::1]:8443",
            "http://[::1]",
            "null",
        ] {
            assert!(super::is_valid_origin(ok), "{ok} should be valid");
        }
        for bad in [
            "app.example.com",
            "https://",
            "https://a/b",
            "https://a?x=1",
            "https://a#frag",
            "https://a:notaport",
            "https://[::1",
        ] {
            assert!(!super::is_valid_origin(bad), "{bad} should be invalid");
        }
    }

    /// `--log-format` defaults to JSON, parses json/text (case-insensitive),
    /// and rejects an unknown format.
    #[test]
    fn log_format_parsing() {
        use super::LogFormat;
        std::env::remove_var(super::LOG_FORMAT_ENV);
        assert_eq!(
            Config::parse(&argv(&[])).unwrap().log_format,
            LogFormat::Json
        );
        assert_eq!(
            Config::parse(&argv(&["--log-format", "text"]))
                .unwrap()
                .log_format,
            LogFormat::Text
        );
        assert_eq!(
            Config::parse(&argv(&["--log-format", "JSON"]))
                .unwrap()
                .log_format,
            LogFormat::Json
        );
        assert!(matches!(
            Config::parse(&argv(&["--log-format", "yaml"])),
            Err(ConfigError::InvalidValue { .. })
        ));
    }

    /// `--dev` is a valueless flag, off by default.
    #[test]
    fn dev_flag_parsing() {
        std::env::remove_var(super::DEV_ENV);
        assert!(!Config::parse(&argv(&[])).unwrap().dev);
        assert!(Config::parse(&argv(&["--dev"])).unwrap().dev);
    }
}
