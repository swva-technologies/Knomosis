<!--
Knomosis  - A Societal Kernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Knomosis Gateway Operator Runbook

The operator reference for `knomosis-gateway` (Workstream GW) — the
synchronous HTTP/JSON + Server-Sent-Events service that fronts the Knomosis
binary host (§10, submit; §11, its event stream) and the indexer SQLite
(§11A, what is final) for a browser-facing BFF.

Design + rationale: `docs/dev_history/gateway_integration_plan.md`.
Contract: `docs/api/gateway.openapi.yaml`.
Supply-chain review: `docs/audits/gateway_dependency_audit.md`.

This runbook describes the **currently-shipped** surface — including native
in-process HTTPS / mTLS (G4.2, §3 / §4).  What it does not do is in §11.

---

## 1. Roles and topology

The gateway is one stateless process in a small fleet; it adds **no
persistence of its own** (only an idempotency cache and the entries that
are not final yet, both in memory).

```
  L1 ◄─► knomosis-l1 ─► knomosis-host ◄──────── submit ───────┐
                              │ --events-listen               │
                 final entries│          every entry at once  │
                              ├──────────────────────────► knomosis-gateway ──HTTP/JSON+SSE──► Licio BFF
                              ▼                               ▲
                       knomosis-indexer ── SQLite, read only ─┘
```

Four upstreams: the **host** (submit, loopback plaintext), its **event
stream** (TCP), the **indexer SQLite file** (read-only, **same host** —
WAL shared memory is host-local), and an **L1 node** (plain HTTP), whose
`KnomosisInbox` says which account an address has.

The indexer stores what is final.  The gateway puts the entries after that
over it, as the event stream brings them, and answers from both.  Every answer
says up to which entry it goes (`seq`) and up to which it is final
(`finalSeq`).  Without `--events-addr` it answers what is final alone, 13 to
25 minutes behind.

  * **App / platform engineer** — deploys + configures the gateway, owns the
    config-consistency obligations (§10), watches the dashboards (§9).
  * **On-call** — responds to the failure signatures (§8).
  * The gateway holds **no signing keys** (the submit path forwards
    client-signed `SignedAction` bytes opaquely).

---

## 2. Endpoint surface

| Method + path | Purpose | Auth |
|---|---|---|
| `GET /healthz` | Liveness (always `200` while the process runs). | exempt |
| `GET /readyz` | Readiness: probes each configured upstream. | exempt |
| `GET /v1/info` | Deployment + protocol metadata + the config echo. | required |
| `GET /v1/addresses/{address}`, `GET /v1/actors/{id}` | An account: its signer address and next nonce.  L1's inbox says which account an address has. | required |
| `GET /v1/rooms/{room}[/proposals/{proposal}]` | A governed room; a proposal and its tally. | required |
| `GET /v1/actors/{id}/deals`, `GET /v1/deals/{payer}/{deal}` | An account's open deals; one deal with its terms, its offers and its juries. | required |
| `GET /v1/deals/{payer}/{deal}/jury` | Who was drawn for a deal's jury, and which of them voted. | required |
| `GET /v1/juries/{pool}[/places/{place}]` | A pool of jurors and its limits; one place in it. | required |
| `GET /v1/withdrawals/{withdrawal}` | The L1 call that pays a withdrawal, once L1 has settled its period; needs `--events-addr`. | required |
| `GET /v1/actors/{id}/balances[/{resource}]` | Balance view(s). | required |
| `GET /v1/actors/{id}/budget` | The actor's prepaid action budget. | required |
| `GET /v1/pools/{pool}?resource={0\|1}` | Gas-pool resource view. | required |
| `POST /v1/actions` | Submit a client-signed `SignedAction` to the host. | required |
| `POST /v1/actions/check` | Whether an action would run now, condition by condition, before anybody signs it; needs `--events-addr`. | required |
| `GET /v1/events?since=&limit=&type=` | The final events, page by page. | required |
| `GET /v1/events/stream?since=&type=` | Every event at once (SSE), with `final` and `back` marks. | required |

Every response carries an `X-Request-Id` correlation token (§6).  Errors are
RFC 9457 `application/problem+json` with a stable `type` URI.

---

## 3. Configuration reference (implemented flags)

Every flag has a `KNX_GW_*` environment fallback (CLI > env > default); `--help`
documents them all.  Validation **fails fast** at startup with a typed error
naming the offending knob (`OperatorExitCode::OperatorAction`, exit `2`).
Secrets (the auth token file) are passed **by path, never argv/env value**.

| Flag (env) | Default | Purpose |
|---|---|---|
| `--listen` (`KNX_GW_LISTEN`) | `127.0.0.1:8080` | HTTP listen address (loopback-safe). |
| `--max-connections` (`…_MAX_CONNECTIONS`) | `1024` | Cap on simultaneously-active **plaintext** connections; the gateway serves each on its own thread (the spawn-storm DoS bound + concurrency governor). |
| `--indexer-db` (`…_INDEXER_DB`) | unset → reads `503` | Indexer SQLite path, opened **read-only**. |
| `--deployment-id` | `""` | `/v1/info` metadata echo. |
| `--host-addr` (`…_HOST_ADDR`) | unset → submit `503` | Host upstream (loopback plaintext); probed by `/readyz`. |
| `--host-pool-size` / `--host-max-inflight` | `8` / = pool | Persistent host connections / concurrent-checkout cap. |
| `--request-deadline-ms` | `5000` | Per-operation host connect/read/write timeout on the submit path (each of the three operations gets the full value, so a worst-case submit can take up to ~3×). |
| `--events-addr` (`…_EVENTS_ADDR`) | unset → answers end at what is final, `/v1/events/stream` is `503` | The host's `--events-listen` address.  **Requires `--indexer-db`.** |
| `--l1-rpc` / `--inbox` (`…_L1_RPC` / `…_INBOX`) | unset → `/v1/addresses/{address}` is `503` | An L1 node's JSON-RPC (`http://` only) and the `KnomosisInbox` contract, which gives each address its account.  They go together. |
| `--auth-token-file` (`…_AUTH_TOKEN_FILE`) | unset → **fail-closed** | Bearer token(s), one per line.  Must **not** be world-readable. |
| `--rate-limit-rps` (`…_RATE_LIMIT_RPS`) | `100` (`0`=off) | Per-credential token-bucket cap → `429` + `Retry-After`. |
| `--idempotency-ttl-secs` | `120` (`0`=off) | `Idempotency-Key` response-cache TTL.  Entries are scoped per credential AND bound to a SHA-256 of the request body: a genuine retry replays, a key reused for different bytes is `422` (§8). |
| `--tls-listen` (`…_TLS_LISTEN`) | unset → HTTPS off | Native HTTPS listen address (rustls 0.23, TLS 1.3); runs **alongside** `--listen`. Requires `--tls-cert` + `--tls-key`. |
| `--tls-cert` / `--tls-key` (`…_TLS_CERT` / `…_TLS_KEY`) | unset | PEM cert chain (leaf first) + private key (PKCS#8 / RSA / SEC1) for `--tls-listen`. Required when it is set. Key bytes by **path**, never argv/env. |
| `--mtls-client-ca` (`…_MTLS_CLIENT_CA`) | unset → no client auth | PEM CA bundle; presence **requires** a client cert chaining to it (mTLS). |
| `--mtls-crl` (`…_MTLS_CRL`) | unset → no revocation check | PEM CRL bundle; with it the mTLS verifier rejects a revoked-but-unexpired client cert.  **Requires `--mtls-client-ca`.** |
| `--tls-max-connections` (`…_TLS_MAX_CONNECTIONS`) | `1024` | Cap on concurrent TLS connections (each on its own thread); the spawn-storm bound. |
| `--sse-max-streams` (`…_SSE_MAX_STREAMS`) | `256` | Max concurrent SSE streams; an over-cap connect is `503`. |
| `--sse-heartbeat-secs` (`…_SSE_HEARTBEAT_SECS`) | `15` | SSE heartbeat-comment interval when a stream is idle. |
| `--sse-write-timeout-ms` (`…_SSE_WRITE_TIMEOUT_MS`) | `30000` | Per-record SSE write deadline; a record/heartbeat write that blocks longer (a stalled browser) drops the stream.  Honoured on **both** transports (each owns its socket). |
| `--cors-origin` (`…_CORS_ORIGIN`) | unset → no CORS | Browser CORS allowlist: an exact origin, a comma-separated list, or `*`.  Enables the OPTIONS preflight + `Access-Control-*` decoration.  Leave unset for a server-side BFF caller. |
| `--log-format` (`…_LOG_FORMAT`) | `json` | Structured-log format: `json` (machine-readable, the default the log-based metrics consume) or `text` (human-readable). |
| `--dev` (`…_DEV`) | off | Run against **in-process mock upstreams** (a mock host with an event stream, a seeded read-only indexer DB and a mock L1 node).  **Development only** — overrides `--host-addr` / `--events-addr` / `--indexer-db` / `--l1-rpc` / `--inbox`; never use in production. |

---

## 4. Security model

  * **Fail-closed bearer auth.**  With **no** `--auth-token-file`, every
    non-exempt request is denied (`401`); only `/healthz` + `/readyz` stay
    open.  The token compare is constant-time (`subtle`); the gateway
    **refuses to start** if the token file is world-readable (`other`
    permission bits set).  Tokens never appear in logs (§6).
  * **No key custody.**  `POST /v1/actions` forwards the client's signed
    bytes opaquely; the gateway cannot forge or alter an action.
  * **Read isolation.**  Reads use a pure `SQLITE_OPEN_READ_ONLY` handle — a
    gateway logic bug *cannot* mutate the indexer database.
  * **Per-credential rate limiting.**  A token-bucket per credential →
    `429` + `Retry-After` + a `retryAfterMs` problem extension.
  * **Resource bounds.**  Concurrent streams, host connections, in-flight
    submits and the idempotency cache are all bounded;
    an over-cap request is a `503`, never unbounded growth.
  * **TLS termination.**  Two supported models: **native in-process HTTPS**
    (`--tls-listen`, rustls 0.23, TLS 1.3 floor, the `aws-lc-rs` backend with post-quantum `X25519MLKEM768` preferred), which
    runs **alongside** the plaintext `--listen` socket and can additionally
    **require client certificates** via `--mtls-client-ca` (mTLS); **or** an
    **L7 edge** that terminates TLS and forwards loopback-plaintext HTTP (then
    leave `--tls-listen` unset and keep `--listen` loopback).  The native path
    feeds the **same** auth / rate / dispatch core through a strict,
    smuggling-proof HTTP/1.1 reader (TLS 1.3 only; `Transfer-Encoding` and
    ambiguous `Content-Length` rejected), and **fails fast at startup** on a
    bad cert / key / CA.  Bind `--tls-listen` to a public interface only when
    you intend the gateway to face clients directly.

---

## 5. Start / stop, health, and readiness

  * **Start:** `knomosis-gateway --listen … --indexer-db … --auth-token-file
    … [--host-addr …] [--events-addr …]`.  Startup logs the
    identifier + version + listen addr, and **warns loudly** if no auth token
    file is configured (fail-closed).
  * **Liveness (`/healthz`):** a static `200` — the process is up.
  * **Readiness (`/readyz`):** probes each *configured* upstream — a fresh
    indexer cursor read, a TCP connect to the host, and whether the event
    stream is connected — and answers `200` iff all pass, else `503` with a
    per-upstream boolean body.  **An unconfigured upstream is treated as
    satisfied** (not blocking).  Health-gate rollout on `/readyz` before
    sending traffic.

    The result is **cached for one second** (EG.4).  `/readyz` is exempt
    from both the auth gate and the rate limiter — it has to be, for an
    orchestrator to reach it — so without a cache each call would re-probe
    every configured upstream, letting an unauthenticated caller pin a
    connection thread for up to the two-second timeout, worst exactly when
    the host is already down.  Caching makes the
    probe rate independent of the request rate, and callers arriving
    while a probe is in flight are served the previous sample
    immediately rather than queueing behind it — so a dead upstream
    slows at most one request per second, not every request.  A poll period of 1–10 s
    is unaffected; a probe interval *below* one second will read a
    repeated value, which is the intended behaviour rather than a
    limitation.
  * **`/v1/info`:** the deployment id, the host's wire `PROTOCOL_VERSION`,
    the indexer's cursor
    + schema version, and the **budget/pool config echo** (so a §10 drift is
    observable).
  * **Graceful stop:** send **SIGTERM** or **SIGINT** (§7).
  * **TLS certificate rotation (native HTTPS):** replace the `--tls-cert` /
    `--tls-key` (and, for mTLS, `--mtls-client-ca`) files in place, then send
    **`SIGHUP`** — the native-TLS listener hot-reloads the `ServerConfig` for
    **new** connections with **no downtime** (existing sessions keep their
    certificate).  A reload that fails to load / build (e.g. a half-written
    file, or a key that does not match the cert) is **logged and ignored** —
    the previously-loaded certificate keeps serving, so a fat-fingered rotation
    never takes the listener down.  (No effect when `--tls-listen` is unset.)

---

## 6. Observability

  * **Per-request correlation id** (`X-Request-Id: req-<nonce>-<seq>`) on
    every response, mirrored into the RFC 9457 `problem.instance` on error
    bodies — so a client's error maps to a server log line.
  * **Structured per-request log** (one line at completion): `request_id`,
    `method`, `path`, `status`, `latency_us`.  This is the **log-based
    metrics** surface (OQ-GW-10): derive per-endpoint rate / status / latency
    from it.  A `/metrics` endpoint is a deferred alternative.
  * **Secret redaction (§8.1):** the request log records **only** the method
    / path / status / latency / id — never the `Authorization` header /
    token, an `Idempotency-Key`, or a body (a log-capture test guards this).
  * **SSE stream lifecycle** is logged at open + close (with the
    reason).

---

## 7. Graceful shutdown

SIGTERM / SIGINT set the shared shutdown flag; `serve` then drains:

  1. The listeners' accept loops exit (no new connection accepted); in-flight
     requests **complete** (bounded by `--request-deadline-ms`).
  2. The in-flight connections are drained under a **15 s deadline** — `serve`
     waits for the shared `active_connections` gauge to reach `0` (each
     connection thread observes the flag and exits within its per-read socket
     timeout); a stuck connection cannot hang shutdown past the deadline.
  3. Every live SSE stream ends with `event: error`
     `{"error":"server_shutdown"}`, behind a whole message.  A client comes
     back with the last `id` it has and misses nothing.

Process exit is clean (`OperatorExitCode::Success`, `0`).  A `SIGKILL` still
stops the process (without the drain).

---

## 8. Failure signatures and remediation

| Signature | Likely cause | Remediation |
|---|---|---|
| `503` `events-unavailable` on `/v1/events/stream` | No `--events-addr`. | Configure it; restart. |
| `503` `reads-unavailable` on read endpoints | No `--indexer-db`. | Configure the read DB; restart. |
| `503` `upstream-unavailable` storms | Host down or rejecting; `/readyz` red. | Check the upstream; the gateway recovers automatically when it returns. |
| `503` `Busy` storms on `POST /v1/actions` | Host worker queue saturated (`Verdict::Busy`) or the connection pool exhausted. | Honour `Retry-After`; raise host capacity / `--host-pool-size`; investigate the host. |
| `422` `idempotency-key-reuse` on `POST /v1/actions` | The client sent an `Idempotency-Key` it had already used, within the TTL, for a DIFFERENT body — a retry wrapper keyed on something that is not the request, or a nonce counter that reset. | **A client bug the gateway is surfacing rather than absorbing.**  Replaying the earlier verdict would return `Ok` for an action that was never submitted, so the gateway refuses instead.  The client either retries with byte-identical content (which replays normally) or uses a fresh key.  A rising rate here means a client is losing actions somewhere — chase it, do not suppress it by lowering `--idempotency-ttl-secs`. |
| `finalSeq` moves, `seq` stays equal to it | The event stream is down: the gateway answers what is final alone.  `/readyz` shows `events: false`. | Check the host and `--events-listen`; the gateway reconnects by itself. |
| `finalSeq` stands still, `seq` moves | Nothing becomes final: `knomosis-l1` does not reach L1, or the indexer has stopped. | Check both; no entry is lost. |
| Many SSE `event: back` | L1 has other entries than this node ran first: normal at the end of a turn, not otherwise. | Check that `knomosis-l1` keeps up with L1. |
| SSE `event: error{read_failed}` then close | The index could not be read, or an event in it cannot be decoded. | **Fail-closed by design**.  Look at the gateway's log; rebuild the index from the host if the file is damaged. |
| Stale / lagging reads | Read-only WAL goes stale when the **indexer writer dies** (OQ-GW-13). | `/readyz` enforces a live cursor read; restart the indexer writer. |
| New SSE connections refused at high fan-out | The configured `--sse-max-streams` cap is reached (a `503` + short `Retry-After`). | Raise `--sse-max-streams` (each live stream is one thread); the no-leak soak confirms slots are never *leaked*.  (The former `tiny_http` task-ceiling, OQ-GW-14, is closed — the own HTTP stack serves each connection on its own thread, so the ceiling is exactly `--sse-max-streams`.) |
| Startup refuses with a permission error | The `--auth-token-file` is world-readable. | `chmod 600` the token file. |
| Every request `401` despite a token | No `--auth-token-file` configured (fail-closed) — see the startup warning. | Configure the token file. |

---

## 9. Monitoring checklist

  * **`/readyz`** green (host reachable, event stream connected, indexer
    readable).
  * **Request-log metrics** (per endpoint): rate, `status` distribution
    (watch `5xx` / `429`), `latency_us` p50/p99.
  * **Marks**: a read's `seq` advancing with the use of the chain, its
    `finalSeq` with every turn (6 minutes).
  * **SSE**: live-stream count vs `--sse-max-streams`; how often the event
    stream of the host is reconnected.
  * **Submit**: `Busy` / `503` rate; the idempotency-cache hit rate.

---

## 10. Operator obligations (config the gateway can't self-check)

The gateway **cannot** verify these against the live deployment; a mismatch
silently renders the wrong numbers.  Keep them in lockstep and verify via
`/v1/info`:

  * `--indexer-db` points at the **same** indexer the host/upstreams feed,
    on the **same host** (WAL is host-local), with the **writer live**.

---

## 11. Known limitations / deferred

  * **Native TLS / mTLS (G4.2)** — **implemented** (`--tls-listen` /
    `--tls-cert` / `--tls-key` / `--mtls-client-ca` / `--mtls-crl` for
    revocation, rustls 0.23, TLS 1.3, §3 / §4); certificate **rotation is
    hot-reloaded on `SIGHUP`** (§5, no downtime).  Edge termination stays a
    supported alternative.  Both transports now bound slow-loris with an overall
    per-request read deadline (a wall-clock cap on cumulative read time), not
    just a per-read timeout.
  * **Concurrent-SSE ceiling (OQ-GW-14) — CLOSED.** Formerly the plaintext
    path's `tiny_http` connection model pinned one task per hijacked stream,
    capping concurrent SSE *below* `--sse-max-streams`.  The G4.2/G4.6 own-HTTP-
    stack unification serves each connection on its own thread on **both**
    transports, so the live-stream ceiling is now exactly `--sse-max-streams`
    (a real `503` over cap) — no transport asymmetry.
  * **SSE stalled-reader write deadline (OQ-GW-15) — CLOSED.** Each connection
    now owns its socket on both transports, so `--sse-write-timeout-ms` is a
    real `SO_SNDTIMEO`: a stalled browser that stops reading is dropped within
    the deadline (and releases its `--sse-max-streams` slot) on plaintext as
    well as native TLS.
  * **Throughput bench (G4.6)** — shipped as the `knomosis-gateway-bench`
    binary (read-path throughput + latency, with a JSON report + `--baseline`
    regression detection; see §12).  It is a **manual** tool (the numbers vary
    by machine — not a CI gate); the read path is bounded by the storage
    connection mutex (OQ-GW-9).
  * **Cross-instance idempotency** (OQ-GW-4) + **cross-host reads**
    (OQ-GW-9, the indexer query server) are out of v1 scope.

---

## 12. Quick reference

```bash
# Minimal read-only deployment (TLS at the edge):
knomosis-gateway --listen 127.0.0.1:8080 \
  --indexer-db /var/lib/knomosis/index.db \
  --auth-token-file /etc/knomosis/gw.tokens     # chmod 600

# Native HTTPS (rustls 0.23, TLS 1.3) + mTLS, alongside the plaintext socket:
knomosis-gateway --listen 127.0.0.1:8080 \
  --tls-listen 0.0.0.0:8443 \
  --tls-cert /etc/knomosis/tls/server.crt \
  --tls-key  /etc/knomosis/tls/server.key \      # chmod 600
  --mtls-client-ca /etc/knomosis/tls/clients-ca.crt \
  --indexer-db /var/lib/knomosis/index.db \
  --auth-token-file /etc/knomosis/gw.tokens     # chmod 600

# Full surface (reads + submit + events):
knomosis-gateway --listen 127.0.0.1:8080 \
  --indexer-db /var/lib/knomosis/index.db \
  --host-addr 127.0.0.1:7654 \
  --events-addr 127.0.0.1:7655 \
  --auth-token-file /etc/knomosis/gw.tokens

# Health / readiness / metadata:
curl -fsS localhost:8080/healthz
curl -fsS localhost:8080/readyz | jq
curl -fsS -H 'Authorization: Bearer <tok>' localhost:8080/v1/info | jq

# Graceful stop:
kill -TERM <pid>     # drains in-flight requests + closes SSE streams cleanly
# (TLS cert rotation, no downtime: replace the cert/key files, then)
kill -HUP <pid>      # hot-reloads the native-TLS certificate

# Read-path throughput / latency benchmark (manual; numbers vary by machine):
knomosis-gateway-bench --actors 1000 --resources 2 --requests 10000 \
  --workers 32 --report bench.json
# Regression-check a later run against the saved baseline (exit 1 on a >10% drift):
knomosis-gateway-bench --actors 1000 --resources 2 --requests 10000 \
  --workers 32 --baseline bench.json
```
