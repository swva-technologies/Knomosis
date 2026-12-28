// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Request routing — the pure, transport-agnostic core.
//!
//! [`route`] maps a `(method, path)` pair to a [`Route`] — a typed
//! description of *what was requested*, free of any `tiny_http` type
//! and of any application state — so the routing decisions are
//! unit-testable in isolation.  Turning a [`Route`] into a concrete
//! response (which may read state) is the dispatcher's job
//! ([`crate::dispatch`]); writing that response to the socket is the IO
//! shell's ([`super::server`]).  This three-way split — *parse →
//! dispatch → write* — is the seam every later endpoint extends.
//!
//! **Surface (G1.2b → G3.3).**  The operational endpoints plus the 405 +
//! `Allow` discipline and the `/v1` prefix, the read routes (accounts,
//! balances, budgets, pools, rooms, proposals, swap rounds and deals), `POST /v1/actions` (G2) and
//! `POST /v1/actions/check`, and the
//! `GET /v1/events` page with its `since` / `limit` / repeatable
//! `type` query parameters (G3.3) and the live SSE stream
//! (`GET /v1/events/stream`, G3.5).
//!
//! [`route`] takes the request's `query` string (the part after `?`, or
//! `""`) alongside the method + path, so query-parameter selectors —
//! currently `GET /v1/pools/{id}?resource={0|1}` — are parsed in this
//! pure, testable layer rather than in the IO shell.

/// A typed description of a routed request — *what* was requested,
/// independent of *how* it is answered (that is [`crate::dispatch`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Route {
    /// `GET /healthz` — liveness.
    Health,
    /// `GET /readyz` — readiness.
    Ready,
    /// `GET /v1/info` — deployment metadata.
    Info,
    /// `GET /v1/limits` — limits to propose to whoever signs an action.
    Limits,
    /// A known path hit with a method it does not permit.  `allow` is
    /// the value for the `Allow` header (the methods the path accepts).
    MethodNotAllowed {
        /// The `Allow` header value (e.g. `"GET"`).
        allow: &'static str,
    },
    /// No route matched the path.  Carries the requested path for the
    /// problem `detail`.
    NotFound {
        /// The unmatched request path.
        path: String,
    },
    /// `GET /v1/actors/{actor}/balances` — all balances for an actor.
    ActorBalances {
        /// The actor id from the path.
        actor: u64,
    },
    /// `GET /v1/actors/{actor}/balances/{resource}` — one balance.
    ActorBalance {
        /// The actor id from the path.
        actor: u64,
        /// The resource id from the path.
        resource: u64,
    },
    /// `GET /v1/actors/{actor}/budget` — the actor's action budget.
    ActorBudget {
        /// The actor id from the path.
        actor: u64,
    },
    /// `GET /v1/actors/{actor}` — the account's signer and next nonce.
    ActorAccount {
        /// The actor id from the path.
        actor: u64,
    },
    /// `GET /v1/actors/{actor}/orders` — an account's unpaid swap orders.
    ActorOrders {
        /// The actor id from the path.
        actor: u64,
    },
    /// `GET /v1/actors/{actor}/deals` — an account's open deals.
    ActorDeals {
        /// The actor id from the path.
        actor: u64,
    },
    /// `GET /v1/deals/{payer}/{deal}` — an open deal.
    Deal {
        /// The payer from the path.
        payer: u64,
        /// The payer's number for the deal from the path.
        deal: u64,
    },
    /// `GET /v1/deals/{payer}/{deal}/jury` — who is drawn to decide it.
    Jury {
        /// The payer from the path.
        payer: u64,
        /// The payer's number for the deal from the path.
        deal: u64,
    },
    /// `GET /v1/juries/{pool}` — a pool of jurors.
    JuryPool {
        /// The pool from the path.
        pool: u64,
    },
    /// `GET /v1/juries/{pool}/places/{place}` — a place in it.
    JuryPlace {
        /// The pool from the path.
        pool: u64,
        /// The place from the path.
        place: u64,
    },
    /// `GET /v1/swaps` — the running swap round.
    Swaps,
    /// `GET /v1/addresses/{address}` — the account of an L1 address.
    AddressAccount {
        /// The address from the path.
        address: [u8; 20],
    },
    /// `GET /v1/rooms/{room}` — a governed room.
    Room {
        /// The room from the path.
        room: u64,
    },
    /// `GET /v1/rooms/{room}/proposals/{proposal}` — a proposal and its
    /// tally.
    Proposal {
        /// The room from the path.
        room: u64,
        /// The proposal from the path.
        proposal: u64,
    },
    /// `GET /v1/withdrawals/{id}` — the call that has L1 pay a withdrawal.
    Withdrawal {
        /// The withdrawal's number from the path.
        id: u64,
    },
    /// `POST /v1/actions` — submit a client-signed `SignedAction` to the
    /// host (the dispatcher reads the request body + `Content-Type`).
    SubmitAction,
    /// `POST /v1/actions/check` — ask whether an action would run now.
    CheckAction,
    /// `GET /v1/pools/{pool}?resource={0|1}` — one gas-pool resource
    /// view (a single `PoolView`).  `resource` defaults to `0` (ETH)
    /// when the query parameter is absent.
    Pool {
        /// The gas-pool actor id from the path.
        pool: u64,
        /// The selected resource (`0` = ETH, `1` = BOLD); the pool view
        /// rejects any other value as a `400`.
        resource: u64,
    },
    /// `GET /v1/events?since={cursor}&limit={n}&type={t}...` — a
    /// cursor-paginated page of the final events.  The query parameters are
    /// parsed + validated here (the pure layer).
    Events {
        /// Return events with `seq` strictly greater than this.  Defaults to `0` when absent.
        since: u64,
        /// Soft lower bound on the page size, clamped to `1..=1000`;
        /// defaults to `100`.
        limit: usize,
        /// Optional repeatable event-type-name filter (empty = all types).
        types: Vec<String>,
    },
    /// `GET /v1/events/stream?since={cursor}&type={t}...` — the live
    /// Server-Sent-Events stream (§6.1).  `Last-Event-ID`
    /// (a header) takes precedence over `since` and is read in the IO shell,
    /// not here.
    EventStream {
        /// The `since` cursor, if present (absent ⇒ `Last-Event-ID`, or
        /// what comes next).
        since: Option<u64>,
        /// Optional repeatable event-type-name filter (empty = all types).
        types: Vec<String>,
    },
    /// A structurally-matched path with a malformed parameter (e.g. a
    /// non-numeric id).  Carries the problem `detail`.
    BadRequest {
        /// The problem detail describing the malformed parameter.
        detail: String,
    },
}

/// The outcome of dispatching a [`Route`]: an HTTP status, a
/// `Content-Type`, a body, and any response-specific headers (e.g.
/// `Allow`, `Retry-After`, `X-Knomosis-Seq`).  Deliberately free of any
/// `tiny_http` type so the dispatcher stays unit-testable in isolation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RouteOutcome {
    /// HTTP status code (e.g. `200`, `404`).
    pub status: u16,
    /// `Content-Type` header value for the response.
    pub content_type: &'static str,
    /// Response body bytes (UTF-8 text / JSON / problem+json).
    pub body: String,
    /// Response-specific headers, applied in order by the IO shell.
    pub headers: Vec<(&'static str, String)>,
}

/// `Content-Type` for plain-text responses.
const TEXT_PLAIN: &str = "text/plain; charset=utf-8";
/// `Content-Type` for JSON responses.
const APPLICATION_JSON: &str = "application/json";
/// `Content-Type` for RFC 9457 problem-details responses.
const APPLICATION_PROBLEM_JSON: &str = "application/problem+json";
/// `Content-Type` for the Server-Sent-Events stream (used by a `HEAD` on the
/// stream endpoint, which returns the head a `GET` would open, body-less).
const TEXT_EVENT_STREAM: &str = "text/event-stream";

impl RouteOutcome {
    /// A plain-text outcome with no extra headers.
    pub(crate) fn text(status: u16, body: &str) -> Self {
        Self {
            status,
            content_type: TEXT_PLAIN,
            body: body.to_string(),
            headers: Vec::new(),
        }
    }

    /// A bodiless `204 No Content` outcome (the CORS preflight answer).  The
    /// `Content-Type` is irrelevant for an empty body but is carried for a
    /// uniform writer; the IO shell sends no `Content-Length` (RFC 9110 §8.6).
    pub(crate) fn no_content() -> Self {
        Self {
            status: 204,
            content_type: TEXT_PLAIN,
            body: String::new(),
            headers: Vec::new(),
        }
    }

    /// A bodiless `200` with the `text/event-stream` content type — the
    /// response head a `GET /v1/events/stream` opens, returned (headers only,
    /// no hijack) for a `HEAD` on that endpoint (RFC 9110 §9.3.2).
    pub(crate) fn event_stream_head() -> Self {
        Self {
            status: 200,
            content_type: TEXT_EVENT_STREAM,
            body: String::new(),
            headers: Vec::new(),
        }
    }

    /// A JSON outcome (body already serialized) with no extra headers.
    pub(crate) fn json(status: u16, body: String) -> Self {
        Self {
            status,
            content_type: APPLICATION_JSON,
            body,
            headers: Vec::new(),
        }
    }

    /// An RFC 9457 `application/problem+json` outcome.  Built by
    /// [`crate::problem::Problem::into_outcome`].
    pub(crate) fn problem(status: u16, body: String) -> Self {
        Self {
            status,
            content_type: APPLICATION_PROBLEM_JSON,
            body,
            headers: Vec::new(),
        }
    }

    /// Append a response header (e.g. `Allow` on a 405).  Builder
    /// style so call sites read as `outcome.with_header("Allow", "GET")`.
    #[must_use]
    pub fn with_header(mut self, name: &'static str, value: impl Into<String>) -> Self {
        self.headers.push((name, value.into()));
        self
    }

    /// Attach a validator: the `ETag` and, beside it, the
    /// [`VALIDATED_CACHE_CONTROL`] directive.  Every `ETag` the gateway
    /// emits goes through here, so no authenticated representation is
    /// left to a cache's heuristic freshness.
    #[must_use]
    pub fn with_etag(self, etag: impl Into<String>) -> Self {
        self.with_header("ETag", etag)
            .with_header("Cache-Control", VALIDATED_CACHE_CONTROL)
    }
}

/// The cache directive beside every `ETag`: the representation is
/// per-credential (`private`: no shared cache may store it) and must be
/// revalidated before each reuse (`no-cache`), which the weak `ETag`
/// makes cheap.  A revalidation re-presents the credential, so a rotated
/// or revoked token never reads a cached balance.
pub(crate) const VALIDATED_CACHE_CONTROL: &str = "private, no-cache";

/// Apply an `If-None-Match` conditional to a computed [`RouteOutcome`]:
/// when the request carried an `If-None-Match` that matches the
/// response's weak `ETag` (or `*`), collapse a `200` into a `304 Not
/// Modified` with an empty body, preserving the `ETag` for revalidation
/// (RFC 9110 §13.1.2 / §15.4.5).  A non-`200` outcome, a response with no
/// `ETag`, or an absent / non-matching `If-None-Match` is returned
/// unchanged.
#[must_use]
pub fn apply_conditional(outcome: RouteOutcome, if_none_match: Option<&str>) -> RouteOutcome {
    let Some(inm) = if_none_match else {
        return outcome;
    };
    if outcome.status != 200 {
        return outcome;
    }
    let Some((_, etag)) = outcome
        .headers
        .iter()
        .find(|(name, _)| name.eq_ignore_ascii_case("etag"))
    else {
        return outcome;
    };
    let etag = etag.clone();
    // Weak comparison (RFC 9110 §8.8.3.2): the client echoes the exact
    // ETag it received; `*` matches any current representation.
    let trimmed = inm.trim();
    if trimmed == "*" || trimmed == etag {
        RouteOutcome {
            status: 304,
            content_type: outcome.content_type,
            body: String::new(),
            // RFC 9110 §15.4.5: a 304 carries the Cache-Control the
            // 200 would have.
            headers: vec![
                ("ETag", etag),
                ("Cache-Control", VALIDATED_CACHE_CONTROL.to_string()),
            ],
        }
    } else {
        outcome
    }
}

/// Route a request by `method` (canonical uppercase token, e.g.
/// `"GET"`), `path` (request target with any query string stripped),
/// and `query` (the raw query string after `?`, or `""`) to a [`Route`].
///
/// Surface:
///   * `GET /healthz` / `/readyz` / `/v1/info` / `/v1/limits` / `/v1/swaps` → the respective route.
///   * `GET /v1/actors/{id}[/{balances[/{resource}]|budget|orders|deals}]`,
///     `/v1/addresses/{address}`, `/v1/rooms/{id}[/proposals/{id}]`,
///     `/v1/deals/{payer}/{id}[/jury]`, `/v1/juries/{id}[/places/{id}]`,
///     `/v1/withdrawals/{id}` → the reads.
///   * `POST /v1/actions` / `/v1/actions/check` → the respective route.
///   * `GET /v1/pools/{id}?resource={0|1}` → [`Route::Pool`].
///   * a known path with a non-permitted method → [`Route::MethodNotAllowed`].
///   * an unknown path → [`Route::NotFound`].
#[must_use]
pub fn route(method: &str, path: &str, query: &str) -> Route {
    // HEAD is identical to GET except that the response carries no body
    // (RFC 9110 §9.3.2), so it routes exactly as GET (the writer suppresses the
    // body); a HEAD on any GET resource is served headers-only, and on a
    // non-GET resource (e.g. `POST /v1/actions`) yields the same `405`.
    let method = if method == "HEAD" { "GET" } else { method };
    match path {
        "/healthz" => get_only(method, Route::Health),
        "/readyz" => get_only(method, Route::Ready),
        "/v1/info" => get_only(method, Route::Info),
        "/v1/limits" => get_only(method, Route::Limits),
        "/v1/swaps" => get_only(method, Route::Swaps),
        "/v1/actions" => post_only(method, Route::SubmitAction),
        "/v1/actions/check" => post_only(method, Route::CheckAction),
        "/v1/events" => route_v1_events(method, query),
        "/v1/events/stream" => route_v1_event_stream(method, query),
        _ => route_v1_records(method, path)
            .or_else(|| route_v1_pools(method, path, query))
            .unwrap_or_else(|| Route::NotFound {
                path: path.to_string(),
            }),
    }
}

/// Parse the read paths that name records: accounts, balances, budgets,
/// orders, deals, juries, rooms, proposals and withdrawals.  `None` where the
/// path has none of their shapes
/// (→ 404); a method other than `GET` is a 405 and a malformed id a 400.
fn route_v1_records(method: &str, path: &str) -> Option<Route> {
    let segs: Vec<&str> = path
        .strip_prefix("/v1/")?
        .split('/')
        .filter(|s| !s.is_empty())
        .collect();
    let route = match segs[..] {
        ["actors", actor] => id("actor", actor).map(|actor| Route::ActorAccount { actor }),
        ["actors", actor, "balances"] => {
            id("actor", actor).map(|actor| Route::ActorBalances { actor })
        }
        ["actors", actor, "balances", resource] => id("actor", actor).and_then(|actor| {
            let resource = id("resource", resource)?;
            Ok(Route::ActorBalance { actor, resource })
        }),
        ["actors", actor, "budget"] => id("actor", actor).map(|actor| Route::ActorBudget { actor }),
        ["actors", actor, "orders"] => id("actor", actor).map(|actor| Route::ActorOrders { actor }),
        ["actors", actor, "deals"] => id("actor", actor).map(|actor| Route::ActorDeals { actor }),
        ["deals", payer, deal] => id("payer", payer).and_then(|payer| {
            let deal = id("deal", deal)?;
            Ok(Route::Deal { payer, deal })
        }),
        ["deals", payer, deal, "jury"] => id("payer", payer).and_then(|payer| {
            let deal = id("deal", deal)?;
            Ok(Route::Jury { payer, deal })
        }),
        ["juries", pool] => id("pool", pool).map(|pool| Route::JuryPool { pool }),
        ["juries", pool, "places", place] => id("pool", pool).and_then(|pool| {
            let place = id("place", place)?;
            Ok(Route::JuryPlace { pool, place })
        }),
        ["addresses", address] => parse_address(address)
            .map(|address| Route::AddressAccount { address })
            .ok_or_else(|| format!("invalid address {address:?}")),
        ["rooms", room] => id("room", room).map(|room| Route::Room { room }),
        ["rooms", room, "proposals", proposal] => id("room", room).and_then(|room| {
            let proposal = id("proposal", proposal)?;
            Ok(Route::Proposal { room, proposal })
        }),
        ["withdrawals", number] => id("withdrawal", number).map(|id| Route::Withdrawal { id }),
        _ => return None,
    };
    if method != "GET" {
        return Some(Route::MethodNotAllowed { allow: "GET" });
    }
    Some(route.unwrap_or_else(|detail| Route::BadRequest { detail }))
}

/// Parse a decimal id from the path, or say which one is malformed.
fn id(name: &str, segment: &str) -> Result<u64, String> {
    segment
        .parse()
        .map_err(|_| format!("invalid {name} id {segment:?}"))
}

/// Parse a `0x`-prefixed 20-byte address, in either case.
fn parse_address(segment: &str) -> Option<[u8; 20]> {
    let digits = segment.strip_prefix("0x")?.as_bytes();
    if digits.len() != 40 {
        return None;
    }
    let mut address = [0u8; 20];
    for (byte, pair) in address.iter_mut().zip(digits.chunks(2)) {
        let nibble = |c: u8| char::from(c).to_digit(16);
        *byte = u8::try_from(nibble(pair[0])? * 16 + nibble(pair[1])?).ok()?;
    }
    Some(address)
}

/// Parse the `/v1/pools/{pool}` family with its optional `?resource=`
/// selector.  Returns `None` if the path is not in this family (→ 404);
/// a matched shape with a non-permitted method yields
/// [`Route::MethodNotAllowed`], and a malformed pool id or `resource`
/// value yields [`Route::BadRequest`].  The `resource` parameter
/// defaults to `0` (ETH) when absent; the dispatcher enforces the
/// `{0, 1}` domain.
fn route_v1_pools(method: &str, path: &str, query: &str) -> Option<Route> {
    let rest = path.strip_prefix("/v1/pools/")?;
    let mut segs = rest.split('/').filter(|s| !s.is_empty());
    let pool_str = segs.next()?;
    if segs.next().is_some() {
        // `/pools/{id}` takes no further path segment (the resource is a
        // query parameter, not a path segment).
        return None;
    }
    if method != "GET" {
        return Some(Route::MethodNotAllowed { allow: "GET" });
    }
    let Ok(pool) = pool_str.parse::<u64>() else {
        return Some(Route::BadRequest {
            detail: format!("invalid pool id {pool_str:?}"),
        });
    };
    // `?resource=` selects ETH (0) or BOLD (1); absent → 0.
    let resource_raw = query_param(query, "resource").unwrap_or("0");
    let Ok(resource) = resource_raw.parse::<u64>() else {
        return Some(Route::BadRequest {
            detail: format!("invalid resource selector {resource_raw:?}"),
        });
    };
    Some(Route::Pool { pool, resource })
}

/// Parse `GET /v1/events?since={cursor}&limit={n}&type={t}...` — the
/// cursor-paginated page.  `since` defaults to `0`; `limit` defaults to `100` and is range-checked to the
/// contract's `1..=1000`; `type` is repeatable (the event-type-name
/// filter).  A malformed `since` / `limit` yields [`Route::BadRequest`];
/// a non-`GET` method yields [`Route::MethodNotAllowed`].
fn route_v1_events(method: &str, query: &str) -> Route {
    if method != "GET" {
        return Route::MethodNotAllowed { allow: "GET" };
    }
    let since_raw = query_param(query, "since").unwrap_or("0");
    let Ok(since) = since_raw.parse::<u64>() else {
        return Route::BadRequest {
            detail: format!("invalid since cursor {since_raw:?}"),
        };
    };
    let limit_raw = query_param(query, "limit").unwrap_or("100");
    let Ok(limit) = limit_raw.parse::<usize>() else {
        return Route::BadRequest {
            detail: format!("invalid limit {limit_raw:?}"),
        };
    };
    if !(1..=1000).contains(&limit) {
        return Route::BadRequest {
            detail: format!("limit {limit} out of range 1..=1000"),
        };
    }
    Route::Events {
        since,
        limit,
        types: query_param_all(query, "type"),
    }
}

/// Parse `GET /v1/events/stream?since={cursor}&type={t}...` — the live SSE
/// stream.  `since` is **optional** here (absent ⇒ the `Last-Event-ID`
/// header / live tail; a malformed value ⇒ [`Route::BadRequest`]); `type`
/// is the repeatable event-type filter.  A non-`GET` method yields
/// [`Route::MethodNotAllowed`].
fn route_v1_event_stream(method: &str, query: &str) -> Route {
    if method != "GET" {
        return Route::MethodNotAllowed { allow: "GET" };
    }
    let since = match query_param(query, "since") {
        None => None,
        Some(raw) => match raw.parse::<u64>() {
            Ok(s) => Some(s),
            Err(_) => {
                return Route::BadRequest {
                    detail: format!("invalid since cursor {raw:?}"),
                }
            }
        },
    };
    Route::EventStream {
        since,
        types: query_param_all(query, "type"),
    }
}

/// Extract the first value of query parameter `key` from a raw query
/// string (`a=1&b=2`), or `None` if the key is absent.  Performs no
/// percent-decoding: the only query parameters this gateway reads are
/// short numeric selectors (`?resource=0`) and event-type names
/// (`?type=balanceChanged`, drawn from a fixed `[A-Za-z]` registry), for
/// which percent-encoding does not arise; a future parameter that needs
/// decoding adds it here.
fn query_param<'q>(query: &'q str, key: &str) -> Option<&'q str> {
    query.split('&').find_map(|pair| {
        let (k, v) = pair.split_once('=')?;
        (k == key).then_some(v)
    })
}

/// Collect **every** value of a repeatable query parameter `key` (e.g.
/// `?type=a&type=b` → `["a", "b"]`), in query order.  Empty values and
/// bare keys (no `=`) are skipped.  No percent-decoding (see
/// [`query_param`]).
fn query_param_all(query: &str, key: &str) -> Vec<String> {
    query
        .split('&')
        .filter_map(|pair| {
            let (k, v) = pair.split_once('=')?;
            (k == key && !v.is_empty()).then(|| v.to_string())
        })
        .collect()
}

/// Return `route` for `GET`; otherwise [`Route::MethodNotAllowed`] with
/// an `Allow: GET` hint — these endpoints are read-only, so `GET` is the
/// only permitted method.  (Endpoints with a richer method set, e.g.
/// `POST /v1/actions`, supply their own `allow` value as they land.)
fn get_only(method: &str, route: Route) -> Route {
    if method == "GET" {
        route
    } else {
        Route::MethodNotAllowed { allow: "GET" }
    }
}

/// Return `route` for `POST`; otherwise [`Route::MethodNotAllowed`] with
/// an `Allow: POST` hint.  Used by the write endpoints (`/v1/actions`).
fn post_only(method: &str, route: Route) -> Route {
    if method == "POST" {
        route
    } else {
        Route::MethodNotAllowed { allow: "POST" }
    }
}

#[cfg(test)]
mod tests {
    use super::{apply_conditional, query_param, query_param_all, route, Route, RouteOutcome};

    /// Route with an empty query string (the common case in these
    /// tests; the pool tests that exercise `?resource=` call `route`
    /// with an explicit query directly).
    fn r(method: &str, path: &str) -> Route {
        route(method, path, "")
    }

    #[test]
    fn static_get_routes() {
        assert_eq!(r("GET", "/healthz"), Route::Health);
        assert_eq!(r("GET", "/readyz"), Route::Ready);
        assert_eq!(r("GET", "/v1/info"), Route::Info);
        assert_eq!(r("GET", "/v1/limits"), Route::Limits);
        assert_eq!(r("GET", "/v1/swaps"), Route::Swaps);
    }

    #[test]
    fn record_routes() {
        assert_eq!(r("GET", "/v1/actors/7"), Route::ActorAccount { actor: 7 });
        assert_eq!(
            r("GET", "/v1/actors/7/orders"),
            Route::ActorOrders { actor: 7 }
        );
        let address = "/v1/addresses/0x7E5f4552091A69125d5DfCb7b8C2659029395Bdf";
        let Route::AddressAccount { address: parsed } = r("GET", address) else {
            panic!("no address route");
        };
        assert_eq!((parsed[0], parsed[19]), (0x7e, 0xdf));
        assert_eq!(r("GET", "/v1/rooms/1"), Route::Room { room: 1 });
        let deal = |payer, deal| Route::Deal { payer, deal };
        assert_eq!(r("GET", "/v1/deals/7/0"), deal(7, 0));
        assert_eq!(
            r("GET", "/v1/deals/7/2/jury"),
            Route::Jury { payer: 7, deal: 2 }
        );
        assert_eq!(
            r("GET", "/v1/actors/7/deals"),
            Route::ActorDeals { actor: 7 }
        );
        assert_eq!(r("GET", "/v1/juries/4"), Route::JuryPool { pool: 4 });
        assert_eq!(
            r("GET", "/v1/juries/4/places/9"),
            Route::JuryPlace { pool: 4, place: 9 }
        );
        assert_eq!(
            r("GET", "/v1/rooms/1/proposals/3"),
            Route::Proposal {
                room: 1,
                proposal: 3
            }
        );
        assert_eq!(r("GET", "/v1/withdrawals/7"), Route::Withdrawal { id: 7 });
        for path in [
            "/v1/actors/x",
            "/v1/withdrawals/x",
            "/v1/rooms/-1",
            "/v1/rooms/1/proposals/x",
            "/v1/deals/1/x",
            "/v1/deals/x/1/jury",
            "/v1/juries/1/places/x",
            "/v1/addresses/7E5f",
            "/v1/addresses/0x7e",
            &address.replace("7E", "7G"),
        ] {
            assert!(
                matches!(r("GET", path), Route::BadRequest { .. }),
                "{path} is malformed"
            );
        }
        assert!(matches!(
            r("GET", "/v1/rooms/1/members"),
            Route::NotFound { .. }
        ));
        assert_eq!(
            r("POST", "/v1/rooms/1"),
            Route::MethodNotAllowed { allow: "GET" }
        );
    }

    #[test]
    fn head_routes_identically_to_get() {
        // HEAD on a GET resource resolves to the GET route (the writer omits
        // the body); HEAD on a non-GET resource yields the same 405 as GET.
        assert_eq!(r("HEAD", "/healthz"), Route::Health);
        assert_eq!(r("HEAD", "/v1/info"), Route::Info);
        assert_eq!(
            route("HEAD", "/v1/actors/7/balances", ""),
            Route::ActorBalances { actor: 7 }
        );
        assert_eq!(
            r("HEAD", "/v1/actions"),
            Route::MethodNotAllowed { allow: "POST" }
        );
    }

    #[test]
    fn unknown_path_is_not_found_with_path() {
        assert_eq!(
            r("GET", "/v1/balances"),
            Route::NotFound {
                path: "/v1/balances".to_string()
            }
        );
    }

    #[test]
    fn non_get_on_known_path_is_method_not_allowed() {
        assert_eq!(
            r("POST", "/healthz"),
            Route::MethodNotAllowed { allow: "GET" }
        );
        // An unknown path takes precedence as NotFound regardless of
        // method (there is no path to disallow a method on).
        assert!(matches!(r("POST", "/nope"), Route::NotFound { .. }));
    }

    #[test]
    fn actor_balances_list_route() {
        assert_eq!(
            r("GET", "/v1/actors/7/balances"),
            Route::ActorBalances { actor: 7 }
        );
        // A trailing slash normalises to the list route.
        assert_eq!(
            r("GET", "/v1/actors/7/balances/"),
            Route::ActorBalances { actor: 7 }
        );
    }

    #[test]
    fn actor_balance_single_route() {
        assert_eq!(
            r("GET", "/v1/actors/7/balances/0"),
            Route::ActorBalance {
                actor: 7,
                resource: 0
            }
        );
    }

    #[test]
    fn malformed_id_is_bad_request() {
        assert!(matches!(
            r("GET", "/v1/actors/abc/balances"),
            Route::BadRequest { .. }
        ));
        assert!(matches!(
            r("GET", "/v1/actors/7/balances/xyz"),
            Route::BadRequest { .. }
        ));
    }

    #[test]
    fn non_get_balances_is_method_not_allowed() {
        assert_eq!(
            r("POST", "/v1/actors/7/balances"),
            Route::MethodNotAllowed { allow: "GET" }
        );
    }

    #[test]
    fn unrelated_or_overlong_actors_path_is_not_found() {
        // Right prefix, wrong shape → 404 (not this route family).
        assert!(matches!(
            r("GET", "/v1/actors/7/nonsense"),
            Route::NotFound { .. }
        ));
        // A trailing extra segment → 404.
        assert!(matches!(
            r("GET", "/v1/actors/7/balances/0/extra"),
            Route::NotFound { .. }
        ));
    }

    #[test]
    fn actor_budget_route() {
        assert_eq!(
            r("GET", "/v1/actors/7/budget"),
            Route::ActorBudget { actor: 7 }
        );
        // `/budget` takes no sub-segment.
        assert!(matches!(
            r("GET", "/v1/actors/7/budget/extra"),
            Route::NotFound { .. }
        ));
        // A malformed actor id on `/budget` → 400.
        assert!(matches!(
            r("GET", "/v1/actors/abc/budget"),
            Route::BadRequest { .. }
        ));
        // An unknown sub-resource → 404.
        assert!(matches!(
            r("GET", "/v1/actors/7/widgets"),
            Route::NotFound { .. }
        ));
    }

    #[test]
    fn pool_route_defaults_to_eth() {
        // No `?resource=` → ETH (resource 0).
        assert_eq!(
            route("GET", "/v1/pools/161", ""),
            Route::Pool {
                pool: 161,
                resource: 0
            }
        );
    }

    #[test]
    fn pool_route_resource_selector() {
        assert_eq!(
            route("GET", "/v1/pools/161", "resource=0"),
            Route::Pool {
                pool: 161,
                resource: 0
            }
        );
        assert_eq!(
            route("GET", "/v1/pools/161", "resource=1"),
            Route::Pool {
                pool: 161,
                resource: 1
            }
        );
        // The selector is found among other query parameters.
        assert_eq!(
            route("GET", "/v1/pools/161", "foo=bar&resource=1"),
            Route::Pool {
                pool: 161,
                resource: 1
            }
        );
    }

    #[test]
    fn pool_route_malformed_id_or_selector_is_bad_request() {
        // A non-numeric pool id → 400.
        assert!(matches!(
            route("GET", "/v1/pools/abc", ""),
            Route::BadRequest { .. }
        ));
        // A non-numeric `?resource=` → 400.
        assert!(matches!(
            route("GET", "/v1/pools/161", "resource=eth"),
            Route::BadRequest { .. }
        ));
    }

    #[test]
    fn pool_route_method_and_shape() {
        // Non-GET on a well-formed pool path → 405 + Allow.
        assert_eq!(
            route("POST", "/v1/pools/161", ""),
            Route::MethodNotAllowed { allow: "GET" }
        );
        // A trailing path segment (the resource is a query param, not a
        // path segment) → 404.
        assert!(matches!(
            route("GET", "/v1/pools/161/0", ""),
            Route::NotFound { .. }
        ));
    }

    #[test]
    fn submit_action_route() {
        assert_eq!(r("POST", "/v1/actions"), Route::SubmitAction);
        // A non-POST method on the submit path → 405 + Allow: POST.
        assert_eq!(
            r("GET", "/v1/actions"),
            Route::MethodNotAllowed { allow: "POST" }
        );
        assert_eq!(r("POST", "/v1/actions/check"), Route::CheckAction);
        assert_eq!(
            r("GET", "/v1/actions/check"),
            Route::MethodNotAllowed { allow: "POST" }
        );
    }

    #[test]
    fn events_route_defaults() {
        // No query → since 0 ("from oldest"), limit 100, no type filter.
        assert_eq!(
            route("GET", "/v1/events", ""),
            Route::Events {
                since: 0,
                limit: 100,
                types: vec![],
            }
        );
    }

    #[test]
    fn events_route_parses_since_limit_and_types() {
        assert_eq!(
            route("GET", "/v1/events", "since=104233&limit=50"),
            Route::Events {
                since: 104_233,
                limit: 50,
                types: vec![],
            }
        );
        // `type` is repeatable, collected in query order.
        assert_eq!(
            route(
                "GET",
                "/v1/events",
                "type=balanceChanged&since=7&type=nonceAdvanced"
            ),
            Route::Events {
                since: 7,
                limit: 100,
                types: vec!["balanceChanged".to_string(), "nonceAdvanced".to_string()],
            }
        );
    }

    #[test]
    fn events_route_validates_since_and_limit() {
        // Non-numeric since → 400.
        assert!(matches!(
            route("GET", "/v1/events", "since=abc"),
            Route::BadRequest { .. }
        ));
        // Non-numeric limit → 400.
        assert!(matches!(
            route("GET", "/v1/events", "limit=lots"),
            Route::BadRequest { .. }
        ));
        // Zero / over-max limit → 400 (the contract's 1..=1000).
        assert!(matches!(
            route("GET", "/v1/events", "limit=0"),
            Route::BadRequest { .. }
        ));
        assert!(matches!(
            route("GET", "/v1/events", "limit=1001"),
            Route::BadRequest { .. }
        ));
    }

    #[test]
    fn events_route_method_discipline() {
        assert_eq!(
            route("POST", "/v1/events", ""),
            Route::MethodNotAllowed { allow: "GET" }
        );
    }

    #[test]
    fn event_stream_route_parses_optional_since_and_types() {
        // No query → live tail (since None), no filter.
        assert_eq!(
            route("GET", "/v1/events/stream", ""),
            Route::EventStream {
                since: None,
                types: vec![],
            }
        );
        // `since` + a repeatable `type` filter.
        assert_eq!(
            route(
                "GET",
                "/v1/events/stream",
                "since=104233&type=balanceChanged&type=nonceAdvanced"
            ),
            Route::EventStream {
                since: Some(104_233),
                types: vec!["balanceChanged".to_string(), "nonceAdvanced".to_string()],
            }
        );
        // A malformed `since` → 400; a non-GET → 405.
        assert!(matches!(
            route("GET", "/v1/events/stream", "since=soon"),
            Route::BadRequest { .. }
        ));
        assert_eq!(
            route("POST", "/v1/events/stream", ""),
            Route::MethodNotAllowed { allow: "GET" }
        );
    }

    #[test]
    fn query_param_all_collects_repeats() {
        assert_eq!(
            query_param_all("type=a&type=b&x=1", "type"),
            vec!["a".to_string(), "b".to_string()]
        );
        // Empty values + bare keys are skipped.
        assert_eq!(
            query_param_all("type=&type=c", "type"),
            vec!["c".to_string()]
        );
        assert!(query_param_all("x=1", "type").is_empty());
    }

    #[test]
    fn query_param_extraction() {
        assert_eq!(query_param("resource=1", "resource"), Some("1"));
        assert_eq!(query_param("a=1&resource=2&b=3", "resource"), Some("2"));
        assert_eq!(query_param("a=1&b=2", "resource"), None);
        assert_eq!(query_param("", "resource"), None);
        // A bare key with no `=` is not a value-bearing match.
        assert_eq!(query_param("resource", "resource"), None);
        // The first occurrence wins.
        assert_eq!(query_param("resource=1&resource=2", "resource"), Some("1"));
    }

    #[test]
    fn conditional_collapses_matching_etag_to_304() {
        let outcome = RouteOutcome::json(200, "{}".to_string()).with_etag("W/\"7-42\"");
        // A matching If-None-Match → 304, empty body, ETag preserved.
        let r = apply_conditional(outcome.clone(), Some("W/\"7-42\""));
        assert_eq!(r.status, 304);
        assert!(r.body.is_empty());
        assert!(r
            .headers
            .iter()
            .any(|(n, v)| *n == "ETag" && v == "W/\"7-42\""));
        // ... and keeps the Cache-Control the 200 carried (RFC 9110 §15.4.5).
        assert!(r
            .headers
            .iter()
            .any(|(n, v)| *n == "Cache-Control" && v == "private, no-cache"));
        // `*` matches any current representation.
        assert_eq!(apply_conditional(outcome.clone(), Some("*")).status, 304);
        // A non-matching validator leaves the 200 intact.
        assert_eq!(
            apply_conditional(outcome.clone(), Some("W/\"7-99\"")).status,
            200
        );
        // An absent If-None-Match is unchanged.
        assert_eq!(apply_conditional(outcome, None).status, 200);
    }

    #[test]
    fn conditional_ignores_non_200_and_etagless() {
        // A non-200 outcome is never collapsed, even with `*`.
        let not_found = RouteOutcome::problem(404, "{}".to_string());
        assert_eq!(apply_conditional(not_found, Some("*")).status, 404);
        // A 200 carrying no ETag is returned unchanged.
        let no_etag = RouteOutcome::json(200, "{}".to_string());
        assert_eq!(apply_conditional(no_etag, Some("anything")).status, 200);
    }
}
