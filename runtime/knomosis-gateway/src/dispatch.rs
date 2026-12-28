// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The dispatch layer: turn a [`Route`] (what was requested) into a
//! [`RouteOutcome`] (the response), reading [`AppState`] where the
//! endpoint needs it.  Sits between the pure router
//! ([`crate::http::router`]) and the IO shell ([`crate::http::server`])
//! — the *dispatch* step of the parse → dispatch → write pipeline.
//!
//! Only `/healthz` (liveness) is state-free; `/readyz` and `/v1/info`
//! read [`AppState`] (the readiness probes + the indexer cursor /
//! config echo, G1.8), as do the reads and the events page over the
//! index (G1.6b / G1.7 / G3.3) and `POST /v1/actions` over the host pool
//! (G2.2, which also consumes the [`RequestPayload`] body).  The auth +
//! rate-limit gates run in the IO shell *before* dispatch (G1.4 / G1.3).

use crate::http::{Route, RouteOutcome};
use crate::index::Index;
use crate::problem::Problem;
use crate::state::AppState;

/// The request payload a dispatched route may consume: the body bytes and
/// their declared `Content-Type`.  Empty for body-less methods (every
/// read; `EMPTY` is the shared no-body value).  Only `POST /v1/actions`
/// and `POST /v1/actions/check` read it (G2.2).
#[derive(Clone, Copy)]
pub struct RequestPayload<'a> {
    /// The request `Content-Type` header value, if present.
    pub content_type: Option<&'a str>,
    /// The request body bytes.
    pub body: &'a [u8],
    /// The request `Idempotency-Key` header value, if present (G2.4).
    pub idempotency_key: Option<&'a str>,
    /// The presenting credential's [`crate::auth::credential_key`], if the
    /// request carried a bearer token.  Namespaces the idempotency cache
    /// so one client's cached verdict is never replayed to another that
    /// happened to choose the same `Idempotency-Key`.
    pub credential: Option<u64>,
}

impl RequestPayload<'_> {
    /// The empty payload (no body, no content type) — used by every
    /// body-less route and the dispatch unit tests.
    pub const EMPTY: RequestPayload<'static> = RequestPayload {
        content_type: None,
        body: &[],
        idempotency_key: None,
        credential: None,
    };
}

/// Dispatch a routed request to its response.
///
/// Total over [`Route`]: every variant maps to a concrete outcome, so
/// adding a route forces a dispatch arm (the compiler enforces it).
#[must_use]
pub fn dispatch(route: &Route, state: &AppState, payload: &RequestPayload) -> RouteOutcome {
    match route {
        Route::Health => RouteOutcome::text(200, "ok\n"),
        Route::Ready => crate::system::readyz(state),
        Route::Info => crate::system::info_view(state),
        Route::Limits => crate::system::limits_view(state),
        Route::SubmitAction => crate::submit::handler::handle(state, payload),
        Route::CheckAction => crate::submit::handler::check(state.config.events_addr, payload),
        Route::ActorBalances { actor } => with_index(state, |index| {
            crate::reads::balances::actor_balances(index, *actor)
        }),
        Route::ActorBalance { actor, resource } => with_index(state, |index| {
            crate::reads::balances::actor_balance(index, *actor, *resource)
        }),
        Route::ActorBudget { actor } => with_index(state, |index| {
            crate::reads::budget::actor_budget(index, *actor)
        }),
        Route::ActorAccount { actor } => with_index(state, |index| {
            crate::reads::accounts::actor_account(index, *actor)
        }),
        Route::ActorOrders { actor } => with_index(state, |index| {
            crate::reads::swaps::actor_orders(index, *actor)
        }),
        Route::ActorDeals { actor } => with_index(state, |index| {
            crate::reads::deals::actor_deals(index, *actor)
        }),
        Route::Deal { payer, deal } => with_index(state, |index| {
            crate::reads::deals::deal_view(index, (*payer, *deal))
        }),
        Route::Jury { payer, deal } => with_index(state, |index| {
            let l1_inbox = state.config.l1_inbox.as_ref();
            crate::reads::deals::jury_view(index, l1_inbox, (*payer, *deal))
        }),
        Route::JuryPool { pool } => with_index(state, |index| {
            crate::reads::deals::jury_pool_view(index, *pool)
        }),
        Route::JuryPlace { pool, place } => with_index(state, |index| {
            crate::reads::deals::place_view(index, *pool, *place)
        }),
        Route::Swaps => with_index(state, crate::reads::swaps::running_round),
        Route::AddressAccount { address } => with_index(state, |index| {
            crate::reads::accounts::address_account(index, state.config.l1_inbox.as_ref(), address)
        }),
        Route::Room { room } => {
            with_index(state, |index| crate::reads::rooms::room_view(index, *room))
        }
        Route::Proposal { room, proposal } => with_index(state, |index| {
            crate::reads::rooms::proposal_view(index, *room, *proposal)
        }),
        Route::Withdrawal { id } => {
            crate::reads::withdrawals::withdrawal(state.config.events_addr, *id)
        }
        Route::Pool { pool, resource } => with_index(state, |index| {
            crate::reads::pools::pool_view(index, *pool, *resource)
        }),
        Route::Events {
            since,
            limit,
            types,
        } => with_index(state, |index| {
            crate::events::page::events_page(index, *since, *limit, types)
        }),
        // The live SSE stream is hijacked in the connection handler
        // (`crate::http::conn` takes over the connection via the
        // `Handled::Stream` directive), so it never reaches dispatch; this
        // defensive arm signals a wiring bug.
        Route::EventStream { .. } => Problem::new("internal", "Internal Error", 500)
            .with_detail("event stream must be served by the SSE hijack, not dispatch")
            .into_outcome(),
        Route::MethodNotAllowed { allow } => Problem::method_not_allowed()
            .into_outcome()
            .with_header("Allow", *allow),
        Route::BadRequest { detail } => Problem::new("bad-request", "Bad Request", 400)
            .with_detail(detail.clone())
            .into_outcome(),
        Route::NotFound { path } => Problem::not_found(path).into_outcome(),
    }
}

/// Run `f` against the index, or answer `503` if there is none (the
/// gateway was started without `--indexer-db`).
fn with_index(state: &AppState, f: impl FnOnce(&Index) -> RouteOutcome) -> RouteOutcome {
    match &state.index {
        Some(index) => f(index),
        None => Problem::new("reads-unavailable", "Reads Unavailable", 503)
            .with_detail("reads are disabled: the gateway was started without --indexer-db")
            .into_outcome(),
    }
}

#[cfg(test)]
mod tests {
    use super::{dispatch as dispatch_inner, RequestPayload};
    use crate::config::Config;
    use crate::http::{Route, RouteOutcome};
    use crate::state::AppState;

    /// Dispatch with an empty request body (the body-less common case the
    /// read / system routes use); the submit body path is covered in the
    /// integration tests.
    fn dispatch(route: &Route, state: &AppState) -> RouteOutcome {
        dispatch_inner(route, state, &RequestPayload::EMPTY)
    }

    fn state() -> AppState {
        AppState::new(Config::test_default()).expect("no DB to open")
    }

    #[test]
    fn health_is_text_200() {
        let o = dispatch(&Route::Health, &state());
        assert_eq!(o.status, 200);
        assert_eq!(o.content_type, "text/plain; charset=utf-8");
        assert_eq!(o.body, "ok\n");
        assert!(o.headers.is_empty());
    }

    #[test]
    fn info_dispatches_to_typed_view() {
        // Dispatch routes `/v1/info` to the typed `system::info_view`
        // (the field-level rendering is covered in `system`'s tests).
        let o = dispatch(&Route::Info, &state());
        assert_eq!(o.status, 200);
        assert_eq!(o.content_type, "application/json");
        let v: serde_json::Value = serde_json::from_str(&o.body).expect("json");
        assert_eq!(v["submitProtocolVersion"], knomosis_host::PROTOCOL_VERSION);
    }

    #[test]
    fn ready_dispatches_to_readiness_probe() {
        // With no upstreams configured, readiness is satisfied (200).
        let o = dispatch(&Route::Ready, &state());
        assert_eq!(o.status, 200);
        assert_eq!(o.content_type, "application/json");
        let v: serde_json::Value = serde_json::from_str(&o.body).expect("json");
        assert_eq!(v["ready"], true);
    }

    #[test]
    fn method_not_allowed_carries_allow_header() {
        let o = dispatch(&Route::MethodNotAllowed { allow: "GET" }, &state());
        assert_eq!(o.status, 405);
        assert_eq!(o.content_type, "application/problem+json");
        assert!(o.headers.iter().any(|(n, v)| *n == "Allow" && v == "GET"));
    }

    #[test]
    fn not_found_is_problem_json_404_with_path() {
        let o = dispatch(
            &Route::NotFound {
                path: "/v1/x".to_string(),
            },
            &state(),
        );
        assert_eq!(o.status, 404);
        assert_eq!(o.content_type, "application/problem+json");
        assert!(o.body.contains("/v1/x"));
    }

    #[test]
    fn read_route_without_indexer_db_is_503() {
        // `state()` configures no --indexer-db, so reads are disabled.
        let o = dispatch(&Route::ActorBalances { actor: 7 }, &state());
        assert_eq!(o.status, 503);
        assert_eq!(o.content_type, "application/problem+json");
        let o = dispatch(
            &Route::ActorBalance {
                actor: 7,
                resource: 0,
            },
            &state(),
        );
        assert_eq!(o.status, 503);
        let o = dispatch(&Route::ActorBudget { actor: 7 }, &state());
        assert_eq!(o.status, 503);
        let o = dispatch(
            &Route::Pool {
                pool: 7,
                resource: 0,
            },
            &state(),
        );
        assert_eq!(o.status, 503);
        let o = dispatch(
            &Route::Events {
                since: 0,
                limit: 100,
                types: vec![],
            },
            &state(),
        );
        assert_eq!(o.status, 503);
    }

    #[test]
    fn bad_request_is_problem_json_400() {
        let o = dispatch(
            &Route::BadRequest {
                detail: "invalid actor id".to_string(),
            },
            &state(),
        );
        assert_eq!(o.status, 400);
        assert_eq!(o.content_type, "application/problem+json");
        assert!(o.body.contains("invalid actor id"));
    }
}
