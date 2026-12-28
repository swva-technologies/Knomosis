// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! G2.2 `POST /v1/actions` intake: content-negotiate the request body into
//! opaque CBE `SignedAction` bytes, forward them to the host pool (G2.1b),
//! and map the verdict (§5).
//!
//! Two body forms (abi.md §10 / the OpenAPI):
//!   * `application/octet-stream` — the **canonical, zero-dependency**
//!     path: the body *is* the raw CBE bytes.
//!   * `application/json` — an `ActionSubmission` whose `signedAction` is
//!     the same bytes, Base64-encoded.
//!
//! Any other `Content-Type` is a `415`.  The bytes are **forwarded
//! verbatim** — the gateway never inspects, re-encodes, or re-signs them
//! (§8.2, no key custody).
//!
//! [`check`] takes the same bodies to `POST /v1/actions/check`, where
//! nobody looks at the signature, and answers with the ledger's conditions.

use std::net::SocketAddr;

use knomosis_event_stream::{outlook, MAX_ACTION_BYTES};
use serde::Deserialize;

use crate::dispatch::RequestPayload;
use crate::http::RouteOutcome;
use crate::problem::Problem;
use crate::state::AppState;

use super::{base64, idempotency, verdict_map};

/// The `application/json` submit body (the OpenAPI `ActionSubmission`).
#[derive(Deserialize)]
struct ActionSubmission {
    #[serde(rename = "signedAction")]
    signed_action: String,
    /// Encoding of the decoded bytes; only `cbe` is defined.  Accepted
    /// and validated, but otherwise inert — the bytes are forwarded
    /// opaquely.
    #[serde(default)]
    encoding: Option<String>,
}

/// Handle `POST /v1/actions`.
#[must_use]
pub fn handle(state: &AppState, request: &RequestPayload) -> RouteOutcome {
    // Idempotency replay (G2.4): a duplicate `Idempotency-Key` within the
    // TTL returns the cached original response with NO second host
    // round-trip — so a client retry never re-submits a processed action
    // (which the kernel nonce would otherwise decline with a *different*
    // verdict).
    // The lookup is namespaced by the presenting credential, so a key another
    // client chose can never replay ITS verdict here (which would also mean
    // this action was silently never submitted).
    //
    // A key hit is only a retry if the BYTES match.  The fingerprint is
    // over the raw request body rather than the decoded action, so it
    // also separates the same action sent as octet-stream from the same
    // action sent as base64 JSON — two different requests, and the
    // gateway has no business deciding they are interchangeable.
    let fingerprint = request
        .idempotency_key
        .map(|_| idempotency::fingerprint(request.body));
    if let (Some(key), Some(fp)) = (request.idempotency_key, fingerprint.as_ref()) {
        match state.idempotency.get(request.credential, key, fp) {
            idempotency::Lookup::Hit(cached) => return cached,
            idempotency::Lookup::Conflict => {
                return Problem::new("idempotency-key-reuse", "Idempotency-Key Reused", 422)
                    .with_detail(
                        "this Idempotency-Key was already used for a different request body; \
                     replaying the earlier verdict would mean this action is never submitted. \
                     Retry with the identical body, or use a fresh key",
                    )
                    .into_outcome();
            }
            idempotency::Lookup::Miss => {}
        }
    }

    // The submit path is available only when a host upstream is configured.
    let Some(pool) = &state.host_pool else {
        return Problem::new("submit-unavailable", "Submit Unavailable", 503)
            .with_detail("the submit path is disabled: the gateway was started without --host-addr")
            .into_outcome();
    };
    let action = match decode_body(request.content_type, request.body) {
        Ok(action) => action,
        Err(problem) => return problem,
    };
    if action.is_empty() {
        return Problem::new("parse-error", "Empty action", 400)
            .with_detail("the submitted SignedAction is empty")
            .into_outcome();
    }
    let result = pool.submit(&action);
    let outcome = verdict_map::map_submit_result(result);

    // Cache a *definitive* outcome under the idempotency key (a no-op when
    // the cache is disabled, the key is absent, or the outcome is a
    // transient 5xx — see `idempotency::is_cacheable`).
    if let (Some(key), Some(fp)) = (request.idempotency_key, fingerprint) {
        state.idempotency.put(request.credential, key, fp, &outcome);
    }
    outcome
}

/// Handle `POST /v1/actions/check`: whether the action would run now, asked of
/// the host whose event listener is `events`.  Nothing is submitted.
#[must_use]
pub fn check(events: Option<SocketAddr>, request: &RequestPayload) -> RouteOutcome {
    let unavailable = |detail: &str| {
        Problem::new("check-unavailable", "Check Unavailable", 503)
            .with_detail(detail)
            .into_outcome()
    };
    let no_action = || {
        Problem::new("parse-error", "Not an action", 400)
            .with_detail("the bytes are no CBE SignedAction")
            .into_outcome()
    };
    let Some(host) = events else {
        return unavailable("the gateway was started without --events-addr");
    };
    let action = match decode_body(request.content_type, request.body) {
        Ok(action) => action,
        Err(problem) => return problem,
    };
    if MAX_ACTION_BYTES < action.len() {
        return no_action();
    }
    match outlook(host, &action) {
        Ok(Some(answer)) => RouteOutcome::json(200, answer),
        Ok(None) => no_action(),
        Err(e) => {
            tracing::warn!(error = %e, "no answer about an action");
            unavailable("no turn is open, or the host does not answer")
        }
    }
}

/// Content-negotiate the request body into opaque CBE bytes, or an error
/// outcome (`400` malformed / `415` unsupported media type).
fn decode_body(content_type: Option<&str>, body: &[u8]) -> Result<Vec<u8>, RouteOutcome> {
    // Match the media type prefix, ignoring any parameters (e.g.
    // `; charset=utf-8`) and case (RFC 9110 §8.3.1).
    let media = content_type
        .unwrap_or("")
        .split(';')
        .next()
        .unwrap_or("")
        .trim();

    if media.eq_ignore_ascii_case("application/octet-stream") {
        // Canonical path: the body is the raw CBE bytes.
        Ok(body.to_vec())
    } else if media.eq_ignore_ascii_case("application/json") {
        let submission: ActionSubmission = serde_json::from_slice(body).map_err(|e| {
            Problem::new("parse-error", "Malformed JSON", 400)
                .with_detail(format!("invalid ActionSubmission JSON: {e}"))
                .into_outcome()
        })?;
        if let Some(encoding) = &submission.encoding {
            if !encoding.eq_ignore_ascii_case("cbe") {
                return Err(Problem::new("parse-error", "Unsupported encoding", 400)
                    .with_detail(format!(
                        "unsupported encoding {encoding:?}; only \"cbe\" is defined"
                    ))
                    .into_outcome());
            }
        }
        base64::decode(&submission.signed_action).ok_or_else(|| {
            Problem::new("parse-error", "Malformed base64", 400)
                .with_detail("signedAction is not valid standard Base64")
                .into_outcome()
        })
    } else {
        Err(Problem::new("unsupported-media-type", "Unsupported Media Type", 415)
            .with_detail(format!(
                "unsupported Content-Type {media:?}; use application/octet-stream or application/json"
            ))
            .into_outcome())
    }
}

#[cfg(test)]
mod tests {
    use super::{check, decode_body, RequestPayload, MAX_ACTION_BYTES};
    use crate::mock_events::MockEvents;

    /// The ledger's answer is passed on as it is, and whatever is no action
    /// is refused.
    #[test]
    fn an_action_is_checked() {
        let host = MockEvents::start().unwrap();
        let ask = |events, body| {
            let request = RequestPayload {
                content_type: Some("application/octet-stream"),
                body,
                ..RequestPayload::EMPTY
            };
            check(events, &request)
        };
        let there = Some(host.addr());
        assert_eq!(ask(there, b"action").status, 400);
        host.outlook(r#"{"runs":true}"#);
        let answer = ask(there, b"action");
        assert_eq!((answer.status, &*answer.body), (200, r#"{"runs":true}"#));
        assert_eq!(ask(there, &[0; MAX_ACTION_BYTES + 1]).status, 400);
        assert_eq!(check(there, &RequestPayload::EMPTY).status, 415);
        drop(host);
        for events in [None, there] {
            assert_eq!(ask(events, b"action").status, 503);
        }
    }

    #[test]
    fn octet_stream_is_the_raw_body() {
        let bytes = b"\x01\x02opaque-cbe";
        assert_eq!(
            decode_body(Some("application/octet-stream"), bytes).unwrap(),
            bytes
        );
        // Content-Type parameters + case are tolerated.
        assert_eq!(
            decode_body(Some("Application/Octet-Stream; charset=binary"), bytes).unwrap(),
            bytes
        );
    }

    #[test]
    fn json_body_base64_decodes_signed_action() {
        // "Zm9vYmFy" is base64("foobar").
        let body = br#"{"signedAction":"Zm9vYmFy","encoding":"cbe"}"#;
        assert_eq!(
            decode_body(Some("application/json"), body).unwrap(),
            b"foobar"
        );
        // `encoding` is optional.
        let body = br#"{"signedAction":"Zm9v"}"#;
        assert_eq!(decode_body(Some("application/json"), body).unwrap(), b"foo");
    }

    #[test]
    fn malformed_json_or_base64_is_400() {
        // Not JSON.
        let err = decode_body(Some("application/json"), b"not json").unwrap_err();
        assert_eq!(err.status, 400);
        // Valid JSON, invalid base64.
        let body = br#"{"signedAction":"!!!!"}"#;
        assert_eq!(
            decode_body(Some("application/json"), body)
                .unwrap_err()
                .status,
            400
        );
        // Valid JSON, unsupported encoding.
        let body = br#"{"signedAction":"Zm9v","encoding":"json"}"#;
        assert_eq!(
            decode_body(Some("application/json"), body)
                .unwrap_err()
                .status,
            400
        );
    }

    #[test]
    fn unsupported_or_absent_content_type_is_415() {
        assert_eq!(
            decode_body(Some("text/plain"), b"x").unwrap_err().status,
            415
        );
        assert_eq!(decode_body(None, b"x").unwrap_err().status, 415);
    }
}
