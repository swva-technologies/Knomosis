// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `GET /v1/withdrawals/{id}`: how a withdrawal is paid out.
//!
//! The kernel proves the withdrawal in the state of the last period that L1
//! has settled, which is a week behind the ledger.  Whoever sends the call to
//! `KnomosisBridge` has it pay the recipient.

use std::net::SocketAddr;

use knomosis_event_stream::withdrawal_call;
use serde_json::json;

use crate::events::decode::hex;
use crate::http::RouteOutcome;
use crate::problem::Problem;
use crate::reads::absent;

/// The OpenAPI `Withdrawal`, from the host whose event listener is `events`.
#[must_use]
pub fn withdrawal(events: Option<SocketAddr>, id: u64) -> RouteOutcome {
    let unavailable = |detail: &str| {
        Problem::new("withdrawals-unavailable", "Withdrawals Unavailable", 503)
            .with_detail(detail)
            .into_outcome()
    };
    let Some(host) = events else {
        return unavailable("the gateway was started without --events-addr");
    };
    match withdrawal_call(host, id) {
        Ok(Some(call)) => {
            let body = json!({"withdrawalId": id.to_string(), "calldata": hex(&call)});
            RouteOutcome::json(200, body.to_string())
        }
        Ok(None) => absent(format!("no settled period has withdrawal {id}")),
        Err(e) => {
            tracing::warn!(error = %e, "no answer about a withdrawal");
            unavailable("the host does not answer")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::withdrawal;
    use crate::mock_events::MockEvents;
    use serde_json::{json, Value};

    #[test]
    fn a_settled_withdrawal_comes_with_its_call() {
        let host = MockEvents::start().unwrap();
        host.withdrawal(7, &[0xb5, 0x79]);
        let there = withdrawal(Some(host.addr()), 7);
        assert_eq!(there.status, 200);
        assert_eq!(
            serde_json::from_str::<Value>(&there.body).unwrap(),
            json!({"withdrawalId": "7", "calldata": "0xb579"})
        );
        assert_eq!(withdrawal(Some(host.addr()), 8).status, 404);
        let gone = host.addr();
        drop(host);
        for events in [None, Some(gone)] {
            assert_eq!(withdrawal(events, 7).status, 503);
        }
    }
}
