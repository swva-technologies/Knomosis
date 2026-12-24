// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `GET /v1/events`: the final events, page by page.  An entry's events are
//! always on one page, so `limit` is the size at which a page ends rather
//! than its greatest.  Nothing on a page is ever taken back.

use knomosis_indexer::cursor::{decode_cursor, CURSOR_KEY};
use knomosis_indexer::event_log::read_events;
use knomosis_storage::storage::Storage;
use serde_json::{json, Value};

use crate::events::decode::render_entry;
use crate::http::RouteOutcome;
use crate::index::Index;
use crate::reads::{cell, read_failed};

/// How many entries are read at a time.
const CHUNK: usize = 256;

/// How many entries a page looks through for the types that are asked for.
const MAX_LOOKED_AT: usize = 1 << 14;

/// The events after entry `since`, of the given `types` or of all.
#[must_use]
pub fn events_page(index: &Index, since: u64, limit: usize, types: &[String]) -> RouteOutcome {
    match page(index, since, limit, types) {
        Ok(body) => RouteOutcome::json(200, body.to_string()),
        Err(outcome) => outcome,
    }
}

fn page(index: &Index, since: u64, limit: usize, types: &[String]) -> Result<Value, RouteOutcome> {
    let snapshot = index.storage().snapshot();
    let snap = snapshot.map_err(|e| read_failed("snapshot failed", &e))?;
    let cursor = decode_cursor(cell(&*snap, CURSOR_KEY)?.as_deref())
        .map_err(|e| read_failed("corrupt cell", &e))?;
    let mut events = Vec::new();
    let mut next = since;
    let mut looked_at = 0;
    let has_more = 'page: loop {
        let entries =
            read_events(&*snap, next, CHUNK).map_err(|e| read_failed("event read failed", &e))?;
        let last = entries.len() < CHUNK;
        for (seq, entry) in entries {
            if limit <= events.len() || looked_at == MAX_LOOKED_AT {
                break 'page true;
            }
            let entry = render_entry(seq, &entry, types)
                .map_err(|e| read_failed("event decode failed", &e))?;
            events.extend(entry);
            next = seq;
            looked_at += 1;
        }
        if last {
            next = next.max(cursor);
            break false;
        }
    };
    Ok(json!({ "events": events, "nextCursor": next.to_string(), "hasMore": has_more }))
}

#[cfg(test)]
mod tests {
    use super::events_page;
    use crate::index::testing::{balance, host, Fixture};

    /// Pages end behind whole entries, pass over what is not asked for, and
    /// lead to the end of what is final.
    #[test]
    fn pages_lead_through_the_final_events() {
        let index = Fixture::new();
        index.commit(1, &[balance(1, 0, 10), balance(2, 0, 20)]);
        index.commit(2, &[balance(1, 0, 11)]);
        index.commit(9, &[]);
        for (since, limit, kind, seqs, next, more) in [
            (0, 1, None, &["1", "1"][..], "1", true),
            (1, 1, None, &["2"], "9", false),
            (0, 9, None, &["1", "1", "2"], "9", false),
            (0, 9, Some("nonceAdvanced"), &[], "9", false),
            (12, 9, None, &[], "12", false),
        ] {
            let types: Vec<_> = kind.map(str::to_owned).into_iter().collect();
            let page = events_page(&index, since, limit, &types);
            assert_eq!(page.status, 200);
            let page: serde_json::Value = serde_json::from_str(&page.body).unwrap();
            let events = page["events"].as_array().unwrap();
            let found: Vec<_> = events.iter().map(|e| e["seq"].as_str().unwrap()).collect();
            assert_eq!(found, seqs);
            assert_eq!(page["nextCursor"], next);
            assert_eq!(page["hasMore"], more);
        }
        // Live entries are on no page.
        let _host = host(&index, |host| {
            host.entry(10, &[balance(1, 0, 12)]).settle(9)
        });
        let page = events_page(&index, 2, 9, &[]);
        assert!(page.body.contains("\"events\":[]"));
    }
}
