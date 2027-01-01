// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Gateway ↔ Lean cross-stack pin for the §6.2 event envelope.
//!
//! The gateway's `events::decode::render_entry` decodes the CBE bytes of the
//! kernel's events and renders the §6.2 JSON envelope.  The byte authority is
//! the Lean `Encoding.Event.encode` instance, captured by the Lean-generated
//! fixture `solidity/test/CrossCheck/fixtures/event_cbe.json`.  For every live
//! constructor the gateway renders the real Lean bytes, under the event's
//! canonical name, and its own encoder gives the same bytes back.
//!
//! Gated on the Lean-generated fixture's presence (written by `lake test`);
//! skips locally when absent, fails under CI.

use std::path::PathBuf;

use knomosis_gateway::events::decode::render_entry;
use knomosis_gateway::ledger::codec::{decode_event, encode_event};
use serde::Deserialize;

/// The highest event tag the frozen Lean `Event` set defines
/// (`sharesReturned`).  A fixture tag above this means the Lean
/// corpus grew ahead of this pin — update both in lockstep.
const MAX_KNOWN_TAG: u64 = 47;

/// Pinned generator identifier (a Lean-side version bump forces an explicit
/// update here, so the fixture can never silently change shape).
const EXPECTED_FIXTURE_IDENTIFIER: &str = "knomosis/event-cbe/v2";

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Header {
    identifier: String,
    count: usize,
    known_tag_count: u64,
    #[allow(dead_code)]
    note: String,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Entry {
    /// The Lean constructor name — the canonical §11A.5 event-type name the
    /// gateway must render (e.g. `"balanceChanged"`, `"reserveSeeded"`).
    kind: String,
    /// The frozen constructor tag (`0..=47`).
    tag: u64,
    /// `"canonical"` (one per tag) or an edge-case label.
    category: String,
    /// The real Lean `Encoding.Event.encode` bytes, `0x`-hex.
    expected_cbe: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Fixture {
    header: Header,
    entries: Vec<Entry>,
}

/// `<repo>/solidity/test/CrossCheck/fixtures/event_cbe.json`.
fn locate_fixture() -> Option<PathBuf> {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    // <repo>/runtime/knomosis-gateway -> <repo>
    let repo = manifest.parent()?.parent()?;
    let fixture = repo
        .join("solidity")
        .join("test")
        .join("CrossCheck")
        .join("fixtures")
        .join("event_cbe.json");
    fixture.exists().then_some(fixture)
}

fn load_fixture() -> Option<Fixture> {
    let Some(path) = locate_fixture() else {
        assert!(
            std::env::var_os("CI").is_none(),
            "event_cbe.json is absent under CI — regenerate via \
             `KNOMOSIS_FIXTURES_OVERWRITE=1 lake test`."
        );
        eprintln!("[SKIP] event_cbe.json not found; run `lake test`.");
        return None;
    };
    let bytes =
        std::fs::read(&path).unwrap_or_else(|e| panic!("cannot read {}: {e}", path.display()));
    Some(serde_json::from_slice(&bytes).unwrap_or_else(|e| panic!("malformed fixture: {e}")))
}

/// Decode a `0x`-prefixed lowercase hex string to bytes (a tiny inline decoder
/// so the pin pulls in no extra dev-dependency).
fn decode_hex(s: &str) -> Vec<u8> {
    let stripped = s
        .strip_prefix("0x")
        .unwrap_or_else(|| panic!("expectedCbe not 0x-prefixed: {s}"));
    assert!(stripped.len().is_multiple_of(2), "odd-length hex: {s}");
    (0..stripped.len())
        .step_by(2)
        .map(|i| {
            u8::from_str_radix(&stripped[i..i + 2], 16)
                .unwrap_or_else(|e| panic!("bad hex ({s}): {e}"))
        })
        .collect()
}

/// Header sanity: the generator identifier is pinned and the count matches.
#[test]
fn lean_event_fixture_header_ok() {
    let Some(fx) = load_fixture() else { return };
    assert_eq!(fx.header.identifier, EXPECTED_FIXTURE_IDENTIFIER);
    assert_eq!(fx.header.count, fx.entries.len());
}

/// The load-bearing pin: the gateway renders **every** frozen Lean event type
/// from its real CBE bytes to a well-formed §6.2 envelope, naming it by its
/// canonical type.
#[test]
fn gateway_renders_every_frozen_lean_event_type() {
    let Some(fx) = load_fixture() else { return };
    let mut tags_seen = std::collections::BTreeSet::new();
    for (i, e) in fx.entries.iter().enumerate() {
        assert!(
            e.tag <= MAX_KNOWN_TAG,
            "fixture entry {} ({}) has tag {} > {MAX_KNOWN_TAG}; the Lean corpus \
             drifted ahead of the gateway pin",
            e.kind,
            e.category,
            e.tag,
        );
        let bytes = decode_hex(&e.expected_cbe);
        let event = decode_event(&bytes).expect("decodes");
        assert_eq!(encode_event(&event), bytes, "{} ({})", e.kind, e.category);
        let seq = 1_000 + i as u64;
        let mut rendered = render_entry(seq, &[bytes], &[]).unwrap_or_else(|err| {
            panic!(
                "gateway failed to render real Lean bytes for {} ({}): {err}",
                e.kind, e.category
            )
        });
        let rendered = rendered.remove(0);
        // The gateway names the event by its canonical Lean constructor.
        assert_eq!(
            rendered.event_type, e.kind,
            "gateway rendered tag {} ({}) as type {:?}, expected the Lean name {:?}",
            e.tag, e.category, rendered.event_type, e.kind,
        );
        // The §6.2 identity fields round-trip the inputs.
        assert_eq!(rendered.seq, seq.to_string());
        assert_eq!(rendered.index, 0);
        // The envelope serialises to the §6.2 object shape.
        let value = serde_json::to_value(&rendered).expect("envelope serialises");
        let obj = value.as_object().expect("envelope is a JSON object");
        assert_eq!(
            obj.get("type").and_then(|v| v.as_str()),
            Some(e.kind.as_str())
        );
        assert!(obj.contains_key("seq"));
        assert!(obj.contains_key("index"));
        assert!(obj.contains_key("payload"));
        tags_seen.insert(e.tag);
    }
    // Every live frozen tag is exercised.
    assert_eq!(tags_seen.len(), 36);
    assert_eq!(
        tags_seen.iter().max().map(|tag| tag + 1),
        Some(fx.header.known_tag_count)
    );
}

/// The §6.2 value rules over real Lean bytes: big integers (amounts, ids,
/// nonces) render as **decimal strings**, and the subject `actor` / `resource`
/// are denormalised for filtering.  Pinned on `balanceChanged` (tag 0), whose
/// canonical fixture entry is `resource 7, actor 42, old 100, new 250`.
#[test]
fn gateway_event_envelope_value_rules() {
    let Some(fx) = load_fixture() else { return };
    let bc = fx
        .entries
        .iter()
        .find(|e| e.tag == 0 && e.category == "canonical")
        .expect("a canonical balanceChanged entry");
    let rendered = &render_entry(42, &[decode_hex(&bc.expected_cbe)], &[]).expect("renders")[0];
    assert_eq!(rendered.event_type, "balanceChanged");
    // The subject actor + resource are denormalised as decimal strings.
    assert_eq!(rendered.actor.as_deref(), Some("42"));
    assert_eq!(rendered.resource.as_deref(), Some("7"));
    // The typed payload renders amounts as decimal strings (§6.2), not numbers.
    let payload = &rendered.payload;
    assert_eq!(payload["actor"], "42");
    assert_eq!(payload["resource"], "7");
    assert_eq!(payload["oldValue"], "100");
    assert_eq!(payload["newValue"], "250");
    assert!(
        payload["newValue"].is_string(),
        "a big integer must serialise as a decimal STRING, not a JSON number"
    );
}
