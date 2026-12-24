// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `GET /v1/events/stream`: every entry with events as soon as the host has
//! run it, as Server-Sent Events.  Three messages, each with an `id` to
//! resume from:
//!
//! - `entry`: a log entry and its events.
//! - `final`: every entry up to `seq` is final.
//! - `back`: forget the entries after `seq`; what replaces them follows.
//!
//! A stream reads the whole log, so a client that comes back late or reads
//! slowly loses nothing.  Each has a thread, and a write that times out ends
//! it.

use std::io::Write;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use serde_json::json;

use crate::events::decode::render_entry;
use crate::index::{Index, Marks};

/// How many entries are read at a time.
const CHUNK: usize = 256;

/// How long a stream sleeps at most before it looks at the shutdown flag.
const NAP: Duration = Duration::from_secs(1);

/// An RAII reservation of one live-SSE-stream slot, bounded by the configured
/// `--sse-max-streams`.  The guard's `Drop` releases it on every exit path.
pub(crate) struct StreamSlot {
    active: Arc<AtomicUsize>,
}

impl StreamSlot {
    /// Try to reserve a slot.  A `fetch_add` whose prior value is already at
    /// (or above) `max` is over budget, so it is immediately undone and `None`
    /// returned; otherwise the reservation stands and the guard is returned.
    pub(crate) fn try_acquire(active: &Arc<AtomicUsize>, max: usize) -> Option<Self> {
        let prev = active.fetch_add(1, Ordering::SeqCst);
        if prev >= max {
            active.fetch_sub(1, Ordering::SeqCst);
            return None;
        }
        Some(Self {
            active: Arc::clone(active),
        })
    }
}

impl Drop for StreamSlot {
    fn drop(&mut self) {
        self.active.fetch_sub(1, Ordering::SeqCst);
    }
}

/// What a stream is asked for.
pub(crate) struct StreamRequest<'a> {
    pub(crate) index: &'a Index,
    /// The entry the client has read up to; the newest if it does not say.
    pub(crate) since: Option<u64>,
    /// The types of events to send, or none for all.
    pub(crate) types: &'a [String],
    /// The `Last-Event-ID` header, which goes before `since`.
    pub(crate) last_event_id: Option<&'a str>,
    /// The longest silence.
    pub(crate) heartbeat: Duration,
    pub(crate) shutdown: &'a AtomicBool,
    /// The per-request correlation id (stamped on the SSE head).
    pub(crate) request_id: &'a str,
    /// Browser-CORS response headers to stamp on the SSE head.
    pub(crate) cors_headers: &'a [(&'static str, String)],
}

/// Why a stream ended.
#[derive(Debug, thiserror::Error)]
pub(crate) enum StreamEnd {
    /// The client is gone or has stopped reading.
    #[error("the client is gone: {0}")]
    Disconnected(#[from] std::io::Error),
    /// The gateway is stopping.
    #[error("the gateway is stopping")]
    Shutdown,
    /// The index could not be read.
    #[error("the index could not be read: {0}")]
    Index(String),
}

/// Write the response head, then stream until the client leaves, the gateway
/// stops, or the index fails.
pub(crate) fn run_one_stream<W: Write>(writer: &mut W, request: &StreamRequest<'_>) -> StreamEnd {
    let Err(end) = stream(writer, request);
    let error = match &end {
        StreamEnd::Disconnected(_) => return end,
        StreamEnd::Shutdown => "server_shutdown",
        StreamEnd::Index(_) => "read_failed",
    };
    let data = json!({ "error": error });
    let _ = write!(writer, "event: error\ndata: {data}\n\n").and_then(|()| writer.flush());
    end
}

fn stream<W: Write>(
    writer: &mut W,
    request: &StreamRequest<'_>,
) -> Result<std::convert::Infallible, StreamEnd> {
    write_sse_head(writer, request.request_id, request.cors_headers)?;
    let events = |after| {
        let read = request.index.events(after, CHUNK);
        read.map_err(|e| StreamEnd::Index(e.to_string()))
    };
    // What the client has, and has been told is final.
    let view = request.index.view();
    let now = view.map_err(|e| StreamEnd::Index(e.to_string()))?.marks();
    let mut at = resume_point(request.last_event_id, request.since, now);
    let mut told_final = None;
    let mut wrote = Instant::now();
    loop {
        if request.shutdown.load(Ordering::Relaxed) {
            return Err(StreamEnd::Shutdown);
        }
        let (entries, now, version) = events(at.seq)?;
        if at.generation != now.generation {
            at.generation = now.generation;
            if at.settled < at.seq {
                at.seq = at.settled;
                write_mark(writer, "back", at, at.seq)?;
                continue;
            }
        }
        let all = entries.len() < CHUNK;
        let mut written = false;
        for (seq, entry) in entries {
            at.seq = seq;
            at.settled = at.settled.max(seq.min(now.settled));
            let events = render_entry(seq, &entry, request.types)
                .map_err(|e| StreamEnd::Index(e.to_string()))?;
            if !events.is_empty() {
                let data = json!({ "seq": seq.to_string(), "events": events });
                write!(writer, "id: {at}\nevent: entry\ndata: {data}\n\n")?;
                written = true;
            }
        }
        let settled = at.settled.max(now.settled);
        if all && told_final != Some(settled) {
            told_final = Some(settled);
            at.settled = settled;
            write_mark(writer, "final", at, settled)?;
            written = true;
        }
        if !written && request.heartbeat <= wrote.elapsed() {
            // A comment, which leaves the client's `id` alone.
            write!(writer, ":\n\n")?;
            written = true;
        }
        if written {
            writer.flush()?;
            wrote = Instant::now();
        }
        if all {
            request.index.wait(version, NAP.min(request.heartbeat));
        }
    }
}

fn write_mark<W: Write>(writer: &mut W, event: &str, at: Marks, seq: u64) -> std::io::Result<()> {
    let data = json!({ "seq": seq.to_string() });
    write!(writer, "id: {at}\nevent: {event}\ndata: {data}\n\n")
}

/// Where a client goes on.
fn resume_point(last_event_id: Option<&str>, since: Option<u64>, now: Marks) -> Marks {
    if let Some(id) = last_event_id.and_then(parse_id) {
        return id;
    }
    match since {
        None => now,
        Some(seq) if seq <= now.settled => Marks {
            seq,
            settled: seq,
            ..now
        },
        // The client does not say whose entries it has past the final mark.
        // No list has the number 0.
        Some(seq) => Marks {
            seq,
            generation: 0,
            ..now
        },
    }
}

/// Read an `id` of this stream.
fn parse_id(id: &str) -> Option<Marks> {
    let mut numbers = id.trim().split('.').map(str::parse);
    let mut number = || numbers.next()?.ok();
    let marks = Marks {
        seq: number()?,
        settled: number()?,
        generation: number()?,
    };
    numbers.next().is_none().then_some(marks)
}

/// Write the raw HTTP/1.1 SSE response head over the hijacked socket: a
/// `200` with `text/event-stream`, `Cache-Control: no-store`,
/// `X-Accel-Buffering: no` (defeats intermediary buffering), the
/// `X-Request-Id` correlation token, and any browser-CORS headers.  No
/// `Content-Length` — the body streams until the connection closes.  A
/// CORS header carrying a control character is skipped (response-splitting
/// guard, defensive — the gateway controls these values).
fn write_sse_head<W: Write>(
    writer: &mut W,
    request_id: &str,
    cors_headers: &[(&'static str, String)],
) -> std::io::Result<()> {
    write!(
        writer,
        "HTTP/1.1 200 OK\r\n\
         Content-Type: text/event-stream\r\n\
         Cache-Control: no-store\r\n\
         Connection: keep-alive\r\n\
         X-Accel-Buffering: no\r\n\
         X-Request-Id: {request_id}\r\n"
    )?;
    for (name, value) in cors_headers {
        if !value.bytes().any(|b| matches!(b, b'\r' | b'\n')) {
            write!(writer, "{name}: {value}\r\n")?;
        }
    }
    write!(writer, "\r\n")?;
    writer.flush()
}
