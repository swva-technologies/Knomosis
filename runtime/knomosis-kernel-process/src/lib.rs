// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Client of `knomosis serve`, the long-lived kernel process
//! (`docs/abi.md` §8.2).
//!
//! [`KernelProcess`] owns the child: it starts it, sends one framed
//! request at a time, and starts a new one when the child exits, breaks
//! the protocol or misses its deadline.  The host submits actions through
//! it.
//!
//! The child's stderr is drained on a thread of its own, into the log, so
//! however much the child writes there it never blocks on a full pipe.
//!
//! ## An action is never lost or doubled by a restart
//!
//! A child that dies during a submission may or may not have logged the
//! action.  The next child says how many entries the log holds, and this
//! process is the log's only writer, so the count settles it: one more
//! than before means the action was accepted, and the same number means it
//! is still to be sent.

pub mod peers;
pub mod wire;

use std::ffi::OsString;
use std::io::{BufRead, BufReader, Read};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStderr, ChildStdin, Command, Stdio};
use std::sync::mpsc::{sync_channel, Receiver, RecvTimeoutError};
use std::sync::{Condvar, Mutex, PoisonError};
use std::time::Duration;

use wire::{
    ConfirmedRequest, Events, EventsRequest, FollowRequest, Followed, MadeRequest, OwedRequest,
    PostingRequest, RelayRequest, Reply, RootsRequest, SettleRequest, Status, StepsRequest,
    WireError, WithdrawalRequest, MAX_REQUEST_BYTES, OUTLOOK, SUBMIT,
};

/// How long the child may take over one request.
pub const DEFAULT_REQUEST_TIMEOUT: Duration = Duration::from_mins(1);

/// How long the child may take to read the log and replay it from its
/// last snapshot.
pub const DEFAULT_START_TIMEOUT: Duration = Duration::from_mins(10);

/// How long to leave the child to others while it works out the state that
/// events are asked from.
const REPLAY_PAUSE: Duration = Duration::from_millis(1);

/// The most of one stderr line that reaches the log.
const MAX_LOG_LINE_BYTES: u64 = 4 * 1024;

/// A question about the log.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Query {
    /// The state root before a position of L1's list, in hex.
    StateRoot {
        /// The position.
        position: u64,
    },
}

impl Query {
    /// The request frame's payload.
    fn payload(self) -> Vec<u8> {
        let Self::StateRoot { position } = self;
        let mut payload = vec![1];
        payload.extend_from_slice(&position.to_be_bytes());
        payload
    }
}

/// Why the kernel gave no reply.  Each failure ends the child; the next
/// request starts another.
#[derive(Debug, thiserror::Error)]
pub enum KernelProcessError {
    /// The binary did not start.
    #[error("could not start {binary:?}: {source}")]
    Spawn {
        /// The binary.
        binary: PathBuf,
        /// The operating system's reason.
        source: std::io::Error,
    },
    /// The child exited, or closed its end of a pipe.
    #[error("the kernel process ended; see its stderr in the log")]
    Ended,
    /// The child was killed for not answering in time.
    #[error("the kernel process did not answer within {0:?} and was killed")]
    TimedOut(Duration),
    /// The child sent bytes that are not a reply.
    #[error("the kernel process broke the protocol: {0}")]
    Protocol(&'static str),
}

impl From<WireError> for KernelProcessError {
    fn from(e: WireError) -> Self {
        match e {
            WireError::Io(_) => Self::Ended,
            WireError::Protocol(what) => Self::Protocol(what),
        }
    }
}

/// How to run the kernel.
#[derive(Clone, Debug)]
pub struct KernelCommand {
    /// The `knomosis` binary.
    pub binary: PathBuf,
    /// The log it serves.
    pub log: PathBuf,
    /// The deployment's flags (`--deployment-id`, the genesis settings).
    pub flags: Vec<OsString>,
    /// See [`DEFAULT_START_TIMEOUT`].
    pub start_timeout: Duration,
    /// See [`DEFAULT_REQUEST_TIMEOUT`].
    pub request_timeout: Duration,
}

impl KernelCommand {
    /// Serve the log at `log` with the binary at `binary`, with no flags and
    /// the default timeouts.
    #[must_use]
    pub fn new(binary: impl Into<PathBuf>, log: impl Into<PathBuf>) -> Self {
        Self {
            binary: binary.into(),
            log: log.into(),
            flags: Vec::new(),
            start_timeout: DEFAULT_START_TIMEOUT,
            request_timeout: DEFAULT_REQUEST_TIMEOUT,
        }
    }

    /// Add a flag, or a flag and its value.
    pub fn flag<A: Into<OsString>>(&mut self, args: impl IntoIterator<Item = A>) {
        self.flags.extend(args.into_iter().map(Into::into));
    }

    /// Start the child and wait until it is ready.  Also gives the number
    /// of entries in the log, and that of the last of them.
    fn start(&self) -> Result<(Running, u64, u64), KernelProcessError> {
        let mut child = Command::new(&self.binary)
            .args(&self.flags)
            .arg("serve")
            .arg(&self.log)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|source| KernelProcessError::Spawn {
                binary: self.binary.clone(),
                source,
            })?;
        let (Some(stdin), Some(stdout), Some(stderr)) =
            (child.stdin.take(), child.stdout.take(), child.stderr.take())
        else {
            unreachable!("all three streams are piped above");
        };
        std::thread::spawn(move || drain(stderr));
        // One request is in flight at a time, so one slot is enough for
        // the reader never to wait.
        let (send, replies) = sync_channel(1);
        std::thread::spawn(move || {
            let mut stdout = stdout;
            while send.send(wire::read_reply_bytes(&mut stdout)).is_ok() {}
        });
        let running = Running {
            child,
            stdin,
            replies,
        };
        let (status, body) = running.receive(self.start_timeout)?;
        match (status, body.as_chunks()) {
            (Status::Ok, (&[entries, last], [])) => Ok((
                running,
                u64::from_be_bytes(entries),
                u64::from_be_bytes(last),
            )),
            _ => Err(KernelProcessError::Protocol("not a ready frame")),
        }
    }
}

/// A child that is ready for a request.
struct Running {
    child: Child,
    stdin: ChildStdin,
    replies: Receiver<Result<(Status, Vec<u8>), WireError>>,
}

impl Running {
    /// Wait for the next frame.
    fn receive(&self, timeout: Duration) -> Result<(Status, Vec<u8>), KernelProcessError> {
        match self.replies.recv_timeout(timeout) {
            Ok(reply) => Ok(reply?),
            Err(RecvTimeoutError::Timeout) => Err(KernelProcessError::TimedOut(timeout)),
            Err(RecvTimeoutError::Disconnected) => Err(KernelProcessError::Ended),
        }
    }

    /// Send a payload and wait for its reply.
    fn exchange(&mut self, payload: &[u8], timeout: Duration) -> Result<Reply, KernelProcessError> {
        wire::write_request(&mut self.stdin, payload).map_err(|_| KernelProcessError::Ended)?;
        let (status, body) = self.receive(timeout)?;
        let text =
            String::from_utf8(body).map_err(|_| KernelProcessError::Protocol("not UTF-8"))?;
        Ok(Reply { status, text })
    }
}

impl Drop for Running {
    /// Kill the child and wait for it, so that it has let go of the log
    /// before another starts.  Every entry it logged is already written.
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Copy the child's stderr into the log, line by line, until it closes.
fn drain(stderr: ChildStderr) {
    let mut stderr = BufReader::new(stderr);
    let mut line = Vec::new();
    loop {
        line.clear();
        // A longer line comes out in pieces.
        match (&mut stderr)
            .take(MAX_LOG_LINE_BYTES)
            .read_until(b'\n', &mut line)
        {
            Ok(0) | Err(_) => return,
            Ok(_) => tracing::warn!(
                target: "knomosis_kernel",
                "{}",
                String::from_utf8_lossy(&line).trim_end()
            ),
        }
    }
}

/// The child, while there is one, and the log's length as far as this
/// process knows.
struct State {
    running: Option<Running>,
    entries: u64,
    /// The number of the last entry when the child started.
    last: u64,
}

/// A kernel process that is there whenever a request needs it.
pub struct KernelProcess {
    command: KernelCommand,
    state: Mutex<State>,
    /// How often the log may have changed.
    changes: Mutex<u64>,
    /// Told of each of them.
    changed: Condvar,
}

impl std::fmt::Debug for KernelProcess {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("KernelProcess")
            .field("command", &self.command)
            .finish_non_exhaustive()
    }
}

impl KernelProcess {
    /// A kernel that starts with the first request.
    #[must_use]
    pub fn new(command: KernelCommand) -> Self {
        Self {
            command,
            state: Mutex::new(State {
                running: None,
                entries: 0,
                last: 0,
            }),
            changes: Mutex::new(0),
            changed: Condvar::new(),
        }
    }

    /// The log this kernel serves.
    #[must_use]
    pub fn log(&self) -> &Path {
        &self.command.log
    }

    /// Start the child now, so that a kernel that cannot serve this log
    /// fails here and not at the first request.
    ///
    /// # Errors
    ///
    /// The child did not start or did not become ready.
    pub fn start(&self) -> Result<(), KernelProcessError> {
        self.with_state(|state| self.running(state).map(|_| ()))
    }

    /// Submit a CBE-encoded signed action; the text of an [`Status::Ok`] is
    /// the number of its entry.  If the child fails, another finds out
    /// whether the action was logged, and is sent it if not.
    ///
    /// # Errors
    ///
    /// The action's fate is unknown or it was not taken: two children
    /// failed on it, or no second one would start.  Sending it again is
    /// safe: an action is accepted once.
    pub fn submit(&self, action: &[u8]) -> Result<Reply, KernelProcessError> {
        if action.len() >= MAX_REQUEST_BYTES {
            return Ok(Reply {
                status: Status::Malformed,
                text: format!("{} bytes are no signed action", action.len()),
            });
        }
        let payload = [&[SUBMIT], action].concat();
        self.with_state(|state| {
            // A log this process has not read yet has no entry count to
            // compare with.
            self.running(state)?;
            let before = state.entries;
            let mut reply = self.exchange(state, &payload);
            if let Err(e) = &reply {
                tracing::error!(error = %e, "kernel failed during a submission; restarting it");
                self.running(state)?;
                if state.entries > before {
                    return Ok(Reply {
                        status: Status::Ok,
                        text: state.last.to_string(),
                    });
                }
                reply = self.exchange(state, &payload);
            }
            let reply = reply?;
            if reply.status == Status::Ok {
                state.entries += 1;
            }
            Ok(reply)
        })
        .inspect(|reply| {
            if reply.status == Status::Ok {
                self.note_change();
            }
        })
    }

    /// Answer the program that follows L1.  `payload` is a
    /// [`FollowRequest`]'s, a [`SettleRequest`]'s or a [`ConfirmedRequest`]'s, and
    /// the reply's text a [`Followed`], or it is a
    /// [`PostingRequest`]'s, a [`RelayRequest`]'s, a [`RootsRequest`]'s, a
    /// [`StepsRequest`]'s, a [`WithdrawalRequest`]'s, a [`MadeRequest`]'s or an
    /// [`OwedRequest`]'s.
    ///
    /// # Errors
    ///
    /// The child failed; the next request starts another.  Sending this one
    /// again is safe.
    pub fn follow(&self, payload: &[u8]) -> Result<Reply, KernelProcessError> {
        let kind = payload.first().copied();
        let follows = matches!(
            kind,
            Some(FollowRequest::KIND | SettleRequest::KIND | ConfirmedRequest::KIND)
        );
        let asks = matches!(
            kind,
            Some(
                PostingRequest::KIND
                    | RelayRequest::KIND
                    | RootsRequest::KIND
                    | StepsRequest::KIND
                    | WithdrawalRequest::KIND
                    | MadeRequest::KIND
                    | OwedRequest::KIND
            )
        );
        if !follows && !asks {
            return Ok(Reply {
                status: Status::Malformed,
                text: "neither about L1's turns nor about what to send there".to_owned(),
            });
        }
        self.with_state(|state| {
            let reply = self.exchange(state, payload)?;
            if follows && reply.status == Status::Ok {
                state.entries = Followed::parse(&reply.text)?.entries;
            }
            Ok(reply)
        })
        .inspect(|_| {
            if follows {
                self.note_change();
            }
        })
    }

    /// The events of the log's next entries.
    ///
    /// # Errors
    ///
    /// The child failed, or refused to say; the next question starts another.
    pub fn events(&self, from: EventsRequest) -> Result<Events, KernelProcessError> {
        let payload = from.payload();
        loop {
            let reply = self.with_state(|state| self.exchange(state, &payload))?;
            match reply.status {
                Status::Ok => return Ok(Events::parse(&reply.text)?),
                Status::Busy => std::thread::sleep(REPLAY_PAUSE),
                Status::Refused | Status::Malformed => {
                    tracing::error!(reason = reply.text, "the kernel gives no events");
                    return Err(KernelProcessError::Protocol("no events"));
                }
            }
        }
    }

    /// The call of `KnomosisBridge` that has L1 pay the withdrawal `id`.  `None`
    /// while no settled period has it.
    ///
    /// # Errors
    ///
    /// The child failed, or said something else; the next question starts
    /// another.
    pub fn withdrawal(&self, id: u64) -> Result<Option<Vec<u8>>, KernelProcessError> {
        let payload = WithdrawalRequest { id }.payload();
        let reply = self.with_state(|state| self.exchange(state, &payload))?;
        match reply.status {
            Status::Ok => hex::decode(reply.text)
                .map(Some)
                .map_err(|_| KernelProcessError::Protocol("not a call")),
            Status::Refused => Ok(None),
            Status::Malformed | Status::Busy => {
                Err(KernelProcessError::Protocol("no answer about a withdrawal"))
            }
        }
    }

    /// Ask what the ledger asks of an action, whose signature may be 65 zero
    /// bytes: its conditions as JSON, or `None` if the bytes are no action.
    ///
    /// # Errors
    ///
    /// No turn is open to the action now, or the child failed; the next question
    /// starts another.
    pub fn outlook(&self, action: &[u8]) -> Result<Option<String>, KernelProcessError> {
        let payload = [&[OUTLOOK], action].concat();
        let reply = self.with_state(|state| self.exchange(state, &payload))?;
        match reply.status {
            Status::Ok => Ok(Some(reply.text)),
            Status::Malformed => Ok(None),
            Status::Busy => Err(KernelProcessError::Protocol(
                "no turn is open to the action",
            )),
            Status::Refused => Err(KernelProcessError::Protocol("no answer about an action")),
        }
    }

    /// A number that changes whenever the log or what is final of it may
    /// have.
    #[must_use]
    pub fn changes(&self) -> u64 {
        *self.changes.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Wait until [`Self::changes`] is another number than `seen`, but no
    /// longer than `timeout`.  Says whether it is.
    pub fn wait_change(&self, seen: u64, timeout: Duration) -> bool {
        let changes = self.changes.lock().unwrap_or_else(PoisonError::into_inner);
        let (changes, _) = self
            .changed
            .wait_timeout_while(changes, timeout, |changes| *changes == seen)
            .unwrap_or_else(PoisonError::into_inner);
        *changes != seen
    }

    /// Tell whoever waits for a change.
    fn note_change(&self) {
        *self.changes.lock().unwrap_or_else(PoisonError::into_inner) += 1;
        self.changed.notify_all();
    }

    /// Ask a question about the log.
    ///
    /// # Errors
    ///
    /// The child failed; the next question starts another.
    pub fn query(&self, query: Query) -> Result<Reply, KernelProcessError> {
        self.with_state(|state| self.exchange(state, &query.payload()))
    }

    /// Run `f` as the only user of the child.
    fn with_state<T>(&self, f: impl FnOnce(&mut State) -> T) -> T {
        f(&mut self.state.lock().unwrap_or_else(PoisonError::into_inner))
    }

    /// The child, started if there is none.
    fn running<'a>(&self, state: &'a mut State) -> Result<&'a mut Running, KernelProcessError> {
        let running = if let Some(running) = state.running.take() {
            running
        } else {
            let (running, entries, last) = self.command.start()?;
            (state.entries, state.last) = (entries, last);
            tracing::info!(log = %self.command.log.display(), entries, "kernel process ready");
            running
        };
        Ok(state.running.insert(running))
    }

    /// Send a payload to the child, and end the child if it fails.
    fn exchange(&self, state: &mut State, payload: &[u8]) -> Result<Reply, KernelProcessError> {
        let reply = self
            .running(state)?
            .exchange(payload, self.command.request_timeout);
        if reply.is_err() {
            state.running = None;
        }
        reply
    }
}

#[cfg(test)]
mod tests {
    use super::Query;

    /// The payload `docs/abi.md` §8.2 gives the question.
    #[test]
    fn query_payload() {
        assert_eq!(
            Query::StateRoot { position: 0x0102 }.payload(),
            [1, 0, 0, 0, 0, 0, 0, 1, 2]
        );
    }
}
