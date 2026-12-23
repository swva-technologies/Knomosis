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
//! it; the fault-proof observer asks a read-only one for state roots and
//! terminate bundles.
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

use std::ffi::OsString;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStderr, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::mpsc::{sync_channel, Receiver, RecvTimeoutError};
use std::sync::{Mutex, PoisonError};
use std::time::Duration;

/// The longest request frame the kernel reads (Lean `maxRequestBytes`).
pub const MAX_REQUEST_BYTES: usize = 64 * 1024;

/// The longest reply this client accepts.  The largest is a terminate
/// bundle's JSON.
pub const MAX_REPLY_BYTES: usize = 64 * 1024 * 1024;

/// How long the child may take over one request.
pub const DEFAULT_REQUEST_TIMEOUT: Duration = Duration::from_mins(1);

/// How long the child may take to read the log and replay it from its
/// last snapshot.
pub const DEFAULT_START_TIMEOUT: Duration = Duration::from_mins(10);

/// The most of one stderr line that reaches the log.
const MAX_LOG_LINE_BYTES: u64 = 4 * 1024;

/// What a request came to.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Status {
    /// The action is accepted and logged, or the question answered.
    Ok,
    /// The action is not admissible, or the question has no answer.
    Refused,
    /// The request, or the action in it, does not decode.
    Malformed,
}

/// The kernel's reply: a status, and the answer or the reason.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Reply {
    /// What the request came to.
    pub status: Status,
    /// The answer, or the reason there is none.
    pub text: String,
}

/// A question about the log.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Query {
    /// The state root after the first `idx` entries, in hex.
    StateRoot {
        /// The number of entries.
        idx: u64,
    },
    /// Entry `idx`'s terminate bundle, as JSON.
    TerminateBundle {
        /// The entry.
        idx: u64,
        /// The batch `[prev_end, end)` to prove its inclusion in.
        batch: Option<(u64, u64)>,
    },
}

impl Query {
    /// The request frame's payload.
    fn payload(self) -> Vec<u8> {
        let (kind, args) = match self {
            Self::StateRoot { idx } => (1, vec![idx]),
            Self::TerminateBundle { idx, batch: None } => (2, vec![idx]),
            Self::TerminateBundle {
                idx,
                batch: Some((prev_end, end)),
            } => (2, vec![idx, prev_end, end]),
        };
        let mut payload = vec![kind];
        for arg in args {
            payload.extend_from_slice(&arg.to_be_bytes());
        }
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

/// How to run the kernel.
#[derive(Clone, Debug)]
pub struct KernelCommand {
    /// The `knomosis` binary.
    pub binary: PathBuf,
    /// The log it serves.
    pub log: PathBuf,
    /// Whether another process writes the log.
    pub read_only: bool,
    /// The deployment's flags (`--deployment-id`, the genesis settings).
    pub flags: Vec<OsString>,
    /// See [`DEFAULT_START_TIMEOUT`].
    pub start_timeout: Duration,
    /// See [`DEFAULT_REQUEST_TIMEOUT`].
    pub request_timeout: Duration,
}

impl KernelCommand {
    /// Serve the log at `log` with the binary at `binary`, as its writer,
    /// with no flags and the default timeouts.
    #[must_use]
    pub fn new(binary: impl Into<PathBuf>, log: impl Into<PathBuf>) -> Self {
        Self {
            binary: binary.into(),
            log: log.into(),
            read_only: false,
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
    /// of entries in the log.
    fn start(&self) -> Result<(Running, u64), KernelProcessError> {
        let mut command = Command::new(&self.binary);
        command.args(&self.flags).arg("serve");
        if self.read_only {
            command.arg("--read-only");
        }
        let mut child = command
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
            while send.send(read_reply(&mut stdout)).is_ok() {}
        });
        let running = Running {
            child,
            stdin,
            replies,
        };
        let (status, body) = running.receive(self.start_timeout)?;
        match (status, <[u8; 8]>::try_from(body)) {
            (Status::Ok, Ok(entries)) => Ok((running, u64::from_be_bytes(entries))),
            _ => Err(KernelProcessError::Protocol("not a ready frame")),
        }
    }
}

/// A child that is ready for a request.
struct Running {
    child: Child,
    stdin: ChildStdin,
    replies: Receiver<Result<(Status, Vec<u8>), KernelProcessError>>,
}

impl Running {
    /// Wait for the next frame.
    fn receive(&self, timeout: Duration) -> Result<(Status, Vec<u8>), KernelProcessError> {
        match self.replies.recv_timeout(timeout) {
            Ok(reply) => reply,
            Err(RecvTimeoutError::Timeout) => Err(KernelProcessError::TimedOut(timeout)),
            Err(RecvTimeoutError::Disconnected) => Err(KernelProcessError::Ended),
        }
    }

    /// Send a payload and wait for its reply.
    fn exchange(&mut self, payload: &[u8], timeout: Duration) -> Result<Reply, KernelProcessError> {
        let length = u32::try_from(payload.len())
            .map_err(|_| KernelProcessError::Protocol("request too long"))?;
        let mut frame = length.to_be_bytes().to_vec();
        frame.extend_from_slice(payload);
        self.stdin
            .write_all(&frame)
            .and_then(|()| self.stdin.flush())
            .map_err(|_| KernelProcessError::Ended)?;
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

/// Read one reply frame.
fn read_reply(stdout: &mut ChildStdout) -> Result<(Status, Vec<u8>), KernelProcessError> {
    let mut read = |buffer: &mut [u8]| {
        stdout
            .read_exact(buffer)
            .map_err(|_| KernelProcessError::Ended)
    };
    let mut head = [0; 5];
    read(&mut head)?;
    let [l0, l1, l2, l3, status] = head;
    let length = u32::from_be_bytes([l0, l1, l2, l3]) as usize;
    if length == 0 || length > MAX_REPLY_BYTES {
        return Err(KernelProcessError::Protocol("a reply of impossible length"));
    }
    let status = match status {
        0 => Status::Ok,
        1 => Status::Refused,
        2 => Status::Malformed,
        _ => return Err(KernelProcessError::Protocol("an unknown status")),
    };
    let mut body = vec![0; length - 1];
    read(&mut body)?;
    Ok((status, body))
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
}

/// A kernel process that is there whenever a request needs it.
pub struct KernelProcess {
    command: KernelCommand,
    state: Mutex<State>,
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
            }),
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

    /// Submit a CBE-encoded signed action.  If the child fails, another
    /// finds out whether the action was logged, and is sent it if not.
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
        let payload = [&[0], action].concat();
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
                        text: String::new(),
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
            let (running, entries) = self.command.start()?;
            state.entries = entries;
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

    /// The payloads `docs/abi.md` §8.2 gives each question.
    #[test]
    fn query_payloads() {
        let args = |payload: &[u8]| {
            payload[1..]
                .chunks(8)
                .map(|c| u64::from_be_bytes(c.try_into().unwrap()))
                .collect::<Vec<_>>()
        };
        let bundle = |batch| Query::TerminateBundle { idx: 7, batch }.payload();
        for (payload, kind, expected) in [
            (
                Query::StateRoot { idx: 1 << 40 }.payload(),
                1,
                vec![1 << 40],
            ),
            (bundle(None), 2, vec![7]),
            (bundle(Some((5, 9))), 2, vec![7, 5, 9]),
        ] {
            assert_eq!((payload[0], args(&payload)), (kind, expected));
        }
    }
}
