// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Kernel abstraction for the knomosis-host network adaptor.
//!
//! ## What this module provides
//!
//!   * [`Kernel`] — the synchronous trait the network adaptor
//!     consumes.  Submitting a CBE-encoded `SignedAction` yields
//!     a [`KernelResponse`].
//!   * [`mock::MockKernel`] — a configurable in-memory kernel for
//!     tests and dev mode.  Records every submission; returns
//!     verdicts from a configurable sequence (defaults to `Ok`).
//!   * [`persistent::PersistentKernel`] — the Lean kernel: one
//!     long-lived `knomosis serve` process, restarted when it fails.
//!
//! ## Why the abstraction
//!
//! The host's network surface is independently testable: the
//! `MockKernel` lets integration tests exercise the full TCP /
//! Unix socket / TLS / queueing paths without a Lean toolchain in
//! the test environment.  The `PersistentKernel` is the production
//! wiring; it can be swapped for a future async-IPC kernel without
//! touching the network layer.

use crate::verdict::VerdictResponse;

/// The response the host returns to the client.  Mirrors
/// [`VerdictResponse`] but kept distinct so the kernel doesn't
/// have to import the wire-format encoder.
pub type KernelResponse = VerdictResponse;

/// The kernel abstraction.  Implementations decide admissibility
/// for incoming CBE-encoded `SignedAction` bytes.
///
/// ## Trait requirements
///
///   * **`Send + Sync`.**  The kernel is shared across the worker
///     thread; trait objects (`Box<dyn Kernel>`) require these
///     bounds for `std::thread::spawn` to accept the closure that
///     owns the kernel.
///   * **Interior mutability via `&self`.**  The kernel may hold
///     mutable state (e.g. a connection pool, a log file handle)
///     but exposes only `&self` to the worker.  Implementations
///     use `Mutex`, `RwLock`, or atomic types as needed.
///   * **Synchronous.**  Submissions block until the verdict is
///     ready.  The worker is single-threaded so back-pressure
///     propagates upstream via the bounded queue.
pub trait Kernel: Send + Sync {
    /// Submit one CBE-encoded `SignedAction`.  Returns the
    /// resulting verdict + optional human-readable reason.
    ///
    /// Implementations must not panic on any input; malformed
    /// CBE bytes should produce `Verdict::ParseError` rather than
    /// a Rust panic.
    fn submit(&self, signed_action_bytes: &[u8]) -> KernelResponse;

    /// A diagnostic identifier the host emits at startup, for operator visibility — e.g. `"mock/v1"` or
    /// `"knomosis-host-persistent/v1"`.
    fn identifier(&self) -> &str;
}

/// In-memory mock kernel for tests and dev mode.
pub mod mock {
    use std::sync::Mutex;

    use crate::verdict::Verdict;

    use super::{Kernel, KernelResponse};

    /// A configurable in-memory kernel.  Records every submission
    /// and returns verdicts from a configurable response sequence.
    ///
    /// Default behaviour: returns `Verdict::Ok` for every
    /// submission.  Tests configure custom response sequences via
    /// [`MockKernel::set_responses`].
    #[derive(Debug, Default)]
    pub struct MockKernel {
        inner: Mutex<MockInner>,
    }

    /// The mock kernel's mutable interior.
    #[derive(Debug, Default)]
    struct MockInner {
        /// Every submission recorded in arrival order — populated ONLY
        /// when [`MockKernel::with_recording`] has been called.
        ///
        /// Recording is off by default because `--mock` runs the mock
        /// as a long-lived dev server: an unconditional record retains
        /// every payload the process has ever seen, so the daemon's
        /// memory grows without bound for the whole run.  Tests that
        /// assert on payload ORDER opt in; the submission count is
        /// tracked separately and is always accurate.
        recorded: Vec<Vec<u8>>,
        /// Whether `recorded` is being populated.
        record_submissions: bool,
        /// Number of submissions seen, tracked unconditionally so
        /// `len` / `is_empty` stay correct with recording off.
        submission_count: usize,
        /// Response sequence; cycles when exhausted.  Empty
        /// sequence means "always Ok".
        responses: Vec<KernelResponse>,
        /// Index into `responses` for the next submission.
        next_response: usize,
    }

    impl MockKernel {
        /// Construct a mock kernel that returns `Verdict::Ok` for
        /// every submission.
        #[must_use]
        pub fn new() -> Self {
            Self::default()
        }

        /// Replace the response sequence.  Each `submit` returns
        /// the next element of `responses`, cycling when
        /// exhausted.  Passing an empty `Vec` reverts to "always
        /// Ok".
        pub fn set_responses(&self, responses: Vec<KernelResponse>) {
            let mut inner = self.inner.lock().unwrap_or_else(|p| p.into_inner());
            inner.responses = responses;
            inner.next_response = 0;
        }

        /// Retain every submitted payload so [`Self::recorded`] can
        /// return them.  Off by default — see `MockInner::recorded`.
        ///
        /// Intended for tests that assert on payload content or
        /// ORDER.  A long-running `--mock` server must not enable it:
        /// the retained payloads are never released.
        #[must_use]
        pub fn with_recording(self) -> Self {
            self.inner
                .lock()
                .unwrap_or_else(|p| p.into_inner())
                .record_submissions = true;
            self
        }

        /// Clone the recorded submissions.  Order-preserving and
        /// COMPLETE: every submission since recording was enabled, in
        /// arrival order.
        ///
        /// # Panics
        ///
        /// Panics if recording was never enabled.  Returning an empty
        /// vec instead would silently break the completeness this
        /// method promises — a caller asserting "these are all the
        /// submissions" would read a truthful-looking empty answer.
        #[must_use]
        pub fn recorded(&self) -> Vec<Vec<u8>> {
            let inner = self.inner.lock().unwrap_or_else(|p| p.into_inner());
            assert!(
                inner.record_submissions,
                "MockKernel::recorded() requires MockKernel::with_recording(); \
                 recording is off by default so a long-running --mock server does \
                 not retain every payload it has ever seen"
            );
            inner.recorded.clone()
        }

        /// Number of submissions seen.  Accurate whether or not
        /// recording is enabled.
        #[must_use]
        pub fn len(&self) -> usize {
            self.inner
                .lock()
                .unwrap_or_else(|p| p.into_inner())
                .submission_count
        }

        /// `true` iff nothing has been submitted yet.
        #[must_use]
        pub fn is_empty(&self) -> bool {
            self.len() == 0
        }
    }

    impl Kernel for MockKernel {
        fn submit(&self, signed_action_bytes: &[u8]) -> KernelResponse {
            let mut inner = self.inner.lock().unwrap_or_else(|p| p.into_inner());
            inner.submission_count += 1;
            if inner.record_submissions {
                inner.recorded.push(signed_action_bytes.to_vec());
            }
            // The configured response sequence (cycling; empty means
            // "always Ok").  The mock decides nothing else: budget
            // admission is the Lean kernel's alone (PersistentKernel).
            if inner.responses.is_empty() {
                KernelResponse::with_reason(Verdict::Ok, inner.submission_count.to_string())
            } else {
                let response_count = inner.responses.len();
                let idx = inner.next_response % response_count;
                let response = inner.responses[idx].clone();
                inner.next_response = inner.next_response.wrapping_add(1);
                response
            }
        }

        fn identifier(&self) -> &'static str {
            "knomosis-host-mock/v1"
        }
    }

    #[cfg(test)]
    mod tests {
        use super::MockKernel;
        use crate::kernel::Kernel;
        use crate::verdict::{Verdict, VerdictResponse};

        /// Default mock returns `Ok` for every submission.
        #[test]
        fn default_always_ok() {
            let k = MockKernel::new();
            let r1 = k.submit(b"first");
            let r2 = k.submit(b"second");
            assert_eq!(r1.verdict, Verdict::Ok);
            assert_eq!(r2.verdict, Verdict::Ok);
            assert_eq!(k.len(), 2);
        }

        /// Mock records every submission in arrival order.
        #[test]
        fn records_in_order() {
            let k = MockKernel::new().with_recording();
            k.submit(b"a");
            k.submit(b"b");
            k.submit(b"c");
            assert_eq!(
                k.recorded(),
                vec![b"a".to_vec(), b"b".to_vec(), b"c".to_vec()]
            );
        }

        /// Recording is OFF by default: a long-running `--mock`
        /// server must not retain every payload it has ever seen.
        /// The submission count stays accurate regardless.
        #[test]
        fn recording_is_off_by_default_but_the_count_is_not() {
            let k = MockKernel::new();
            assert!(k.is_empty());
            k.submit(b"a");
            k.submit(b"b");
            assert_eq!(k.len(), 2);
            assert!(!k.is_empty());
        }

        /// `recorded()` promises completeness, so with recording off it
        /// panics rather than returning a truthful-looking empty vec.
        #[test]
        #[should_panic(expected = "requires MockKernel::with_recording")]
        fn recorded_without_opt_in_panics_rather_than_lying() {
            let k = MockKernel::new();
            k.submit(b"a");
            let _ = k.recorded();
        }

        /// Response sequence cycles when exhausted.
        #[test]
        fn responses_cycle() {
            let k = MockKernel::new();
            k.set_responses(vec![
                VerdictResponse::from_verdict(Verdict::NotAdmissible),
                VerdictResponse::from_verdict(Verdict::Ok),
            ]);
            let r1 = k.submit(b"a");
            let r2 = k.submit(b"b");
            let r3 = k.submit(b"c"); // wraps
            let r4 = k.submit(b"d");
            assert_eq!(r1.verdict, Verdict::NotAdmissible);
            assert_eq!(r2.verdict, Verdict::Ok);
            assert_eq!(r3.verdict, Verdict::NotAdmissible);
            assert_eq!(r4.verdict, Verdict::Ok);
        }

        /// Reasons survive through `submit` → response.
        #[test]
        fn reason_survives() {
            let k = MockKernel::new();
            k.set_responses(vec![VerdictResponse::with_reason(
                Verdict::NotAdmissible,
                "nonce mismatch",
            )]);
            let r = k.submit(b"x");
            assert_eq!(r.verdict, Verdict::NotAdmissible);
            assert_eq!(r.reason, "nonce mismatch");
        }

        /// Setting an empty response Vec reverts to default Ok
        /// behaviour.
        #[test]
        fn empty_responses_reverts_to_ok() {
            let k = MockKernel::new();
            k.set_responses(vec![VerdictResponse::from_verdict(Verdict::Busy)]);
            assert_eq!(k.submit(b"x").verdict, Verdict::Busy);
            k.set_responses(vec![]);
            assert_eq!(k.submit(b"y").verdict, Verdict::Ok);
        }

        /// `is_empty` flips after a single submission.
        #[test]
        fn is_empty_flips() {
            let k = MockKernel::new();
            assert!(k.is_empty());
            k.submit(b"x");
            assert!(!k.is_empty());
        }

        /// Identifier is the documented v1 string.
        #[test]
        fn identifier_constant() {
            let k = MockKernel::new();
            assert_eq!(k.identifier(), "knomosis-host-mock/v1");
        }

        /// MockKernel is `Send + Sync` for the worker thread.
        #[test]
        fn is_send_sync() {
            fn assert_send_sync<T: Send + Sync>() {}
            assert_send_sync::<MockKernel>();
        }

        /// Records preserve raw bytes (including zero bytes and
        /// non-UTF-8 sequences).
        #[test]
        fn raw_bytes_preserved() {
            let k = MockKernel::new().with_recording();
            let payload = vec![0x00u8, 0xff, 0xaa, 0x55, 0xc3, 0x28]; // includes invalid UTF-8
            k.submit(&payload);
            assert_eq!(k.recorded()[0], payload);
        }
    }
}

pub mod persistent;

#[cfg(test)]
mod tests {
    use super::{Kernel, KernelResponse};

    /// The trait is object-safe (we use `Box<dyn Kernel>`).
    #[test]
    fn kernel_trait_is_object_safe() {
        struct Stub;
        impl Kernel for Stub {
            fn submit(&self, _: &[u8]) -> KernelResponse {
                KernelResponse::from_verdict(crate::verdict::Verdict::Ok)
            }
            fn identifier(&self) -> &'static str {
                "stub"
            }
        }
        // If trait isn't object-safe this fails to compile.
        let _k: Box<dyn Kernel> = Box::new(Stub);
    }
}
