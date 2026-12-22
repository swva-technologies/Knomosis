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
//!     a [`KernelResponse`]; the kernel also declares its
//!     `ok_admission_stage` so callers know what `Verdict::Ok`
//!     means under this deployment.
//!   * [`SubscribableKernel`] — an optional extension trait for
//!     kernels that emit per-action stage transitions
//!     asynchronously (consensus kernels, observer-aware
//!     kernels).  Returns a [`Subscription`] carrying the current
//!     stage plus a receiver of future monotonic stage
//!     transitions.
//!   * [`mock::MockKernel`] — a configurable in-memory kernel for
//!     tests and dev mode.  Records every submission; returns
//!     verdicts from a configurable sequence (defaults to `Ok`).
//!     Declares `Finalized` (centralized synchronous semantics).
//!   * [`persistent::PersistentKernel`] — the Lean kernel: one
//!     long-lived `knomosis serve` process, restarted when it fails.
//!     Declares `Finalized`.
//!
//! ## Why the abstraction
//!
//! The host's network surface is independently testable: the
//! `MockKernel` lets integration tests exercise the full TCP /
//! Unix socket / TLS / queueing paths without a Lean toolchain in
//! the test environment.  The `PersistentKernel` is the production
//! wiring; it can be swapped for a future async-IPC kernel without
//! touching the network layer.
//!
//! ## Forward compatibility with decentralized sequencing
//!
//! The trait split (`Kernel` + `SubscribableKernel`) is designed
//! so a future `ConsensusKernel` — fronting a sequencer set that
//! commits ordering via consensus and finalizes via L1 — slots in
//! without disrupting existing kernels.  Such a kernel would:
//!
//!   1. Implement `Kernel::submit` synchronously, returning
//!      `Verdict::Ok` once consensus has committed (or
//!      `Verdict::Busy` if consensus is still in flight at the
//!      configured timeout).
//!   2. Override `Kernel::ok_admission_stage` to return
//!      `Sequenced` (or `LocallyAdmitted` for an even-eagerer
//!      kernel that returns `Ok` before consensus completes).
//!   3. Implement `SubscribableKernel::subscribe` so clients
//!      (via the future RH-D event-subscription protocol) can
//!      track the action through later stages — most notably
//!      the `Sequenced → Finalized` transition that follows L1
//!      finalization minutes after consensus.
//!
//! The wire format the host speaks to clients does NOT change
//! across this transition; only the kernel-API surface grows.

use crate::admission::{AdmissionReceipt, AdmissionStage};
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
///
/// ## Stage commitment via `ok_admission_stage`
///
/// Every kernel declares which [`AdmissionStage`] its `Verdict::Ok`
/// response corresponds to.  Centralized kernels (the current
/// `MockKernel` and `PersistentKernel`) declare `Finalized` because
/// synchronous admission collapses every stage: by the time the
/// kernel returns `Ok`, the local log is canonical.  Future
/// consensus-aware kernels declare a weaker stage (typically
/// `Sequenced` for a kernel that waits for consensus, or
/// `LocallyAdmitted` for one that does not).
///
/// This method is **invariant** for a given kernel instance — it
/// reflects the kernel's design, not per-request data.  Clients
/// can query it once at handshake time (RH-D will document the
/// `getInfo` preamble); operators see it in the host's startup
/// log line.
pub trait Kernel: Send + Sync {
    /// Submit one CBE-encoded `SignedAction`.  Returns the
    /// resulting verdict + optional human-readable reason.
    ///
    /// Implementations must not panic on any input; malformed
    /// CBE bytes should produce `Verdict::ParseError` rather than
    /// a Rust panic.
    fn submit(&self, signed_action_bytes: &[u8]) -> KernelResponse;

    /// A diagnostic identifier the host emits at startup (the
    /// equivalent of `knomosis-l1-ingest::INGEST_IDENTIFIER`).  Used
    /// for operator visibility — e.g. `"mock/v1"` or
    /// `"knomosis-host-persistent/v1"`.
    fn identifier(&self) -> &str;

    /// Admission stage corresponding to this kernel's
    /// `Verdict::Ok` response byte.
    ///
    /// **Default**: [`AdmissionStage::Finalized`].  This is the
    /// strongest claim and is correct for any kernel where
    /// synchronous admission is canonical (centralized
    /// deployments, including the present `MockKernel` and
    /// `PersistentKernel`).
    ///
    /// Consensus-aware kernels OVERRIDE this to return a weaker
    /// stage (`Sequenced` or `LocallyAdmitted`) so clients know
    /// that further stage transitions may follow asynchronously.
    /// They also (typically) implement [`SubscribableKernel`] so
    /// clients can watch for those transitions.
    fn ok_admission_stage(&self) -> AdmissionStage {
        AdmissionStage::Finalized
    }
}

/// A subscription handle returned by [`SubscribableKernel::subscribe`].
///
/// Carries the **current** stage (the latest known stage at
/// subscription time) plus a `Receiver` that emits **future**
/// stage transitions in strict-increasing order.  The receiver
/// closes (sender dropped) when the action reaches a terminal
/// stage (typically `Finalized`) or when the kernel determines no
/// further transitions are possible.  Once closed,
/// `events.try_recv()` returns `Err(TryRecvError::Disconnected)`
/// after any still-buffered events are drained.
///
/// The split between `current` and `events` avoids a race: a
/// caller that subscribes after the action has already progressed
/// to `Sequenced` is told the current stage atomically with
/// obtaining the receiver, so no transition is silently missed.
///
/// ## Monotonicity contract
///
/// For any subscription `s`, the sequence of stages observed via
/// `s` is `current` followed by the events emitted on
/// `s.events`.  This sequence MUST be **strictly increasing**
/// (each event stage `> current` at subscribe time; each
/// subsequent event `>` the previous).  The trait's
/// implementations MUST guarantee this; subscribers can rely on
/// it (e.g., they can `assert!(prev < next)` rather than
/// `assert!(prev <= next)`).
///
/// ## Implementation requirements — the "atomic snapshot" rule
///
/// To honour strict-increasing monotonicity in the presence of
/// concurrent stage-advance, implementations of
/// `SubscribableKernel::subscribe` MUST satisfy the **atomic
/// snapshot rule**:
///
/// > Under whatever synchronization primitive guards the action's
/// > internal `current_stage` field, `subscribe` must read
/// > `current_stage` AND drain any channel-buffered events
/// > already `≤ current_stage` while holding that primitive.
///
/// In practice this means the canonical implementation holds a
/// single `Mutex` (or equivalent) across BOTH operations that
/// advance an action's stage:
///
///   1. `slot.current_stage = next_stage;`
///   2. `slot.tx.send(next_stage).unwrap();`
///
/// AND across both operations in `subscribe`:
///
///   1. let snapshot = `slot.current_stage`;
///   2. let receiver = `slot.tx.subscribe()` (or equivalent);
///
/// Holding the mutex across both pairs guarantees that the
/// snapshot read by `subscribe` is consistent with the channel's
/// buffered contents: any event already-sent at the moment of
/// snapshot is reflected in the snapshot (so it won't be
/// re-emitted); any event sent after the snapshot is strictly
/// greater than the snapshot (so it can be safely emitted).
///
/// A naive implementation that bumps `current_stage` and `send`s
/// the channel WITHOUT holding the mutex across both can lead to
/// the subscriber observing duplicate stages (e.g., `current =
/// Sequenced` followed by `events.recv() = Sequenced` again).
/// This violates strict-increasing monotonicity and is a
/// correctness bug.
///
/// ## Consumption discipline
///
/// `std::sync::mpsc::Receiver` has no non-destructive peek API,
/// so this struct deliberately does NOT provide an `is_closed`
/// helper: any such helper would either consume a buffered event
/// or fail to distinguish "alive with pending event" from "dead
/// with pending event."  Callers should use `events.recv`,
/// `events.recv_timeout`, or `events.try_recv` directly and
/// handle the three `TryRecvError` cases explicitly.
pub struct Subscription {
    /// Latest stage known to the kernel at the moment
    /// `subscribe` returned.
    pub current: AdmissionStage,
    /// Receiver of future stage transitions.  Each emitted stage
    /// is strictly greater than the previous (`current` for the
    /// first emission, the previous emission otherwise).  See the
    /// struct-level "atomic snapshot" rule for the implementation
    /// constraint that makes this guarantee sound.
    pub events: std::sync::mpsc::Receiver<AdmissionStage>,
}

/// Optional extension trait for kernels that emit per-action
/// stage transitions asynchronously.
///
/// Implementing this trait is **not required** for inclusion in
/// knomosis-host: the worker dispatches via `Kernel::submit` and
/// uses the trait's response for the wire byte.  Implement
/// `SubscribableKernel` only if the kernel has stage transitions
/// to emit beyond `ok_admission_stage()` — typically a consensus
/// kernel awaiting L1 finalization, or a kernel that surfaces
/// later events via an observer.
///
/// Future RH-D (`knomosis-event-subscribe`) integration will fan
/// subscriptions out to clients via a separate wire-format
/// protocol.  Until then, `SubscribableKernel` is the
/// design-stable seam that lets that work proceed without
/// breaking the existing `Kernel` trait.
///
/// ## Action identifiers
///
/// Subscription is keyed by an opaque kernel-defined `action_id`
/// — typically the bytes carried in
/// [`AdmissionReceipt::action_id`] for the corresponding
/// submission.  Kernels that don't issue ids cannot meaningfully
/// implement this trait.
pub trait SubscribableKernel: Kernel {
    /// Subscribe to admission-stage transitions for the action
    /// identified by `action_id`.  Returns `Some(Subscription)`
    /// if the kernel knows about the action; `None` if not.
    ///
    /// The returned subscription's `current` stage MUST be
    /// `>= self.ok_admission_stage()` for any action this kernel
    /// has previously admitted (returned `Verdict::Ok` for) — the
    /// stage ladder is monotonic across the kernel's lifetime
    /// for any given action.
    fn subscribe(&self, action_id: &[u8]) -> Option<Subscription>;

    /// Generate a stable identifier for the supplied
    /// CBE-encoded signed action.  Returned as part of the
    /// receipt in [`receipt_for`].
    ///
    /// Default uses a tag-free placeholder; real kernels should
    /// override (typically keccak-256 of the signed-action
    /// bytes, matching the L1 contract conventions).
    fn action_id_for(&self, signed_action_bytes: &[u8]) -> Vec<u8> {
        // Default: empty byte string.  Indicates "no subscription
        // possible" to downstream callers.
        let _ = signed_action_bytes;
        Vec::new()
    }

    /// Build an [`AdmissionReceipt`] for an action that just
    /// reached the kernel's `ok_admission_stage`.  Convenience
    /// helper for kernels that always return Ok at a fixed
    /// stage; consensus kernels with variable per-action
    /// staging override this.
    fn receipt_for(&self, signed_action_bytes: &[u8]) -> AdmissionReceipt {
        AdmissionReceipt::with_id(
            self.ok_admission_stage(),
            self.action_id_for(signed_action_bytes),
        )
    }
}

/// In-memory mock kernel for tests and dev mode.
pub mod mock {
    use std::sync::Mutex;

    use crate::admission::AdmissionStage;
    use crate::verdict::Verdict;

    use super::{Kernel, KernelResponse};

    /// A configurable in-memory kernel.  Records every submission
    /// and returns verdicts from a configurable response sequence.
    ///
    /// Default behaviour: returns `Verdict::Ok` for every
    /// submission.  Tests configure custom response sequences via
    /// [`MockKernel::set_responses`].
    ///
    /// Declares [`AdmissionStage::Finalized`] for `Verdict::Ok` by
    /// default (matching `PersistentKernel`'s centralized semantics).
    /// Tests targeting consensus-style flows can override via
    /// [`MockKernel::set_ok_stage`].
    #[derive(Debug)]
    pub struct MockKernel {
        inner: Mutex<MockInner>,
    }

    impl Default for MockKernel {
        fn default() -> Self {
            Self {
                inner: Mutex::new(MockInner::default()),
            }
        }
    }

    /// The mock kernel's mutable interior.
    #[derive(Debug)]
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
        /// Stage corresponding to `Verdict::Ok` for this mock.
        /// Defaults to `Finalized` (centralized semantics).
        ok_stage: AdmissionStage,
    }

    impl Default for MockInner {
        fn default() -> Self {
            Self {
                recorded: Vec::new(),
                record_submissions: false,
                submission_count: 0,
                responses: Vec::new(),
                next_response: 0,
                ok_stage: AdmissionStage::Finalized,
            }
        }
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

        /// Override the admission stage this mock reports for
        /// `Verdict::Ok`.  Default is
        /// [`AdmissionStage::Finalized`]; tests targeting
        /// consensus-style staging set `Sequenced` or
        /// `LocallyAdmitted` to verify downstream code handles
        /// weaker-stage claims correctly.
        ///
        /// This method affects only the value reported by
        /// [`Kernel::ok_admission_stage`]; the wire byte returned
        /// by `submit` is unchanged.
        pub fn set_ok_stage(&self, stage: AdmissionStage) {
            let mut inner = self.inner.lock().unwrap_or_else(|p| p.into_inner());
            inner.ok_stage = stage;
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
                KernelResponse::from_verdict(Verdict::Ok)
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

        fn ok_admission_stage(&self) -> AdmissionStage {
            self.inner
                .lock()
                .map_or(AdmissionStage::Finalized, |i| i.ok_stage)
        }
    }

    #[cfg(test)]
    mod tests {
        use super::MockKernel;
        use crate::admission::AdmissionStage;
        use crate::kernel::Kernel;
        use crate::verdict::{Verdict, VerdictResponse};

        /// Default mock declares `Finalized` (centralized
        /// synchronous semantics).
        #[test]
        fn default_ok_stage_is_finalized() {
            let k = MockKernel::new();
            assert_eq!(k.ok_admission_stage(), AdmissionStage::Finalized);
        }

        /// `set_ok_stage` overrides the reported stage.
        #[test]
        fn set_ok_stage_overrides() {
            let k = MockKernel::new();
            k.set_ok_stage(AdmissionStage::Sequenced);
            assert_eq!(k.ok_admission_stage(), AdmissionStage::Sequenced);
            k.set_ok_stage(AdmissionStage::LocallyAdmitted);
            assert_eq!(k.ok_admission_stage(), AdmissionStage::LocallyAdmitted);
            k.set_ok_stage(AdmissionStage::Finalized);
            assert_eq!(k.ok_admission_stage(), AdmissionStage::Finalized);
        }

        /// Setting `ok_stage` does NOT change the wire-format
        /// verdict byte.  This is the invariant the trait
        /// promises: wire format is independent of stage
        /// commitment.
        #[test]
        fn set_ok_stage_doesnt_change_wire_verdict() {
            let k = MockKernel::new();
            k.set_ok_stage(AdmissionStage::LocallyAdmitted);
            let r = k.submit(b"x");
            assert_eq!(r.verdict, Verdict::Ok);
            assert_eq!(r.verdict.to_byte(), 0);
        }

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
    use super::{Kernel, KernelResponse, SubscribableKernel, Subscription};
    use crate::admission::{AdmissionReceipt, AdmissionStage};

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

    /// Default `ok_admission_stage` on a stub kernel is
    /// `Finalized` — the conservative default for centralized
    /// synchronous kernels.
    #[test]
    fn default_ok_stage_is_finalized() {
        struct Stub;
        impl Kernel for Stub {
            fn submit(&self, _: &[u8]) -> KernelResponse {
                KernelResponse::from_verdict(crate::verdict::Verdict::Ok)
            }
            fn identifier(&self) -> &'static str {
                "stub"
            }
        }
        let k = Stub;
        assert_eq!(k.ok_admission_stage(), AdmissionStage::Finalized);
    }

    /// `SubscribableKernel` is `?Sized`-compatible — usable as a
    /// trait object via `Box<dyn SubscribableKernel>`.
    #[test]
    fn subscribable_kernel_is_object_safe() {
        struct Stub;
        impl Kernel for Stub {
            fn submit(&self, _: &[u8]) -> KernelResponse {
                KernelResponse::from_verdict(crate::verdict::Verdict::Ok)
            }
            fn identifier(&self) -> &'static str {
                "stub"
            }
        }
        impl SubscribableKernel for Stub {
            fn subscribe(&self, _: &[u8]) -> Option<Subscription> {
                None
            }
        }
        let _k: Box<dyn SubscribableKernel> = Box::new(Stub);
    }

    /// Default `SubscribableKernel::action_id_for` returns empty
    /// bytes (the "no subscription" signal).
    #[test]
    fn default_action_id_is_empty() {
        struct Stub;
        impl Kernel for Stub {
            fn submit(&self, _: &[u8]) -> KernelResponse {
                KernelResponse::from_verdict(crate::verdict::Verdict::Ok)
            }
            fn identifier(&self) -> &'static str {
                "stub"
            }
        }
        impl SubscribableKernel for Stub {
            fn subscribe(&self, _: &[u8]) -> Option<Subscription> {
                None
            }
        }
        let k = Stub;
        assert!(k.action_id_for(b"x").is_empty());
    }

    /// Default `SubscribableKernel::receipt_for` produces a
    /// receipt at the kernel's declared `ok_admission_stage`
    /// with the kernel's `action_id_for` bytes.
    #[test]
    fn default_receipt_matches_ok_stage_and_action_id() {
        struct Stub;
        impl Kernel for Stub {
            fn submit(&self, _: &[u8]) -> KernelResponse {
                KernelResponse::from_verdict(crate::verdict::Verdict::Ok)
            }
            fn identifier(&self) -> &'static str {
                "stub"
            }
            fn ok_admission_stage(&self) -> AdmissionStage {
                AdmissionStage::Sequenced
            }
        }
        impl SubscribableKernel for Stub {
            fn subscribe(&self, _: &[u8]) -> Option<Subscription> {
                None
            }
            fn action_id_for(&self, bytes: &[u8]) -> Vec<u8> {
                bytes.to_vec()
            }
        }
        let k = Stub;
        let receipt = k.receipt_for(b"hello");
        assert_eq!(receipt.stage, AdmissionStage::Sequenced);
        assert_eq!(receipt.action_id, b"hello".to_vec());
    }

    /// Subscription event-stream semantics: caller observes
    /// stages via `try_recv`/`recv_timeout` exhaustively until
    /// `TryRecvError::Disconnected` indicates the kernel has
    /// concluded the action.  This test exercises the three
    /// `TryRecvError` arms explicitly.
    #[test]
    fn subscription_try_recv_arm_semantics() {
        use std::sync::mpsc::{channel, TryRecvError};
        let (tx, rx) = channel::<AdmissionStage>();
        let sub = Subscription {
            current: AdmissionStage::LocallyAdmitted,
            events: rx,
        };
        // Empty + sender alive → Empty arm.
        assert!(matches!(sub.events.try_recv(), Err(TryRecvError::Empty)));
        // Send one event; try_recv yields it.
        tx.send(AdmissionStage::Sequenced).unwrap();
        assert_eq!(sub.events.try_recv().unwrap(), AdmissionStage::Sequenced);
        // After draining the pending event, still Empty.
        assert!(matches!(sub.events.try_recv(), Err(TryRecvError::Empty)));
        // Drop the sender; try_recv now reports Disconnected.
        drop(tx);
        assert!(matches!(
            sub.events.try_recv(),
            Err(TryRecvError::Disconnected)
        ));
    }

    /// Sender-drop ordering with buffered events: try_recv
    /// drains buffered events FIRST, then reports
    /// `Disconnected` once empty.  This is the std::sync::mpsc
    /// contract; callers writing drain loops can rely on it.
    #[test]
    fn subscription_drains_before_reporting_disconnected() {
        use std::sync::mpsc::{channel, TryRecvError};
        let (tx, rx) = channel::<AdmissionStage>();
        tx.send(AdmissionStage::Sequenced).unwrap();
        tx.send(AdmissionStage::Finalized).unwrap();
        drop(tx);
        let sub = Subscription {
            current: AdmissionStage::LocallyAdmitted,
            events: rx,
        };
        assert_eq!(sub.events.try_recv().unwrap(), AdmissionStage::Sequenced);
        assert_eq!(sub.events.try_recv().unwrap(), AdmissionStage::Finalized);
        assert!(matches!(
            sub.events.try_recv(),
            Err(TryRecvError::Disconnected)
        ));
    }

    /// **Worked example**: a `StagingKernel` test fixture that
    /// emits a `LocallyAdmitted → Sequenced → Finalized` chain
    /// for every submitted action, demonstrating the canonical
    /// staging flow a future `ConsensusKernel` would follow.
    ///
    /// The fixture follows the [`Subscription`] atomic-snapshot
    /// rule: a single `Mutex` guards each action slot, and BOTH
    /// the driver-side advance (`current = X; tx.send(X)`) AND
    /// the subscriber-side snapshot (`let cur = current; let rx
    /// = tx_clone_or_take`) are performed while holding it.
    /// This eliminates the duplicate-event race the audit flagged
    /// in finding #8.
    ///
    /// **Strict-monotonicity check.**  The subscriber asserts
    /// `prev < next` (strict) rather than `prev <= next`,
    /// witnessing that the trait's contract holds for this
    /// implementation.
    #[test]
    fn staging_kernel_emits_strictly_monotonic_chain() {
        use std::collections::HashMap;
        use std::sync::mpsc::{channel, Receiver, Sender};
        use std::sync::Mutex;
        use std::time::Duration;

        /// Per-action state.  The single `Mutex<ActionSlot>`
        /// guarding it is the synchronisation primitive whose
        /// scope satisfies the atomic-snapshot rule.
        struct ActionSlot {
            current: AdmissionStage,
            tx: Sender<AdmissionStage>,
            /// Single-subscriber fixture: the receiver moves into
            /// the first `Subscription`; subsequent `subscribe`
            /// calls return None.
            rx: Option<Receiver<AdmissionStage>>,
        }

        struct StagingKernel {
            actions: Mutex<HashMap<Vec<u8>, ActionSlot>>,
        }

        impl StagingKernel {
            /// Canonical driver: advances an action's stage AND
            /// emits the corresponding event while holding the
            /// slot's mutex.  This is the pattern the contract
            /// requires of production implementations.
            fn advance(&self, action_id: &[u8], next: AdmissionStage) {
                let mut guard = self.actions.lock().unwrap();
                let slot = guard.get_mut(action_id).expect("known action");
                assert!(
                    next > slot.current,
                    "advance must be strictly increasing: {:?} -> {:?}",
                    slot.current,
                    next
                );
                slot.current = next;
                slot.tx.send(next).expect("subscriber alive");
            }
        }

        impl Kernel for StagingKernel {
            fn submit(&self, bytes: &[u8]) -> KernelResponse {
                let action_id = bytes.to_vec();
                let (tx, rx) = channel();
                self.actions.lock().unwrap().insert(
                    action_id,
                    ActionSlot {
                        current: AdmissionStage::LocallyAdmitted,
                        tx,
                        rx: Some(rx),
                    },
                );
                KernelResponse::from_verdict(crate::verdict::Verdict::Ok)
            }
            fn identifier(&self) -> &'static str {
                "staging/v1"
            }
            fn ok_admission_stage(&self) -> AdmissionStage {
                AdmissionStage::LocallyAdmitted
            }
        }

        impl SubscribableKernel for StagingKernel {
            fn subscribe(&self, action_id: &[u8]) -> Option<Subscription> {
                // Hold the mutex across BOTH the snapshot of
                // `current` and the take of `rx`.  Any concurrent
                // `advance()` is blocked on the same mutex, so
                // the snapshot is consistent: events buffered
                // before this point are all `≤ current`; events
                // sent after will be `> current`.
                let mut guard = self.actions.lock().unwrap();
                let slot = guard.get_mut(action_id)?;
                let rx = slot.rx.take()?;
                Some(Subscription {
                    current: slot.current,
                    events: rx,
                })
            }
            fn action_id_for(&self, bytes: &[u8]) -> Vec<u8> {
                bytes.to_vec()
            }
        }

        let kernel = StagingKernel {
            actions: Mutex::new(HashMap::new()),
        };
        let r = kernel.submit(b"action-1");
        assert_eq!(r.verdict, crate::verdict::Verdict::Ok);
        assert_eq!(kernel.ok_admission_stage(), AdmissionStage::LocallyAdmitted);

        let sub = kernel.subscribe(b"action-1").expect("subscription");
        assert_eq!(sub.current, AdmissionStage::LocallyAdmitted);

        // Drive subsequent stages via the canonical advance() helper.
        kernel.advance(b"action-1", AdmissionStage::Sequenced);
        kernel.advance(b"action-1", AdmissionStage::Finalized);

        // Observe.  STRICT monotonicity (each event > previous).
        let mut prev = sub.current;
        let mut observed = vec![prev];
        while let Ok(s) = sub.events.recv_timeout(Duration::from_millis(50)) {
            assert!(prev < s, "strict monotonicity violated: {prev:?} -> {s:?}");
            observed.push(s);
            prev = s;
        }
        assert_eq!(
            observed,
            vec![
                AdmissionStage::LocallyAdmitted,
                AdmissionStage::Sequenced,
                AdmissionStage::Finalized,
            ]
        );

        // Second subscribe returns None (receiver claimed).
        assert!(kernel.subscribe(b"action-1").is_none());

        // Unknown action returns None.
        assert!(kernel.subscribe(b"never-submitted").is_none());

        // `receipt_for` builds a stage receipt with the kernel's
        // declared stage + the test-defined action_id.
        let receipt = kernel.receipt_for(b"action-2");
        assert_eq!(receipt.stage, AdmissionStage::LocallyAdmitted);
        assert_eq!(receipt.action_id, b"action-2".to_vec());

        // `AdmissionReceipt::finalized` is the canonical
        // centralized-kernel constructor.
        let centralized = AdmissionReceipt::finalized();
        assert_eq!(centralized.stage, AdmissionStage::Finalized);
    }

    /// AR-RHC-audit-2 #8 / audit-3 #1: subscribe-during-advance
    /// race.  This test demonstrates that a correctly-implemented
    /// `SubscribableKernel` satisfies strict-increasing
    /// monotonicity under BOTH possible race orderings:
    ///
    ///   1. **subscribe-before-advance**: subscriber registers
    ///      before any advance() runs.  Observes
    ///      `[LocallyAdmitted, Sequenced, Finalized]`.
    ///   2. **subscribe-after-advance**: subscriber registers
    ///      AFTER the advancer has driven the action all the way
    ///      to Finalized.  Observes `[Finalized]` ONLY — the
    ///      buffered `Sequenced` event was drained inside
    ///      `subscribe()` (because it's ≤ current=Finalized).
    ///
    /// The fixture's `subscribe()` follows the canonical
    /// "atomic snapshot rule" by draining the channel under the
    /// mutex AFTER reading `current`: every buffered event is ≤
    /// current (since the advance held the same mutex), so
    /// discarding them all leaves the channel empty.  Future
    /// advances send strictly-greater events, satisfying the
    /// strict-increasing contract.
    ///
    /// Without the drain, the subscribe-after-advance scenario
    /// would observe `[Finalized, Sequenced, Finalized]` —
    /// strict-monotonicity violation.  Audit-3 #1 found this
    /// bug in the original fixture.
    #[test]
    fn subscribe_during_advance_no_duplicate_events() {
        use std::collections::HashMap;
        use std::sync::mpsc::{channel, Receiver, Sender};
        use std::sync::Mutex;
        use std::time::Duration;

        struct ActionSlot {
            current: AdmissionStage,
            tx: Sender<AdmissionStage>,
            rx: Option<Receiver<AdmissionStage>>,
        }
        struct StagingKernel {
            actions: Mutex<HashMap<Vec<u8>, ActionSlot>>,
        }
        impl StagingKernel {
            fn advance(&self, action_id: &[u8], next: AdmissionStage) {
                let mut guard = self.actions.lock().unwrap();
                let slot = guard.get_mut(action_id).expect("known action");
                if next > slot.current {
                    slot.current = next;
                    let _ = slot.tx.send(next);
                }
            }
        }
        impl Kernel for StagingKernel {
            fn submit(&self, bytes: &[u8]) -> KernelResponse {
                let (tx, rx) = channel();
                self.actions.lock().unwrap().insert(
                    bytes.to_vec(),
                    ActionSlot {
                        current: AdmissionStage::LocallyAdmitted,
                        tx,
                        rx: Some(rx),
                    },
                );
                KernelResponse::from_verdict(crate::verdict::Verdict::Ok)
            }
            fn identifier(&self) -> &'static str {
                "racy-stage/v1"
            }
            fn ok_admission_stage(&self) -> AdmissionStage {
                AdmissionStage::LocallyAdmitted
            }
        }
        impl SubscribableKernel for StagingKernel {
            fn subscribe(&self, action_id: &[u8]) -> Option<Subscription> {
                // Hold the mutex across BOTH:
                //   (a) reading `slot.current`
                //   (b) draining any channel-buffered events ≤
                //       current that were sent before subscribe.
                // Step (b) is the load-bearing fix audit-3 #1
                // identified: without it, a late subscriber would
                // see `current = Finalized` AND a buffered
                // `Sequenced` event still in the channel,
                // violating strict-monotonicity.
                let mut guard = self.actions.lock().unwrap();
                let slot = guard.get_mut(action_id)?;
                let current = slot.current;
                let rx = slot.rx.take()?;
                // Drain buffered events.  Under the mutex, no
                // concurrent advance can send; after this loop
                // returns Empty, the channel is empty.  Every
                // drained event satisfies `event <= current`
                // because advance() is monotonically increasing
                // and updates `current` under this same mutex.
                while rx.try_recv().is_ok() {}
                Some(Subscription {
                    current,
                    events: rx,
                })
            }
        }

        // --- Scenario 1: subscribe-before-advance ---
        let kernel = std::sync::Arc::new(StagingKernel {
            actions: Mutex::new(HashMap::new()),
        });
        kernel.submit(b"a1");
        let sub1 = kernel.subscribe(b"a1").expect("sub1");
        assert_eq!(sub1.current, AdmissionStage::LocallyAdmitted);
        kernel.advance(b"a1", AdmissionStage::Sequenced);
        kernel.advance(b"a1", AdmissionStage::Finalized);

        let mut observed1 = vec![sub1.current];
        while let Ok(s) = sub1.events.recv_timeout(Duration::from_millis(50)) {
            observed1.push(s);
        }
        // STRICT monotonicity: each event > previous.
        for window in observed1.windows(2) {
            assert!(
                window[0] < window[1],
                "scenario 1: duplicate / regressing stage at {observed1:?}"
            );
        }
        assert_eq!(
            observed1,
            vec![
                AdmissionStage::LocallyAdmitted,
                AdmissionStage::Sequenced,
                AdmissionStage::Finalized,
            ],
            "scenario 1: subscribe-before-advance must observe full chain"
        );

        // --- Scenario 2: subscribe-AFTER-advance (the bug case) ---
        kernel.submit(b"a2");
        // Drive the advancer fully BEFORE subscribing.  This is
        // the ordering the original audit-3 test missed.
        kernel.advance(b"a2", AdmissionStage::Sequenced);
        kernel.advance(b"a2", AdmissionStage::Finalized);

        let sub2 = kernel.subscribe(b"a2").expect("sub2");
        // With the drain in subscribe(), buffered Sequenced and
        // Finalized events are discarded under the mutex.
        // Subscriber observes only the snapshot current = Finalized.
        assert_eq!(sub2.current, AdmissionStage::Finalized);
        let mut observed2 = vec![sub2.current];
        while let Ok(s) = sub2.events.recv_timeout(Duration::from_millis(50)) {
            observed2.push(s);
        }
        // STRICT monotonicity: each event > previous (vacuously
        // true if observed2.len() == 1).
        for window in observed2.windows(2) {
            assert!(
                window[0] < window[1],
                "scenario 2: duplicate / regressing stage at {observed2:?}"
            );
        }
        // The observed sequence MUST be exactly [Finalized] —
        // no buffered events leak through.
        assert_eq!(
            observed2,
            vec![AdmissionStage::Finalized],
            "scenario 2: subscribe-after-advance must drain buffered events"
        );

        // --- Scenario 3: concurrent advancer + subscriber ---
        // The previous version of this test had a 5ms sleep in
        // the advancer that always let the subscriber win the
        // race.  We now run both orderings deterministically via
        // scenarios 1 and 2; the concurrent case below confirms
        // strict monotonicity under genuine race conditions
        // without making any timing assumption.
        let kernel_c = std::sync::Arc::clone(&kernel);
        kernel.submit(b"a3");
        let advancer = std::thread::spawn(move || {
            kernel_c.advance(b"a3", AdmissionStage::Sequenced);
            kernel_c.advance(b"a3", AdmissionStage::Finalized);
        });
        let sub3 = kernel.subscribe(b"a3").expect("sub3");
        advancer.join().unwrap();

        let mut observed3 = vec![sub3.current];
        while let Ok(s) = sub3.events.recv_timeout(Duration::from_millis(50)) {
            observed3.push(s);
        }
        // STRICT monotonicity holds regardless of race ordering.
        for window in observed3.windows(2) {
            assert!(
                window[0] < window[1],
                "scenario 3: duplicate / regressing stage at {observed3:?}"
            );
        }
        assert_eq!(
            *observed3.last().unwrap(),
            AdmissionStage::Finalized,
            "scenario 3: subscriber must eventually reach Finalized"
        );
        assert!(
            observed3[0] >= AdmissionStage::LocallyAdmitted,
            "scenario 3: initial stage must be at least LocallyAdmitted"
        );
    }
}
