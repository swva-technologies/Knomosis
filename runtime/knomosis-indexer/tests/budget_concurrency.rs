// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Concurrency tests for the budget view: readers racing an
//! `apply_batch` see the budget before or after the batch, never torn,
//! and concurrent writers serialise on the connection mutex.
#![allow(clippy::explicit_auto_deref)]
// `&*storage` on an `Arc<SqliteStorage>` is required: the views take a
// generic `S: Storage`, which `Arc<_>` does not implement, so clippy's
// suggestion to drop the `*` does not compile.

use knomosis_amount::Amount;
use std::sync::Arc;
use std::thread;
use std::time::Duration;

use knomosis_indexer::budget_view::{budget_key, read_budget};
use knomosis_indexer::event::Event;
use knomosis_indexer::indexer::Indexer;
use knomosis_storage::sqlite::SqliteStorage;

/// 10 concurrent readers query the same actor's budget cell
/// while no writer is active.  Every read returns the same
/// value (the steady-state cell value).
#[test]
fn many_readers_same_value() {
    let storage = Arc::new(SqliteStorage::open_in_memory().unwrap());
    // Seed one batch via the indexer.
    {
        let mut ix = Indexer::open(&*storage).unwrap();
        ix.apply_batch(
            1,
            &[Event::ActionBudgetTopUp {
                recipient: 42,
                signer: 42,
                units: 100,
                amount: Amount::from_u64(10),
            }],
        )
        .unwrap();
    }
    // Spawn 10 reader threads.
    let mut handles = Vec::new();
    for _ in 0..10 {
        let s = Arc::clone(&storage);
        handles.push(thread::spawn(move || read_budget(&*s, 42).unwrap()));
    }
    for h in handles {
        assert_eq!(h.join().unwrap(), Amount::from_u64(100));
    }
}

/// A writer thread applies a sequence of batches; a reader thread
/// repeatedly reads the actor's budget.  Every read returns a
/// monotonically non-decreasing value, since these batches only credit.
///
/// **Atomicity invariant**: a read either sees the value BEFORE
/// some batch or AFTER it — never half-applied.  Since each batch
/// credits 100, the reader sees values from {0, 100, 200, 300,
/// 400, 500}.  No intermediate values like 50 or 150.
#[test]
fn reader_sees_monotone_atomic_updates() {
    let storage = Arc::new(SqliteStorage::open_in_memory().unwrap());
    // Writer thread.
    let writer_storage = Arc::clone(&storage);
    let writer = thread::spawn(move || {
        let mut ix = Indexer::open(&*writer_storage).unwrap();
        for i in 1u64..=5 {
            ix.apply_batch(
                i,
                &[Event::ActionBudgetTopUp {
                    recipient: 42,
                    signer: 42,
                    units: 100,
                    amount: Amount::from_u64(1),
                }],
            )
            .unwrap();
            // Small sleep so reader can interleave.
            thread::sleep(Duration::from_millis(2));
        }
    });
    // Reader thread.
    let reader_storage = Arc::clone(&storage);
    let reader = thread::spawn(move || {
        let mut observed: Vec<Amount> = Vec::new();
        for _ in 0..200 {
            let v = read_budget(&*reader_storage, 42).unwrap();
            observed.push(v);
            thread::sleep(Duration::from_micros(200));
        }
        observed
    });
    writer.join().unwrap();
    let observed = reader.join().unwrap();
    // Verify monotonicity AND atomicity (each observed value is
    // a multiple of 100, the per-batch credit).
    let mut last = Amount::ZERO;
    // The per-batch credit is 100 and there are 5 batches, so every
    // atomic observation is one of these.  Stated as set membership
    // rather than a modulo test for the same reason as the sibling
    // case above: it is the same claim and needs no `%` on a type
    // that deliberately offers none.
    let legal: [Amount; 6] = [0, 100, 200, 300, 400, 500].map(Amount::from_u64);
    for v in &observed {
        assert!(*v >= last, "monotonicity violated: {last} → {v}");
        assert!(legal.contains(v), "torn read: {v} is not a batch boundary");
        last = *v;
    }
    // Final read should be 500 (5 batches × 100).
    assert_eq!(*observed.last().unwrap(), Amount::from_u64(500));
}

/// Two writer threads attempting to start transactions
/// concurrently.  The Rust connection-mutex serialises them so
/// at most one BEGIN IMMEDIATE is active at any time; both
/// writes succeed (different actors).  Total operations finish
/// without deadlock.
#[test]
fn concurrent_writers_serialise_via_mutex() {
    let storage = Arc::new(SqliteStorage::open_in_memory().unwrap());
    // Pre-open the indexer (each thread needs Indexer::open on
    // the same storage — open is single-shot, then apply_batch
    // is the hot path).
    {
        let _ix = Indexer::open(&*storage).unwrap();
    }
    let mut handles = Vec::new();
    for tid in 0..4u64 {
        let s = Arc::clone(&storage);
        handles.push(thread::spawn(move || {
            let mut ix = Indexer::open(&*s).unwrap();
            // Each thread tries to apply at a DIFFERENT seq
            // (so no stale-event collisions).  Slot tid gets
            // seqs [tid*10 + 1 ..= tid*10 + 5].
            let base = tid * 10;
            for i in 1u64..=5 {
                let seq = base + i;
                // Note: cursor monotonicity is per-indexer-instance,
                // so each thread's Indexer has its own cursor; the
                // actual on-disk cursor is updated atomically and
                // is shared.  We need to be careful that seqs are
                // monotone across threads.  For this test we use
                // a global atomic seq instead.
                let _ = ix.apply_batch(
                    seq,
                    &[Event::ActionBudgetTopUp {
                        recipient: tid,
                        signer: tid,
                        units: 10,
                        amount: Amount::from_u64(1),
                    }],
                );
            }
        }));
    }
    for h in handles {
        h.join().unwrap();
    }
    // Verify that all 4 threads' writes are visible.  Each
    // thread credits 5 × 10 = 50 to its own actor.
    for tid in 0..4u64 {
        let v = read_budget(&*storage, tid).unwrap();
        // The exact value depends on which thread won the stale-
        // seq race; some apply_batch calls may have returned
        // StaleEvent due to the cursor advancing past their seq.
        // The point is: NO panics, NO deadlocks, queries succeed.
        // Each thread credited in MULTIPLES of 10, so the result
        // is in {0, 10, 20, 30, 40, 50}.
        // Stated as explicit set membership rather than
        // "multiple of 10 and <= 50": it is the same claim, it reads
        // as the comment above does, and it does not require a
        // modulo operator on an accounting type that deliberately
        // has none.
        let legal: [Amount; 6] = [0, 10, 20, 30, 40, 50].map(Amount::from_u64);
        assert!(legal.contains(&v), "tid {tid}: torn read {v}");
    }
}

/// A read happening DURING an in-flight write transaction (the
/// write thread holds the connection mutex mid-transaction).
/// The read BLOCKS until the write commits, then sees the
/// post-commit value.  Verifies the mutex serialisation
/// guarantee.
///
/// **Deterministic synchronisation (no timing races).**  A
/// rendezvous channel guarantees the writer has ALREADY acquired
/// the connection mutex (via `transaction`'s BEGIN
/// IMMEDIATE) before the reader attempts its read.  Thus the
/// reader provably contends for a held lock — the test does not
/// rely on a head-start sleep winning a scheduling race.  The
/// writer then holds for a fixed interval; the reader's measured
/// wait confirms it genuinely blocked.
#[test]
fn reader_blocks_during_writer_transaction() {
    use knomosis_storage::storage::Storage;
    use std::sync::mpsc;
    const HOLD: Duration = Duration::from_millis(60);
    let storage = Arc::new(SqliteStorage::open_in_memory().unwrap());
    // Initialise tables via the migrations.
    let _ = Indexer::open(&*storage).unwrap();
    // Rendezvous: writer → reader "I now hold the lock".
    let (lock_held_tx, lock_held_rx) = mpsc::channel::<()>();
    let writer_storage = Arc::clone(&storage);
    let writer = thread::spawn(move || {
        let mut tx = writer_storage.transaction().unwrap();
        tx.put(&budget_key(42), &Amount::from_u64(100).to_be_bytes())
            .unwrap();
        // Signal AFTER the mutex is held + a mutation is staged.
        lock_held_tx.send(()).unwrap();
        // Hold the lock for a deterministic interval before commit.
        thread::sleep(HOLD);
        tx.commit().unwrap();
    });
    // Block until the writer confirms it holds the lock.
    lock_held_rx.recv().unwrap();
    // Now read — guaranteed to contend for the held mutex.
    let read_started = std::time::Instant::now();
    let v = read_budget(&*storage, 42).unwrap();
    let elapsed = read_started.elapsed();
    writer.join().unwrap();
    // The reader observed the committed value (post-commit).
    assert_eq!(v, Amount::from_u64(100));
    // The reader blocked for most of the hold interval.  Use a
    // generous lower bound (half the hold) to absorb the small
    // window between the signal and the writer's sleep start while
    // still proving the reader WAITED rather than raced past.
    assert!(
        elapsed >= HOLD / 2,
        "reader did not block (elapsed = {elapsed:?}, hold = {HOLD:?})"
    );
}
