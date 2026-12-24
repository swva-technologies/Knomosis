// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `knomosis-kernel-bench` — what the Lean kernel costs, by log length.
//!
//! ```text
//! knomosis-kernel-bench BINARY LOG_LENGTH...
//! ```
//!
//! Drives one `knomosis serve` process of `BINARY`, which must be built
//! with the production hash and verifier (`scripts/verify_release_crypto.sh`
//! shows how): the fallback hash is slower per call and clusters the
//! tree's keys, so its figures say nothing about a deployment.
//!
//! The workload is one deposit to each of [`SENDERS`] accounts, then
//! signed transfers to recipients spread over [`RECIPIENTS`] accounts, so
//! the state grows with the log.  At each given length the tool reports,
//! over [`SAMPLE`] transfers, the time from a request to its answer (the
//! entry is then on disk); the time to answer for the state root of an
//! old index; and the time a new process takes to be ready.

use std::error::Error;
use std::path::Path;
use std::process::{Command, ExitCode};
use std::time::{Duration, Instant};

use knomosis_bench::fixture::actor_private_scalar;
use knomosis_bench::histogram::Histogram;
use knomosis_cli_common::genesis::GenesisKey;
use knomosis_host::kernel::persistent::KernelSettings;
use knomosis_kernel_process::{KernelCommand, KernelProcess, Query, Reply, Status};
use knomosis_l1_ingest::action::{Action, ActorId, Amount};
use knomosis_l1_ingest::encoding::encode_signed_action;
use knomosis_l1_ingest::key::BridgeActorKey;
use knomosis_l1_ingest::typed_action::signing_input;

/// The accounts that sign transfers: actors 1000 to 1099.
const SENDERS: u64 = 100;
/// The first sender's actor id, past the ids the kernel reserves.
const FIRST_SENDER: ActorId = 1000;
/// The accounts that receive them.
const RECIPIENTS: u64 = 1_000_000;
/// Transfers measured at each log length.
const SAMPLE: u64 = 1000;
/// Old state roots asked for at each log length.
const QUERIES: u64 = 32;
/// The bridge actor, which signs the deposits.
const BRIDGE: ActorId = 0;
/// The seed of every key.
const SEED: u64 = 1;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let lengths: Result<Vec<u64>, _> = args.iter().skip(1).map(|a| a.parse()).collect();
    let (Some(binary), Ok(lengths)) = (args.first(), lengths) else {
        eprintln!("usage: knomosis-kernel-bench BINARY LOG_LENGTH...");
        return ExitCode::from(1);
    };
    // Each measurement appends `SAMPLE` entries to the one log.
    let ascending = lengths
        .windows(2)
        .all(|pair| pair[0].saturating_add(SAMPLE) <= pair[1]);
    if !ascending || lengths.first().is_none_or(|first| *first < SENDERS) {
        eprintln!("the log lengths must start at {SENDERS} or more and ascend by {SAMPLE} or more");
        return ExitCode::from(1);
    }
    match run(Path::new(binary), &lengths) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("knomosis-kernel-bench: {e}");
            ExitCode::from(1)
        }
    }
}

/// Grow one log through every length, measuring at each.
fn run(binary: &Path, lengths: &[u64]) -> Result<(), Box<dyn Error>> {
    for check in ["hash-check", "verify-check"] {
        if !Command::new(binary).arg(check).output()?.status.success() {
            return Err(format!("{check} failed: link the production hash and verifier").into());
        }
    }
    let dir = tempfile::tempdir()?;
    let workload = Workload::new()?;
    let mut command = KernelCommand::new(binary, dir.path().join("log"));
    command.flag(workload.settings().flags());
    let mut kernel = KernelProcess::new(command.clone());
    let mut logged = 0;
    println!(
        "| Log entries | Actions per second | p50 | p99 | Slowest | Old state root | Restart |"
    );
    println!("|---|---|---|---|---|---|---|");
    for &length in lengths {
        while logged < length {
            workload.submit(&kernel, logged)?;
            logged += 1;
        }
        let mut latency = Histogram::new();
        let mut total = Duration::ZERO;
        for _ in 0..SAMPLE {
            let took = workload.submit(&kernel, logged)?;
            latency.record(took);
            total += took;
            logged += 1;
        }
        let summary = latency.summarise();
        let old_root = old_state_roots(&kernel, length)?;
        drop(kernel);
        kernel = KernelProcess::new(command.clone());
        let started = Instant::now();
        kernel.start()?;
        println!(
            "| {length} | {:.0} | {:.2?} | {:.2?} | {:.2?} | {old_root:.2?} | {:.2?} |",
            f64::from(u32::try_from(SAMPLE)?) / total.as_secs_f64(),
            summary.p50(),
            summary.p99(),
            summary.max(),
            started.elapsed(),
        );
    }
    Ok(())
}

/// The mean time to answer for a state root, over positions spread
/// through the log.
fn old_state_roots(kernel: &KernelProcess, length: u64) -> Result<Duration, Box<dyn Error>> {
    let started = Instant::now();
    for i in 0..QUERIES {
        let position = spread(i) % length;
        accepted(&kernel.query(Query::StateRoot { position })?)?;
    }
    Ok(started.elapsed() / u32::try_from(QUERIES)?)
}

/// The keys the workload signs with.
struct Workload {
    bridge: BridgeActorKey,
    senders: Vec<BridgeActorKey>,
}

impl Workload {
    fn new() -> Result<Self, Box<dyn Error>> {
        let key = |index| -> Result<BridgeActorKey, Box<dyn Error>> {
            Ok(BridgeActorKey::from_private_bytes(&actor_private_scalar(
                SEED, index,
            )?)?)
        };
        Ok(Self {
            bridge: key(0)?,
            senders: (1..=usize::try_from(SENDERS)?)
                .map(key)
                .collect::<Result<_, _>>()?,
        })
    }

    /// The genesis that registers every key.
    fn settings(&self) -> KernelSettings {
        let entry = |actor: ActorId, key: &BridgeActorKey| GenesisKey {
            actor,
            key: key.public_key_compressed(),
        };
        let senders = (FIRST_SENDER..).zip(&self.senders);
        KernelSettings {
            genesis_keys: std::iter::once(entry(BRIDGE, &self.bridge))
                .chain(senders.map(|(actor, key)| entry(actor, key)))
                .collect(),
            ..KernelSettings::default()
        }
    }

    /// Submit log entry `n` and time the answer.
    fn submit(&self, kernel: &KernelProcess, n: u64) -> Result<Duration, Box<dyn Error>> {
        let turn = n % SENDERS;
        let sender = FIRST_SENDER + turn;
        let (action, signer, key, nonce) = if n < SENDERS {
            // The fee buys more budget than the run can spend: a unit
            // costs a gwei.
            let deposit = Action::DepositWithFee {
                recipient: sender,
                user_amount: Amount::from_u64(1 << 40),
                pool_amount: Amount::from((1u128 << 40) * 1_000_000_000),
                deposit_id: n,
                seed_amount: Amount::ZERO,
            };
            (deposit, BRIDGE, &self.bridge, n)
        } else {
            let transfer = Action::Transfer {
                r: 0,
                sender,
                receiver: FIRST_SENDER + SENDERS + spread(n) % RECIPIENTS,
                amount: Amount::from_u64(1),
            };
            let key = &self.senders[usize::try_from(turn)?];
            (transfer, sender, key, n / SENDERS - 1)
        };
        let signature = key.sign_keccak256(&signing_input(&action, signer, nonce.into(), &[])?)?;
        let wire = encode_signed_action(&action, signer, nonce.into(), &signature)?;
        let started = Instant::now();
        let reply = kernel.submit(&wire)?;
        let took = started.elapsed();
        accepted(&reply)?;
        Ok(took)
    }
}

/// An error unless the kernel said yes.
fn accepted(reply: &Reply) -> Result<(), String> {
    match reply.status {
        Status::Ok => Ok(()),
        status => Err(format!("the kernel answered {status:?}: {}", reply.text)),
    }
}

/// A fixed permutation of the 64-bit integers (Fibonacci hashing), to
/// spread consecutive numbers.
fn spread(n: u64) -> u64 {
    n.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(32)
}
