// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Budget admission decided by the Lean kernel, over the wire.
//!
//! An in-process `knomosis-host` drives the REAL `knomosis` binary
//! (`PersistentKernel`) built with the production secp256k1 verifier.
//! The genesis registry gives the bridge and one user the same test key
//! (`--genesis-key`), and real ECDSA-signed actions go over raw TCP.
//! The user holds no budget, so its first action is refused with the
//! wire-stable `InsufficientBudget` reason, decided by Lean (the host
//! keeps no budgets of its own).  A deposit that buys one unit pays for
//! one action and not for the next.  A signer outside the registry is
//! refused without that reason.
//!
//! The binary path comes from `KNOMOSIS_SECP_BINARY`;
//! `scripts/verify_secp256k1_link.sh` builds it and runs this test.
//! Without the variable the test reports SKIPPED, unless
//! `KNOMOSIS_REQUIRE_SECP_BINARY=1`, which makes a missing binary a
//! failure (the CI lane sets it).

use std::io::{Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use knomosis_host::frame::encode_frame;
use knomosis_host::kernel::persistent::{KernelSettings, PersistentKernel};
use knomosis_host::kernel::Kernel;
use knomosis_host::listener::tcp::TcpListener;
use knomosis_host::server::{Server, ServerConfigBuilder};
use knomosis_kernel_process::KernelCommand;

use knomosis_l1_ingest::action::{Action, Amount};
use knomosis_l1_ingest::address_book::BRIDGE_ACTOR_ID;
use knomosis_l1_ingest::encoding::signing_input;
use knomosis_l1_ingest::key::BridgeActorKey;
use knomosis_l1_ingest::submitter::SignedActionForSubmit;
use knomosis_l1_ingest::translation::UnsignedAction;

/// The registered test signer.
const SIGNER: u64 = 10;
/// A signer the genesis registry does not hold.
const UNREGISTERED: u64 = 11;

/// The secp-linked binary, or `None` (with a SKIPPED line) when absent.
fn secp_binary() -> Option<PathBuf> {
    match std::env::var_os("KNOMOSIS_SECP_BINARY") {
        Some(p) => Some(PathBuf::from(p)),
        None => {
            assert!(
                std::env::var("KNOMOSIS_REQUIRE_SECP_BINARY").as_deref() != Ok("1"),
                "KNOMOSIS_REQUIRE_SECP_BINARY=1 but KNOMOSIS_SECP_BINARY is unset"
            );
            eprintln!("SKIPPED: set KNOMOSIS_SECP_BINARY to a secp256k1-linked knomosis binary");
            None
        }
    }
}

/// The deterministic test key.
fn test_key() -> BridgeActorKey {
    BridgeActorKey::from_private_bytes(&[0x42; 32]).expect("valid scalar")
}

/// Lowercase hex.
fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write as _;
    bytes.iter().fold(String::new(), |mut s, b| {
        let _ = write!(s, "{b:02x}");
        s
    })
}

/// A `freezeResource 0` action: its precondition is `True`, so admission
/// rests on registration, signature, nonce and budget alone.
const FREEZE: Action = Action::FreezeResource { r: 0 };

/// `action` signed by the test key over the Lean signing input (empty
/// deployment id, as the host sends no `--deployment-id` here).
fn signed_action(action: Action, signer: u64, nonce: u128) -> Vec<u8> {
    let input = signing_input(&action, signer, nonce, &[]).expect("signing input");
    let signature = test_key().sign_keccak256(&input).expect("sign");
    SignedActionForSubmit {
        unsigned: UnsignedAction {
            action,
            signer,
            nonce,
        },
        signature,
    }
    .encode()
    .expect("encode")
}

/// Submit one framed request and read `(verdict byte, reason)`.
fn submit(addr: SocketAddr, body: &[u8]) -> (u8, String) {
    let mut stream = TcpStream::connect(addr).expect("connect");
    stream
        .set_read_timeout(Some(Duration::from_mins(1)))
        .expect("timeout");
    stream
        .write_all(&encode_frame(body).expect("frame"))
        .expect("write");
    let mut head = [0u8; 5];
    stream.read_exact(&mut head).expect("response head");
    let len = u32::from_be_bytes([head[1], head[2], head[3], head[4]]) as usize;
    let mut reason = vec![0u8; len];
    stream.read_exact(&mut reason).expect("reason");
    (head[0], String::from_utf8(reason).expect("utf8 reason"))
}

/// Spawn a host over `kernel` on a random TCP port.
fn spawn_host(kernel: PersistentKernel) -> (SocketAddr, Arc<AtomicBool>, JoinHandle<()>) {
    let listener = TcpListener::bind("127.0.0.1:0".parse().unwrap()).unwrap();
    let addr = listener.local_addr().unwrap();
    let cfg = ServerConfigBuilder::new()
        .tcp(listener)
        .build(Box::new(kernel) as Box<dyn Kernel>)
        .unwrap();
    let stop = Arc::new(AtomicBool::new(false));
    let server_stop = Arc::clone(&stop);
    let handle = thread::spawn(move || Server::new(cfg).run(server_stop));
    thread::sleep(Duration::from_millis(100));
    (addr, stop, handle)
}

/// Stop the host and join it within a deadline.
fn join_host(stop: &Arc<AtomicBool>, handle: JoinHandle<()>) {
    stop.store(true, Ordering::Relaxed);
    let deadline = Instant::now() + Duration::from_secs(10);
    while Instant::now() < deadline && !handle.is_finished() {
        thread::sleep(Duration::from_millis(50));
    }
    assert!(handle.is_finished(), "host failed to shut down");
    handle.join().expect("host join");
}

#[test]
fn lean_budget_rejection_over_wire() {
    let Some(binary) = secp_binary() else {
        return;
    };
    let temp = tempfile::tempdir().unwrap();
    let key = hex(&test_key().public_key_compressed());
    let kernel = PersistentKernel::start(
        KernelCommand::new(binary, temp.path().join("log")),
        &KernelSettings {
            genesis_keys: vec![
                format!("{BRIDGE_ACTOR_ID}:{key}"),
                format!("{SIGNER}:{key}"),
            ],
            // The binary links the production verifier but the fallback
            // hash; the test exercises admission, not the hash.
            allow_fallback_crypto: true,
            ..KernelSettings::default()
        },
    )
    .expect("kernel starts");
    let (addr, stop, handle) = spawn_host(kernel);

    // The signer holds no budget yet.
    let (verdict, reason) = submit(addr, &signed_action(FREEZE, SIGNER, 0));
    assert_eq!((verdict, reason.as_str()), (1, "InsufficientBudget"));

    // The bridge, which pays nothing, credits a deposit whose pool
    // amount of one gwei buys one unit.
    let deposit = Action::DepositWithFee {
        recipient: SIGNER,
        user_amount: Amount::from_u64(1),
        pool_amount: Amount::from_u64(1_000_000_000),
        deposit_id: 1,
        seed_amount: Amount::from_u64(0),
    };
    let (verdict, reason) = submit(addr, &signed_action(deposit, BRIDGE_ACTOR_ID, 0));
    assert_eq!((verdict, reason.as_str()), (0, ""), "deposit admitted");

    // The unit pays for one action and not for the next.
    let (verdict, reason) = submit(addr, &signed_action(FREEZE, SIGNER, 0));
    assert_eq!((verdict, reason.as_str()), (0, ""), "first action admitted");
    let (verdict, reason) = submit(addr, &signed_action(FREEZE, SIGNER, 1));
    assert_eq!((verdict, reason.as_str()), (1, "InsufficientBudget"));

    // A signer outside the genesis registry fails admission itself,
    // so it never reaches the budget gate.
    let (verdict, reason) = submit(addr, &signed_action(FREEZE, UNREGISTERED, 0));
    assert_eq!(verdict, 1, "unregistered signer NotAdmissible");
    assert_ne!(reason, "InsufficientBudget");

    join_host(&stop, handle);
}
