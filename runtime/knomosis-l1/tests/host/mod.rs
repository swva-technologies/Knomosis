// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `knomosis-host` over the production binary, and a client's side of it.
//!
//! The binary's path comes from `KNOMOSIS_PRODUCTION_BINARY`;
//! `scripts/verify_secp256k1_link.sh` builds it and runs this test.  Without
//! the variable the test reports SKIPPED, unless
//! `KNOMOSIS_REQUIRE_PRODUCTION_BINARY=1`, which makes a missing binary a
//! failure (the CI lane sets it).

use std::io::{Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::AtomicBool;
use std::sync::Arc;
use std::time::{Duration, Instant};

use knomosis_action::action::{Action, Limits};
use knomosis_action::encoding::encode_signed_action;
use knomosis_action::key::ActionKey;
use knomosis_action::typed_action::signing_input;
use knomosis_host::frame::encode_frame;
use knomosis_host::kernel::persistent::{KernelSettings, PersistentKernel};
use knomosis_host::l1_socket::L1Socket;
use knomosis_host::listener::tcp::TcpListener;
use knomosis_host::listener::HandlerConfig;
use knomosis_host::peers::{PeerListener, Peers};
use knomosis_host::server::{Server, ServerConfigBuilder};
use knomosis_kernel_process::{KernelCommand, KernelProcess};

/// The first account the inbox gives out.
pub(crate) const ACCOUNT: u64 = 4;

/// The production-linked binary, or `None` (with a SKIPPED line) when absent.
pub(crate) fn production_binary() -> Option<PathBuf> {
    let path = std::env::var_os("KNOMOSIS_PRODUCTION_BINARY").map(PathBuf::from);
    if path.is_none() {
        assert!(
            std::env::var("KNOMOSIS_REQUIRE_PRODUCTION_BINARY").as_deref() != Ok("1"),
            "KNOMOSIS_REQUIRE_PRODUCTION_BINARY=1 but KNOMOSIS_PRODUCTION_BINARY is unset"
        );
        eprintln!("SKIPPED: set KNOMOSIS_PRODUCTION_BINARY to a production-linked knomosis binary");
    }
    path
}

/// A host that runs until the test ends.
pub(crate) struct Node {
    /// Its kernel.
    pub(crate) process: Arc<KernelProcess>,
    /// Where it takes clients' actions.
    pub(crate) clients: SocketAddr,
    /// What it was told about the turns.
    pub(crate) told: Arc<Peers>,
    /// Where it takes other nodes' requests.
    pub(crate) peers: SocketAddr,
}

/// Start the host on a new log in `dir`, with its L1 socket in it too, as
/// `l1.sock`.  Signatures name the deployment.
pub(crate) fn start(binary: &Path, dir: &Path, deployment: &[u8]) -> Node {
    let handler = HandlerConfig::default();
    let told = Arc::clone(&handler.peers);
    let kernel = PersistentKernel::start(
        KernelCommand::new(binary, dir.join("log")),
        &KernelSettings {
            deployment_id: (!deployment.is_empty()).then(|| hex::encode(deployment)),
            ..KernelSettings::default()
        },
        Arc::clone(&told),
    )
    .expect("kernel starts");
    let process = kernel.process();
    let l1 = L1Socket::bind(&dir.join("l1.sock")).unwrap();
    let serving = (Arc::clone(&process), Arc::clone(&told));
    std::thread::spawn(move || l1.serve(&serving.0, &serving.1));
    let any = "127.0.0.1:0".parse().unwrap();
    let listener = TcpListener::bind(any).unwrap();
    let clients = listener.local_addr().unwrap();
    let peer_listener = PeerListener::bind(any).unwrap();
    let peers = peer_listener.local_addr().unwrap();
    let config = ServerConfigBuilder::new()
        .tcp(listener)
        .peers(peer_listener)
        .handler(handler)
        .build(Box::new(kernel))
        .unwrap();
    std::thread::spawn(move || Server::new(config).run(Arc::new(AtomicBool::new(false))));
    Node {
        process,
        clients,
        told,
        peers,
    }
}

/// `replaceKey` of an account below 256 in its short form.
pub(crate) fn replace_key(account: u64, key: &[u8]) -> Vec<u8> {
    let [account, length] = [
        u8::try_from(account).unwrap(),
        u8::try_from(key.len()).unwrap(),
    ];
    [&[4, 1, account, length], key].concat()
}

/// `freezeResource 0`, which nothing but the signature and the budget can
/// stop, signed by an account for a deployment.
pub(crate) fn freeze(key: &ActionKey, account: u64, nonce: u128, deployment: &[u8]) -> Vec<u8> {
    let action = Action::FreezeResource { r: 0 };
    let input = signing_input(&action, account, nonce, Limits::NONE, deployment).unwrap();
    encode_signed_action(
        &action,
        account,
        nonce,
        Limits::NONE,
        &key.sign_keccak256(&input),
    )
    .unwrap()
}

/// Submit one framed request and read `(verdict byte, reason)`.
pub(crate) fn submit(addr: SocketAddr, body: &[u8]) -> (u8, String) {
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

/// Submit until the kernel says more than that no turn is open.
pub(crate) fn submit_when_open(addr: SocketAddr, body: &[u8]) -> (u8, String) {
    let deadline = Instant::now() + Duration::from_mins(1);
    loop {
        let answer = submit(addr, body);
        if answer != (3, "NoTurnOpen".to_owned()) || Instant::now() > deadline {
            return answer;
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}
