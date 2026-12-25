// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Two hosts, of which one holds the turn (`docs/abi.md` §11B).

use std::io::{Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::sync::atomic::AtomicBool;
use std::sync::Arc;
use std::time::Duration;

use knomosis_host::frame::{encode_frame, MAX_SIGNED_ACTION_BYTES};
use knomosis_host::kernel::mock::MockKernel;
use knomosis_host::listener::tcp::TcpListener;
use knomosis_host::listener::HandlerConfig;
use knomosis_host::peers::{PeerListener, Peers};
use knomosis_host::server::{Server, ServerConfigBuilder};
use knomosis_host::verdict::Verdict;
use knomosis_kernel_process::peers::{HolderRequest, Promise, PromisesRequest, PublishRequest};
use knomosis_kernel_process::wire::{read_reply, write_request, Status, SLOT_BYTES};

/// A host that runs until the test ends.  Its kernel numbers the actions that
/// it takes.
struct Node {
    clients: SocketAddr,
    others: SocketAddr,
    peers: Arc<Peers>,
}

impl Node {
    fn start() -> Self {
        let any = "127.0.0.1:0".parse().unwrap();
        let tcp = TcpListener::bind(any).unwrap();
        let peer_listener = PeerListener::bind(any).unwrap();
        let handler = HandlerConfig::default();
        let node = Self {
            clients: tcp.local_addr().unwrap(),
            others: peer_listener.local_addr().unwrap(),
            peers: Arc::clone(&handler.peers),
        };
        let config = ServerConfigBuilder::new()
            .tcp(tcp)
            .peers(peer_listener)
            .handler(handler)
            .build(Box::new(MockKernel::new()))
            .unwrap();
        std::thread::spawn(move || Server::new(config).run(Arc::new(AtomicBool::new(false))));
        node
    }

    /// Say where the turn's holder takes actions.
    fn holder_is(&self, node: Option<SocketAddr>) {
        let reply = self.peers.tell(
            &HolderRequest {
                lease: 60,
                turn: 7,
                charge: 5,
                node,
            }
            .payload(),
        );
        assert_eq!(reply.unwrap().status, Status::Ok);
    }

    /// Submit an action as a client: the verdict and its reason.
    fn submit(&self, action: &[u8]) -> (u8, String) {
        let mut stream = TcpStream::connect(self.clients).unwrap();
        stream.write_all(&encode_frame(action).unwrap()).unwrap();
        stream.shutdown(std::net::Shutdown::Write).unwrap();
        let mut answer = Vec::new();
        stream.read_to_end(&mut answer).unwrap();
        (answer[0], String::from_utf8(answer[5..].to_vec()).unwrap())
    }
}

/// An address where nobody listens.
fn nobody() -> SocketAddr {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    listener.local_addr().unwrap()
}

#[test]
fn the_holder_runs_every_action() {
    let ok = |place: &str| (Verdict::Ok.to_byte(), place.to_owned());
    let (node, holder) = (Node::start(), Node::start());
    node.holder_is(Some(holder.others));
    assert_eq!(node.submit(b"first"), ok("1"));
    assert_eq!(holder.submit(b"second"), ok("2"));
    let longest = vec![7; MAX_SIGNED_ACTION_BYTES];
    assert_eq!(node.submit(&longest), ok("3"));

    // An action from another node goes no further, whoever is said to hold the
    // turn.  A client's does.
    let busy = (Verdict::Busy.to_byte(), "HolderUnreachable".to_owned());
    holder.holder_is(Some(nobody()));
    assert_eq!(node.submit(b"third"), ok("4"));
    assert_eq!(holder.submit(b"lost"), busy);

    // The turn is this node's again.
    node.holder_is(None);
    assert_eq!(node.submit(b"own"), ok("1"));
}

#[test]
fn promises_go_to_whoever_asks() {
    let holder = Node::start();
    let mut stream = TcpStream::connect(holder.others).unwrap();
    let mut ask = |payload: &[u8]| {
        write_request(&mut stream, payload).unwrap();
        read_reply(&mut stream).unwrap()
    };
    // Only `knomosis-l1` can publish, over its own socket.
    let promises = vec![Promise {
        opening: [1; 32],
        first: 3,
        signature: [2; 65],
        elements: vec![0; SLOT_BYTES],
    }];
    let publish = PublishRequest { turn: 7, promises }.payload();
    assert_eq!(ask(&publish).status, Status::Malformed);

    // The question is there before the promise is.
    let peers = Arc::clone(&holder.peers);
    let holds = publish.clone();
    std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(100));
        peers.tell(&holds).unwrap()
    });
    let reply = ask(&PromisesRequest { turn: 7, from: 0 }.payload());
    assert_eq!(reply.status, Status::Ok);
    let bytes = hex::decode(reply.text).unwrap();
    let expected = PublishRequest::read(&publish).unwrap().promises;
    assert_eq!(Promise::read_exact(&bytes).unwrap(), expected);
}
