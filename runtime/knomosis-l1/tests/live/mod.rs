// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The whole suite on a local L1 node, deployed as on Sepolia, and what tests
//! do with it.  `scripts/e2e.sh` starts the node.

use std::io::{BufRead, BufReader, Write};
use std::net::TcpListener;
use std::path::Path;
use std::time::{Duration, Instant};

use knomosis_action::key::ActionKey;
use knomosis_kernel_process::wire::{RootsRequest, SegmentSteps, Status, StepsRequest};
use knomosis_kernel_process::KernelProcess;
use knomosis_l1::blobs::{Archive, Blobs};
use knomosis_l1::check::Check;
use knomosis_l1::follower::{follow, Source};
use knomosis_l1::inbox::{call_data, word, Address, Inbox, SEGMENT_SLOTS, TURN_BLOCKS, TURN_SLOTS};
use knomosis_l1::poster::Poster;
use knomosis_l1::promises::Store;
use knomosis_l1::refutation::ClosedTurn;
use knomosis_l1::rpc::{L1Error, Rpc};
use knomosis_l1::terms::Purse;
use serde_json::{json, Value};

use crate::host::replace_key;

/// The local node.
pub(crate) const NODE: &str = "http://127.0.0.1:8545";

/// What says whether a segment ends in another root than the one given.
const REFUTED: &str = "refuted(uint256,uint256,bytes32,bytes32,bytes)";

/// What runs the first slots of a segment.
const ADVANCE: &str = "advance(uint256,uint256,bytes32,uint256,(uint256,bytes,(bytes,bytes)[],((uint8,uint256,uint256,bytes)[],(bytes,bytes32[],(bytes32,bytes32)[]))[]))";

/// One ether, in wei.
pub(crate) const ETHER: u128 = 1_000_000_000_000_000_000;

/// How often a follower looks at L1.
pub(crate) const POLL: Duration = Duration::from_millis(50);

pub(crate) fn hex(bytes: &[u8]) -> String {
    format!("0x{}", hex::encode(bytes))
}

/// Tell the node something.  It answers `null`, which [`Rpc`] does not take
/// for a result.
fn tell(node: &Rpc, method: &'static str, params: &Value) {
    let answer = node.call(method, params);
    assert!(
        matches!(answer, Err(L1Error::Nothing(_))),
        "{method}: {answer:?}"
    );
}

/// Call a contract with ether, as `from`, which the node lets anybody be.
fn send(node: &Rpc, from: Address, to: &Value, data: &[u8], wei: u128) {
    let who = hex(&from);
    let balance = format!("{:#x}", 100 * ETHER);
    let call = json!({
        "from": who, "to": to, "data": hex(data), "value": format!("{wei:#x}"),
        // The node's own guess is for the block before, and the first entry of
        // a turn needs more.
        "gas": "0xf00000",
    });
    tell(node, "anvil_setBalance", &json!([who, balance]));
    tell(node, "anvil_impersonateAccount", &json!([who]));
    let hash = node.call("eth_sendTransaction", &json!([call])).unwrap();
    let receipt = || node.call("eth_getTransactionReceipt", &json!([hash]));
    wait_for("the call is not mined", || receipt().is_ok());
    let receipt = receipt().unwrap();
    assert_eq!(receipt["status"], "0x1", "{receipt}");
}

/// A beacon node for the local one, which keeps blobs but knows no beacon
/// blocks: it goes by the hash alone.
fn beacon() -> String {
    let server = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", server.local_addr().unwrap());
    std::thread::spawn(move || {
        let node = Rpc::new(NODE).unwrap();
        for client in server.incoming() {
            let mut lines = BufReader::new(client.unwrap());
            let mut request = String::new();
            lines.read_line(&mut request).unwrap();
            let target = request.split(' ').nth(1).unwrap().to_owned();
            while request != "\r\n" {
                request.clear();
                lines.read_line(&mut request).unwrap();
            }
            let (_, hash) = target.split_once("?versioned_hashes=").unwrap();
            let blob = node.call("anvil_getBlobByHash", &json!([hash])).unwrap();
            let answer = json!({"data": [blob]});
            // A client may have been stopped in the meantime.
            let _ = write!(lines.get_mut(), "HTTP/1.1 200 OK\r\n\r\n{answer}");
        }
    });
    url
}

/// The blobs that the node whose files are in `dir` keeps.
pub(crate) fn archive(dir: &Path) -> Archive {
    Archive::open(dir.join("blobs")).unwrap()
}

/// Wait until something holds.
pub(crate) fn wait_for(what: &str, holds: impl Fn() -> bool) {
    let deadline = Instant::now() + Duration::from_mins(2);
    while !holds() {
        assert!(Instant::now() < deadline, "{what}");
        std::thread::sleep(Duration::from_millis(50));
    }
}

/// A number as events have it.
pub(crate) fn number(n: u64) -> Vec<u8> {
    [&[0], &n.to_le_bytes()[..]].concat()
}

/// The position of a turn's first slot.
pub(crate) fn start_of(turn: u64) -> u64 {
    turn * u64::from(TURN_SLOTS)
}

/// L1 with the contracts.
pub(crate) struct L1 {
    pub(crate) node: Rpc,
    pub(crate) inbox: Inbox,
    /// The deployment's id.
    pub(crate) deployment: Vec<u8>,
    pub(crate) address: Address,
    manifest: Value,
    /// The URL of a beacon node for it.
    pub(crate) beacon: String,
}

impl L1 {
    /// The deployment that `KNOMOSIS_L1_MANIFEST` describes, or `None` (with
    /// a SKIPPED line) without the variable.
    pub(crate) fn open() -> Option<Self> {
        let Some(path) = std::env::var_os("KNOMOSIS_L1_MANIFEST") else {
            eprintln!("SKIPPED: scripts/e2e.sh runs this test");
            return None;
        };
        // A client that fails says why there, and then tries again.
        let _ = knomosis_cli_common::logging::init(tracing::Level::WARN);
        let manifest: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        let bytes = |value: &Value| hex::decode(&value.as_str().unwrap()[2..]).unwrap();
        let at = &manifest["contracts"]["KnomosisInbox"];
        let address: Address = bytes(at).try_into().unwrap();
        Some(Self {
            node: Rpc::new(NODE).unwrap(),
            inbox: Inbox::open(Rpc::new(NODE).unwrap(), address).unwrap(),
            deployment: bytes(&manifest["deploymentId"]),
            address,
            manifest,
            beacon: beacon(),
        })
    }

    /// A contract's address, as the node takes it.  The stand-in for BOLD is
    /// `boldToken`.
    pub(crate) fn contract(&self, name: &str) -> &Value {
        let own = &self.manifest["contracts"][name];
        if own.is_null() {
            &self.manifest[name]
        } else {
            own
        }
    }

    /// Give a node an order.
    pub(crate) fn tell(&self, method: &'static str, params: &Value) {
        tell(&self.node, method, params);
    }

    /// Mine to a block, a turn at a time, because the node answers only when
    /// it is done.  Every transaction has mined a block too.
    pub(crate) fn mine_to(&self, block: u64) {
        let mut more = block.saturating_sub(self.inbox.head().unwrap());
        while more > 0 {
            let some = more.min(TURN_BLOCKS);
            self.tell("anvil_mine", &json!([format!("{some:#x}")]));
            more -= some;
        }
    }

    /// Call a contract with ether, as `from`.
    pub(crate) fn send(&self, from: Address, to: &str, data: &[u8], ether: u128) {
        self.pay(from, to, data, ether * ETHER);
    }

    /// The same, for an amount in wei.
    pub(crate) fn pay(&self, from: Address, to: &str, data: &[u8], wei: u128) {
        send(&self.node, from, self.contract(to), data, wei);
    }

    /// What an operator of the host whose files are in `dir` has to look at.
    pub(crate) fn problems(&self, dir: &Path, purses: Vec<Purse>) -> Vec<String> {
        let promises = Store::open(dir.join("promises")).unwrap();
        let socket = dir.join("l1.sock");
        let check = Check::new(self.inbox.clone(), socket, Some(promises), purses);
        check.unwrap().problems()
    }

    /// Take from an address what it could pay L1 with.
    pub(crate) fn impoverish(&self, who: &Address) {
        self.tell("anvil_setBalance", &json!([hex(who), "0x0"]));
    }

    /// What `knomosis-l1` reads for the host whose files are in `dir`, where it
    /// keeps the blobs that `server` has.
    fn source(&self, dir: &Path, server: &str) -> Source {
        Source {
            inbox: Inbox::open(Rpc::new(NODE).unwrap(), self.address).unwrap(),
            blobs: Blobs::new(&[server], Some(archive(dir))).unwrap(),
            promises: Store::open(dir.join("promises")).unwrap(),
            local_nodes: true,
        }
    }

    /// Run `knomosis-l1` for the host whose files are in `dir`.
    pub(crate) fn follow(&self, dir: &Path, poster: Option<Poster>) {
        self.follow_with(dir, &self.beacon, poster);
    }

    /// The same, where `server` stands in for the beacon node.
    pub(crate) fn follow_with(&self, dir: &Path, server: &str, poster: Option<Poster>) {
        let source = self.source(dir, server);
        let socket = dir.join("l1.sock");
        std::thread::spawn(move || follow(&source, &socket, POLL, poster));
    }

    /// Buy the seat at `place`.
    pub(crate) fn enter(&self, owner: Address) {
        self.send(
            owner,
            "KnomosisSequencerBond",
            &call_data("enter()", &[]),
            4,
        );
    }

    /// Say on L1 where a seat's node takes actions.
    pub(crate) fn announce(&self, owner: Address, at: &str) {
        let length = word(at.len().try_into().unwrap());
        let mut announce = call_data("announce(string)", &[word(32), length]);
        announce.extend(at.as_bytes());
        announce.resize(4 + 3 * 32, 0);
        self.send(owner, "KnomosisSequencerBond", &announce, 0);
    }

    /// Queue an action, to run in turn `latest` or before.
    pub(crate) fn queue(&self, caller: Address, mut action: Vec<u8>, latest: u64) {
        let length = word(action.len().try_into().unwrap());
        action.resize(action.len().next_multiple_of(32), 0);
        let mut enqueue = call_data("enqueue(bytes,uint256)", &[word(64), word(latest), length]);
        enqueue.extend(action);
        self.send(caller, "KnomosisInbox", &enqueue, 1);
    }

    /// Give an address the next account, and that a key, by the queue.
    pub(crate) fn join(&self, caller: Address, account: u64, key: &ActionKey, latest: u64) {
        let action = replace_key(account, &key.public_key_compressed());
        self.queue(caller, action, latest);
        assert_eq!(self.inbox.account(&caller).unwrap(), account);
    }

    /// Deposit half an ether, half of it for budget.
    pub(crate) fn deposit(&self, caller: Address) {
        let half = u64::try_from(ETHER / 2).unwrap();
        let deposit = call_data(
            "depositETHWithFee(uint256,uint16)",
            &[word(half), word(5000)],
        );
        self.send(caller, "KnomosisBridge", &deposit, 1);
    }

    /// Set the base fee of the next block.  From there it falls by an eighth
    /// with every empty one.
    pub(crate) fn next_base_fee(&self, gwei: u64) {
        let fee = format!("{:#x}", gwei * 1_000_000_000);
        self.tell("anvil_setNextBlockBaseFeePerGas", &json!([fee]));
    }

    /// Have the refuter run every segment that a closed turn uses, and one more,
    /// from the roots that the kernel has, and count the actions whose cells it
    /// asks for.  It upholds each of those roots, and no other.
    pub(crate) fn judge(&self, kernel: &KernelProcess, turn: u64) -> usize {
        let ask = |payload: &[u8]| {
            let reply = kernel.follow(payload).unwrap();
            assert_eq!(reply.status, Status::Ok, "{}", reply.text);
            reply.text
        };
        let blobs = Blobs::new(&[&self.beacon], None).unwrap();
        let closed = ClosedTurn::read(&self.inbox, &blobs, turn).unwrap();
        let roots = RootsRequest::read_answer(&ask(&RootsRequest { turn }.payload())).unwrap();
        assert_eq!(roots.len(), 1 + (TURN_SLOTS / SEGMENT_SLOTS) as usize);
        let used = u32::try_from(self.inbox.slots(turn).unwrap()).unwrap();
        let mut actions = 0;
        for segment in 0..=used.div_ceil(SEGMENT_SLOTS) {
            let steps = StepsRequest {
                segment,
                turn: closed.request(),
            };
            let steps = SegmentSteps::parse(&ask(&steps.payload())).unwrap();
            actions += steps.steps.len();
            let [pre, post] = [0, 1].map(|n| roots[segment as usize + n]);
            let mut other = post;
            other[31] ^= 1;
            let start = |signature, third, witness: &[u8]| {
                let [turn, segment] = [turn, segment.into()].map(word);
                let head = [turn, segment, pre, third, word(5 * 32)];
                [&call_data(signature, &head)[..], witness].concat()
            };
            let refuted = |post, witness: &[u8]| {
                let length = word(witness.len().try_into().unwrap());
                let witness = [&length[..], witness].concat();
                let data = start(REFUTED, post, &witness);
                let call = json!({"to": self.contract("KnomosisRefuter"), "data": hex(&data)});
                let answer = self.node.call("eth_call", &json!([call, "latest"]));
                answer.unwrap() == hex(&word(1))
            };
            let whole = closed.witness(segment, 0..SEGMENT_SLOTS, &steps).unwrap();
            assert!(!refuted(post, &whole), "segment {segment} of turn {turn}");
            assert!(refuted(other, &whole), "segment {segment} of turn {turn}");
            // The same in two transactions.
            let half = closed.witness(segment, 0..2, &steps).unwrap();
            // The struct itself, without its offset.
            let advance = start(ADVANCE, word(2), &half[32..]);
            self.send([0xB8; 20], "KnomosisRefuter", &advance, 0);
            let rest = closed.witness(segment, 2..SEGMENT_SLOTS, &steps).unwrap();
            assert!(!refuted(post, &rest), "segment {segment} of turn {turn}");
            assert!(refuted(other, &rest), "segment {segment} of turn {turn}");
        }
        actions
    }
}
