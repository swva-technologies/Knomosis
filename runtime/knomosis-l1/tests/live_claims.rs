// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Claims about state roots on real contracts.
//!
//! A local L1 node has the whole suite, deployed as on Sepolia.  Some people
//! queue actions, all in the first period.  Two watchers claim the roots after
//! them, the second with the blobs of the first.  Three others each claim
//! something false: another root after the queue's segment, another root to
//! start from, and too few blobs.  Each loses its bond, the first after its
//! segment has run in several transactions.  A week later the true roots
//! settle, and the empty periods after them.
//!
//! `scripts/verify_posting.sh` starts the node and runs this test.  Without
//! `KNOMOSIS_L1_MANIFEST`, the deployment's manifest, it reports SKIPPED.

#![cfg(unix)]

#[allow(dead_code)] // the other tests need the rest
mod host;
#[allow(dead_code)]
mod live;

use std::fs::File;
use std::path::Path;
use std::process::Command;

use host::{production_binary, start, ACCOUNT};
use knomosis_action::key::ActionKey;
use knomosis_blob::{BlobProver, BLOB_BYTES};
use knomosis_kernel_process::wire::RootsRequest;
use knomosis_kernel_process::Query;
use knomosis_l1::claims::{period_closes, Segment, STAND_BLOCKS};
use knomosis_l1::inbox::{call_data, word, Address, Word, PERIOD_TURNS};
use knomosis_l1::transaction::{Fees, Transaction};
use knomosis_l1::watcher::{Truth, Watcher};
use live::{hex, start_of, wait_for, ETHER, L1, POLL};
use serde_json::{json, Value};
use sha3::{Digest, Keccak256};

/// The contract.
const CHAIN: &str = "KnomosisClaimChain";

/// How many blocks later the local node calls a block final, and some more.
const FINAL: u64 = 100;

/// What the first watcher puts in a transaction: enough to run a few of the
/// queue's actions, but not all of its segment, which takes 2 million.
const LITTLE_GAS: u64 = 1_500_000;

/// The slots of the queue's segment that are used.
const USED: u32 = 7;

impl L1 {
    /// A view of the claim chain or its refuter.
    fn ask(&self, contract: &str, signature: &str, arguments: &[Word]) -> Vec<u8> {
        let data = hex(&call_data(signature, arguments));
        let call = json!([{"to": self.contract(contract), "data": data}, "latest"]);
        let answer = self.node.call("eth_call", &call).unwrap();
        hex::decode(&answer.as_str().unwrap()[2..]).unwrap()
    }

    /// Watch the claims for the host whose files are in `dir`, with a key that
    /// has some ether, and claim too.
    fn watch(&self, dir: &Path, key: ActionKey, max_gas: u64) {
        self.enrich(&key.address());
        let watcher = Watcher::new(self.inbox.clone(), self.beacon.clone()).unwrap();
        let watcher = watcher.acting(key, None, true).with_max_gas(max_gas);
        let socket = dir.join("l1.sock");
        std::thread::spawn(move || watcher.watch(&socket, POLL));
    }

    /// Give an address ether.
    fn enrich(&self, who: &Address) {
        let balance = format!("{:#x}", 100 * ETHER);
        self.tell("anvil_setBalance", &json!([hex(who), balance]));
    }

    /// Give the newest block this number.  The numbers between stay without a
    /// block, because the local node needs half an hour to mine a week.
    fn jump_to(&self, dir: &Path, block: u64) {
        let dump = self.node.call("anvil_dumpState", &json!([])).unwrap();
        let file = dir.join("dump");
        std::fs::write(&file, hex::decode(&dump.as_str().unwrap()[2..]).unwrap()).unwrap();
        let read = Command::new("gzip")
            .arg("-dc")
            .stdin(File::open(file).unwrap())
            .output();
        let mut state: Value = serde_json::from_slice(&read.unwrap().stdout).unwrap();
        // What is left out stays as it is.
        let old = json!(format!(
            "{:#x}",
            self.node.number("eth_blockNumber").unwrap()
        ));
        let mut blocks = state["blocks"].as_array().unwrap().iter();
        let newest = blocks.find(|block| block["header"]["number"] == old);
        let mut newest = newest.unwrap().clone();
        let number = json!(format!("{block:#x}"));
        newest["header"]["number"] = number.clone();
        state["blocks"] = json!([newest]);
        state["transactions"] = json!([]);
        state["accounts"] = json!({});
        state["block"]["number"] = number;
        state["best_block_number"] = json!(block);
        let state = json!([hex(state.to_string().as_bytes())]);
        let loaded = self.node.call("anvil_loadState", &state).unwrap();
        assert_eq!(loaded, true);
    }

    /// Lock a bond for a key and return its number.
    fn lock(&self, key: &ActionKey) -> u64 {
        let next = self.ask(CHAIN, "nextBond()", &[]);
        self.send(key.address(), CHAIN, &call_data("lockBond()", &[]), 17);
        u64::from_be_bytes(next[24..].try_into().unwrap())
    }

    /// Whether a bond is locked.
    fn is_locked(&self, bond: u64) -> bool {
        self.ask(CHAIN, "bonds(uint256)", &[word(bond)])[..32] != [0; 32]
    }

    /// The hashes of the blobs of a bond's claim, if it has made one.
    fn claimed(&self, bond: u64) -> Option<Vec<u8>> {
        let topic = "Claimed(uint256,uint256,(uint256,uint256,bytes32,bytes32[],uint256,uint256))";
        let topics = [hex(&Keccak256::digest(topic)), hex(&word(bond))];
        let filter = json!([{
            "address": self.contract(CHAIN), "fromBlock": "0x0", "topics": topics,
        }]);
        let logs = self.node.call("eth_getLogs", &filter).unwrap();
        let data = logs[0]["data"].as_str()?;
        Some(hex::decode(&data[2..]).unwrap().split_off(7 * 32))
    }

    /// Claim the first period with a blob that holds these elements.
    fn claim(&self, key: &ActionKey, bond: u64, start: Word, elements: &[Word]) {
        let mut blob = elements.concat();
        blob.resize(BLOB_BYTES, 0);
        let latest = json!(["latest", false]);
        let block = self.node.call("eth_getBlockByNumber", &latest).unwrap();
        let number =
            |value: &Value| u64::from_str_radix(&value.as_str().unwrap()[2..], 16).unwrap();
        let hash = hex::decode(&block["hash"].as_str().unwrap()[2..]).unwrap();
        let count = json!([hex(&key.address()), "latest"]);
        let gwei = 1_000_000_000;
        let transaction = Transaction {
            chain_id: self.node.number("eth_chainId").unwrap(),
            nonce: number(&self.node.call("eth_getTransactionCount", &count).unwrap()),
            fees: Fees {
                tip: gwei,
                gas: 2 * u128::from(number(&block["baseFeePerGas"])) + gwei,
                blob_gas: gwei,
            },
            gas_limit: 500_000,
            to: hex::decode(&self.contract(CHAIN).as_str().unwrap()[2..])
                .unwrap()
                .try_into()
                .unwrap(),
            value: 0,
            data: call_data(
                "claim(uint256,uint256,bytes32,uint256,bytes32,bool)",
                &[
                    word(bond),
                    word(0),
                    start,
                    word(number(&block["number"])),
                    hash.try_into().unwrap(),
                    word(1),
                ],
            ),
        };
        let raw = transaction
            .signed(key, &[BlobProver::new(&blob).unwrap()])
            .unwrap();
        self.node
            .call("eth_sendRawTransaction", &json!([hex(&raw)]))
            .unwrap();
        wait_for("the claim is not made", || self.claimed(bond).is_some());
    }
}

#[test]
#[allow(clippy::too_many_lines)] // one story, told in its order
fn only_true_roots_settle() {
    let (Some(binary), Some(l1)) = (production_binary(), L1::open()) else {
        return;
    };
    let key = |byte: u8| ActionKey::from_private_bytes(&[byte; 32]).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let node = start(&binary, dir.path(), &l1.deployment);
    l1.follow(dir.path(), None);

    // Everybody is in the same turn, and in its first segment.
    for account in (ACCOUNT..).take(USED as usize) {
        let person = u8::try_from(account).unwrap();
        l1.join([person; 20], account, &key(0x40 + person), PERIOD_TURNS - 1);
    }
    let used = |turn: &u64| l1.inbox.slots(*turn).unwrap() != 0;
    let turn = (0..PERIOD_TURNS).find(used).unwrap();
    assert_eq!(l1.inbox.slots(turn).unwrap(), 8);

    // The watchers look again with every block.
    let until = |what: &str, holds: &dyn Fn() -> bool| {
        wait_for(what, || {
            l1.tell("anvil_mine", &json!(["0x1"]));
            holds()
        });
    };

    // The first watcher claims the period when that is final.
    let watchers = [key(0x31), key(0x32)];
    let bonds = [0, 1].map(|i: usize| l1.lock(&watchers[i]));
    let [first, second] = watchers;
    l1.watch(dir.path(), first, LITTLE_GAS);
    l1.mine_to(period_closes(0));
    assert!(l1.claimed(bonds[0]).is_none());
    l1.mine_to(period_closes(0) + FINAL);
    until("nobody claims", &|| l1.claimed(bonds[0]).is_some());

    // What it claims is what the ledger has.
    let turns: Vec<(u32, Vec<Word>)> = (0..PERIOD_TURNS)
        .map(|turn| {
            let reply = node.process.follow(&RootsRequest { turn }.payload());
            (1, RootsRequest::read_answer(&reply.unwrap().text).unwrap())
        })
        .collect();
    let truth = Truth::new(&turns).unwrap();
    assert_eq!(truth.elements.len(), 60);

    let at = Segment {
        turn: turn.try_into().unwrap(),
        index: 0,
    };
    let mut elements = truth.elements.clone();
    for element in &mut elements[at.place()..] {
        element[31] ^= 1;
    }
    let mut start = truth.start;
    start[31] ^= 1;
    let cheats = [
        (truth.start, elements),
        (start, truth.elements.clone()),
        // A blob without a root is one of zeros, and those are the roots of an
        // empty ledger.
        (truth.start, truth.elements[..at.place()].to_vec()),
    ];
    let mut cheaters = Vec::new();
    for (byte, (start, elements)) in (0x21..).zip(&cheats) {
        let cheater = key(byte);
        let bond = l1.lock(&cheater);
        l1.enrich(&cheater.address());
        l1.claim(&cheater, bond, *start, elements);
        cheaters.push(bond);
    }
    let made = l1.inbox.head().unwrap();
    l1.mine_to(made + FINAL);
    for bond in &cheaters {
        until("a cheater keeps its bond", &|| !l1.is_locked(*bond));
    }
    // The refuter kept a root on the way.
    let kept = |slots: u32| {
        let head = [word(turn), word(0), truth.start, word(slots.into())];
        let answer = l1.ask(
            "KnomosisRefuter",
            "reached(uint256,uint256,bytes32,uint256)",
            &head,
        );
        answer[..32] == word(1)
    };
    assert!((1..8).any(kept), "the segment ran in one transaction");

    // The second watcher joins the first one's claim.
    l1.watch(dir.path(), second, 1 << 24);
    until("nobody joins", &|| l1.claimed(bonds[1]).is_some());
    assert_eq!(l1.claimed(bonds[1]), l1.claimed(bonds[0]));

    // The week passes.
    let marker = || l1.inbox.marker().unwrap();
    assert_eq!(marker(), 0);
    l1.jump_to(dir.path(), made + STAND_BLOCKS);
    l1.mine_to(made + STAND_BLOCKS + FINAL);
    let late = "the period does not settle";
    until(late, &|| marker() != 0);
    let mut root = l1.ask(CHAIN, "confirmedStateRoot(uint256)", &[word(0)]);
    assert_eq!(root.len(), 32);
    let position = start_of(PERIOD_TURNS);
    let own = node.process.query(Query::StateRoot { position }).unwrap();
    assert_eq!(hex::encode(&root), own.text);
    root.rotate_right(1);
    assert_eq!(root, truth.elements[59]);
    until("empty periods do not settle", &|| 5 < marker());
    assert!(bonds.iter().all(|bond| l1.is_locked(*bond)));
}
