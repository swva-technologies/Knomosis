// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Claims about state roots, on the contracts of [`L1`]: how a test makes and
//! reads them, and the false ones.

use std::fs::File;
use std::path::Path;
use std::process::Command;
use std::sync::Arc;

use knomosis_action::key::ActionKey;
use knomosis_blob::{BlobProver, BLOB_BYTES};
use knomosis_gateway::reads::withdrawals::withdrawal;
use knomosis_host::events::EventListener;
use knomosis_kernel_process::wire::RootsRequest;
use knomosis_kernel_process::Query;
use knomosis_l1::claims::Segment;
use knomosis_l1::inbox::{
    call_data, word, Address, Word, PERIOD_TURNS, SEGMENT_SLOTS, TURN_BLOCKS,
};
use knomosis_l1::transaction::{Fees, Transaction};
use knomosis_l1::watcher::Truth;
use serde_json::{json, Value};
use sha3::{Digest, Keccak256};
use tempfile::TempDir;

use crate::host::{production_binary, start, Node, ACCOUNT};
use crate::live::{hex, start_of, wait_for, ETHER, L1};

/// The contract.
const CHAIN: &str = "KnomosisClaimChain";

/// How many blocks later the local node calls a block final, and some more.
pub(crate) const FINAL: u64 = 100;

/// The slots of the queue's segment that are used.
const USED: u32 = 3;

/// Who gets the ether that leaves the ledger in the first period, and how much
/// that is.
pub(crate) const PAID: (Address, u128) = ([0x77; 20], 1 << 48);

impl L1 {
    /// A view of the claim chain or its refuter.
    pub(crate) fn ask(&self, contract: &str, signature: &str, arguments: &[Word]) -> Vec<u8> {
        let data = hex(&call_data(signature, arguments));
        let call = json!([{"to": self.contract(contract), "data": data}, "latest"]);
        let answer = self.node.call("eth_call", &call).unwrap();
        hex::decode(&answer.as_str().unwrap()[2..]).unwrap()
    }

    /// How much ether somebody has, in wei.
    pub(crate) fn balance(&self, who: &Address) -> u128 {
        let of = json!([hex(who), "latest"]);
        let balance = self.node.call("eth_getBalance", &of).unwrap();
        u128::from_str_radix(&balance.as_str().unwrap()[2..], 16).unwrap()
    }

    /// Give an address ether.
    pub(crate) fn enrich(&self, who: &Address) {
        let balance = format!("{:#x}", 100 * ETHER);
        self.tell("anvil_setBalance", &json!([hex(who), balance]));
    }

    /// Give the newest block this number.  The numbers between stay without a
    /// block, because the local node needs half an hour to mine a week.  The one
    /// after the newest has to be there, for it names the slot of that one's
    /// blobs.  L1's time passes as well, and for the blocks before too, which the
    /// local node mines at once.
    pub(crate) fn jump_to(&self, dir: &Path, block: u64) {
        self.tell("anvil_mine", &json!(["0x1"]));
        let dump = self.node.call("anvil_dumpState", &json!([])).unwrap();
        let file = dir.join("dump");
        std::fs::write(&file, hex::decode(&dump.as_str().unwrap()[2..]).unwrap()).unwrap();
        let read = Command::new("gzip")
            .arg("-dc")
            .stdin(File::open(file).unwrap())
            .output();
        let mut state: Value = serde_json::from_slice(&read.unwrap().stdout).unwrap();
        // What is left out stays as it is.  The daemons may have made blocks
        // since the dump, so that says which one is the newest.
        let old = json!(format!(
            "{:#x}",
            state["best_block_number"].as_u64().unwrap()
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
        let passed = json!([12 * block]);
        self.node.call("evm_increaseTime", &passed).unwrap();
    }

    /// Lock a bond for a key and return its number.
    pub(crate) fn lock(&self, key: &ActionKey) -> u64 {
        let next = self.ask(CHAIN, "nextBond()", &[]);
        self.send(key.address(), CHAIN, &call_data("lockBond()", &[]), 17);
        u64::from_be_bytes(next[24..].try_into().unwrap())
    }

    /// Whether a bond is locked.
    pub(crate) fn is_locked(&self, bond: u64) -> bool {
        self.ask(CHAIN, "bonds(uint256)", &[word(bond)])[..32] != [0; 32]
    }

    /// What the chain logged when a bond made its claims.  The third topic is
    /// the period.
    pub(crate) fn claim_logs(&self, bond: u64) -> Vec<Value> {
        let topic =
            "Claimed(uint256,uint256,(uint256,uint256,bytes32,bytes32[],uint256,uint256,uint256))";
        let topics = [hex(&Keccak256::digest(topic)), hex(&word(bond))];
        let filter = json!([{
            "address": self.contract(CHAIN), "fromBlock": "0x0", "topics": topics,
        }]);
        let logs = self.node.call("eth_getLogs", &filter).unwrap();
        logs.as_array().unwrap().clone()
    }

    /// The hashes of the blobs of a bond's claim, if it has made one.
    pub(crate) fn claimed(&self, bond: u64) -> Option<Vec<u8>> {
        let logs = self.claim_logs(bond);
        let data = logs.first()?["data"].as_str()?;
        Some(hex::decode(&data[2..]).unwrap().split_off(8 * 32))
    }

    /// Claim the first period with a blob that holds these elements.
    pub(crate) fn claim(&self, key: &ActionKey, bond: u64, start: Word, elements: &[Word]) {
        let mut blob = elements.concat();
        blob.resize(BLOB_BYTES, 0);
        let named = self.named();
        let data = call_data(
            "claim(uint256,uint256,bytes32,uint256,bytes32,bool)",
            &[word(bond), word(0), start, named[0], named[1], word(1)],
        );
        self.send_blobs(key, CHAIN, data, &[BlobProver::new(&blob).unwrap()]);
        wait_for("the claim is not made", || self.claimed(bond).is_some());
    }

    /// The number and the hash of the newest block.
    pub(crate) fn named(&self) -> [Word; 2] {
        let block = self.newest();
        let hash = hex::decode(&block["hash"].as_str().unwrap()[2..]).unwrap();
        [word(quantity(&block["number"])), hash.try_into().unwrap()]
    }

    /// The newest block.
    fn newest(&self) -> Value {
        let latest = json!(["latest", false]);
        self.node.call("eth_getBlockByNumber", &latest).unwrap()
    }

    /// Send a transaction with blobs to a contract.
    pub(crate) fn send_blobs(
        &self,
        key: &ActionKey,
        contract: &str,
        data: Vec<u8>,
        blobs: &[BlobProver],
    ) {
        let count = json!([hex(&key.address()), "latest"]);
        let gwei = 1_000_000_000;
        let transaction = Transaction {
            chain_id: self.node.number("eth_chainId").unwrap(),
            nonce: quantity(&self.node.call("eth_getTransactionCount", &count).unwrap()),
            fees: Fees {
                tip: gwei,
                gas: 2 * u128::from(quantity(&self.newest()["baseFeePerGas"])) + gwei,
                blob_gas: gwei,
            },
            gas_limit: 500_000,
            to: hex::decode(&self.contract(contract).as_str().unwrap()[2..])
                .unwrap()
                .try_into()
                .unwrap(),
            value: 0,
            data,
        };
        let raw = transaction.signed(key, blobs).unwrap();
        self.node
            .call("eth_sendRawTransaction", &json!([hex(&raw)]))
            .unwrap();
    }
}

/// A number as L1's node writes it.
fn quantity(value: &Value) -> u64 {
    u64::from_str_radix(&value.as_str().unwrap()[2..], 16).unwrap()
}

/// A host that follows L1, and some people who have queued actions.
pub(crate) struct Story {
    pub(crate) l1: L1,
    pub(crate) node: Node,
    /// The host's files.
    pub(crate) dir: TempDir,
    /// The queue's segment, the first of its turn.
    pub(crate) at: Segment,
}

/// The key of a person.
pub(crate) fn key(byte: u8) -> ActionKey {
    ActionKey::from_private_bytes(&[byte; 32]).unwrap()
}

impl Story {
    /// The start of it, or `None` (with a SKIPPED line) without a node or the
    /// binary.
    pub(crate) fn begin() -> Option<Self> {
        let (binary, l1) = (production_binary()?, L1::open()?);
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
        assert_eq!(l1.inbox.slots(turn).unwrap(), 4);
        let at = Segment {
            turn: turn.try_into().unwrap(),
            index: 0,
        };
        let story = Self { l1, node, dir, at };
        story.withdraw();
        Some(story)
    }

    /// The first person deposits, at a price of gas that leaves something for
    /// the watchers, and withdraws some of it a turn later.
    fn withdraw(&self) {
        let person = u8::try_from(ACCOUNT).unwrap();
        self.l1.next_base_fee(1);
        self.l1.deposit([person; 20]);
        let deposited = self.l1.inbox.head().unwrap();
        self.l1.mine_to(deposited + TURN_BLOCKS);
        let (recipient, amount) = PAID;
        let amount = &amount.to_le_bytes()[..7];
        let action = [&[14, 0, 1, person, 7], amount, &recipient, &[1, 9]].concat();
        self.l1.queue([person; 20], action, PERIOD_TURNS - 1);
    }

    /// Once the first period has settled, L1 pays its withdrawal for the call
    /// that a gateway answers with, whoever sends that.
    pub(crate) fn paid(&self) {
        let events = EventListener::bind("127.0.0.1:0".parse().unwrap()).unwrap();
        let host = events.local_addr().unwrap();
        let (kernel, told) = (Arc::clone(&self.node.process), Arc::clone(&self.node.told));
        std::thread::spawn(move || events.serve(&kernel, &told));
        wait_for("the withdrawal has no call", || {
            withdrawal(Some(host), 0).status == 200
        });
        assert_eq!(withdrawal(Some(host), 1).status, 404);
        let answer: Value = serde_json::from_str(&withdrawal(Some(host), 0).body).unwrap();
        let call = hex::decode(&answer["calldata"].as_str().unwrap()[2..]).unwrap();
        let (recipient, amount) = PAID;
        let balance = || self.l1.balance(&recipient);
        assert_eq!(balance(), 0);
        let anybody = key(0x51).address();
        self.l1.send(anybody, "KnomosisBridge", &call, 0);
        assert_eq!(balance(), amount);
    }

    /// What the ledger has of the first period, when that is final.
    pub(crate) fn truth(&self) -> Truth {
        let roots = |turn| {
            let reply = self.node.process.follow(&RootsRequest { turn }.payload());
            RootsRequest::read_answer(&reply.unwrap().text).ok()
        };
        wait_for("the host lags", || roots(PERIOD_TURNS - 1).is_some());
        let turns: Vec<_> = (0..PERIOD_TURNS)
            .map(|turn| {
                let slots = self.l1.inbox.slots(turn).unwrap();
                let segments = slots.div_ceil(SEGMENT_SLOTS.into()).max(1);
                (segments.try_into().unwrap(), roots(turn).unwrap())
            })
            .collect();
        Truth::new(&turns).unwrap()
    }

    /// Five people each claim something false about the first period: another
    /// root after the queue's segment, the same once more, another root at the
    /// end alone, another root to start from, and too few roots.  Their bonds.
    pub(crate) fn cheat(&self, truth: &Truth) -> Vec<u64> {
        let place = self.at.place();
        let mut elements = truth.elements.clone();
        for element in &mut elements[place..] {
            element[31] ^= 1;
        }
        let mut other = truth.start;
        other[31] ^= 1;
        let mut last = truth.elements.clone();
        last[59][31] ^= 1;
        let cheats = [
            (truth.start, elements.clone()),
            (truth.start, elements),
            (truth.start, last),
            (other, truth.elements.clone()),
            // A blob without a root is one of zeros, and those are the roots
            // of an empty ledger.
            (truth.start, truth.elements[..place].to_vec()),
        ];
        let bonds = (0x21..).zip(cheats).map(|(byte, (start, elements))| {
            let cheater = key(byte);
            let bond = self.l1.lock(&cheater);
            self.l1.enrich(&cheater.address());
            self.l1.claim(&cheater, bond, start, &elements);
            bond
        });
        bonds.collect()
    }

    /// Check that the first period has settled with the ledger's own root.
    pub(crate) fn settled(&self, truth: &Truth) {
        let mut root = self
            .l1
            .ask(CHAIN, "confirmedStateRoot(uint256)", &[word(0)]);
        assert_eq!(root.len(), 32);
        let position = start_of(PERIOD_TURNS);
        let own = self.node.process.query(Query::StateRoot { position });
        assert_eq!(hex::encode(&root), own.unwrap().text);
        root.rotate_right(1);
        assert_eq!(root, truth.elements[59]);
    }
}
