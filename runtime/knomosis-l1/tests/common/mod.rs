// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! An L1 node with one contract, `KnomosisInbox`, for the tests.  It answers
//! for the beacon chain too, whose block for the L1 block `n` has the root
//! `n`.

use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::sync::{Arc, Mutex};

use knomosis_l1::blobs::Blobs;
use knomosis_l1::follower::Source;
use knomosis_l1::inbox::{word, Inbox, Word, DRAW_BLOCK, PERIOD_TURNS, TURN_BLOCKS};
use knomosis_l1::promises::Store;
use knomosis_l1::rpc::Rpc;
use serde_json::{json, Value};

/// The contract's address.
pub(crate) const ADDRESS: [u8; 20] = [0xA1; 20];

/// Its seats' contract.
const SEATS: [u8; 20] = [0xC3; 20];

/// The contract of the claims.
const CLAIMS: [u8; 20] = [0xC4; 20];

/// The block that turn 0 opens in.
const START: u64 = 1000;

/// The account of every address.
pub(crate) const ACCOUNT: u64 = 1025;

/// The base fee of a block, counted from [`START`].
pub(crate) fn base_fee(block: u64) -> u64 {
    100 + block
}

/// A log, in a block counted from [`START`].
#[derive(Clone, Debug)]
pub(crate) struct Log {
    /// The contract that wrote it.  This node returns every contract's.
    pub(crate) emitter: [u8; 20],
    /// The block.
    pub(crate) block: u64,
    /// The topics.
    pub(crate) topics: Vec<Word>,
    /// The data.
    pub(crate) data: Vec<u8>,
}

/// What the chain has.
#[derive(Debug, Default)]
pub(crate) struct Chain {
    /// The newest block, counted from [`START`].
    pub(crate) head: u64,
    /// The newest one that is final.
    pub(crate) finalised: u64,
    /// Who holds every turn.
    pub(crate) holder: [u8; 20],
    /// Whether every period has its randomness.
    pub(crate) drawn: bool,
    /// The slot after the last one taken, in every turn.
    pub(crate) slots: u64,
    /// The turn that a relayed batch gets, and what a segment there costs.
    pub(crate) place: (u64, u64),
    /// How many transactions of any address have landed.
    pub(crate) nonce: u64,
    /// Every transaction sent to the node.
    pub(crate) sent: Vec<String>,
    /// Every log.
    pub(crate) logs: Vec<Log>,
    /// Every blob, with the block it came in.
    pub(crate) blobs: Vec<(u64, Vec<u8>)>,
}

fn hex(bytes: &[u8]) -> String {
    format!("0x{}", hex::encode(bytes))
}

impl Chain {
    /// The block that a node shows for a number, or for a name it has.
    fn block(&self, name: &str) -> Value {
        let number = match name {
            "latest" => START + self.head,
            "finalized" => START + self.finalised,
            number => u64::from_str_radix(&number[2..], 16).unwrap(),
        };
        if number > START + self.head {
            return Value::Null;
        }
        if (number - START) % (PERIOD_TURNS * TURN_BLOCKS) == DRAW_BLOCK {
            return serde_json::from_str(include_str!("../l1_block.json")).unwrap();
        }
        json!({
            "number": format!("{number:#x}"),
            "hash": hex(&word(number)),
            "baseFeePerGas": "0x64",
            "parentBeaconBlockRoot": hex(&word(number - 1)),
        })
    }

    /// What a node answers to a call.
    fn answer(&mut self, method: &str, params: &Value) -> Value {
        match method {
            "eth_blockNumber" => json!(format!("{:#x}", START + self.head)),
            "eth_chainId" => json!("0x1"),
            "eth_getBlockByNumber" => self.block(params[0].as_str().unwrap()),
            "eth_feeHistory" => {
                assert_eq!((&params[0], &params[2]), (&json!("0x1"), &json!([])));
                let number = params[1].as_str().unwrap().strip_prefix("0x").unwrap();
                let block = u64::from_str_radix(number, 16).unwrap() - START;
                // Each list has the next block's fee too.
                let fees = [block, block + 1].map(|b| format!("{:#x}", base_fee(b)));
                json!({
                    "oldestBlock": params[1],
                    "baseFeePerGas": fees,
                    "baseFeePerBlobGas": ["0x7", "0x8"],
                    "gasUsedRatio": [0.5],
                })
            }
            "eth_maxPriorityFeePerGas" => json!("0x3"),
            "eth_blobBaseFee" => json!("0x7"),
            "eth_getTransactionCount" => json!(format!("{:#x}", self.nonce)),
            "eth_getTransactionReceipt" => {
                let landed = |nonce| params[0] == hex(&word(nonce));
                (0..self.nonce).find(|nonce| landed(*nonce)).into()
            }
            "eth_sendRawTransaction" => {
                self.sent.push(params[0].as_str().unwrap().to_owned());
                json!(hex(&word(self.nonce)))
            }
            "eth_call" => {
                let (selector, argument) = params[0]["data"].as_str().unwrap().split_at(10);
                let one = |bytes: &[u8]| json!(format!("0x{:0>64}", hex::encode(bytes)));
                let place = || {
                    let number = |word: &str| u64::from_str_radix(&word[48..], 16).unwrap();
                    let (slots, fee) = argument.split_at(64);
                    let slots = number(slots);
                    assert_eq!(number(fee), base_fee(self.head));
                    let (turn, fee) = self.place;
                    let words = [turn, 0, fee * slots.div_ceil(4)].map(word);
                    json!(hex(&words.concat()))
                };
                // The selectors are `cast sig`'s.
                let (to, answer) = match selector {
                    "0xba9a061a" => (ADDRESS, one(&START.to_be_bytes())),
                    "0x94736694" => (ADDRESS, one(&SEATS)),
                    "0x43ee8213" => (ADDRESS, one(&CLAIMS)),
                    "0x00dde10e" | "0x3acddfc1" => (CLAIMS, one(&[0])),
                    "0x82f4eab1" => (ADDRESS, one(&[self.drawn.into()])),
                    "0x387dd9e9" => (ADDRESS, one(&self.slots.to_be_bytes())),
                    "0x8a8100e7" => (ADDRESS, place()),
                    "0x8086b8ba" => (ADDRESS, one(&ACCOUNT.to_be_bytes())),
                    "0x039ac391" => (SEATS, one(&self.holder)),
                    other => panic!("the follower called {other}"),
                };
                assert_eq!(params[0]["to"], hex(&to));
                answer
            }
            "eth_getLogs" => {
                let filter = &params[0];
                assert_eq!(filter["address"], hex(&ADDRESS));
                let block = |name: &str| {
                    let text = filter[name].as_str().unwrap().strip_prefix("0x").unwrap();
                    u64::from_str_radix(text, 16).unwrap()
                };
                let blocks = block("fromBlock")..=block("toBlock").min(START + self.head);
                let asked = |log: &&Log| {
                    let topics: Vec<Value> = log.topics.iter().map(|t| hex(t).into()).collect();
                    let any = |place: usize| {
                        let asked = filter["topics"][place].as_array();
                        asked.is_none_or(|any| any.contains(&topics[place]))
                    };
                    blocks.contains(&(START + log.block)) && any(0) && any(1)
                };
                let shown = |log: &Log| {
                    let topics: Vec<String> = log.topics.iter().map(|t| hex(t)).collect();
                    json!({
                        "address": hex(&log.emitter),
                        "blockNumber": format!("{:#x}", START + log.block),
                        "topics": topics,
                        "data": hex(&log.data),
                    })
                };
                self.logs.iter().filter(asked).map(shown).collect()
            }
            other => panic!("the follower called {other}"),
        }
    }

    /// What a beacon node answers: every blob of the block, whichever was
    /// asked for.
    fn blobs(&self, path: &str) -> Value {
        let root = path.strip_prefix("/eth/v1/beacon/blobs/").unwrap();
        let (root, query) = root.split_once('?').unwrap();
        assert!(query.starts_with("versioned_hashes=0x01"), "{query}");
        let of_block = |(block, _): &&(u64, Vec<u8>)| hex(&word(START + block)) == root;
        let blobs = self.blobs.iter().filter(of_block);
        json!({"data": blobs.map(|(_, blob)| hex(blob)).collect::<Vec<_>>()})
    }
}

/// Serve `chain` as a node does, open its inbox, and keep promises in `dir`.
pub(crate) fn serve(chain: &Arc<Mutex<Chain>>, dir: &Path) -> Source {
    let server = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", server.local_addr().unwrap());
    let chain = Arc::clone(chain);
    std::thread::spawn(move || {
        for client in server.incoming() {
            let mut client = BufReader::new(client.unwrap());
            let mut length = 0;
            let mut target = String::new();
            client.read_line(&mut target).unwrap();
            loop {
                let mut line = String::new();
                client.read_line(&mut line).unwrap();
                if let Some(value) = line.strip_prefix("Content-Length: ") {
                    length = value.trim().parse().unwrap();
                }
                if line == "\r\n" {
                    break;
                }
            }
            let mut body = vec![0; length];
            client.read_exact(&mut body).unwrap();
            let mut chain = chain.lock().unwrap();
            let answer = if let Some(path) = target.strip_prefix("GET ") {
                chain.blobs(path.split(' ').next().unwrap())
            } else {
                let request: Value = serde_json::from_slice(&body).unwrap();
                let method = request["method"].as_str().unwrap();
                let result = chain.answer(method, &request["params"]);
                json!({"jsonrpc": "2.0", "id": request["id"], "result": result})
            };
            drop(chain);
            write!(client.get_mut(), "HTTP/1.1 200 OK\r\n\r\n{answer}").unwrap();
        }
    });
    Source {
        inbox: Inbox::open(Rpc::new(&url).unwrap(), ADDRESS).unwrap(),
        blobs: Blobs::new(&[&url], None).unwrap(),
        promises: Store::open(dir.join("promises")).unwrap(),
        local_nodes: true,
    }
}
