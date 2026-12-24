// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! An L1 node with one contract, `KnomosisInbox`, for the tests.

use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::sync::{Arc, Mutex};

use knomosis_l1::inbox::{Inbox, Word};
use knomosis_l1::rpc::Rpc;
use serde_json::{json, Value};

/// The contract's address.
pub(crate) const ADDRESS: [u8; 20] = [0xA1; 20];

/// The block that turn 0 opens in.
const START: u64 = 1000;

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
    /// Every log.
    pub(crate) logs: Vec<Log>,
}

fn hex(bytes: &[u8]) -> String {
    format!("0x{}", hex::encode(bytes))
}

impl Chain {
    /// What a node answers to a call.
    fn answer(&self, method: &str, params: &Value) -> Value {
        match method {
            "eth_blockNumber" => json!(format!("{:#x}", START + self.head)),
            "eth_call" => {
                assert_eq!(params[0]["to"], hex(&ADDRESS));
                // The selector of `START()`, as `cast sig` gives it.
                assert_eq!(params[0]["data"], "0xba9a061a");
                json!(format!("{START:#066x}"))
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
                    blocks.contains(&(START + log.block))
                        && filter["topics"][0].as_array().unwrap().contains(&topics[0])
                        && filter["topics"][1] == topics[1]
                };
                let shown = |log: &Log| {
                    let topics: Vec<String> = log.topics.iter().map(|t| hex(t)).collect();
                    json!({"address": hex(&log.emitter), "topics": topics, "data": hex(&log.data)})
                };
                self.logs.iter().filter(asked).map(shown).collect()
            }
            other => panic!("the follower called {other}"),
        }
    }
}

/// Serve `chain` as a node does, and open its inbox.
pub(crate) fn serve(chain: &Arc<Mutex<Chain>>) -> Inbox {
    let server = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", server.local_addr().unwrap());
    let chain = Arc::clone(chain);
    std::thread::spawn(move || {
        for client in server.incoming() {
            let mut client = BufReader::new(client.unwrap());
            let mut length = 0;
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
            let request: Value = serde_json::from_slice(&body).unwrap();
            let method = request["method"].as_str().unwrap();
            let result = chain.lock().unwrap().answer(method, &request["params"]);
            let answer = json!({"jsonrpc": "2.0", "id": request["id"], "result": result});
            write!(client.get_mut(), "HTTP/1.1 200 OK\r\n\r\n{answer}").unwrap();
        }
    });
    Inbox::open(Rpc::new(&url).unwrap(), ADDRESS).unwrap()
}
