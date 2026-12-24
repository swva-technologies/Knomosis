// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The `--dev` mock-upstream profile (§9.3).
//! An L1 node for the `--dev` profile and the tests.  Its one contract is a
//! `KnomosisInbox` that knows which account an address has.

use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::thread::JoinHandle;

use knomosis_l1::inbox::{call_data, word, Accounts, Address};
use knomosis_l1::rpc::Rpc;
use serde_json::Value;

use crate::events::decode::hex;

/// Where the inbox is.
const INBOX: Address = [0xA1; 20];

/// The longest request read.
const MAX_REQUEST_BYTES: u64 = 4096;

/// The node, until it is dropped.
#[derive(Debug)]
pub struct MockL1 {
    accounts: Accounts,
    stop: Arc<AtomicBool>,
    serving: Option<JoinHandle<()>>,
}

impl MockL1 {
    /// Listen on a free loopback port, for an inbox that has given each of
    /// these addresses its account.
    ///
    /// # Errors
    ///
    /// There is no port or no thread.
    pub fn start(owners: &[(Address, u64)]) -> std::io::Result<Self> {
        let listener = TcpListener::bind("127.0.0.1:0")?;
        let url = format!("http://{}", listener.local_addr()?);
        let rpc = Rpc::new(&url).map_err(std::io::Error::other)?;
        let stop = Arc::new(AtomicBool::new(false));
        let (stopped, owners) = (Arc::clone(&stop), owners.to_vec());
        let serving = std::thread::Builder::new()
            .name("knx-gw-mock-l1".to_owned())
            .spawn(move || {
                for peer in listener.incoming().flatten() {
                    if stopped.load(Ordering::SeqCst) {
                        break;
                    }
                    // Whoever hangs up gets no answer.
                    let _ = answer(&peer, &owners);
                }
            })?;
        Ok(Self {
            accounts: Accounts { rpc, inbox: INBOX },
            stop,
            serving: Some(serving),
        })
    }

    /// How to ask it.
    #[must_use]
    pub fn accounts(&self) -> &Accounts {
        &self.accounts
    }
}

impl Drop for MockL1 {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        // Wakes the thread, which then closes the port.
        let _ = self.accounts.of(&[0; 20]);
        if let Some(serving) = self.serving.take() {
            let _ = serving.join();
        }
    }
}

/// Answer one call of `accountOf`.
fn answer(mut peer: &TcpStream, owners: &[(Address, u64)]) -> std::io::Result<()> {
    let mut request = BufReader::new(peer.take(MAX_REQUEST_BYTES));
    let mut length = 0;
    let mut line = String::new();
    while request.read_line(&mut line)? != 0 && !line.trim().is_empty() {
        if let Some(value) = line.strip_prefix("Content-Length: ") {
            length = value.trim().parse().unwrap_or(0);
        }
        line.clear();
    }
    let mut body = Vec::new();
    request.take(length).read_to_end(&mut body)?;
    let call: Value = serde_json::from_slice(&body)?;
    let data = call["params"][0]["data"].as_str().unwrap_or_default();
    let asked = |(owner, _): &&(Address, u64)| {
        let mut argument = [0; 32];
        argument[12..].copy_from_slice(owner);
        let call = call_data("accountOf(address)", &[argument]);
        data == hex(&call)
    };
    let account = owners.iter().find(asked).map_or(0, |(_, account)| *account);
    let body = format!(
        r#"{{"jsonrpc":"2.0","id":1,"result":"{}"}}"#,
        hex(&word(account))
    );
    write!(peer, "HTTP/1.0 200 OK\r\n\r\n{body}")
}
