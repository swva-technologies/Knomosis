// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The programs as an operator runs them, from a deposit to a withdrawal.
//!
//! A local L1 node has the whole suite, deployed as on Sepolia, and
//! `scripts/knomosis_l2_sepolia_stack.sh` starts everything else: the host with
//! the ledger, `knomosis-l1` with a sequencer's seat and once more as a watcher
//! that claims, the indexer and the gateway.  A user queues a key and deposits
//! on L1, and from there on knows only the gateway: it shows the deposit, takes
//! a signed withdrawal, shows that before L1 has it, and a week later answers
//! with the L1 call that pays it.  Every program is killed once in between.
//!
//! `scripts/e2e.sh` builds the programs, starts the node and runs this test.
//! Without `KNOMOSIS_L1_MANIFEST`, the deployment's manifest, it reports
//! SKIPPED.

#![cfg(unix)]

#[allow(dead_code)] // the other tests need the rest
mod claims;
#[allow(dead_code)]
mod host;
#[allow(dead_code)]
mod live;

use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::time::{Duration, Instant};

use claims::{key, FINAL};
use host::{production_binary, ACCOUNT};
use knomosis_action::action::{Action, EthAddress, Limits};
use knomosis_action::encoding::encode_signed_action;
use knomosis_action::key::ActionKey;
use knomosis_action::typed_action::signing_input;
use knomosis_amount::Amount;
use knomosis_l1::claims::{period_closes, STAND_BLOCKS};
use knomosis_l1::inbox::{word, Address, PERIOD_TURNS, TURN_BLOCKS};
use live::{hex, start_of, ETHER, L1, NODE};
use serde_json::{json, Value};
use tempfile::TempDir;

/// What the gateway asks of its clients.
const TOKEN: &str = "0123456789abcdef";

/// The user's account.
const USER: u64 = ACCOUNT + 1;

/// Who gets the withdrawal on L1, and how much that is.
const PAID: (Address, u128) = ([0x77; 20], ETHER / 10);

/// The stack, until the test ends.
struct Stack {
    script: Child,
    gateway: SocketAddr,
    dir: TempDir,
}

/// A port on this machine that nothing uses.
fn free_port() -> SocketAddr {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.local_addr().unwrap()
}

impl Stack {
    /// Start it with a sequencer's key and a watcher's.
    fn start(l1: &L1, binary: &Path, sequencer: [u8; 32], watcher: [u8; 32]) -> Self {
        let dir = tempfile::tempdir().unwrap();
        let key_file = |name: &str, secret: [u8; 32]| -> PathBuf {
            let path = dir.path().join(name);
            std::fs::write(&path, hex::encode(secret)).unwrap();
            std::fs::set_permissions(&path, PermissionsExt::from_mode(0o600)).unwrap();
            path
        };
        let alert = dir.path().join("alert");
        std::fs::write(&alert, "#!/bin/sh\necho \"$1\" >> \"${0%/*}/told\"\n").unwrap();
        std::fs::set_permissions(&alert, PermissionsExt::from_mode(0o700)).unwrap();
        let gateway = free_port();
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let programs = Path::new(env!("CARGO_BIN_EXE_knomosis-l1")).parent();
        let script = Command::new(root.join("scripts/knomosis_l2_sepolia_stack.sh"))
            .env(
                "MANIFEST",
                std::env::var_os("KNOMOSIS_L1_MANIFEST").unwrap(),
            )
            .env("RUNDIR", dir.path().join("run"))
            .env("KNOMOSIS_BIN", binary)
            .env("RUST_BIN_DIR", programs.unwrap())
            .env("HOST_ADDR", free_port().to_string())
            .env("EVENTS_ADDR", free_port().to_string())
            .env("GW_LISTEN", gateway.to_string())
            .env("GW_TOKEN", TOKEN)
            .env("L1_RPC_URL", NODE)
            .env("L1_BEACON_URL", &l1.beacon)
            .env("SEQUENCER_KEY_FILE", key_file("sequencer", sequencer))
            .env("WATCHER_KEY_FILE", key_file("watcher", watcher))
            .env("CLAIM", "1")
            .env("ALERT_CMD", alert)
            .spawn()
            .unwrap();
        let stack = Self {
            script,
            gateway,
            dir,
        };
        until("the gateway is not ready", || {
            TcpStream::connect(gateway).is_ok() && stack.get("/readyz").0 == 200
        });
        stack
    }

    /// Send the gateway a request.
    fn ask(&self, method: &str, path: &str, body: &[u8]) -> (u16, Value) {
        let mut stream = TcpStream::connect(self.gateway).unwrap();
        let head = format!(
            "{method} {path} HTTP/1.1\r\nHost: gateway\r\nAuthorization: Bearer {TOKEN}\r\n\
             Content-Type: application/octet-stream\r\nContent-Length: {}\r\n\
             Connection: close\r\n\r\n",
            body.len(),
        );
        stream.write_all(&[head.as_bytes(), body].concat()).unwrap();
        let mut answer = String::new();
        stream.read_to_string(&mut answer).unwrap();
        let (head, body) = answer.split_once("\r\n\r\n").unwrap();
        let status = head.split(' ').nth(1).unwrap().parse().unwrap();
        (status, serde_json::from_str(body).unwrap_or(Value::Null))
    }

    fn get(&self, path: &str) -> (u16, Value) {
        self.ask("GET", path, &[])
    }

    /// Kill a program at once, and wait until the script has started it again.
    fn kill(&self, name: &str) {
        let file = self.dir.path().join("run").join(format!("{name}.pid"));
        let id = || std::fs::read_to_string(&file).unwrap();
        let old = id();
        let killed = Command::new("kill").args(["-9", old.trim()]).status();
        assert!(killed.unwrap().success(), "{name}");
        until("a program is not started again", || {
            !id().is_empty() && id() != old
        });
    }

    /// The user's ether on the ledger, and whether that is still confirming.
    fn balance(&self) -> (u128, bool) {
        let (status, view) = self.get(&format!("/v1/actors/{USER}/balances/0"));
        assert_eq!(status, 200, "{view}");
        let amount = view["amount"].as_str().unwrap().parse().unwrap();
        (amount, view["confirming"].as_bool().unwrap())
    }
}

impl Drop for Stack {
    fn drop(&mut self) {
        if std::thread::panicking() {
            for file in std::fs::read_dir(self.dir.path().join("run")).unwrap() {
                let path = file.unwrap().path();
                if path.extension().is_some_and(|extension| extension == "out") {
                    let said = std::fs::read_to_string(&path).unwrap();
                    let last: Vec<_> = said.lines().rev().take(20).collect();
                    eprintln!("--- {} (newest first)\n{}", path.display(), last.join("\n"));
                }
            }
        }
        // It stops what it has started.
        let id = self.script.id().to_string();
        let _ = Command::new("kill").arg(id).status();
        let _ = self.script.wait();
    }
}

/// Wait until something holds.  The programs look at L1 once a second.
fn until(what: &str, holds: impl Fn() -> bool) {
    let deadline = Instant::now() + Duration::from_mins(2);
    while !holds() {
        assert!(Instant::now() < deadline, "{what}");
        std::thread::sleep(Duration::from_millis(200));
    }
}

/// The same, with a block a second.
fn until_mined(l1: &L1, what: &str, holds: impl Fn() -> bool) {
    until(what, || {
        l1.tell("anvil_mine", &json!(["0x1"]));
        std::thread::sleep(Duration::from_millis(800));
        holds()
    });
}

/// The user's withdrawal, signed.
fn withdrawal(user: &ActionKey, deployment: &[u8]) -> Vec<u8> {
    let action = Action::Withdraw {
        r: 0,
        sender: USER,
        amount: Amount::from_u128(PAID.1),
        recipient_l1: EthAddress(PAID.0),
        max_fee: Amount::from_u128(0),
    };
    let input = signing_input(&action, USER, 0, Limits::NONE, deployment).unwrap();
    let signature = user.sign_keccak256(&input);
    encode_signed_action(&action, USER, 0, Limits::NONE, &signature).unwrap()
}

#[test]
fn a_deposit_comes_back_out() {
    let (Some(binary), Some(l1)) = (production_binary(), L1::open()) else {
        return;
    };
    let (sequencer, watcher, user) = (key(0x42), key(0x31), key(0x43));
    // The sequencer needs an account to be paid into.
    let first_turn = 2 * PERIOD_TURNS;
    l1.join(sequencer.address(), ACCOUNT, &sequencer, first_turn);
    l1.enter(sequencer.address(), 0);
    l1.enrich(&watcher.address());
    let bond = l1.lock(&watcher);
    let stack = Stack::start(&l1, &binary, [0x42; 32], [0x31; 32]);

    // The seat has every turn of the third period, once it has drawn for it.
    l1.mine_to((first_turn - PERIOD_TURNS / 2) * TURN_BLOCKS);
    until("nobody drew", || l1.inbox.draw(2).unwrap() != [0; 32]);

    // The user finds its account by its address, with the key it queued and
    // half of its deposit.
    l1.join(user.address(), USER, &user, first_turn);
    l1.deposit(user.address());
    // The queue is run some turns later.
    l1.mine_to(l1.inbox.head().unwrap() + 4 * TURN_BLOCKS);
    let own = format!("/v1/addresses/{}", hex(&user.address()));
    until("the account has no key", || {
        stack.get(&own).1["signerAddress"] == json!(hex(&user.address()))
    });
    assert_eq!(stack.get(&own).1["actorId"], json!(USER.to_string()));
    let deposited = ETHER / 4;
    until("the deposit does not show", || {
        stack.balance() == (deposited, true)
    });

    // The gateway takes the withdrawal once the turn is open, and shows it
    // while L1 knows nothing of it.
    l1.mine_to(first_turn * TURN_BLOCKS);
    let signed = withdrawal(&user, &l1.deployment);
    let submit = || stack.ask("POST", "/v1/actions", &signed).1;
    until("the withdrawal is refused", || {
        let verdict = submit();
        if verdict["accepted"] == json!(true) {
            assert_eq!(
                verdict["seq"],
                json!((start_of(first_turn) + 1).to_string())
            );
        }
        verdict["accepted"] == json!(true)
    });
    assert_eq!(submit()["reason"], json!("NonceSpent"));
    until("the withdrawal does not show", || {
        stack.balance() == (deposited - PAID.1, true)
    });
    assert_eq!(l1.inbox.slots(first_turn).unwrap(), 0);

    // Whatever stops is started again, and nothing is lost.  The operator hears
    // of it.
    let programs = ["gateway", "indexer", "l1", "watcher", "host"];
    for name in programs {
        stack.kill(name);
    }
    until("the withdrawal is forgotten", || {
        TcpStream::connect(stack.gateway).is_ok()
            && stack.get("/readyz").0 == 200
            && stack.balance() == (deposited - PAID.1, true)
    });
    let told = std::fs::read_to_string(stack.dir.path().join("told")).unwrap();
    for name in programs {
        let stopped = format!("{name} stopped");
        assert!(
            told.lines().any(|line| line.starts_with(&stopped)),
            "{told}"
        );
    }

    // The sequencer posts it, and it becomes final.
    l1.mine_to((first_turn + 1) * TURN_BLOCKS);
    until_mined(&l1, "the turn is not posted", || {
        l1.inbox.slots(first_turn).unwrap() == 1
    });
    l1.mine_to((first_turn + 2) * TURN_BLOCKS + FINAL);
    until_mined(&l1, "the withdrawal is not final", || {
        stack.balance() == (deposited - PAID.1, false)
    });

    // The watcher claims the period, and a week later it settles.
    let period = first_turn / PERIOD_TURNS;
    l1.mine_to(period_closes(period) + FINAL);
    let claims = || {
        let mut claims = l1.claim_logs(bond).into_iter();
        claims.any(|claim| claim["topics"][2] == json!(hex(&word(period))))
    };
    until_mined(&l1, "nobody claims", claims);
    let paying = || stack.get("/v1/withdrawals/0");
    assert_eq!(paying().0, 404);
    let made = l1.inbox.head().unwrap();
    l1.jump_to(stack.dir.path(), made + STAND_BLOCKS);
    // The node has no final block until that many follow the jump.
    l1.mine_to(made + STAND_BLOCKS + FINAL);
    until_mined(&l1, "the period does not settle", || {
        period < l1.inbox.marker().unwrap()
    });

    // Anybody sends the call that the gateway has for it.
    until_mined(&l1, "the withdrawal has no call", || paying().0 == 200);
    let call = paying().1["calldata"].as_str().unwrap().to_owned();
    assert_eq!(l1.balance(&PAID.0), 0);
    let call = hex::decode(&call[2..]).unwrap();
    l1.send(key(0x51).address(), "KnomosisBridge", &call, 0);
    assert_eq!(l1.balance(&PAID.0), PAID.1);
}
