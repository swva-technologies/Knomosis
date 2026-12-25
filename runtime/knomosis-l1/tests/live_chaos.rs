// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The claims of `live_claims` with everything going wrong that can.
//!
//! In a storm L1 takes blocks back every now and then, whatever is in them.
//! One in forty answers of the L1 node and the beacon node is lost, cut short,
//! late or an error.  And `knomosis-l1 --watch` is killed every few seconds,
//! and started again.  It still has the bond of every cheat burned, claims the
//! period itself, says nothing false, and settles the true roots.
//!
//! `KNOMOSIS_CHAOS_SEED`, a number, makes another storm.
//!
//! `scripts/verify_posting.sh` starts the node and runs this test.  Without
//! `KNOMOSIS_L1_MANIFEST`, the deployment's manifest, it reports SKIPPED.

#![cfg(unix)]

mod claims;
#[allow(dead_code)] // the other tests need the rest
mod host;
#[allow(dead_code)]
mod live;

use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::OpenOptionsExt;
use std::process::{Child, Command};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use claims::{key, Story, FINAL};
use knomosis_l1::claims::{period_closes, STAND_BLOCKS};
use live::{hex, wait_for, L1, NODE};
use serde_json::json;

/// The watcher's key.
const WATCHER: u8 = 0x31;

/// How long L1 takes for a block here.
const BLOCK: Duration = Duration::from_millis(150);

/// What goes wrong, and when.
struct Weather {
    /// Whether anything does.
    storm: AtomicBool,
    /// Whether the test is over.
    over: AtomicBool,
    dice: AtomicU64,
    /// Held while blocks are taken back.  The node refuses a question that it
    /// was asked before that and answers after.
    back: Mutex<()>,
}

impl Weather {
    /// A number below `sides` (`SplitMix64`).
    fn roll(&self, sides: u64) -> u64 {
        let step = 0x9E37_79B9_7F4A_7C15;
        let mut z = self.dice.fetch_add(step, Ordering::Relaxed);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        (z ^ (z >> 31)) % sides
    }

    /// Whether this is one of the times, one in `often`, that something does.
    fn strikes(&self, often: u64) -> bool {
        self.storm.load(Ordering::Relaxed) && self.roll(often) == 0
    }

    fn is_over(&self) -> bool {
        self.over.load(Ordering::Relaxed)
    }
}

/// Bring one HTTP request to a server, and its answer back, if nothing goes
/// wrong.
fn pass(weather: &Weather, client: TcpStream, server: &str) -> std::io::Result<()> {
    let mut client = BufReader::new(client);
    let (mut request, mut length) = (Vec::new(), 0);
    while !request.ends_with(b"\r\n\r\n") {
        let mut line = String::new();
        if client.read_line(&mut line)? == 0 {
            return Ok(());
        }
        if let Some(number) = line.strip_prefix("Content-Length: ") {
            length = number.trim().parse().unwrap();
        }
        request.extend(line.as_bytes());
    }
    let mut body = vec![0; length];
    client.read_exact(&mut body)?;
    request.extend(body);

    let fault = weather.strikes(40).then(|| weather.roll(5));
    if fault == Some(0) {
        return Ok(());
    }
    let mut server = TcpStream::connect(server)?;
    server.write_all(&request)?;
    let mut answer = Vec::new();
    server.read_to_end(&mut answer)?;
    match fault {
        Some(1) => answer.clear(),
        Some(2) => answer.truncate(answer.len() / 2),
        Some(3) => answer = b"HTTP/1.1 503 Service Unavailable\r\n\r\n".to_vec(),
        Some(_) => std::thread::sleep(4 * BLOCK),
        None => {}
    }
    client.get_mut().write_all(&answer)
}

/// A way to a server, on which things go wrong.
fn way(weather: &Arc<Weather>, url: &str) -> String {
    let server = url.strip_prefix("http://").unwrap().to_owned();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let way = format!("http://{}", listener.local_addr().unwrap());
    let weather = Arc::clone(weather);
    std::thread::spawn(move || {
        for client in listener.incoming() {
            let (weather, server) = (Arc::clone(&weather), server.clone());
            // Whoever asked may have been killed.
            std::thread::spawn(move || pass(&weather, client.unwrap(), &server));
        }
    });
    way
}

/// The program, which is killed with the test.
struct Watching(Child);

impl Drop for Watching {
    fn drop(&mut self) {
        self.0.kill().unwrap();
        self.0.wait().unwrap();
    }
}

/// Run the watcher, and kill it every few seconds.
fn watch(weather: &Weather, story: &Story, ways: &[String; 2]) {
    let file = story.dir.path().join("key");
    std::fs::OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .mode(0o600)
        .open(&file)
        .and_then(|mut file| write!(file, "{}", hex::encode([WATCHER; 32])))
        .unwrap();
    while !weather.is_over() {
        let program = Command::new(env!("CARGO_BIN_EXE_knomosis-l1"))
            .args(["--watch", "--claim", "--l1-rpc", &ways[0]])
            .args(["--l1-beacon", &ways[1], "--inbox", &hex(&story.l1.address)])
            .arg("--host-socket")
            .arg(story.dir.path().join("l1.sock"))
            .arg("--key-file")
            .arg(&file)
            .spawn();
        let mut program = Watching(program.unwrap());
        // Three to eight seconds, for a program that looks at L1 every second.
        let mut left = 30 + weather.roll(50);
        // It stops by itself when L1 does not answer at its start.
        while left != 0 && program.0.try_wait().unwrap().is_none() {
            std::thread::sleep(Duration::from_millis(100));
            if weather.is_over() {
                return;
            }
            left -= u64::from(weather.storm.load(Ordering::Relaxed));
        }
    }
}

/// Mine, and take some blocks back every now and then.
fn mine(weather: &Weather, l1: &L1) {
    while !weather.is_over() {
        l1.tell("anvil_mine", &json!(["0x1"]));
        if weather.strikes(12) {
            let _back = weather.back.lock();
            l1.tell("anvil_rollback", &json!([1 + weather.roll(6)]));
        }
        std::thread::sleep(BLOCK);
    }
}

/// Wait until something holds in a storm, and again when the storm is over and
/// nothing is taken back any more.
fn survives(weather: &Weather, story: &Story, ways: &[String; 2], holds: &dyn Fn() -> bool) {
    /// Ends what runs beside the test, however that ends.
    struct End<'a>(&'a Weather);
    impl Drop for End<'_> {
        fn drop(&mut self) {
            self.0.over.store(true, Ordering::Relaxed);
        }
    }
    let holds = || {
        let _back = weather.back.lock();
        holds()
    };
    weather.over.store(false, Ordering::Relaxed);
    std::thread::scope(|scope| {
        let _end = End(weather);
        weather.storm.store(true, Ordering::Relaxed);
        scope.spawn(|| watch(weather, story, ways));
        scope.spawn(|| mine(weather, &story.l1));
        wait_for("not in a storm", holds);
        weather.storm.store(false, Ordering::Relaxed);
        wait_for("not after it", holds);
    });
}

#[test]
fn a_storm_changes_nothing() {
    let Some(story) = Story::begin() else {
        return;
    };
    let l1 = &story.l1;
    let seed = std::env::var("KNOMOSIS_CHAOS_SEED").map_or(0, |seed| seed.parse().unwrap());
    eprintln!("KNOMOSIS_CHAOS_SEED={seed}");
    let weather = Arc::new(Weather {
        storm: AtomicBool::new(false),
        over: AtomicBool::new(false),
        dice: AtomicU64::new(seed),
        back: Mutex::new(()),
    });
    let ways = [NODE, &l1.beacon].map(|url| way(&weather, url));

    // What the storm is not to take back is final when it begins.
    let watcher = key(WATCHER);
    l1.enrich(&watcher.address());
    let own = l1.lock(&watcher);
    l1.mine_to(period_closes(0) + FINAL);
    let truth = story.truth();
    let cheaters = story.cheat(&truth);
    l1.mine_to(l1.inbox.head().unwrap() + FINAL);
    survives(&weather, &story, &ways, &|| {
        let burned = cheaters.iter().all(|bond| !l1.is_locked(*bond));
        burned && l1.claimed(own).is_some()
    });

    // The week passes.
    let settles = l1.inbox.head().unwrap() + STAND_BLOCKS;
    l1.jump_to(story.dir.path(), settles);
    l1.mine_to(settles + FINAL);
    let marker = || l1.inbox.marker().unwrap();
    survives(&weather, &story, &ways, &|| 5 < marker());
    story.settled(&truth);
    // A node answers for a withdrawal once its period has settled for good.
    l1.mine_to(l1.inbox.head().unwrap() + FINAL);
    story.paid();
    assert!(l1.is_locked(own));
}
