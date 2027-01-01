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
//! them, the second with the blobs of the first.  Five others work together
//! against them, and each claims something false: another root after the queue's
//! segment, the same once more, another root at the end alone, another root to
//! start from, and too few roots.  The first watcher alone has all their bonds
//! burned, though a segment does not fit into one of its transactions.  A week
//! later the true roots settle, and the empty periods after them.  Somebody
//! else has claimed them too, by hand, and is paid for it a day after.
//!
//! Somebody also buys the withdrawal that one of the people made.  Its
//! recipient has the money before anything settles, and the buyer after.
//!
//! In a later period a sequencer posts a turn so long that a claim of the
//! period needs more blobs than L1 takes in a transaction.
//!
//! `scripts/e2e.sh` starts the node and runs this test.  Without
//! `KNOMOSIS_L1_MANIFEST`, the deployment's manifest, it reports SKIPPED.

#![cfg(unix)]

#[allow(dead_code)] // the other tests need the rest
mod claims;
#[allow(dead_code)]
mod host;
#[allow(dead_code)]
mod live;

use std::path::Path;

use claims::{key, Story, FINAL, PAID};
use knomosis_action::key::ActionKey;
use knomosis_blob::{BlobProver, BLOB_BYTES};
use knomosis_kernel_process::wire::MadeRequest;
use knomosis_l1::blobs::Blobs;
use knomosis_l1::buyer::Buyer;
use knomosis_l1::claims::{period_closes, EXIT_BLOCKS, PERIOD_BLOCKS, STAND_BLOCKS};
use knomosis_l1::exit::{Exit, ExitError};
use knomosis_l1::inbox::{call_data, word, Address, PERIOD_TURNS, TURN_BLOCKS};
use knomosis_l1::terms::{Owner, Purse, Terms};
use knomosis_l1::watcher::Watcher;
use live::{hex, wait_for, L1, POLL};
use serde_json::{json, Value};

/// What the first watcher puts in a transaction: enough to run a few of the
/// queue's actions, but not all of its segment, which takes 770,000.
const LITTLE_GAS: u64 = 600_000;

/// The period whose claim takes two transactions, the first in which somebody
/// who entered in the first period has turns.
const BUSY: u64 = 2;

/// The first person, who has account 4 and deposits.
const OWNER: Address = [4; 20];

/// Who sells a withdrawal by hand, and who buys it.
const SELLER: Address = [0x78; 20];
const HOLDER: Address = [0x79; 20];

/// The blocks after which anybody can say that a period that began before is
/// stuck: 23 days after its end.
const STUCK: u64 = EXIT_BLOCKS + PERIOD_BLOCKS * 2;

/// The blocks between that and the closing of the chain: eight days.
const NOTICE: u64 = STAND_BLOCKS + 7200;

/// Watch the claims for the host whose files are in `dir`, with a key that has
/// some ether, and maybe claim too.
fn watch(l1: &L1, dir: &Path, key: ActionKey, max_gas: u64, claims: bool) {
    l1.enrich(&key.address());
    let watcher = Watcher::new(l1.inbox.clone(), Blobs::new(&[&l1.beacon], None).unwrap()).unwrap();
    let watcher = watcher.acting(key, None, claims).with_max_gas(max_gas);
    let socket = dir.join("l1.sock");
    std::thread::spawn(move || watcher.watch(&socket, POLL));
}

/// Buy withdrawals of ether for the host whose files are in `dir`, for a fee of
/// 5 wei.
fn buy(l1: &L1, dir: &Path, key: ActionKey) {
    l1.enrich(&key.address());
    let terms = Terms {
        resource: 0,
        most: PAID.1,
        least: 5,
        millionths: 0,
    };
    let buyer = Buyer::new(l1.inbox.clone(), key, vec![terms], u64::MAX).unwrap();
    let socket = dir.join("l1.sock");
    std::thread::spawn(move || buyer.buy(&socket, POLL));
}

/// Post two blobs of nothing in the first turn of the [`BUSY`] period, for the
/// only one with a seat.
fn post_long_turn(l1: &L1, sequencer: &ActionKey) {
    let anybody = [0xB9; 20];
    let turn = BUSY * PERIOD_TURNS;
    l1.mine_to((turn - PERIOD_TURNS / 2) * TURN_BLOCKS);
    if l1.inbox.draw(BUSY).unwrap() == [0; 32] {
        l1.send(
            anybody,
            "KnomosisInbox",
            &l1.inbox.drawing(BUSY - 1).unwrap(),
            0,
        );
    }
    l1.mine_to((turn + 1) * TURN_BLOCKS);
    let blank = || BlobProver::new(&vec![0; BLOB_BYTES]).unwrap();
    let post = call_data("post(uint256,uint256)", &[word(turn), word(2048)]);
    l1.enrich(&sequencer.address());
    l1.send_blobs(sequencer, "KnomosisInbox", post, &[blank(), blank()]);
    wait_for("the long turn is not posted", || {
        l1.inbox.slots(turn).unwrap() == 2048
    });
}

#[test]
fn only_true_roots_settle() {
    let Some(story) = Story::begin() else {
        return;
    };
    let (l1, dir) = (&story.l1, story.dir.path());
    withdraw_more(l1);
    let sequencer = key(0x34);
    l1.enter(sequencer.address());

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
    let owner = first.address();
    watch(l1, dir, first, LITTLE_GAS, true);
    l1.mine_to(period_closes(0));
    assert!(l1.claimed(bonds[0]).is_none());
    l1.mine_to(period_closes(0) + FINAL);
    until("nobody claims", &|| l1.claimed(bonds[0]).is_some());

    let truth = story.truth();
    let third = key(0x36);
    l1.enrich(&third.address());
    let by_hand = l1.lock(&third);
    l1.claim(&third, by_hand, truth.start, &truth.elements);
    let (recipient, amount) = PAID;
    assert_eq!(l1.balance(&recipient), 0);
    buy(l1, dir, key(0x33));
    until("nobody buys", &|| l1.balance(&recipient) != 0);
    let price = l1.balance(&recipient);
    assert!((amount - 9..=amount - 5).contains(&price), "{price}");
    buy_by_hand(&story);
    let cheaters = story.cheat(&truth);
    let made = l1.inbox.head().unwrap();
    let others = |of: &str| of.contains("other roots of period 0");
    let found = l1.problems(dir, Vec::new());
    assert_eq!(
        found.iter().filter(|line| others(line)).count(),
        cheaters.len(),
        "{found:?}"
    );
    l1.mine_to(made + FINAL);
    for bond in &cheaters {
        until("a cheater keeps its bond", &|| !l1.is_locked(*bond));
    }
    // The refuter kept a root on the way.
    let turn = word(story.at.turn.into());
    let kept = |slots: u64| {
        let head = [turn, word(0), truth.start, word(slots)];
        let reached = "reached(uint256,uint256,bytes32,uint256)";
        l1.ask("KnomosisRefuter", reached, &head)[..32] == word(1)
    };
    assert!((1..4).any(kept), "the segment ran in one transaction");

    // The second watcher joins the first one's claim.
    watch(l1, dir, second, 1 << 24, true);
    until("nobody joins", &|| l1.claimed(bonds[1]).is_some());
    assert_eq!(l1.claimed(bonds[1]), l1.claimed(bonds[0]));

    watch(l1, dir, third, 1 << 24, false);

    // Only the true claim is left, and the watcher has little ether.
    let purse = |least| vec![Purse { owner, least }];
    assert_eq!(l1.problems(dir, purse(1)), [""; 0]);
    let poor = l1.problems(dir, purse(u128::MAX));
    assert!(
        poor.len() == 1 && poor[0].contains(" wei, and should have "),
        "{poor:?}"
    );

    // The roots after a turn of 512 segments and 59 of one take eight blobs.
    post_long_turn(l1, &sequencer);
    l1.mine_to(period_closes(BUSY) + FINAL);
    let of_busy = |bond| {
        let mut logs = l1.claim_logs(bond);
        logs.retain(|log| log["topics"][2] == hex(&word(BUSY)));
        logs
    };
    // The word before the blobs says since when a claim has all of them.  Nobody
    // may be about to send something when the time jumps.
    let is_whole = |log: &Value| {
        let data = hex::decode(&log["data"].as_str().unwrap()[2..]).unwrap();
        data[6 * 32..7 * 32] != [0; 32]
    };
    until("nobody claims all of the long turn", &|| {
        bonds
            .iter()
            .all(|bond| of_busy(*bond).last().is_some_and(is_whole))
    });
    assert!(bonds.iter().any(|bond| of_busy(*bond).len() == 2));
    let made = l1.inbox.head().unwrap();

    // The week passes.
    let marker = || l1.inbox.marker().unwrap();
    assert_eq!(marker(), 0);
    assert!(story.node.process.withdrawal(0).unwrap().is_none());
    l1.jump_to(dir, made + STAND_BLOCKS);
    l1.mine_to(made + STAND_BLOCKS + FINAL);
    until("the period does not settle", &|| marker() != 0);
    story.settled(&truth);
    until("the buyer does not collect", &|| {
        l1.ask("KnomosisBridge", "isRedeemed(uint64)", &[word(0)]) == word(1)
    });
    assert_eq!(l1.balance(&recipient), price);
    until("empty periods do not settle", &|| 5 < marker());
    assert!(bonds.iter().all(|bond| l1.is_locked(*bond)));

    collects(l1, dir);
    everybody_leaves(l1, dir);
}

/// Somebody that has claimed but does not go on is paid a day later.
fn collects(l1: &L1, dir: &Path) {
    let pot = || l1.ask("KnomosisInbox", "pot()", &[]);
    let full = pot();
    l1.jump_to(dir, l1.inbox.head().unwrap() + 4 * PERIOD_BLOCKS);
    wait_for("nobody collects", || {
        l1.tell("anvil_mine", &json!(["0x1"]));
        pot() != full
    });
}

/// Two withdrawals that the buyer does not want, since they give nothing for
/// being paid at once.  One goes to who makes it, the other to [`SELLER`].
fn withdraw_more(l1: &L1) {
    for recipient in [OWNER, SELLER] {
        let [person, ..] = OWNER;
        let action = [&[14, 0, 1, person, 2, 0, 1], &recipient[..], &[0]].concat();
        l1.queue(OWNER, action, PERIOD_TURNS - 1);
    }
}

/// [`HOLDER`] buys the second for nothing off, and does not collect it.
fn buy_by_hand(story: &Story) {
    let made = MadeRequest { first: 1 }.payload();
    let made = story.node.process.follow(&made).unwrap().text;
    let made = MadeRequest::read_answer(&made).unwrap();
    assert_eq!(made.len(), 2);
    let l1 = &story.l1;
    let mut buy = call_data(
        "buyWithdrawal((uint64,address,uint256,uint256,uint64,uint64),uint256,uint256,bytes32)",
        &[],
    );
    buy.extend_from_slice(&made[1]);
    let [number, hash] = l1.named();
    buy.extend([word(0), number, hash].concat());
    l1.pay(HOLDER, "KnomosisBridge", &buy, 256);
    assert_eq!(l1.balance(&SELLER), 256);
}

/// Another deposit is not claimed for 23 days.  Then anybody says so, and eight
/// days later closes the chain and has its owner paid it and everything they have
/// on the ledger.
fn everybody_leaves(l1: &L1, dir: &Path) {
    let anybody = key(0x35).address();
    let call = |contract: &str, data: &[u8]| l1.send(anybody, contract, data, 0);
    let exit = Exit::new(l1.inbox.clone()).unwrap();
    let of = |owner| exit.payments(&dir.join("l1.sock"), Owner::Address(owner));
    let payments = || of(OWNER);

    l1.deposit(OWNER);
    let deposited = l1.inbox.head().unwrap();
    assert!(matches!(payments(), Err(ExitError::Open)));
    l1.jump_to(dir, deposited + STUCK);
    // The periods before the deposit's are empty.
    let is = |view: &str| l1.ask("KnomosisClaimChain", view, &[]) != word(0);
    let settle = call_data("settleEmpty()", &[]);
    let batch = |period| l1.ask("KnomosisInbox", "hasBatch(uint256)", &[word(period)]) == word(1);
    while !batch(l1.inbox.marker().unwrap()) {
        call("KnomosisClaimChain", &settle);
    }
    call("KnomosisClaimChain", &call_data("giveNotice()", &[]));
    l1.jump_to(dir, deposited + STUCK + 100 + NOTICE);
    call("KnomosisClaimChain", &call_data("close()", &[]));
    assert!(is("closed()"));

    wait_for("the node does not get to the last settled state", || {
        !matches!(payments(), Err(ExitError::Behind))
    });
    let owed = payments().unwrap();
    let what: Vec<_> = owed.iter().map(|payment| payment.what.as_str()).collect();
    assert_eq!(what, ["balance", "budget", "deposit", "withdrawal"]);
    let before = l1.balance(&OWNER);
    for payment in &owed {
        call("KnomosisBridge", &payment.call);
    }
    let paid: u128 = owed
        .iter()
        .map(|payment| payment.amount.parse::<u128>().unwrap())
        .sum();
    assert_eq!(l1.balance(&OWNER), before + paid);
    assert_eq!(payments().unwrap(), []);

    // Who bought a withdrawal is owed it, and who sold it is not.
    assert_eq!(of(SELLER).unwrap(), []);
    let bought = of(HOLDER).unwrap();
    assert_eq!(bought.len(), 1);
    let before = l1.balance(&HOLDER);
    call("KnomosisBridge", &bought[0].call);
    assert_eq!(l1.balance(&HOLDER), before + 256);
    assert_eq!(of(HOLDER).unwrap(), []);
}
