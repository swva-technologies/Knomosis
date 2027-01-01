// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! What sequencers may post, on the contracts of the whole suite.
//!
//! Two of three sequencers run a node.  Each of them takes an order of the same
//! swap round, one in ether and one in BOLD, and both orders are paid at one
//! price when the round is over.  The third posts whatever it likes: slots that
//! hold no action, and actions that nobody may do.  None of them does anything,
//! the one good action among them runs, and L1's contract agrees with the
//! nodes about each.
//!
//! `scripts/e2e.sh` starts the node and runs this test.  Without
//! `KNOMOSIS_L1_MANIFEST`, the deployment's manifest, it reports SKIPPED.

#![cfg(unix)]

#[allow(dead_code)] // the other tests need the rest
mod host;
#[allow(dead_code)]
mod live;

use host::{production_binary, start, submit_when_open, Node, ACCOUNT};
use knomosis_action::action::{Action, Limits};
use knomosis_action::encoding::{encode_action, encode_amount, encode_signed_action, encode_u64};
use knomosis_action::key::{ActionKey, SIGNATURE_LEN};
use knomosis_action::typed_action::signing_input;
use knomosis_amount::Amount;
use knomosis_kernel_process::peers::Promise;
use knomosis_kernel_process::wire::EventsRequest;
use knomosis_kernel_process::Query;
use knomosis_l1::inbox::{
    call_data, word, Address, Word, CLOSING_BLOCKS, DRAW_BLOCK, PERIOD_TURNS, TURN_BLOCKS,
};
use knomosis_l1::poster::Poster;
use knomosis_l1::promises::Store;
use live::{hex, number, start_of, wait_for, ETHER, L1};
use serde_json::json;
use sha3::{Digest, Keccak256};

/// The account that holds the pool.
const RESERVE: u64 = 3;

/// What L1 draws for the period of the test.  Its turns fall to all three
/// seats early on, two of them in one round to both nodes.  One draw in some
/// 700 has no such turns.
const DRAW: u64 = 3;

/// How much BOLD somebody gives the pool.
const BOLD: u128 = 10_000_000_000_000_000;

/// Who deployed the contracts, and has all of the test BOLD.
const DEPLOYER: Address = [
    0xf3, 0x9f, 0xd6, 0xe5, 0x1a, 0xad, 0x88, 0xf6, 0xf4, 0xce, 0x6a, 0xb8, 0x82, 0x72, 0x79, 0xcf,
    0xff, 0xb9, 0x22, 0x66,
];

/// The ether that the deposits below leave in the pool: a tenth of a quarter
/// ether and of a half.
const POOLED_ETHER: u128 = ETHER / 40 + ETHER / 20;

/// Where in a slot's elements an action's kind is, behind the account that
/// signs it, the signature and the limits.
const KIND: usize = 90;

/// Somebody who signs actions.
struct User<'a> {
    deployment: &'a [u8],
    account: u64,
    key: ActionKey,
}

impl User<'_> {
    /// The address that its account belongs to.
    fn address(&self) -> Address {
        [u8::try_from(self.account).unwrap(); 20]
    }

    fn sign(&self, action: &Action, nonce: u64) -> [u8; SIGNATURE_LEN] {
        let nonce = nonce.into();
        let input = signing_input(action, self.account, nonce, Limits::NONE, self.deployment);
        self.key.sign_keccak256(&input.unwrap())
    }

    /// An action as the host takes it.
    fn submission(&self, action: &Action, nonce: u64) -> Vec<u8> {
        let signature = self.sign(action, nonce);
        encode_signed_action(action, self.account, nonce.into(), Limits::NONE, &signature).unwrap()
    }

    /// An action of the swap pool, for the host too.  A wallet makes these.
    fn swap(&self, swap: &Swap, nonce: u64) -> Vec<u8> {
        // Everything but the action is as in this one.
        let (other, limits) = (Action::RevokeLocalPolicy, Limits::NONE);
        let input = signing_input(&other, self.account, 0, limits, self.deployment).unwrap();
        let mut fields = vec![Keccak256::digest(swap.type_text()).into()];
        fields.extend(swap.members());
        let ends = [
            limits.max_charge,
            limits.last_turn,
            limits.relay_only.into(),
        ];
        fields.extend([self.account, nonce].into_iter().chain(ends).map(word));
        let message = [&input[..34], &Keccak256::digest(fields.concat())].concat();
        let signature = self.key.sign_keccak256(&message);
        let signed =
            encode_signed_action(&other, self.account, nonce.into(), limits, &signature).unwrap();
        let behind = &signed[encode_action(&other).unwrap().len()..];
        [&encode_u64(swap.kind())[..], &swap.fields(), behind].concat()
    }

    /// One slot that holds an action, whose short form is given too.
    fn slot(&self, action: &Action, short: &[u8], nonce: u64) -> Vec<u8> {
        let account = u8::try_from(self.account).unwrap();
        let signature = self.sign(action, nonce);
        let no_limits = [&[0, 8][..], &[0xFF; 8], &[8], &[0xFF; 8]].concat();
        elements(&[&[1, 1, account][..], &signature, &no_limits, short].concat())
    }
}

/// What somebody does with the swap pool in a round.
#[derive(Clone, Copy)]
enum Swap {
    /// Pay in an amount of a resource, for at least so much of the other.
    Order(u64, u64, u128, u128),
    /// Have an account paid for what it paid in of a resource.
    Settle(u64, u64, u64, u128),
}

impl Swap {
    fn kind(self) -> u64 {
        match self {
            Self::Order(..) => 33,
            Self::Settle(..) => 34,
        }
    }

    fn type_text(self) -> String {
        let own = match self {
            Self::Order(..) => {
                "SwapOrder(uint64 round,uint64 fromResource,uint256 amount,uint256 minAmountOut"
            }
            Self::Settle(..) => {
                "SwapSettle(uint64 round,uint64 fromResource,uint64 account,uint256 amountOut"
            }
        };
        let signed = "uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly";
        format!("{own},{signed})")
    }

    fn members(self) -> [Word; 4] {
        let (round, resource, third, last) = match self {
            Self::Order(round, resource, amount, least) => (round, resource, amount, least),
            Self::Settle(round, resource, account, out) => (round, resource, account.into(), out),
        };
        [round.into(), resource.into(), third, last].map(|n| Amount::from_u128(n).to_be_bytes())
    }

    fn fields(self) -> Vec<u8> {
        let amount = |n| encode_amount(Amount::from_u128(n));
        let (round, resource, third, last) = match self {
            Self::Order(round, resource, paid, least) => (round, resource, amount(paid), least),
            Self::Settle(round, resource, account, out) => {
                (round, resource, encode_u64(account), out)
            }
        };
        [encode_u64(round), encode_u64(resource), third, amount(last)].concat()
    }
}

/// The field elements of a slot with these bytes: 31 in each, behind a zero.
fn elements(bytes: &[u8]) -> Vec<u8> {
    let mut slot = bytes.to_vec();
    slot.resize(4 * 31, 0);
    slot.chunks(31)
        .flat_map(|part| [&[0], part].concat())
        .collect()
}

/// Deposit BOLD, with half an ether for budget.
fn deposit_bold(l1: &L1, caller: Address, amount: u128) {
    let address = |name: &str| -> Word {
        let digits = &l1.contract(name).as_str().unwrap()[2..];
        hex::decode(format!("{digits:0>64}"))
            .unwrap()
            .try_into()
            .unwrap()
    };
    let wide = |n: u128| -> Word { [[0; 16], n.to_be_bytes()].concat().try_into().unwrap() };
    let mut who = [0; 32];
    who[12..].copy_from_slice(&caller);
    let give = call_data("transfer(address,uint256)", &[who, wide(amount)]);
    l1.send(DEPLOYER, "boldToken", &give, 0);
    let bridge = address("KnomosisBridge");
    let approve = call_data("approve(address,uint256)", &[bridge, wide(amount)]);
    l1.send(caller, "boldToken", &approve, 0);
    let deposit = call_data(
        "depositERC20(uint64,address,uint256,uint256)",
        &[word(1), address("boldToken"), wide(amount), wide(ETHER / 2)],
    );
    l1.send(caller, "KnomosisBridge", &deposit, 1);
}

/// Whether the ledger did this in an entry of the turn, at the slot or behind.
fn did(node: &Node, signer: u64, swap: &Swap, from: u64) -> bool {
    let event = [number(swap.kind()), number(signer), swap.fields()].concat();
    let entries = node.process.events(EventsRequest::Start(from)).unwrap();
    entries
        .entries
        .iter()
        .any(|entry| entry.events.contains(&event))
}

#[test]
#[allow(clippy::too_many_lines)] // one story, told in its order
fn every_slot_does_what_it_may() {
    let (Some(binary), Some(l1)) = (production_binary(), L1::open()) else {
        return;
    };
    let inbox = &l1.inbox;
    let key = |byte: u8| ActionKey::from_private_bytes(&[byte; 32]).unwrap();
    let user = |i: u8| User {
        deployment: &l1.deployment,
        account: ACCOUNT + u64::from(i),
        key: key(0x50 + i),
    };
    let [seller, buyer, poor] = [0, 1, 2].map(user);

    // The third seat has no node.
    let seats = [0x41, 0x42, 0x44].map(key);
    let owners = [0, 1, 2].map(|i: usize| seats[i].address());
    let dirs = [(); 2].map(|()| tempfile::tempdir().unwrap());
    let nodes = [0, 1].map(|i: usize| start(&binary, dirs[i].path(), &l1.deployment));
    for (i, owner) in owners.iter().enumerate() {
        l1.enter(*owner, i.try_into().unwrap());
    }
    for (i, seat) in [0x41, 0x42].map(key).into_iter().enumerate() {
        l1.announce(owners[i], &nodes[i].peers.to_string());
        l1.follow(dirs[i].path(), Some(Poster::new(seat)));
    }
    // The nodes would show the block that draws a turn after it.
    let first_turn = 2 * PERIOD_TURNS;
    let second = (first_turn - PERIOD_TURNS) * TURN_BLOCKS;
    let draws = second + DRAW_BLOCK;
    // A transaction of theirs mines a block too, and could take the number.  The
    // only one that they have to send until then is the draw before this one.
    l1.mine_to(second - TURN_BLOCKS);
    wait_for("nobody drew", || inbox.draw(1).unwrap() != [0; 32]);
    l1.mine_to(draws - 1);
    l1.tell("anvil_setNextBlockPrevRandao", &json!([hex(&word(DRAW))]));
    l1.mine_to(draws);
    l1.send(DEPLOYER, "KnomosisInbox", &inbox.drawing(1).unwrap(), 0);
    assert_eq!(inbox.draw(2).unwrap(), word(DRAW));

    // Everybody has a key, and two of them have budget.
    for user in [&seller, &buyer, &poor] {
        l1.join(user.address(), user.account, &user.key, first_turn);
    }
    l1.deposit(seller.address());
    deposit_bold(&l1, buyer.address(), 2 * BOLD);

    let holder = |turn: u64| {
        let holder = inbox.holder(turn).unwrap();
        owners.iter().position(|owner| *owner == holder).unwrap()
    };
    let next = |from: u64, holds: &dyn Fn(u64) -> bool| {
        let turn = (from..first_turn + PERIOD_TURNS).find(|turn| holds(*turn));
        turn.unwrap_or_else(|| {
            let holders: Vec<_> = (from..first_turn + PERIOD_TURNS).map(holder).collect();
            panic!("the draw has no such turn from {from} on: {holders:?}")
        })
    };
    let has_node = |turn: u64| holder(turn) < 2;
    let root = |node: &Node, position: u64| {
        let answer = node.process.query(Query::StateRoot { position });
        answer.unwrap().text
    };
    let same = |position: u64| {
        wait_for("the nodes differ", || {
            root(&nodes[0], position) == root(&nodes[1], position)
        });
    };
    // Hand the first node some actions in a turn, whoever holds that, and close
    // it once they are on L1.
    let run = |turn: u64, actions: &[(bool, Vec<u8>)]| {
        l1.next_base_fee(20);
        l1.mine_to(turn * TURN_BLOCKS);
        for node in &nodes {
            wait_for("a node does not know what the turn costs", || {
                let open = node.told.open_turn();
                open.is_some_and(|(open, charge)| open == turn && 0 < charge)
            });
        }
        let mut slots = 0;
        for (runs, action) in actions {
            let (code, text) = submit_when_open(nodes[0].clients, action);
            if *runs {
                slots += 1;
                assert_eq!((code, text), (0, (start_of(turn) + slots).to_string()));
            } else {
                assert_eq!((code, &*text), (1, "NotAdmissible"));
            }
        }
        l1.mine_to((turn + 1) * TURN_BLOCKS);
        wait_for("the turn is not posted", || {
            inbox.slots(turn).unwrap() == slots
        });
        same(start_of(turn + 1));
    };

    // The pool has some ether from the deposits, and gets BOLD.
    let give = Action::Transfer {
        r: 1,
        sender: buyer.account,
        receiver: RESERVE,
        amount: Amount::from_u128(BOLD),
    };
    let filled = next(first_turn, &has_node);
    run(filled, &[(true, buyer.submission(&give, 0))]);

    // One order in each half of a round, at different sequencers.
    let first = next(filled + 1, &|turn| {
        turn % 2 == 0 && has_node(turn) && has_node(turn + 1) && holder(turn) != holder(turn + 1)
    });
    let round = first / 2;
    let paid = [ETHER / 2000, BOLD / 200];
    // Both sides' reserves, with twice what came in.
    let [ether, bold] = [POOLED_ETHER + 2 * paid[0], BOLD + 2 * paid[1]];
    let out = [
        paid[0] * bold * 9970 / (ether * 10_000),
        paid[1] * ether * 9970 / (bold * 10_000),
    ];
    let orders = [0, 1].map(|i| {
        let resource = u64::try_from(i).unwrap();
        Swap::Order(round, resource, paid[i], out[i] * 95 / 100)
    });
    let wants = Swap::Order(round, 0, paid[0], out[0] * 105 / 100);
    run(
        first,
        &[
            (false, seller.swap(&wants, 0)),
            (true, seller.swap(&orders[0], 0)),
        ],
    );
    run(first + 1, &[(true, buyer.swap(&orders[1], 1))]);

    // Anybody has them paid, and nobody gets more or gets it twice.
    let paying = next(first + 2, &has_node);
    let settle = |i: usize, out| {
        let user = [&seller, &buyer][i];
        Swap::Settle(round, u64::try_from(i).unwrap(), user.account, out)
    };
    let settled = [settle(0, out[0]), settle(1, out[1])];
    run(
        paying,
        &[
            (false, seller.swap(&settle(0, out[0] + 1), 1)),
            (true, seller.swap(&settled[0], 1)),
            (true, seller.swap(&settled[1], 2)),
            (false, seller.swap(&settled[1], 3)),
        ],
    );
    for node in &nodes {
        assert!(did(node, seller.account, &orders[0], start_of(first)));
        assert!(did(node, buyer.account, &orders[1], start_of(first + 1)));
        for swap in &settled {
            assert!(did(node, seller.account, swap, start_of(paying)));
        }
    }

    // The third sequencer posts what it likes.  Its first slots differ in one
    // byte from the good one, which is the last but one.
    let revoke = Action::RevokeLocalPolicy;
    let revoked = |user: &User, nonce| user.slot(&revoke, &[16], nonce);
    let good = revoked(&seller, 3);
    assert_eq!(good[KIND], 16);
    let changed = |at: usize, byte: u8| {
        assert_ne!(good[at], byte);
        let mut slot = good.clone();
        slot[at] = byte;
        slot
    };
    let theft = Action::Transfer {
        r: 0,
        sender: poor.account,
        receiver: seller.account,
        amount: Amount::from_u64(9),
    };
    let elsewhere = User {
        deployment: b"elsewhere",
        ..user(0)
    };
    let mut posted = vec![
        // Not a slot's element.
        changed(0, 1),
        // It takes no slots, two, more than an action may, and all.
        changed(1, 0),
        changed(1, 2),
        changed(1, 11),
        changed(1, 0xFF),
        // A retired kind, and no kind.
        changed(KIND, 23),
        changed(KIND, 0xC8),
        // A number of more bytes than there are.
        seller.slot(
            &Action::TopUpActionBudget {
                recipient: 0,
                units: 0,
            },
            &[32, 0xFF],
            3,
        ),
        // Another signature, and bytes behind it.
        changed(40, good[40] ^ 1),
        changed(127, 1),
        elements(&[&[1], &[0xFF; 123][..]].concat()),
        elements(&[]),
        // The next nonce, one that is spent, another deployment, somebody
        // who has paid for nothing, and what the policy refuses.
        revoked(&seller, 4),
        revoked(&seller, 2),
        revoked(&elsewhere, 3),
        revoked(&poor, 0),
        seller.slot(
            &theft,
            &[
                0,
                0,
                1,
                u8::try_from(poor.account).unwrap(),
                1,
                u8::try_from(seller.account).unwrap(),
                1,
                9,
            ],
            3,
        ),
    ];
    let runs = u64::try_from(posted.len()).unwrap();
    posted.push(good.clone());
    // It has run, and one whose second slot is not there.
    posted.push(good.clone());
    posted.push(changed(1, 2));
    let count = u64::try_from(posted.len()).unwrap();

    let hostile = next(paying + 1, &|turn| holder(turn) == 2);
    l1.next_base_fee(20);
    l1.mine_to(hostile * TURN_BLOCKS);
    let dir = tempfile::tempdir().unwrap();
    let store = Store::open(dir.path().to_owned()).unwrap();
    let opening = inbox.opening(hostile).unwrap();
    let mut kept = store.turn(hostile, opening, 0).unwrap();
    let promises = (0..).zip(posted).map(|(first, elements)| Promise {
        opening,
        first,
        signature: [0; 65],
        elements,
    });
    kept.append(promises.collect()).unwrap();
    l1.mine_to((hostile + 1) * TURN_BLOCKS);
    let [_, _, seat] = seats;
    let head = inbox.head().unwrap();
    Poster::new(seat).tend(inbox, Some(&kept), head).unwrap();
    wait_for("the turn is not posted", || {
        inbox.slots(hostile).unwrap() == count
    });
    l1.mine_to(hostile * TURN_BLOCKS + CLOSING_BLOCKS);
    let start = start_of(hostile);
    for node in &nodes {
        let before = root(node, start);
        wait_for("the good action does not run", || {
            root(node, start + count) != before
        });
        assert_eq!(root(node, start + runs), before);
        assert_eq!(root(node, start + runs + 1), root(node, start + count));
    }
    same(start + count);

    // L1's contract reaches the same roots, slot by slot.
    let turns = [filled, first, first + 1, paying, hostile];
    for turn in turns {
        l1.judge(&nodes[1].process, turn);
    }
}
