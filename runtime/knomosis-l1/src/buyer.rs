// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Whoever buys withdrawals, so that their owners have the money within the
//! hour and not after a week.
//!
//! It buys what its own kernel has in turns that L1 has finalised, and names a
//! finalised block, so L1 refuses the purchase on any chain that has something
//! else.  A bought withdrawal is paid to the buyer once the claims of its period
//! have settled, and this program then sends the call for that.
//!
//! Its operator says for each resource how much may be tied up at once and what
//! fee makes up for that ([`Terms`]).  It buys as soon as a withdrawal's owner
//! gives that much.  Before it buys anything other than ether, the operator has
//! to let the bridge take that much of the token from the key's address.
//!
//! What has been bought is read from L1's logs, so nothing is kept.

use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;
use std::path::Path;
use std::sync::LazyLock;
use std::time::Duration;

use knomosis_action::key::ActionKey;
use knomosis_kernel_process::wire::{MadeRequest, WithdrawalRequest, WithdrawalWords};

use crate::claims::{period_closes, ClaimChain, STAND_BLOCKS};
use crate::follower::{ActError, FollowError, Host};
use crate::inbox::{
    address_word, amount, call_data, keccak, number, view, word, Address, Inbox, Word,
    CLOSING_BLOCKS, PERIOD_TURNS, TURN_BLOCKS, TURN_SLOTS,
};
use crate::rpc::L1Error;
use crate::sender::{Call, Sender, PATIENCE_BLOCKS};
use crate::terms::{share, Terms};

/// For how many blocks a sale's highest fee rises (`SALE_RISE_BLOCKS`).
const RISE_BLOCKS: u64 = 300;

/// For how many blocks L1 knows the block that a purchase names.
const KNOWN_BLOCKS: u64 = 256;

/// How far back that block may be, so that the purchase has time to land.
const MOST_DEPTH: u64 = 240;

/// The most gas of a purchase, which writes a new slot and may make the
/// recipient's account.  The recipient's own code runs in it too, and is
/// not to run up a bill.
const BUY_GAS: u64 = 500_000;

/// The most gas of the call that pays a withdrawal.
const COLLECT_GAS: u64 = 1_000_000;

/// How often fees are doubled at most.  They are after a few blocks, and then
/// only for a purchase that takes the place of one that L1 would refuse by then.
const MOST_DOUBLINGS: u32 = 6;

/// The type of a `PendingWithdrawal` in a function's signature.
const RECORD: &str = "(uint64,address,uint256,uint256,uint64,uint64)";

/// The first topic of the log of a sale.
static SOLD: LazyLock<Word> =
    LazyLock::new(|| keccak("WithdrawalSold(uint64,address,bytes32,uint256)"));

/// A withdrawal in the ledger.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Record {
    /// As L1 takes it.
    words: WithdrawalWords,
    resource: u64,
    amount: u128,
    /// The most its owner gives for having it at once.
    max_fee: u128,
    /// The turn it was made in.
    turn: u64,
}

impl Record {
    /// Read a withdrawal; nothing if it is worth more than a `u128` holds.
    fn read(words: WithdrawalWords) -> Option<Self> {
        let at = |i: usize| -> Option<Word> { words[32 * i..32 * (i + 1)].try_into().ok() };
        let position: u64 = number(&at(4)?)?;
        Some(Self {
            resource: number(&at(0)?)?,
            amount: amount(&at(2)?)?,
            max_fee: amount(&at(3)?).unwrap_or(u128::MAX),
            turn: position / u64::from(TURN_SLOTS),
            words,
        })
    }

    /// The period whose claims have to settle before L1 pays it.
    fn period(&self) -> u64 {
        self.turn / PERIOD_TURNS
    }

    /// The first block in which its period could settle.
    fn ends(&self) -> u64 {
        period_closes(self.period()) + STAND_BLOCKS
    }

    /// The highest fee that L1 lets a buyer keep in a block, if it is on sale
    /// (`KnomosisBridge.highestFee`, Lean's `saleFee`).
    fn highest_fee(&self, block: u64) -> Option<u128> {
        let opens = self.turn * TURN_BLOCKS + CLOSING_BLOCKS;
        let (top, ends) = (opens + RISE_BLOCKS, self.ends());
        let limit = self.max_fee.min(self.amount);
        if block < opens || ends <= block {
            None
        } else if block < top {
            Some(share(limit, block - opens, RISE_BLOCKS))
        } else {
            Some(share(limit, ends - block, ends - top))
        }
    }

    /// The fee to buy it for after the block `head`: the highest one that L1
    /// takes in each block up to `until`, if that is enough.
    fn offer(&self, terms: &Terms, head: u64, until: u64) -> Option<u128> {
        let fee = self.highest_fee(head)?.min(self.highest_fee(until)?);
        (terms.fee(self.amount) <= fee).then_some(fee)
    }
}

/// What a transaction is for: buying a withdrawal, or having it paid.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Due {
    Buy(u64),
    Collect(u64),
}

/// What was sent last.
#[derive(Clone, Copy, Debug)]
struct Sent {
    due: Due,
    /// The block it was first sent after.
    since: u64,
    doublings: u32,
    /// The last block in which L1 takes it.
    until: u64,
}

impl Sent {
    /// What to send after the block `head` in its place, if L1 takes that up to
    /// `until`.  It stays as it is as long as it may land.
    fn next(self, head: u64, until: u64) -> Self {
        let late = self.doublings == 0 && self.since + PATIENCE_BLOCKS <= head;
        let over = self.until <= head + PATIENCE_BLOCKS;
        if self.doublings < MOST_DOUBLINGS && (late || over) {
            Self {
                doublings: self.doublings + 1,
                until,
                ..self
            }
        } else {
            self
        }
    }
}

/// Whoever buys withdrawals.
#[derive(Debug)]
pub struct Buyer {
    chain: ClaimChain,
    bridge: Address,
    terms: Vec<Terms>,
    /// Nothing is sent while a block's base fee is higher, in wei.
    max_base_fee: u64,
    sender: Sender<Due>,
    /// What `sender` has under way.
    sent: Option<Sent>,
    /// The withdrawals whose purchase landed or was overtaken.  They are not
    /// tried again: one whose recipient does not take the money would cost gas
    /// for ever.
    tried: BTreeSet<u64>,
}

impl Buyer {
    /// Buy with a key that nothing else uses.
    ///
    /// # Errors
    ///
    /// The node does not answer, or there is no bridge.
    pub fn new(
        inbox: Inbox,
        key: ActionKey,
        terms: Vec<Terms>,
        max_base_fee: u64,
    ) -> Result<Self, L1Error> {
        let bridge = inbox.bridge()?;
        Ok(Self {
            chain: ClaimChain::open(inbox)?,
            bridge,
            terms,
            max_base_fee,
            sender: Sender::new(key),
            sent: None,
            tried: BTreeSet::new(),
        })
    }

    /// Buy for ever, by the kernel behind the host's `--l1-socket`.  Whatever
    /// fails is tried again after `poll`.
    pub fn buy(mut self, socket: &Path, poll: Duration) -> ! {
        loop {
            let Err(error) = self.session(socket, poll);
            tracing::warn!(%error, "not buying withdrawals; trying again");
            std::thread::sleep(poll);
        }
    }

    /// Buy over one connection until something fails: a round for each new
    /// block.
    fn session(&mut self, socket: &Path, poll: Duration) -> Result<Infallible, ActError> {
        let mut session = Session {
            host: Host::connect(socket)?,
            buyer: self,
            next: 0,
            read: 0,
            bought: BTreeMap::new(),
            records: BTreeMap::new(),
        };
        loop {
            let head = session.buyer.chain.inbox.head()?;
            session.round(head)?;
            while session.buyer.chain.inbox.head()? == head {
                std::thread::sleep(poll);
            }
        }
    }

    /// What this key bought in some blocks: the numbers and the prices.
    fn bought(&self, first: u64, last: u64) -> Result<Vec<(u64, u128)>, L1Error> {
        let by = self.sender.address();
        bought(&self.chain.inbox, &self.bridge, &by, first, last)
    }

    /// Whether L1 has paid a withdrawal.
    fn is_paid(&self, id: u64) -> Result<bool, L1Error> {
        is_paid(&self.chain.inbox, &self.bridge, id)
    }

    /// Whether it has for good.
    fn was_paid(&self, id: u64) -> Result<bool, L1Error> {
        let data = call_data("isRedeemed(uint64)", &[word(id)]);
        let paid = self.chain.inbox.rpc.final_call(&self.bridge, &data)?;
        Ok(paid == word(1))
    }

    /// Whether somebody has bought a withdrawal.
    fn is_sold(&self, record: &Record) -> Result<bool, L1Error> {
        let buyer = buyer_of(&self.chain.inbox, &self.bridge, &record.words)?;
        Ok(buyer != [0; 32])
    }
}

/// What an address bought of a bridge in some blocks: the numbers and the
/// prices.
pub(crate) fn bought(
    inbox: &Inbox,
    bridge: &Address,
    by: &Address,
    first: u64,
    last: u64,
) -> Result<Vec<(u64, u128)>, L1Error> {
    let topics = [&[*SOLD][..], &[], &[address_word(by)]];
    let blocks = inbox.start + first..=inbox.start + last;
    inbox.rpc.logs(bridge, &topics, blocks, |_, topics, data| {
        sale(topics, data)
    })
}

/// The number and the price in a sale's log.  A price that a `u128` does not
/// hold is read as the highest that one does.
fn sale(topics: &[Word], data: &[u8]) -> Option<(u64, u128)> {
    let price: &Word = data.try_into().ok()?;
    Some((number(topics.get(1)?)?, amount(price).unwrap_or(u128::MAX)))
}

/// Whether L1 has paid a withdrawal.
pub(crate) fn is_paid(inbox: &Inbox, bridge: &Address, id: u64) -> Result<bool, L1Error> {
    Ok(view(&inbox.rpc, bridge, "isRedeemed(uint64)", &[word(id)])? != [0; 32])
}

/// Who bought a withdrawal, as a word that is 0 if nobody did.
pub(crate) fn buyer_of(
    inbox: &Inbox,
    bridge: &Address,
    words: &WithdrawalWords,
) -> Result<Word, L1Error> {
    let data = record_call(&format!("recordOf({RECORD})"), words, &[]);
    let hash = inbox.rpc.eth_call(bridge, &data)?;
    let hash = hash.try_into().map_err(|_| L1Error::Answer("a hash"))?;
    view(&inbox.rpc, bridge, "buyerOf(bytes32)", &[hash])
}

/// A call whose first argument is a withdrawal.
fn record_call(signature: &str, words: &WithdrawalWords, more: &[Word]) -> Vec<u8> {
    let mut data = keccak(signature)[..4].to_vec();
    data.extend_from_slice(words);
    data.extend(more.concat());
    data
}

/// What the buyer knows of the withdrawals.
struct Session<'a> {
    buyer: &'a mut Buyer,
    host: Host,
    /// The number of the next withdrawal to ask the kernel for.
    next: u64,
    /// The first block whose sales are not final.
    read: u64,
    /// What was bought in final blocks and is not paid for good: the prices, by
    /// number.
    bought: BTreeMap<u64, u128>,
    /// The withdrawals that were bought or still may be.
    records: BTreeMap<u64, Record>,
}

impl Session<'_> {
    /// Collect what can be, or buy.  Only one transaction is under way at a
    /// time, so that whatever has been bought is counted before the next one.
    fn round(&mut self, head: u64) -> Result<(), ActError> {
        let inbox = self.buyer.chain.inbox.clone();
        let finalised = inbox.finalised()?.min(head);
        if self.read <= finalised {
            self.bought.extend(self.buyer.bought(self.read, finalised)?);
            self.read = finalised + 1;
        }
        let mut bought = self.bought.clone();
        if self.read <= head {
            bought.extend(self.buyer.bought(self.read, head)?);
        }
        self.learn(&bought, head)?;

        let base = inbox.fees_at(head, &self.buyer.sender.address())?.base_fee;
        if self.buyer.max_base_fee < base {
            return Ok(());
        }
        let marker = inbox.marker()?;
        let mut due = Vec::new();
        let mut paid = Vec::new();
        for id in bought.keys() {
            let settled = self
                .records
                .get(id)
                .is_some_and(|record| record.period() < marker);
            if settled && self.buyer.is_paid(*id)? {
                paid.push(*id);
            } else if settled {
                due.push(Due::Collect(*id));
            }
        }
        for id in paid {
            bought.remove(&id);
            if self.bought.contains_key(&id) && self.buyer.was_paid(id)? {
                self.bought.remove(&id);
            }
        }
        if head <= finalised + MOST_DEPTH && !self.buyer.chain.is_closed()? {
            due.extend(
                self.wanted(&bought, finalised, head)
                    .into_iter()
                    .map(Due::Buy),
            );
        }
        // Whatever is under way goes on.
        if let Some(sent) = self.buyer.sent {
            if let Some(at) = due.iter().position(|other| *other == sent.due) {
                due.swap(0, at);
            }
        }
        for due in due {
            if self.act(due, finalised, head)? {
                break;
            }
        }
        Ok(())
    }

    /// Ask the kernel for the withdrawals that have become final, and forget
    /// those that are of no use any more.
    fn learn(&mut self, bought: &BTreeMap<u64, u128>, head: u64) -> Result<(), ActError> {
        let terms = &self.buyer.terms;
        let useful = |id: &u64, record: &Record| {
            let terms = terms.iter().find(|terms| terms.resource == record.resource);
            let fee = record.max_fee.min(record.amount);
            bought.contains_key(id)
                || head < record.ends()
                    && terms.is_some_and(|terms| terms.fee(record.amount) <= fee)
        };
        self.records.retain(|id, record| useful(id, record));
        loop {
            let text = self
                .host
                .ask(0, &MadeRequest { first: self.next }.payload())?;
            let made = MadeRequest::read_answer(&text).map_err(FollowError::from)?;
            if made.is_empty() {
                return Ok(());
            }
            for words in made {
                let record = Record::read(words).filter(|record| useful(&self.next, record));
                if let Some(record) = record {
                    self.records.insert(self.next, record);
                }
                self.next += 1;
            }
        }
    }

    /// What to buy now, by number, if `bought` is what money is tied up in.
    fn wanted(&self, bought: &BTreeMap<u64, u128>, finalised: u64, head: u64) -> Vec<u64> {
        let tied = |resource: u64| {
            let prices = bought.iter().filter(|(id, _)| {
                let record = self.records.get(id);
                record.is_none_or(|record| record.resource == resource)
            });
            prices.fold(0, |sum: u128, (_, price)| sum.saturating_add(*price))
        };
        let mut wanted = Vec::new();
        for terms in &self.buyer.terms {
            let room = terms.most.saturating_sub(tied(terms.resource));
            wanted.extend(self.records.iter().filter_map(|(id, record)| {
                let fee = record.offer(terms, head, finalised + KNOWN_BLOCKS)?;
                let fits = record.resource == terms.resource
                    && !bought.contains_key(id)
                    && !self.buyer.tried.contains(id)
                    && record.turn * TURN_BLOCKS + CLOSING_BLOCKS <= finalised + 1
                    && record.amount - fee <= room;
                fits.then_some(*id)
            }));
        }
        wanted
    }

    /// Send a transaction if L1 would take it, and say whether nothing else is
    /// to be sent in this block.
    fn act(&mut self, due: Due, finalised: u64, head: u64) -> Result<bool, ActError> {
        let (Due::Buy(id) | Due::Collect(id)) = due;
        let Some(record) = self.records.get(&id) else {
            return Ok(false);
        };
        let buyer = &mut *self.buyer;
        let inbox = &buyer.chain.inbox;
        let (data, value, most_gas, until) = match due {
            Due::Buy(_) => {
                let terms = buyer.terms.iter();
                let mut terms = terms.filter(|terms| terms.resource == record.resource);
                let until = finalised + KNOWN_BLOCKS;
                let terms = terms.next();
                let Some(fee) = terms.and_then(|terms| record.offer(terms, head, until)) else {
                    return Ok(false);
                };
                let ether = record.resource == 0;
                let named = inbox.block_hash(finalised)?;
                let more = [amount_word(fee), word(inbox.start + finalised), named];
                let signature = format!("buyWithdrawal({RECORD},uint256,uint256,bytes32)");
                let price = if ether { record.amount - fee } else { 0 };
                let data = record_call(&signature, &record.words, &more);
                (data, price, BUY_GAS, until)
            }
            Due::Collect(_) => match self.host.ask(0, &WithdrawalRequest { id }.payload()) {
                Ok(text) => {
                    let data = hex::decode(text).map_err(|_| L1Error::Answer("a call"))?;
                    (data, 0, COLLECT_GAS, u64::MAX)
                }
                // The kernel does not know yet that the period has settled.
                Err(FollowError::Refused { .. }) => return Ok(false),
                Err(error) => return Err(error.into()),
            },
        };
        let from = buyer.sender.address();
        let gas = inbox.rpc.gas_of(&from, &buyer.bridge, value, &data)?;
        let Some(gas) = gas.filter(|gas| *gas <= most_gas) else {
            if buyer.sent.take_if(|sent| sent.due == due).is_some() {
                // It may have landed, and then has to be counted first.
                buyer.tried.insert(id);
                return Ok(true);
            }
            if matches!(due, Due::Buy(_)) && buyer.is_sold(record)? {
                self.records.remove(&id);
            } else {
                tracing::warn!(?due, "L1 would refuse this");
            }
            return Ok(false);
        };
        let sent = match buyer.sent {
            Some(sent) if sent.due == due => sent.next(head, until),
            _ => Sent {
                due,
                since: head,
                doublings: 0,
                until,
            },
        };
        buyer.sent = Some(sent);
        let call = Call {
            due,
            to: buyer.bridge,
            // The estimate is for the state before the block it lands in.
            gas_limit: gas + gas / 4,
            data,
            value,
            blobs: &[],
        };
        let landed = buyer.sender.send(inbox, None, call, sent.doublings)?;
        if landed {
            tracing::info!(?due, "on L1");
            buyer.sent = None;
            buyer.tried.insert(id);
        }
        Ok(true)
    }
}

/// An amount as a word.
fn amount_word(amount: u128) -> Word {
    let mut word = [0; 32];
    word[16..].copy_from_slice(&amount.to_be_bytes());
    word
}

#[cfg(test)]
mod tests {
    use super::{amount_word, sale, word, Due, Record, Sent, Terms, MOST_DOUBLINGS, SOLD};

    fn record(amount: u128, max_fee: u128) -> Record {
        let words = [
            word(0),
            word(1),
            amount_word(amount),
            amount_word(max_fee),
            word(7),
            word(0),
        ];
        Record::read(words.concat().try_into().unwrap()).unwrap()
    }

    /// The numbers of the Lean suite `WithdrawalSale`.
    #[test]
    fn the_fee_over_a_sale() {
        let sold = record(1_000_000, 3000);
        assert_eq!(sold.ends(), 52_225);
        for (block, fee) in [
            (54, None),
            (55, Some(0)),
            (56, Some(10)),
            (355, Some(3000)),
            (26_290, Some(1500)),
            (52_224, Some(0)),
            (52_225, None),
        ] {
            assert_eq!(sold.highest_fee(block), fee, "{block}");
        }
        assert_eq!(record(5, 3000).highest_fee(355), Some(5));
        let most = record(u128::MAX, u128::MAX);
        assert_eq!(most.highest_fee(355), Some(u128::MAX));
        assert_eq!(most.highest_fee(205), Some(u128::MAX / 2));
    }

    /// It is bought once the fee is what the operator wants, for one that L1
    /// takes for a few blocks more.
    #[test]
    fn a_sale_at_any_price() {
        let topics = [*SOLD, word(7), word(1)];
        let mut price = word(9);
        assert_eq!(sale(&topics, &price), Some((7, 9)));
        price[0] = 1;
        assert_eq!(sale(&topics, &price), Some((7, u128::MAX)));
        assert_eq!(sale(&topics, &price[1..]), None);
    }

    #[test]
    fn the_offer() {
        let terms = Terms {
            resource: 0,
            most: 0,
            least: 500,
            millionths: 1000,
        };
        let sold = record(1_000_000, 3000);
        assert_eq!(terms.fee(sold.amount), 1500);
        assert_eq!(sold.offer(&terms, 204, 364), None);
        assert_eq!(sold.offer(&terms, 205, 365), Some(1500));
        assert_eq!(sold.offer(&terms, 300, 460), Some(2450));
        assert_eq!(sold.offer(&terms, 26_200, 26_360), None);
        let falling = sold.offer(&terms, 20_000, 20_160).unwrap();
        assert_eq!(Some(falling), sold.highest_fee(20_160));
        assert!(falling < sold.highest_fee(20_000).unwrap());
        assert_eq!(sold.offer(&terms, 52_100, 52_260), None);
        assert_eq!(record(1_000_000, 1499).offer(&terms, 355, 515), None);
    }

    /// Its fees are doubled once, and a new one is sent before L1 refuses it.
    #[test]
    fn a_purchase_that_does_not_land() {
        let first = Sent {
            due: Due::Buy(0),
            since: 100,
            doublings: 0,
            until: 290,
        };
        let at = |sent: Sent, head: u64| {
            let next = sent.next(head, head + 190);
            (next.doublings, next.until)
        };
        assert_eq!(at(first, 102), (0, 290));
        assert_eq!(at(first, 103), (1, 293));
        let second = first.next(103, 293);
        assert_eq!(at(second, 289), (1, 293));
        assert_eq!(at(second, 290), (2, 480));
        let last = Sent {
            doublings: MOST_DOUBLINGS,
            ..second
        };
        assert_eq!(at(last, 290), (MOST_DOUBLINGS, 293));
    }
}
