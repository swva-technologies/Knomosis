// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! What an operator has to look at.
//!
//! [`Check::problems`] asks L1, the host and the promises on disk once, and
//! keeps nothing.  Something outside this machine should run it, or notice
//! that it does not run: a program that has stopped cannot say so itself.
//! `docs/operations_runbook.md` says what to do about each line.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use knomosis_blob::BlobProver;
use serde_json::json;

use crate::claims::{period_closes, ClaimChain, Made, PERIOD_BLOCKS};
use crate::follower::{ActError, FollowError, Host};
use crate::inbox::{
    address, address_word, amount, view, word, Address, Inbox, Word, CLOSING_BLOCKS, PERIOD_TURNS,
    TURN_BLOCKS,
};
use crate::promises::Store;
use crate::rpc::{quantity, shown, L1Error};
use crate::sender::blobs_of;
use crate::terms::Purse;
use crate::watcher::Truth;

/// L1's blocks in a day.
const DAY: u64 = 7200;

/// How many seconds old the newest block may be: ten blocks.
const STALE_SECONDS: u64 = 120;

/// After how many blocks L1 should have finalised one.  It takes 64 to 96.
const FINALITY_BLOCKS: u64 = 160;

/// How many turns the ledger may be behind.
const LAG_TURNS: u64 = 3;

/// The age of an unsettled period, in days, from which something is wrong.
/// A period ends, is claimed and settles within seven and a half, and from the
/// ninth on nothing can be posted.
const LATE_DAYS: u64 = 8;

/// What to look at.
#[derive(Debug)]
pub struct Check {
    chain: ClaimChain,
    bridge: Address,
    host_socket: PathBuf,
    promises: Option<Store>,
    purses: Vec<Purse>,
}

type Found = Result<Vec<String>, ActError>;

/// What is checked, and how.
type Part = (&'static str, fn(&Check) -> Found);

impl Check {
    /// Look at an inbox's deployment and the host behind `host_socket`: at
    /// what the seats of the `purses` promised, if there are `promises`, and at
    /// whether each purse has enough ether.
    ///
    /// # Errors
    ///
    /// The node does not answer, or lacks a contract.
    pub fn new(
        inbox: Inbox,
        host_socket: PathBuf,
        promises: Option<Store>,
        purses: Vec<Purse>,
    ) -> Result<Self, L1Error> {
        Ok(Self {
            bridge: inbox.bridge()?,
            chain: ClaimChain::open(inbox)?,
            host_socket,
            promises,
            purses,
        })
    }

    /// What somebody has to look at, a line for each thing.  What cannot be
    /// checked is a line too.
    #[must_use]
    pub fn problems(&self) -> Vec<String> {
        let parts: [Part; 6] = [
            ("L1", Self::node),
            ("the ledger", Self::ledger),
            ("the claims", Self::claims),
            ("the postings", Self::postings),
            ("the purses", Self::purses),
            ("the bridge", Self::bridge),
        ];
        let look = |(what, part): Part| {
            part(self).unwrap_or_else(|error| vec![format!("cannot check {what}: {error}")])
        };
        parts.into_iter().flat_map(look).collect()
    }

    /// Whether the L1 node has the newest blocks.
    fn node(&self) -> Found {
        let inbox = &self.chain.inbox;
        let newest = json!(["latest", false]);
        let block = inbox.rpc.call("eth_getBlockByNumber", &newest)?;
        let time = quantity(&block["timestamp"]).ok_or(L1Error::Answer("a block"))?;
        let now = SystemTime::now().duration_since(UNIX_EPOCH);
        let age = now.map_or(0, |now| now.as_secs()).saturating_sub(time);
        let mut found = Vec::new();
        if STALE_SECONDS < age {
            found.push(format!("the L1 node's newest block is {age} seconds old"));
        }
        let behind = inbox.head()?.saturating_sub(inbox.finalised()?);
        if FINALITY_BLOCKS < behind {
            found.push(format!("L1 has not finalised its last {behind} blocks"));
        }
        Ok(found)
    }

    /// Whether the ledger follows L1.
    fn ledger(&self) -> Found {
        let inbox = &self.chain.inbox;
        let (open, last) = (
            inbox.head()? / TURN_BLOCKS,
            inbox.finalised()? / TURN_BLOCKS,
        );
        let stands = Host::connect(&self.host_socket).and_then(|mut host| host.standing())?;
        let mut found = Vec::new();
        if stands.next + LAG_TURNS < open {
            let next = stands.next;
            found.push(format!("the ledger wants turn {next}, and L1 is at {open}"));
        }
        if stands.settled + LAG_TURNS < last {
            let settled = stands.settled;
            found.push(format!(
                "the ledger is final up to turn {settled}, and L1 up to {last}"
            ));
        }
        Ok(found)
    }

    /// Whether periods settle, and somebody claims each and nobody anything
    /// false.  Older claims than a day's were looked at before.
    fn claims(&self) -> Found {
        let chain = &self.chain;
        if chain.is_closed()? {
            return Ok(vec!["the chain is closed for good".to_owned()]);
        }
        let (head, marker) = (chain.inbox.head()?, chain.marker()?);
        let mut found = Vec::new();
        let days = head.saturating_sub(marker * PERIOD_BLOCKS) / DAY;
        if LATE_DAYS <= days {
            found.push(format!(
                "period {marker} began {days} days ago and has not settled"
            ));
        }
        let mut host = Host::connect(&self.host_socket)?;
        let ready = host.standing()?.settled / PERIOD_TURNS;
        let mut truths = BTreeMap::new();
        let mut claimed = BTreeSet::new();
        for part in marker..=head / PERIOD_BLOCKS {
            let first = part * PERIOD_BLOCKS;
            let last = head.min(first + PERIOD_BLOCKS - 1);
            for Made { block, claim, .. } in chain.claims(first, last)? {
                let period = claim.period;
                if period < marker || claim.since == 0 || !chain.is_claim(&claim)? {
                    continue;
                }
                claimed.insert(period);
                if ready <= period || block + DAY < head {
                    continue;
                }
                let (start, blobs) = match truths.entry(period) {
                    Entry::Occupied(known) => known.into_mut(),
                    Entry::Vacant(place) => {
                        let truth = Truth::read(&mut host, &chain.inbox, period)?;
                        let blobs = blobs_of(&truth.elements.concat())?;
                        let hashes = blobs.iter().map(BlobProver::versioned_hash);
                        place.insert((truth.start, hashes.collect::<Vec<_>>()))
                    }
                };
                if claim.start != *start || claim.blobs != *blobs {
                    let bond = claim.bond;
                    found.push(format!(
                        "bond {bond} claims other roots of period {period} than the ledger's"
                    ));
                }
            }
        }
        for period in marker..ready {
            let late = period_closes(period) + DAY < head;
            if late && !claimed.contains(&period) && chain.has_batch(period)? {
                found.push(format!("nobody claims period {period}"));
            }
        }
        Ok(found)
    }

    /// Whether L1 has what the purses' seats promised in the last day.
    fn postings(&self) -> Found {
        let Some(promises) = &self.promises else {
            return Ok(Vec::new());
        };
        let inbox = &self.chain.inbox;
        let head = inbox.head()?;
        let mut found = Vec::new();
        for (turn, opening) in promises.turns().map_err(FollowError::Store)? {
            let opened = turn * TURN_BLOCKS;
            if !(opened + CLOSING_BLOCKS..opened + DAY).contains(&head)
                || inbox.opening(turn)? != opening
            {
                continue;
            }
            let holder = inbox.holder(turn)?;
            if self.purses.iter().any(|purse| purse.owner == holder)
                && inbox.posting(turn, head)?.is_none()
            {
                let holder = shown(&holder);
                found.push(format!(
                    "{holder} posted nothing of what it promised in turn {turn}"
                ));
            }
        }
        Ok(found)
    }

    /// Whether each purse has enough ether.
    fn purses(&self) -> Found {
        let mut found = Vec::new();
        for Purse { owner, least } in &self.purses {
            let has = self.ether(owner)?;
            if has < *least {
                let owner = shown(owner);
                found.push(format!("{owner} has {has} wei, and should have {least}"));
            }
        }
        Ok(found)
    }

    /// Whether the bridge has what it owes, and room for more.
    fn bridge(&self) -> Found {
        let rpc = &self.chain.inbox.rpc;
        let mut found = Vec::new();
        for resource in 0..2 {
            let of = |signature| view(rpc, &self.bridge, signature, &[word(resource)]);
            let most = |word: Word| amount(&word).unwrap_or(u128::MAX);
            let limit = most(of("limitOf(uint64)")?);
            if limit == 0 {
                continue;
            }
            let locked = most(of("lockedOf(uint64)")?);
            let has = if resource == 0 {
                self.ether(&self.bridge)?
            } else {
                let token =
                    address(of("resourceToken(uint64)")?).ok_or(L1Error::Answer("a token"))?;
                let owner = [address_word(&self.bridge)];
                most(view(rpc, &token, "balanceOf(address)", &owner)?)
            };
            if has < locked {
                found.push(format!(
                    "the bridge has {has} of resource {resource}, and owes {locked}"
                ));
            }
            if limit - limit / 10 < locked {
                found.push(format!(
                    "the bridge has {locked} of resource {resource} locked, and takes {limit}"
                ));
            }
        }
        Ok(found)
    }

    /// An address's ether, in wei.
    fn ether(&self, owner: &Address) -> Result<u128, L1Error> {
        let rpc = &self.chain.inbox.rpc;
        let text = rpc.call("eth_getBalance", &json!([shown(owner), "latest"]))?;
        let text = text.as_str().and_then(|text| text.strip_prefix("0x"));
        text.and_then(|text| u128::from_str_radix(text, 16).ok())
            .ok_or(L1Error::Answer("a balance"))
    }
}
