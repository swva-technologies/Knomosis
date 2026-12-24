// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Other people's signed actions, brought to L1 without any sequencer
//! (`docs/planning/open_sequencing_design.md` §9).
//!
//! The host hands over every action that its own kernel did not run: those
//! that went to a turn's holder, those that came when nobody held one, and
//! those that say "relay only".  Whatever has not run when the next turn opens
//! goes into a batch.  The kernel picks what goes in, so that each action runs
//! and they pay for the batch together; what the holder did run after all has
//! a spent nonce by then.
//!
//! The money is this key's until the batch runs, some 20 minutes later.  An
//! action that its signer has replaced by then pays nothing.

use knomosis_kernel_process::wire::{PostingFees, RelayRequest, Relayable, SLOT_BYTES};

use crate::follower::{FollowError, Host};
use crate::inbox::{call_data, word, Address, Inbox, DELAY_BLOCKS, TURN_BLOCKS};
use crate::poster::{blobs_of, Call, Due, PostError, Poster, PATIENCE_BLOCKS};
use crate::rpc::L1Error;

/// For how many turns an action is offered: a batch that its signer's last
/// one is in has run by then.
const KEPT_TURNS: u64 = 8;

/// The most bytes of actions that the kernel is asked about: more than a
/// blob holds, and less than a request.
const MAX_OFFERED_BYTES: usize = 256 * 1024;

/// How often the fees of a batch are doubled.  It can wait, unlike a posting.
const MAX_DOUBLINGS: u64 = 2;

/// Why nothing was relayed.
#[derive(Debug, thiserror::Error)]
pub(crate) enum RelayError {
    /// The host or its kernel.
    #[error(transparent)]
    Host(#[from] FollowError),
    /// L1.
    #[error(transparent)]
    Post(#[from] PostError),
}

impl From<L1Error> for RelayError {
    fn from(error: L1Error) -> Self {
        Self::Post(error.into())
    }
}

/// A batch that has not landed.
#[derive(Debug)]
struct Batch {
    /// The block it was put together at.
    since: u64,
    /// The last turn it may run in.
    latest: u64,
    /// What its place cost then, in wei.
    fee: u128,
    /// Its slots' field elements.
    elements: Vec<u8>,
}

/// What waits to be relayed.
#[derive(Debug, Default)]
pub(crate) struct Relayer {
    /// The actions, each with the turn it came in: first those that the kernel
    /// was not asked about yet, then those that it left out, then those that
    /// came in the newest turn.
    actions: Vec<(u64, Vec<u8>)>,
    batch: Option<Batch>,
    /// How many batches there were.
    batches: u64,
}

impl Relayer {
    /// Take in actions that came in `turn`, and drop the old ones.
    fn take(&mut self, turn: u64, actions: Vec<Vec<u8>>) {
        self.actions.retain(|(since, _)| turn < since + KEPT_TURNS);
        for action in actions {
            if !self.actions.iter().any(|(_, old)| *old == action) {
                self.actions.push((turn, action));
            }
        }
    }

    /// The actions that came before `turn`, as many as the kernel is asked
    /// about.
    fn offered(&self, turn: u64) -> Vec<&[u8]> {
        let mut size = 0;
        let came = self.actions.iter().take_while(|(since, _)| *since < turn);
        came.map(|(_, action)| &action[..])
            .take_while(|action| {
                size += action.len() + 4;
                size <= MAX_OFFERED_BYTES
            })
            .collect()
    }

    /// The kernel was asked about the first `count` actions before `turn` and
    /// chose some.  Those go, and the rest get in line behind the actions that
    /// it was not asked about, which would never have their turn otherwise.
    fn answered(&mut self, turn: u64, count: usize, chosen: &[usize]) {
        let came = self.actions.iter().take_while(|(since, _)| *since < turn);
        let waiting = came.count();
        let mut index = 0;
        self.actions.retain(|_| {
            index += 1;
            // The kernel names only what it was offered.
            count < index || !chosen.contains(&(index - 1))
        });
        let gone = index - self.actions.len();
        self.actions[..waiting - gone].rotate_left(count - gone);
    }
}

/// A fee with room for two blocks in which it rises as fast as it can.
fn raised(fee: u64) -> u64 {
    fee.saturating_add(fee.div_ceil(4))
}

impl Batch {
    /// Put a batch together from the actions `offered`, and say which ones it
    /// has.  There is none if no action would run.
    fn build(
        inbox: &Inbox,
        host: &mut Host,
        head: u64,
        relayer: &Address,
        offered: &[&[u8]],
    ) -> Result<Option<(Self, Vec<usize>)>, RelayError> {
        let now = inbox.fees_at(head, relayer)?;
        let fees = PostingFees {
            base_fee: raised(now.base_fee),
            blob_base_fee: raised(now.blob_base_fee),
            ..now
        };
        let mut place = inbox.relay_place(1, head)?;
        // A batch that does not fit behind the last one goes a turn later,
        // where it costs more, so the kernel is asked again.
        for _ in 0..2 {
            let (turn, waits, _) = place;
            let request = RelayRequest {
                turn,
                waits,
                fees,
                actions: offered.to_vec(),
            };
            let Relayable { chosen, elements } = host.relayable(&request)?;
            if chosen.is_empty() {
                return Ok(None);
            }
            let slots = u32::try_from(elements.len() / SLOT_BYTES).unwrap_or(u32::MAX);
            place = inbox.relay_place(slots, head)?;
            if place.0 == turn {
                let batch = Self {
                    since: head,
                    latest: turn + 1,
                    fee: place.2,
                    elements,
                };
                return Ok(Some((batch, chosen)));
            }
        }
        Ok(None)
    }
}

impl Poster {
    /// Relay what is due at the block `head`, if this key relays.
    pub(crate) fn relay(
        &mut self,
        inbox: &Inbox,
        host: &mut Host,
        head: u64,
    ) -> Result<(), RelayError> {
        let (turn, address) = (head / TURN_BLOCKS, self.address());
        let Some(relayer) = &mut self.relayer else {
            return Ok(());
        };
        relayer.take(turn, host.waiting()?);
        // One that has not landed is of no use once its turn is near.
        let too_late = |batch: &mut Batch| batch.latest * TURN_BLOCKS <= head + DELAY_BLOCKS;
        relayer.batch.take_if(too_late);
        if relayer.batch.is_none() {
            let offered = relayer.offered(turn);
            if offered.is_empty() {
                return Ok(());
            }
            let count = offered.len();
            let built = Batch::build(inbox, host, head, &address, &offered)?;
            let chosen = built.as_ref().map_or(&[][..], |(_, chosen)| chosen);
            relayer.answered(turn, count, chosen);
            let Some((batch, _)) = built else {
                return Ok(());
            };
            relayer.batch = Some(batch);
            relayer.batches += 1;
        }
        let (number, Some(batch)) = (relayer.batches, relayer.batch.take()) else {
            return Ok(());
        };
        let doublings = ((head - batch.since) / PATIENCE_BLOCKS).min(MAX_DOUBLINGS);
        let slots = (batch.elements.len() / SLOT_BYTES).try_into();
        let blobs = blobs_of(&batch.elements).map_err(PostError::from)?;
        let call = Call {
            due: Due::Relay(number),
            data: call_data(
                "relay(uint256,uint256)",
                &[word(slots.unwrap_or(u64::MAX)), word(batch.latest)],
            ),
            // The fee follows the base fee, and a turn more costs an eighth
            // more.  What is too much comes back.
            value: batch.fee.saturating_mul(3) << doublings,
            blobs: &blobs,
        };
        let sent = self.send(inbox, call, u32::try_from(doublings).unwrap_or(0));
        if let (Some(relayer), Ok(false) | Err(_)) = (&mut self.relayer, &sent) {
            relayer.batch = Some(batch);
        }
        Ok(sent.map(|_| ())?)
    }
}

#[cfg(test)]
mod tests {
    use super::{Relayer, KEPT_TURNS};

    /// An action is offered once its turn is over, once, and not for ever.
    #[test]
    fn actions_are_offered_after_their_turn() {
        let mut relayer = Relayer::default();
        relayer.take(5, vec![vec![1], vec![2]]);
        assert!(relayer.offered(5).is_empty());
        relayer.take(6, vec![vec![2], vec![3]]);
        assert_eq!(relayer.offered(6), [[1], [2]]);
        assert_eq!(relayer.offered(7), [[1], [2], [3]]);
        relayer.take(5 + KEPT_TURNS, vec![vec![0; 200_000], vec![1; 100_000]]);
        assert_eq!(relayer.offered(5 + KEPT_TURNS), [[3]]);
        assert_eq!(relayer.offered(6 + KEPT_TURNS).len(), 2);
    }

    /// Actions that never run do not keep the ones behind them from being
    /// offered, and what one signer sent stays in order.
    #[test]
    fn actions_left_out_get_in_line_again() {
        let mut relayer = Relayer::default();
        let big = |mark| vec![mark; 100_000];
        relayer.take(5, vec![big(1), big(2), big(3), vec![4], vec![5]]);
        relayer.take(6, vec![vec![6]]);
        let marks = |relayer: &Relayer, turn| -> Vec<u8> {
            relayer.offered(turn).iter().map(|a| a[0]).collect()
        };
        assert_eq!(marks(&relayer, 6), [1, 2]);
        relayer.answered(6, 2, &[]);
        assert_eq!(marks(&relayer, 6), [3, 4, 5, 1]);
        relayer.answered(6, 4, &[1, 3, 4]);
        assert_eq!(marks(&relayer, 6), [2, 3, 5]);
        assert_eq!(marks(&relayer, 7), [2, 3, 5, 6]);
    }
}
