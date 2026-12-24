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
//! action that its signer has replaced by then pays nothing.  Until then no other
//! batch has the same action.  If the batch did not run, its actions are offered
//! again.

use knomosis_kernel_process::wire::{PostingFees, RelayRequest, Relayable, SLOT_BYTES};
use serde_json::Value;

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

/// How many places are tried for a batch.
const MAX_PLACES: usize = 4;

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

/// A signed action and the turn it came in.
type Came = (u64, Vec<u8>);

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
    /// The actions in it.
    actions: Vec<Came>,
    /// The transactions that were sent with it.
    transactions: Vec<Value>,
}

/// What waits to be relayed.
#[derive(Debug, Default)]
pub(crate) struct Relayer {
    /// The actions, each with the turn it came in: first those that the kernel
    /// was not asked about yet, then those that it left out, then those that
    /// came in the newest turn.
    actions: Vec<Came>,
    batch: Option<Batch>,
    /// The last turns that the batches L1 has may run in, and their actions.
    landed: Vec<(u64, Vec<Came>)>,
    /// How many batches there were.
    batches: u64,
}

impl Relayer {
    /// Take in actions that came in `turn`, and drop the old ones.
    fn take(&mut self, turn: u64, actions: Vec<Vec<u8>>) {
        // What a batch did run is spent when its last turn is over, and the
        // kernel leaves it out.
        for (_, back) in self.landed.extract_if(.., |(latest, _)| *latest < turn) {
            self.actions.splice(..0, back);
        }
        self.actions.retain(|(since, _)| turn < since + KEPT_TURNS);
        for action in actions {
            if !self.has(&action) {
                self.actions.push((turn, action));
            }
        }
    }

    /// Whether an action waits here, or in a batch that has not run.
    fn has(&self, action: &[u8]) -> bool {
        let sent = self.batch.iter().map(|batch| &batch.actions);
        let landed = self.landed.iter().map(|(_, actions)| actions);
        sent.chain(landed)
            .chain([&self.actions])
            .flatten()
            .any(|(_, old)| old == action)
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
    /// chose some.  Those are returned, and the rest get in line behind the actions that
    /// it was not asked about, which would never have their turn otherwise.
    fn answered(&mut self, turn: u64, count: usize, chosen: &[usize]) -> Vec<Came> {
        let came = self.actions.iter().take_while(|(since, _)| *since < turn);
        let waiting = came.count();
        let mut index = 0;
        let gone: Vec<Came> = self
            .actions
            .extract_if(..count, |_| {
                index += 1;
                chosen.contains(&(index - 1))
            })
            .collect();
        self.actions[..waiting - gone.len()].rotate_left(count - gone.len());
        gone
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
        let answer = place_batch(
            offered.len(),
            |slots| Ok::<_, RelayError>(inbox.relay_place(slots, head)?),
            |(turn, waits, _), kept| {
                run_in_both(kept, |later, kept| {
                    let actions = kept.iter().map(|index| offered[*index]).collect();
                    let request = RelayRequest {
                        turn: turn + later,
                        waits: waits + later,
                        fees,
                        actions,
                    };
                    Ok(host.relayable(&request)?)
                })
            },
        )?;
        Ok(
            answer.map(|((turn, _, fee), Relayable { chosen, elements })| {
                let batch = Self {
                    since: head,
                    latest: turn + 1,
                    fee,
                    elements,
                    actions: Vec::new(),
                    transactions: Vec::new(),
                };
                (batch, chosen)
            }),
        )
    }
}

/// A turn, how many turns after the first one that is, and what a batch pays.
type Place = (u64, u64, u128);

/// Choose among the actions `kept` those that run in a turn and also in the
/// next one, where the batch may land: some are too late there, and others too
/// early here.  `choose` says which of some actions run together, 0 or 1 turns
/// later.
fn run_in_both<E>(
    kept: &[usize],
    mut choose: impl FnMut(u64, &[usize]) -> Result<Relayable, E>,
) -> Result<Relayable, E> {
    let mut chosen: Vec<usize> = (0..kept.len()).collect();
    let (mut later, mut asked) = (0, false);
    loop {
        let actions: Vec<usize> = chosen.iter().map(|index| kept[*index]).collect();
        let answer = choose(later, &actions)?;
        let all = answer.chosen.len() == chosen.len();
        chosen = answer.chosen.iter().map(|index| chosen[*index]).collect();
        // What was picked for one turn runs there, so only the other is asked.
        if all && asked || chosen.is_empty() {
            let elements = answer.elements;
            return Ok(Relayable { chosen, elements });
        }
        (later, asked) = (1 - later, true);
    }
}

/// Choose among `count` actions those that run in the turn that a batch of them
/// gets, and return that place too.  `place` says where a number of slots goes,
/// and `choose` which of some actions run there.
fn place_batch<E>(
    count: usize,
    mut place: impl FnMut(u32) -> Result<Place, E>,
    mut choose: impl FnMut(Place, &[usize]) -> Result<Relayable, E>,
) -> Result<Option<(Place, Relayable)>, E> {
    let mut kept: Vec<usize> = (0..count).collect();
    let mut at = place(1)?;
    // A batch that does not fit behind the last one goes a turn later, where it
    // costs more, so fewer may run.  If those fit in the turn before, it is
    // their turn, and the others do not come back.
    for _ in 0..MAX_PLACES {
        let Relayable { chosen, elements } = choose(at, &kept)?;
        if chosen.is_empty() {
            return Ok(None);
        }
        let chosen: Vec<usize> = chosen.iter().map(|index| kept[*index]).collect();
        let slots = u32::try_from(elements.len() / SLOT_BYTES).unwrap_or(u32::MAX);
        let next = place(slots)?;
        if next.0 == at.0 {
            return Ok(Some((next, Relayable { chosen, elements })));
        }
        if next.0 < at.0 {
            kept = chosen;
        }
        at = next;
    }
    Ok(None)
}

impl Poster {
    /// Take in the actions that wait to be relayed, if this key relays.  The
    /// host drops them once nobody has asked for a minute.
    pub(crate) fn collect(&mut self, host: &mut Host, head: u64) -> Result<(), FollowError> {
        if let Some(relayer) = &mut self.relayer {
            relayer.take(head / TURN_BLOCKS, host.waiting()?);
        }
        Ok(())
    }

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
        // Another call may have taken its place as the last one that was sent.
        if let Some(batch) = &relayer.batch {
            if inbox.has_any(&batch.transactions)? {
                let batch = relayer.batch.take();
                let landed = batch.map(|batch| (batch.latest, batch.actions));
                relayer.landed.extend(landed);
            }
        }
        // One that has not landed is of no use once its turn is near.
        let too_late = |batch: &mut Batch| batch.latest * TURN_BLOCKS <= head + DELAY_BLOCKS;
        if let Some(batch) = relayer.batch.take_if(too_late) {
            relayer.actions.splice(..0, batch.actions);
        }
        if relayer.batch.is_none() {
            let offered = relayer.offered(turn);
            if offered.is_empty() {
                return Ok(());
            }
            let count = offered.len();
            let built = Batch::build(inbox, host, head, &address, &offered)?;
            let chosen = built.as_ref().map_or(&[][..], |(_, chosen)| chosen);
            let actions = relayer.answered(turn, count, chosen);
            let Some((batch, _)) = built else {
                return Ok(());
            };
            relayer.batch = Some(Batch { actions, ..batch });
            relayer.batches += 1;
        }
        let (number, Some(mut batch)) = (relayer.batches, relayer.batch.take()) else {
            return Ok(());
        };
        let doublings = ((head - batch.since) / PATIENCE_BLOCKS).min(MAX_DOUBLINGS);
        let slots = (batch.elements.len() / SLOT_BYTES).try_into();
        let blobs = blobs_of(&batch.elements).map_err(PostError::from)?;
        let due = Due::Relay(number);
        let call = Call {
            due,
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
        if let Some(last) = self.sent.as_ref().filter(|sent| sent.due == due) {
            if !batch.transactions.contains(&last.hash) {
                batch.transactions.push(last.hash.clone());
            }
        }
        if let Some(relayer) = &mut self.relayer {
            relayer.batch = Some(batch);
        }
        Ok(sent?)
    }
}

#[cfg(test)]
mod tests {
    use super::{place_batch, run_in_both, Relayable, Relayer, KEPT_TURNS, SLOT_BYTES};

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

    /// Eight slots fit in turn 7.  All sixteen actions would run there, and only
    /// half of them pay for turn 8, so those have their place in turn 7.
    #[test]
    fn fewer_actions_go_in_the_turn_before() {
        let place = |slots| Ok::<_, ()>((if slots > 8 { 8 } else { 7 }, 0, 1));
        let choose = |(turn, _, _), kept: &[usize]| {
            let runs = |index: &usize| turn == 7 || kept[*index] % 2 == 1;
            let chosen: Vec<usize> = (0..kept.len()).filter(runs).collect();
            let elements = vec![0; chosen.len() * SLOT_BYTES];
            Ok(Relayable { chosen, elements })
        };
        let (at, batch) = place_batch(16, place, choose).unwrap().unwrap();
        assert_eq!(at.0, 7);
        assert_eq!(batch.chosen, [1, 3, 5, 7, 9, 11, 13, 15]);
        assert_eq!(batch.elements.len(), 8 * SLOT_BYTES);
        let nobody = |_, _: &[usize]| {
            Ok(Relayable {
                chosen: Vec::new(),
                elements: Vec::new(),
            })
        };
        assert!(place_batch(16, place, nobody).unwrap().is_none());
    }

    /// In the first turn action 0 is too early and in the second action 1 too
    /// late, and action 3 runs only behind action 1.
    #[test]
    fn actions_run_in_either_turn() {
        let mut asked = Vec::new();
        let choose = |later, kept: &[usize]| {
            asked.push((later, kept.to_vec()));
            let runs = |index: &usize| match kept[*index] {
                10 => later == 1,
                11 => later == 0,
                13 => kept.contains(&11),
                _ => true,
            };
            let chosen: Vec<usize> = (0..kept.len()).filter(runs).collect();
            let elements = vec![0; chosen.len()];
            Ok::<_, ()>(Relayable { chosen, elements })
        };
        let batch = run_in_both(&[10, 11, 12, 13, 14], choose).unwrap();
        assert_eq!((batch.chosen, batch.elements.len()), (vec![2, 4], 2));
        let some = [vec![10, 11, 12, 13, 14], vec![11, 12, 13, 14]];
        let less = [vec![12, 13, 14], vec![12, 14]];
        let [all, first] = some;
        let [second, both] = less;
        assert_eq!(asked[..2], [(0, all), (1, first)]);
        assert_eq!(asked[2..], [(0, second), (1, both)]);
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
        assert_eq!(
            relayer.answered(6, 4, &[1, 3, 4]),
            [(5, vec![4]), (5, big(1))]
        );
        assert_eq!(marks(&relayer, 6), [2, 3, 5]);
        assert_eq!(marks(&relayer, 7), [2, 3, 5, 6]);
    }

    /// An action is in one batch at a time, and is offered again once that
    /// batch can no longer run.
    #[test]
    fn a_batch_keeps_its_actions() {
        let mut relayer = Relayer::default();
        relayer.take(5, vec![vec![1], vec![2]]);
        let gone = relayer.answered(6, 2, &[0]);
        relayer.landed.push((9, gone));
        relayer.take(9, vec![vec![1], vec![2]]);
        assert_eq!(relayer.offered(9), [[2]]);
        relayer.take(10, vec![vec![1]]);
        assert_eq!(relayer.offered(10), [[1], [2]]);
        relayer.landed.push((12, relayer.actions.split_off(0)));
        relayer.take(5 + KEPT_TURNS, Vec::new());
        assert!(relayer.actions.is_empty());
    }
}
