// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The governed rooms and their proposals, as the kernel holds them.
//!
//! The kernel changes a room in six ways and announces each by one event
//! (tags 25 to 30), so replaying `RoomAction.apply`
//! (`LegalKernel/Governance/Action.lean`) over the events gives the
//! kernel's own records.  The kernel emits an event only for an action it
//! accepted, so nothing is re-checked here beyond what the arithmetic
//! needs.
//!
//! A cell holds the kernel's own bytes for it (`getCellValue`): rooms
//! under `"r/" + room(8BE)`, proposals under
//! `"p/" + room(8BE) + proposal(8BE)`.  `tests/lean_rooms.rs` compares
//! the two byte for byte.

use knomosis_storage::storage::{StorageError, StorageTransaction};

use crate::decoder::{decode_proposal, decode_room, encode_proposal, encode_room, DecodeError};
use crate::event::Event;
use crate::room::{Choice, Effect, Outcome, Proposal, ProposalId, Room, RoomAction, RoomId};

/// Log entries in a turn (Lean's `Governance.slotsPerTurn`).
pub const SLOTS_PER_TURN: u64 = 3272;

/// The turn of the log entry with this sequence number.  Sequence numbers
/// start at 1 and the kernel's log positions at 0.
#[must_use]
pub const fn turn_of(seq: u64) -> u64 {
    seq.saturating_sub(1) / SLOTS_PER_TURN
}

/// Why a room event could not be applied.  Each means that the view has
/// missed an event, so the batch is refused.
#[derive(Debug, thiserror::Error)]
pub enum RoomError {
    /// The underlying storage failed.
    #[error("storage error: {0}")]
    Storage(#[from] StorageError),
    /// A stored record does not decode.
    #[error("corrupt room record: {0}")]
    Corrupt(#[from] DecodeError),
    /// The event is about a room the view does not hold.
    #[error("no room {0}")]
    NoRoom(RoomId),
    /// The event is about a proposal the view does not hold.
    #[error("no proposal {1} in room {0}")]
    NoProposal(RoomId, ProposalId),
    /// A count left its range.
    #[error("a count of room {0} left its range")]
    Count(RoomId),
}

/// The storage key of a room.
#[must_use]
pub fn room_key(room: RoomId) -> [u8; 10] {
    let mut key = [0u8; 10];
    key[..2].copy_from_slice(b"r/");
    key[2..].copy_from_slice(&room.to_be_bytes());
    key
}

/// The storage key of a proposal.  A room's proposals share the first ten
/// bytes and sort by number.
#[must_use]
pub fn proposal_key(room: RoomId, proposal: ProposalId) -> [u8; 18] {
    let mut key = [0u8; 18];
    key[..2].copy_from_slice(b"p/");
    key[2..10].copy_from_slice(&room.to_be_bytes());
    key[10..].copy_from_slice(&proposal.to_be_bytes());
    key
}

/// Stage `event`'s effect on the rooms, if it has one, in `tx`.
///
/// # Errors
///
/// See [`RoomError`].
pub fn apply_room_event(
    tx: &mut dyn StorageTransaction,
    seq: u64,
    event: &Event,
) -> Result<(), RoomError> {
    let Event::Room { room, action, .. } = event else {
        return Ok(());
    };
    let room = *room;
    match action {
        RoomAction::Open {
            registrar,
            steward,
            charter,
        } => put_room(
            tx,
            room,
            &Room {
                registrar: *registrar,
                steward: *steward,
                charter: *charter,
                members: 0,
            },
        ),
        RoomAction::SetRole { member, .. } => {
            let mut r = get_room(tx, room)?;
            r.members = if *member {
                r.members.checked_add(1)
            } else {
                r.members.checked_sub(1)
            }
            .ok_or(RoomError::Count(room))?;
            put_room(tx, room, &r)
        }
        RoomAction::Propose { proposal, effect } => {
            let r = get_room(tx, room)?;
            let rule = match effect {
                Effect::Payout { .. } | Effect::Deal(_) => r.charter.payout_rule,
                Effect::Charter(_) | Effect::Officers { .. } => r.charter.charter_rule,
            };
            let p = Proposal {
                effect: *effect,
                rule,
                opened: turn_of(seq),
                electorate: r.members,
                approve: 0,
                reject: 0,
                abstain: 0,
                outcome: Outcome::Pending,
            };
            put_proposal(tx, room, *proposal, &p)
        }
        RoomAction::CastVote { proposal, choice } => {
            let mut p = get_proposal(tx, room, *proposal)?;
            let count = match choice {
                Choice::Approve => &mut p.approve,
                Choice::Reject => &mut p.reject,
                Choice::Abstain => &mut p.abstain,
            };
            *count = count.checked_add(1).ok_or(RoomError::Count(room))?;
            put_proposal(tx, room, *proposal, &p)
        }
        RoomAction::CancelProposal { proposal } => settle(tx, room, *proposal, Outcome::Cancelled),
        RoomAction::Enact { proposal, effect } => {
            settle(tx, room, *proposal, Outcome::Enacted)?;
            let mut r = get_room(tx, room)?;
            match effect {
                Effect::Charter(charter) => r.charter = *charter,
                Effect::Officers { registrar, steward } => {
                    r.registrar = *registrar;
                    r.steward = *steward;
                }
                Effect::Payout { .. } | Effect::Deal(_) => return Ok(()),
            }
            put_room(tx, room, &r)
        }
    }
}

fn settle(
    tx: &mut dyn StorageTransaction,
    room: RoomId,
    proposal: ProposalId,
    outcome: Outcome,
) -> Result<(), RoomError> {
    let mut p = get_proposal(tx, room, proposal)?;
    p.outcome = outcome;
    put_proposal(tx, room, proposal, &p)
}

fn get_room(tx: &dyn StorageTransaction, room: RoomId) -> Result<Room, RoomError> {
    let cell = tx.get(&room_key(room))?.ok_or(RoomError::NoRoom(room))?;
    Ok(decode_room(&cell)?)
}

fn put_room(tx: &mut dyn StorageTransaction, room: RoomId, r: &Room) -> Result<(), RoomError> {
    Ok(tx.put(&room_key(room), &encode_room(r))?)
}

fn get_proposal(
    tx: &dyn StorageTransaction,
    room: RoomId,
    proposal: ProposalId,
) -> Result<Proposal, RoomError> {
    let cell = tx
        .get(&proposal_key(room, proposal))?
        .ok_or(RoomError::NoProposal(room, proposal))?;
    Ok(decode_proposal(&cell)?)
}

fn put_proposal(
    tx: &mut dyn StorageTransaction,
    room: RoomId,
    proposal: ProposalId,
    p: &Proposal,
) -> Result<(), RoomError> {
    Ok(tx.put(&proposal_key(room, proposal), &encode_proposal(p))?)
}

#[cfg(test)]
mod tests {
    use super::{apply_room_event, turn_of, RoomError, SLOTS_PER_TURN};
    use crate::event::Event;
    use crate::room::{Choice, RoomAction};
    use knomosis_storage::sqlite::SqliteStorage;
    use knomosis_storage::storage::Storage;

    #[test]
    fn turns_count_log_positions_from_zero() {
        assert_eq!(turn_of(1), 0);
        assert_eq!(turn_of(SLOTS_PER_TURN), 0);
        assert_eq!(turn_of(SLOTS_PER_TURN + 1), 1);
    }

    #[test]
    fn an_event_about_a_missing_record_is_refused() {
        let storage = SqliteStorage::open_in_memory().unwrap();
        let mut tx = storage.transaction().unwrap();
        let mut apply = |action| {
            let event = Event::Room {
                signer: 9,
                room: 1,
                action,
            };
            apply_room_event(&mut *tx, 1, &event).unwrap_err()
        };
        assert!(matches!(
            apply(RoomAction::SetRole {
                actor: 7,
                member: true
            }),
            RoomError::NoRoom(1)
        ));
        assert!(matches!(
            apply(RoomAction::CastVote {
                proposal: 4,
                choice: Choice::Approve
            }),
            RoomError::NoProposal(1, 4)
        ));
    }
}
