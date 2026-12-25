// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Rust mirror of Lean's `LegalKernel.Events.Event` inductive.
//!
//! ## Frozen constructor indices
//!
//! Per `LegalKernel/Events/Types.lean` (§8.9.2) and `docs/abi.md`
//! §5.3, every event has a frozen index.  This module exposes the same shape as a Rust enum so
//! the decoder can produce typed values without reaching into
//! raw bytes everywhere.
//!
//! | Tag | Constructor                    | Fields                                                            |
//! |-----|--------------------------------|-------------------------------------------------------------------|
//! | 0   | `BalanceChanged`               | `r, a, old_v, new_v`                                              |
//! | 1   | `NonceAdvanced`                | `a, old_n, new_n`                                                 |
//! | 2   | `IdentityRegistered`           | `a, key`                                                          |
//! | 3   | `IdentityRevoked`              | `a`                                                               |
//! | 4   | `TimeRecorded`                 | `t`                                                               |
//! | 5   | RETIRED | a permanent hole; never reuse |
//! | 6   | RETIRED | a permanent hole; never reuse |
//! | 7   | RETIRED | a permanent hole; never reuse |
//! | 8   | `RewardIssued`                 | `r, a, amount`                                                    |
//! | 9   | `WithdrawalRequested`          | `r, a, amount, recipient_l1, withdrawal_id`                       |
//! | 10  | `DepositCredited`              | `r, a, amount, deposit_id`                                        |
//! | 11  | `LocalPolicyDeclared`          | `a, policy_bytes`                                                 |
//! | 12  | `LocalPolicyRevoked`           | `a`                                                               |
//! | 13  | RETIRED | a permanent hole; never reuse |
//! | 14  | RETIRED | a permanent hole; never reuse |
//! | 15  | RETIRED | a permanent hole; never reuse |
//! | 16  | `DepositWithFeeCredited`       | `recipient, user_amount, pool_amount, units, deposit_id`          |
//! | 17  | `ActionBudgetTopUp`            | `recipient, signer, units, amount`                                |
//! | 18  | RETIRED | a permanent hole; never reuse |
//! | 19  | RETIRED | a permanent hole; never reuse |
//! | 20  | `BudgetConsumed`               | `actor, amount`                                                   |
//! | 21  | RETIRED (`ammSwapExecuted`)    | the excised L1-AMM mirror's event — a permanent hole; never reuse |
//! | 22  | `AmmReservesReclaimed`         | `resource, amount, reserve_actor, pool_actor`                     |
//! | 23  | `ReserveSwapExecuted`          | `from_resource, to_resource, user, amount_in, amount_out, ra`     |
//! | 24  | `ReserveSeeded`                | `resource, amount, reserve_actor, deposit_id`                     |
//! | 25 to 30 | `Room`                    | `signer`, then the room action's fields ([`crate::room`])         |
//! | 31  | `PosterPaid`                   | `poster, units`                                                   |
//! | 32  | `BudgetSold`                   | `seller, units, amount`                                           |
//!
//! Tags 16, 17 and 31 credit an actor's action budget, 20 and 32 debit
//! it, so together they carry the budget exactly.  The decoder refuses a retired tag like a
//! never-assigned one.  Tags 23/24 (Workstream SB) are the USER-swap
//! execution event (with a user party and kernel-derived amounts) and
//! the deposit-seed attribution event.
//!
//! ## Field types (mirrored from Lean)
//!
//! Lean's types map to Rust as follows:
//!
//!   * `Authority.ActorId` (UInt64) → [`ActorId`] = `u64`.
//!   * `Authority.ResourceId` (UInt64) → [`ResourceId`] = `u64`.
//!   * `Authority.Amount` (Nat, bounded `< Laws.maxAmount = 2^256`)
//!     → [`Amount`] = [`knomosis_amount::Amount`], a 256-bit
//!     unsigned integer.  The width is the kernel's own ceiling, not
//!     a margin: see that crate's docs.
//!   * `Authority.Nonce` → [`Nonce`] = `u64`.
//!   * `Authority.PublicKey` (ByteArray) → `Vec<u8>`.
//!   * `Bridge.WithdrawalId` (UInt64) → [`WithdrawalId`] = `u64`.
//!   * `Bridge.DepositId` (UInt64) → [`DepositId`] = `u64`.
//!   * `Bridge.EthAddress` (Fin 2^160) → 20-byte `[u8; 20]`.
//!   * `Nat` (general) → `u64` at the encoding boundary.

use crate::room::{RoomAction, RoomId};

/// 64-bit ActorId mirroring `Authority.ActorId`.
pub type ActorId = u64;

/// 64-bit ResourceId mirroring `Authority.ResourceId`.
pub type ResourceId = u64;

/// 256-bit Amount mirroring `Authority.Amount`.
///
/// The kernel bounds a credited amount by `Laws.maxAmount = 2^256`
/// (`Laws.AmountBounded`), so this type holds exactly what the kernel
/// admits.  It replaced a `u128`, under which a perfectly kernel-legal
/// balance could exceed the representation by ordinary accumulation.
pub type Amount = knomosis_amount::Amount;

/// 64-bit Nonce mirroring `Authority.Nonce` at its 8-byte wire head.
pub type Nonce = u64;

/// 64-bit WithdrawalId mirroring `Bridge.WithdrawalId`.
pub type WithdrawalId = u64;

/// 64-bit DepositId mirroring `Bridge.DepositId`.
pub type DepositId = u64;

/// 20-byte big-endian Ethereum address mirroring `Bridge.EthAddress`.
pub type EthAddress = [u8; 20];

/// Units of action budget, at their 8-byte wire head.
pub type BudgetUnits = u64;

/// Native ETH's resource id: the one resource fees and budget top-ups
/// are paid in.  Mirrors `KnomosisBridge.sol::RESOURCE_ID_ETH`.
pub const RESOURCE_ID_ETH: ResourceId = 0;

/// Rust mirror of Lean's `LegalKernel.Events.Event` inductive.
///
/// The variant *order* matches the Lean inductive's constructor
/// declaration order, and the variants' [`Event::tag`] values
/// match the Lean side's `Event.tag` (§AR.6 / m-7).  Both are
/// frozen at the workspace level: changing the order or removing
/// a variant is a backwards-incompatible wire-format change.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Event {
    /// A balance changed for `(resource, actor)`.  Tag 0.
    BalanceChanged {
        /// Resource whose balance changed.
        resource: ResourceId,
        /// Actor whose balance changed.
        actor: ActorId,
        /// Pre-update balance.
        old_value: Amount,
        /// Post-update balance.
        new_value: Amount,
    },
    /// An actor's nonce advanced.  Tag 1.
    NonceAdvanced {
        /// Actor whose nonce advanced.
        actor: ActorId,
        /// Pre-advance nonce.
        old_nonce: Nonce,
        /// Post-advance nonce.
        new_nonce: Nonce,
    },
    /// A public key was registered (or rotated) for an actor.
    /// Tag 2.
    IdentityRegistered {
        /// Actor whose key was registered.
        actor: ActorId,
        /// Newly-registered key bytes.
        key: Vec<u8>,
    },
    /// An actor's key registration was revoked.  Tag 3.
    IdentityRevoked {
        /// Actor whose key was revoked.
        actor: ActorId,
    },
    /// A timestamp was recorded.  Tag 4.
    TimeRecorded {
        /// Recorded timestamp.
        time: u64,
    },
    /// A reward was issued.  Tag 8.
    RewardIssued {
        /// Reward resource.
        resource: ResourceId,
        /// Recipient actor.
        recipient: ActorId,
        /// Reward amount.
        amount: Amount,
    },
    /// A withdrawal was requested (L2 → L1).  Tag 9.
    WithdrawalRequested {
        /// Resource being withdrawn.
        resource: ResourceId,
        /// Sender actor on L2.
        sender: ActorId,
        /// Amount being withdrawn.
        amount: Amount,
        /// Recipient on L1.
        recipient_l1: EthAddress,
        /// Assigned withdrawal id (matches the post-state
        /// `BridgeState.nextWdId`).
        withdrawal_id: WithdrawalId,
    },
    /// A deposit was credited (L1 → L2).  Tag 10.
    DepositCredited {
        /// Resource being credited.
        resource: ResourceId,
        /// Recipient actor on L2.
        recipient: ActorId,
        /// Credited amount.
        amount: Amount,
        /// L1 deposit-receipt id (matches the consumed deposit).
        deposit_id: DepositId,
    },
    /// An actor declared a local policy.  Tag 11.
    ///
    /// The policy bytes are kept opaque at this level: the
    /// indexer doesn't reason about policy semantics, only
    /// records that a declaration occurred.
    LocalPolicyDeclared {
        /// Actor declaring the policy.
        actor: ActorId,
        /// CBE-encoded policy bytes (opaque to the indexer).
        policy: Vec<u8>,
    },
    /// An actor revoked their local policy.  Tag 12.
    LocalPolicyRevoked {
        /// Actor revoking the policy.
        actor: ActorId,
    },
    /// An ETH deposit was credited together with the action budget its
    /// fee bought.  Tag 16.
    DepositWithFeeCredited {
        /// L2 recipient of `user_amount` and of the budget.
        recipient: ActorId,
        /// ETH credited to `recipient`.
        user_amount: Amount,
        /// ETH the gas pool kept of the fee.
        pool_amount: Amount,
        /// Budget units credited to `recipient`.
        units: BudgetUnits,
        /// L1 deposit-receipt id (matches the consumed deposit).
        deposit_id: DepositId,
    },
    /// `signer` paid `amount` of ETH to the gas pool for `units` of
    /// `recipient`'s action budget.  Tag 17.
    ActionBudgetTopUp {
        /// Actor whose budget was credited.
        recipient: ActorId,
        /// Actor who paid; `recipient` itself, or someone it allowed.
        signer: ActorId,
        /// Budget units credited to `recipient`.
        units: BudgetUnits,
        /// ETH paid to the gas pool.
        amount: Amount,
    },
    /// An actor was charged for an action it signed.  The kernel emits
    /// it on every admission whose signer is not the bridge actor.
    /// Tag 20.
    BudgetConsumed {
        /// Actor whose budget was debited.
        actor: ActorId,
        /// Units charged: what the action's slots cost in its turn.
        amount: BudgetUnits,
    },
    /// The disabled AMM's frozen L2 reserve balance was swept into
    /// the gas-pool actor (Workstream GP.11.10 post-disable
    /// reclamation; the exact sweep drains the reserve to zero).
    /// Tag 22.
    AmmReservesReclaimed {
        /// The swept resource.
        resource: ResourceId,
        /// The swept amount (the reserve's entire balance).
        amount: Amount,
        /// The drained AMM reserve actor.
        reserve_actor: ActorId,
        /// The credited gas-pool actor.
        pool_actor: ActorId,
    },
    /// A USER-signed L2 AMM swap was executed against the reserve
    /// actor's live balances (Workstream SB; `Laws.reserveSwap`).
    /// The event has a user party and `amount_out` is the
    /// kernel-COMPUTED constant-product quote, not an attested
    /// value.  Tag 23.
    ReserveSwapExecuted {
        /// Source resource (the one the user pays in).
        from_resource: ResourceId,
        /// Destination resource (the one the user receives).
        to_resource: ResourceId,
        /// The swapping user.
        user: ActorId,
        /// Amount paid in by the user.
        amount_in: Amount,
        /// The kernel-computed amount credited to the user.
        amount_out: Amount,
        /// The AMM reserve actor whose balances back the swap.
        reserve_actor: ActorId,
    },
    /// The AMM reserve was seeded from a deposit's fee split
    /// (Workstream SB): the `depositWithFee` seed leg credited
    /// `reserve_actor` by `amount` at `resource`, attributable to
    /// the L1 deposit `deposit_id`.  Indexers consume this event
    /// to attribute reserve growth to deposit seeding rather than
    /// to swap flow.  Tag 24.
    ReserveSeeded {
        /// The seeded resource.
        resource: ResourceId,
        /// The seed amount.
        amount: Amount,
        /// The credited AMM reserve actor.
        reserve_actor: ActorId,
        /// The originating L1 deposit id.
        deposit_id: u64,
    },
    /// `signer` did this to a governed room.  Tags 25 to 30, one for
    /// each kind of room action.
    Room {
        /// Who signed the action.
        signer: ActorId,
        /// The room.
        room: RoomId,
        /// What was done.
        action: RoomAction,
    },
    /// Whoever posted the turn that an action stands in was paid for it.
    /// Tag 31.
    PosterPaid {
        /// The account that posted.
        poster: ActorId,
        /// Budget units credited to `poster`.
        units: BudgetUnits,
    },
    /// `seller` gave up `units` of its budget, and the gas pool paid it
    /// `amount` of ETH for them.  Tag 32.
    BudgetSold {
        /// Actor whose budget was debited.
        seller: ActorId,
        /// Budget units sold.
        units: BudgetUnits,
        /// ETH the gas pool paid.
        amount: Amount,
    },
}

impl Event {
    /// The constructor index of this event.  Matches Lean's
    /// `Event.tag` (§AR.6 / m-7).
    #[must_use]
    pub const fn tag(&self) -> u8 {
        match self {
            Self::BalanceChanged { .. } => 0,
            Self::NonceAdvanced { .. } => 1,
            Self::IdentityRegistered { .. } => 2,
            Self::IdentityRevoked { .. } => 3,
            Self::TimeRecorded { .. } => 4,
            Self::RewardIssued { .. } => 8,
            Self::WithdrawalRequested { .. } => 9,
            Self::DepositCredited { .. } => 10,
            Self::LocalPolicyDeclared { .. } => 11,
            Self::LocalPolicyRevoked { .. } => 12,
            Self::DepositWithFeeCredited { .. } => 16,
            Self::ActionBudgetTopUp { .. } => 17,
            Self::BudgetConsumed { .. } => 20,
            Self::AmmReservesReclaimed { .. } => 22,
            Self::ReserveSwapExecuted { .. } => 23,
            Self::ReserveSeeded { .. } => 24,
            Self::Room { action, .. } => action.event_tag(),
            Self::PosterPaid { .. } => 31,
            Self::BudgetSold { .. } => 32,
        }
    }

    /// The actor this event affects, if any.  Mirrors Lean's
    /// `Event.actor` (`LegalKernel/Events/Types.lean`).  Returns
    /// `None` for events that don't affect a specific actor
    /// (`TimeRecorded`).
    ///
    /// A budget top-up projects its `recipient`, the actor whose budget
    /// it credits, not the `signer` who paid.
    #[must_use]
    pub const fn actor(&self) -> Option<ActorId> {
        match self {
            // Tags 0/1/2/3/11/12/20 — events whose first-class
            // affected actor is the `actor` field.  (Tag 20
            // `BudgetConsumed` joins this set: its `actor` field
            // is the actor whose budget was debited.)
            Self::BalanceChanged { actor, .. }
            | Self::NonceAdvanced { actor, .. }
            | Self::IdentityRegistered { actor, .. }
            | Self::IdentityRevoked { actor }
            | Self::LocalPolicyDeclared { actor, .. }
            | Self::LocalPolicyRevoked { actor }
            | Self::BudgetConsumed { actor, .. } => Some(*actor),
            // Tags 8 (RewardIssued), 10 (DepositCredited),
            // 16 (DepositWithFeeCredited), 17 (ActionBudgetTopUp):
            // all project `recipient` to the primary actor.
            Self::RewardIssued { recipient, .. }
            | Self::DepositCredited { recipient, .. }
            | Self::DepositWithFeeCredited { recipient, .. }
            | Self::ActionBudgetTopUp { recipient, .. } => Some(*recipient),
            Self::WithdrawalRequested { sender, .. } => Some(*sender),
            Self::PosterPaid { poster, .. } => Some(*poster),
            Self::BudgetSold { seller, .. } => Some(*seller),
            // Tags 22/24 project the reserve actor; tag 23 projects
            // the swapping USER (per Lean's `Event.actor` — indexers
            // key trade history on the user; the reserve legs
            // surface via the accompanying `BalanceChanged`s).
            Self::AmmReservesReclaimed { reserve_actor, .. }
            | Self::ReserveSeeded { reserve_actor, .. } => Some(*reserve_actor),
            Self::ReserveSwapExecuted { user, .. } => Some(*user),
            Self::Room { signer, .. } => Some(*signer),
            Self::TimeRecorded { .. } => None,
        }
    }

    /// The resource this event affects, if any.  Mirrors Lean's
    /// `Event.resource` (`LegalKernel/Events/Types.lean`).
    #[must_use]
    pub const fn resource(&self) -> Option<ResourceId> {
        match self {
            Self::BalanceChanged { resource, .. }
            | Self::RewardIssued { resource, .. }
            | Self::WithdrawalRequested { resource, .. }
            | Self::DepositCredited { resource, .. }
            | Self::AmmReservesReclaimed { resource, .. }
            | Self::ReserveSeeded { resource, .. } => Some(*resource),
            Self::DepositWithFeeCredited { .. }
            | Self::ActionBudgetTopUp { .. }
            | Self::BudgetSold { .. } => Some(RESOURCE_ID_ETH),
            _ => None,
        }
    }

    /// True iff this event records a balance change.  Mirrors
    /// Lean's `Event.isBalanceChange`.
    #[must_use]
    pub const fn is_balance_change(&self) -> bool {
        matches!(self, Self::BalanceChanged { .. })
    }
}

#[cfg(test)]
mod tests {
    use super::{Amount, Event, RESOURCE_ID_ETH};

    /// Tag values match the frozen indices in
    /// `LegalKernel/Events/Types.lean::Event.tag`.
    #[test]
    fn tags_are_frozen() {
        // Construct one of each variant with minimal data and
        // check tag.  This catches accidental variant reorder.
        assert_eq!(
            Event::BalanceChanged {
                resource: 0,
                actor: 0,
                old_value: Amount::from_u64(0),
                new_value: Amount::from_u64(0)
            }
            .tag(),
            0
        );
        assert_eq!(
            Event::NonceAdvanced {
                actor: 0,
                old_nonce: 0,
                new_nonce: 0
            }
            .tag(),
            1
        );
        assert_eq!(
            Event::IdentityRegistered {
                actor: 0,
                key: vec![]
            }
            .tag(),
            2
        );
        assert_eq!(Event::IdentityRevoked { actor: 0 }.tag(), 3);
        assert_eq!(Event::TimeRecorded { time: 0 }.tag(), 4);
        assert_eq!(
            Event::RewardIssued {
                resource: 0,
                recipient: 0,
                amount: Amount::from_u64(0)
            }
            .tag(),
            8
        );
        assert_eq!(
            Event::WithdrawalRequested {
                resource: 0,
                sender: 0,
                amount: Amount::from_u64(0),
                recipient_l1: [0; 20],
                withdrawal_id: 0
            }
            .tag(),
            9
        );
        assert_eq!(
            Event::DepositCredited {
                resource: 0,
                recipient: 0,
                amount: Amount::from_u64(0),
                deposit_id: 0
            }
            .tag(),
            10
        );
        assert_eq!(
            Event::LocalPolicyDeclared {
                actor: 0,
                policy: vec![]
            }
            .tag(),
            11
        );
        assert_eq!(Event::LocalPolicyRevoked { actor: 0 }.tag(), 12);
        assert_eq!(
            Event::DepositWithFeeCredited {
                recipient: 0,
                user_amount: Amount::from_u64(0),
                pool_amount: Amount::from_u64(0),
                units: 0,
                deposit_id: 0,
            }
            .tag(),
            16
        );
        assert_eq!(
            Event::ActionBudgetTopUp {
                recipient: 0,
                signer: 0,
                units: 0,
                amount: Amount::from_u64(0),
            }
            .tag(),
            17
        );
        assert_eq!(
            Event::PosterPaid {
                poster: 0,
                units: 0,
            }
            .tag(),
            31
        );
        assert_eq!(
            Event::BudgetSold {
                seller: 0,
                units: 0,
                amount: Amount::from_u64(0),
            }
            .tag(),
            32
        );
        assert_eq!(
            Event::BudgetConsumed {
                actor: 0,
                amount: 0,
            }
            .tag(),
            20
        );
        // GP.11.10: tag 22.
        assert_eq!(
            Event::AmmReservesReclaimed {
                resource: 0,
                amount: Amount::from_u64(0),
                reserve_actor: 3,
                pool_actor: 1,
            }
            .tag(),
            22
        );
        // Workstream SB: tags 23/24.
        assert_eq!(
            Event::ReserveSwapExecuted {
                from_resource: 0,
                to_resource: 1,
                user: 7,
                amount_in: Amount::from_u64(0),
                amount_out: Amount::from_u64(0),
                reserve_actor: 3,
            }
            .tag(),
            23
        );
        assert_eq!(
            Event::ReserveSeeded {
                resource: 0,
                amount: Amount::from_u64(0),
                reserve_actor: 3,
                deposit_id: 0,
            }
            .tag(),
            24
        );
    }

    /// Workstream SB actor/resource projections: tag 23 projects
    /// the swapping USER (not the reserve actor) and NO resource
    /// (two resources are touched; Lean's `Event.resource` returns
    /// `none`); tag 24 projects the reserve actor and its resource.
    #[test]
    fn reserve_swap_and_seed_projections() {
        let swap = Event::ReserveSwapExecuted {
            from_resource: 0,
            to_resource: 1,
            user: 42,
            amount_in: Amount::from_u64(10),
            amount_out: Amount::from_u64(9),
            reserve_actor: 3,
        };
        assert_eq!(swap.actor(), Some(42), "tag 23 projects the user");
        assert_eq!(swap.resource(), None, "tag 23 has no single resource");
        let seeded = Event::ReserveSeeded {
            resource: 1,
            amount: Amount::from_u64(5),
            reserve_actor: 3,
            deposit_id: 77,
        };
        assert_eq!(seeded.actor(), Some(3), "tag 24 projects the reserve actor");
        assert_eq!(seeded.resource(), Some(1));
    }

    /// `actor` returns the expected variant.
    #[test]
    fn actor_projection() {
        assert_eq!(
            Event::BalanceChanged {
                resource: 1,
                actor: 42,
                old_value: Amount::from_u64(0),
                new_value: Amount::from_u64(100),
            }
            .actor(),
            Some(42)
        );
        assert_eq!(Event::TimeRecorded { time: 1234 }.actor(), None);
    }

    /// `resource` returns the expected variant.
    #[test]
    fn resource_projection() {
        assert_eq!(
            Event::BalanceChanged {
                resource: 99,
                actor: 0,
                old_value: Amount::from_u64(0),
                new_value: Amount::from_u64(0),
            }
            .resource(),
            Some(99)
        );
        assert_eq!(
            Event::NonceAdvanced {
                actor: 0,
                old_nonce: 0,
                new_nonce: 0
            }
            .resource(),
            None
        );
    }

    /// `is_balance_change` exhaustive.
    #[test]
    fn is_balance_change_exhaustive() {
        assert!(Event::BalanceChanged {
            resource: 0,
            actor: 0,
            old_value: Amount::from_u64(0),
            new_value: Amount::from_u64(0)
        }
        .is_balance_change());
        assert!(!Event::IdentityRevoked { actor: 0 }.is_balance_change());
    }

    /// The budget events' `actor()` and `resource()` projections
    /// match Lean's: fees, top-ups and sales are ETH, and a top-up
    /// projects the actor credited, not the one who paid.
    #[test]
    fn budget_event_projections() {
        let deposit = Event::DepositWithFeeCredited {
            recipient: 42,
            user_amount: Amount::from_u64(100),
            pool_amount: Amount::from_u64(10),
            units: 50,
            deposit_id: 7,
        };
        assert_eq!(deposit.actor(), Some(42));
        assert_eq!(deposit.resource(), Some(RESOURCE_ID_ETH));
        let top_up = Event::ActionBudgetTopUp {
            recipient: 55,
            signer: 77,
            units: 100,
            amount: Amount::from_u64(10),
        };
        assert_eq!(top_up.actor(), Some(55));
        assert_eq!(top_up.resource(), Some(RESOURCE_ID_ETH));
        let paid = Event::PosterPaid {
            poster: 2,
            units: 9,
        };
        assert_eq!(paid.actor(), Some(2));
        assert_eq!(paid.resource(), None);
        let sold = Event::BudgetSold {
            seller: 8,
            units: 9,
            amount: Amount::from_u64(9_000_000_000),
        };
        assert_eq!(sold.actor(), Some(8));
        assert_eq!(sold.resource(), Some(RESOURCE_ID_ETH));
        let consumed = Event::BudgetConsumed {
            actor: 99,
            amount: 1,
        };
        assert_eq!(consumed.actor(), Some(99));
        assert_eq!(consumed.resource(), None);
    }
}
