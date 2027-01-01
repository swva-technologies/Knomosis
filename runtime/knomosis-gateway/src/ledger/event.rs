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
//! | 8   | RETIRED | a permanent hole; never reuse |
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
//! | 22  | RETIRED | a permanent hole; never reuse |
//! | 23  | RETIRED | a permanent hole; never reuse |
//! | 24  | `ReserveSeeded`                | `resource, amount, reserve_actor, deposit_id`                     |
//! | 25 to 30 | `Room`                    | `signer`, then the room action's fields ([`crate::ledger::room`])         |
//! | 31  | `PosterPaid`                   | `poster, units`                                                   |
//! | 32  | `BudgetSold`                   | `seller, units, amount`                                           |
//! | 33, 34 | `Swap`                      | `signer`, then the swap action's fields ([`crate::ledger::swap`])         |
//! | 35 to 42 | `Deal`                    | `signer`, then the deal action's fields ([`crate::ledger::deal`])         |
//! | 43 to 47 | `Agent`                   | `signer`, then the action's fields ([`crate::ledger::agent`])      |
//!
//! Tags 16, 17 and 31 credit an actor's action budget, 20 and 32 debit
//! it, so together they carry the budget exactly.  The decoder refuses a
//! retired tag like a never-assigned one.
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

use crate::ledger::agent::AgentAction;
use crate::ledger::deal::DealAction;
use crate::ledger::room::{RoomAction, RoomId};
use crate::ledger::swap::SwapAction;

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
    /// `signer` ordered a swap, or had an order paid.  Tags 33 and 34.
    Swap {
        /// Who signed the action.
        signer: ActorId,
        /// What was done.
        action: SwapAction,
    },
    /// `signer` did this to a jury pool or a deal.  Tags 35 to 42, one for
    /// each kind of deal action.
    Deal {
        /// Who signed the action.
        signer: ActorId,
        /// What was done.
        action: DealAction,
    },
    /// `signer` did this under the votes of a room.  Tags 43 to 47, one for
    /// each kind of agent action.
    Agent {
        /// Who signed the action.
        signer: ActorId,
        /// The room.
        room: RoomId,
        /// What was done.
        action: AgentAction,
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
            Self::WithdrawalRequested { .. } => 9,
            Self::DepositCredited { .. } => 10,
            Self::LocalPolicyDeclared { .. } => 11,
            Self::LocalPolicyRevoked { .. } => 12,
            Self::DepositWithFeeCredited { .. } => 16,
            Self::ActionBudgetTopUp { .. } => 17,
            Self::BudgetConsumed { .. } => 20,
            Self::ReserveSeeded { .. } => 24,
            Self::Room { action, .. } => action.event_tag(),
            Self::PosterPaid { .. } => 31,
            Self::BudgetSold { .. } => 32,
            Self::Swap { action, .. } => action.event_tag(),
            Self::Deal { action, .. } => action.event_tag(),
            Self::Agent { action, .. } => action.event_tag(),
        }
    }
}
