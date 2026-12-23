// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Rust mirror of Lean's `LegalKernel.Authority.Action`.
//!
//! ## Frozen constructor indices
//!
//! The constructor indices on the Lean side (`Encoding/Action.lean`)
//! are FROZEN at the inductive level — the runtime decoder reads the
//! first CBE uint as the constructor tag and matches against these
//! exact values:
//!
//! | Tag | Constructor               | Fields                                     |
//! |-----|---------------------------|--------------------------------------------|
//! | 0   | `Transfer`                | `r, sender, receiver, amount`             |
//! | 1   | `Mint`                    | `r, to, amount`                            |
//! | 2   | `Burn`                    | `r, from_actor, amount`                    |
//! | 3   | `FreezeResource`          | `r`                                        |
//! | 4   | `ReplaceKey`              | `actor, new_key`                           |
//! | 5   | `Reward`                  | `r, to, amount`                            |
//! | 6   | `DistributeOthers`        | `r, excluded, amount`                      |
//! | 7   | `ProportionalDilute`      | `r, excluded, total_reward`                |
//! | 8   | RETIRED | a permanent hole; never reuse |
//! | 9   | RETIRED | a permanent hole; never reuse |
//! | 10  | RETIRED | a permanent hole; never reuse |
//! | 11  | RETIRED | a permanent hole; never reuse |
//! | 12  | `RegisterIdentity`        | `actor, pk`                                |
//! | 13  | `Deposit`                 | `r, recipient, amount, deposit_id`         |
//! | 14  | `Withdraw`                | `r, sender, amount, recipient_l1`          |
//! | 15  | `DeclareLocalPolicy`      | (encoded via `Encoding.LocalPolicy`)      |
//! | 16  | `RevokeLocalPolicy`       | (no fields)                                |
//! | 17  | RETIRED | a permanent hole; never reuse |
//! | 18  | RETIRED | a permanent hole; never reuse |
//! | 19  | `DepositWithFee`          | `recipient, user_amount, pool_amount, deposit_id, seed_amount` |
//! | 20  | `TopUpActionBudget`       | `recipient, units` |
//! | 21  | RETIRED | a permanent hole; never reuse |
//! | 22  | RETIRED | a permanent hole; never reuse |
//! | 23  | RETIRED (`ammSwap`)       | the excised L1-AMM mirror — a permanent hole; never reuse |
//! | 24  | `ReclaimAmmReserves`      | `r, amount, reserve_actor, pool_actor` |
//! | 25  | `ReserveSwap`             | `from_resource, to_resource, user, amount_in, min_amount_out, reserve_actor` |
//!
//! ## What this crate models
//!
//! The L1 ingestor emits `RegisterIdentity` (first-time identity
//! registrations), `ReplaceKey` (key rotations), and — with the
//! opt-in `--materialise-deposits` flag (Workstream SB.9) —
//! `Deposit` / `DepositWithFee` (the materialised L1 deposit
//! credits; see `translation::preview_ingest_materialising`).
//! Every other constructor's tag definition is included so the
//! byte-level encoder covers the full tag table and future work units extend this enum without
//! breaking ABI.
//!
//! `Withdraw` (tag 14) is sketched here for forward-compatibility;
//! the ingestor never emits it (withdrawals originate on the L2).
//! `TopUpActionBudget` (tag 20) is likewise there for encoder
//! completeness: users sign it on the L2.
//!
//! ## Mathematical contract
//!
//! For every `Action` constructed via this enum, the byte output of
//! `encoding::encode_action(&a)` is byte-equal to the Lean
//! reference `LegalKernel.Encoding.Action.encode a` (under the
//! `Action.fieldsBounded` precondition).  This equality is the
//! load-bearing cross-stack property; it is checked by every
//! row of the Lean-authored corpus `tests/lean_encoders.rs` reads.

/// 64-bit ActorId — abbreviation for Lean's `Authority.ActorId`.
pub type ActorId = u64;

/// 64-bit ResourceId — abbreviation for Lean's
/// `Authority.ResourceId`.
pub type ResourceId = u64;

/// `Nat`-valued Amount — abbreviation for Lean's `Authority.Amount`.
///
/// The bound is `< 256^32 = 2^256`, which is what
/// `Encoding.Action.fieldsBounded` actually states for every
/// value-carrying arm (`a < 256 ^ 32`) and what `Laws.maxAmount`
/// caps a credit at.  An earlier version of this docstring claimed
/// the encoder enforced `< 2^64`; it does not, and the claim outlived
/// the `encode_u128_checked` path that once made it true.
pub type Amount = knomosis_amount::Amount;

/// Per-actor monotone counter — abbreviation for Lean's
/// `Authority.Nonce`.
pub type Nonce = u128;

/// 64-bit deposit-id — abbreviation for Lean's
/// `Bridge.DepositId`.
pub type DepositId = u64;

/// 64-bit withdrawal-id — abbreviation for Lean's
/// `Bridge.WithdrawalId`.
pub type WithdrawalId = u64;

/// A 20-byte big-endian Ethereum address.  Mirrors Lean's
/// `Bridge.EthAddress` (`Fin (2^160)`).  Stored as a `[u8; 20]` so
/// the byte layout is unambiguous at the encoding boundary; the
/// `Fin (2^160)` bound is enforced at the type level by this
/// fixed-size array (every 20-byte slice maps to a unique
/// `EthAddress`, and vice-versa).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct EthAddress(pub [u8; 20]);

impl EthAddress {
    /// The zero EthAddress (`0x000...`).
    pub const ZERO: Self = Self([0u8; 20]);

    /// Construct from a 20-byte slice; returns `None` if `bytes`
    /// is not exactly 20 bytes.
    #[must_use]
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != 20 {
            return None;
        }
        let mut out = [0u8; 20];
        out.copy_from_slice(bytes);
        Some(Self(out))
    }

    /// Return the underlying 20 bytes.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8; 20] {
        &self.0
    }

    /// Hex representation (no `0x` prefix, lowercase) — used by
    /// diagnostic logging.
    #[must_use]
    pub fn to_hex(&self) -> String {
        let mut s = String::with_capacity(40);
        for b in self.0 {
            // `format!` would allocate; manual is exact-length.
            s.push(hex_nibble(b >> 4));
            s.push(hex_nibble(b & 0x0f));
        }
        s
    }
}

/// A 33-byte SEC1-compressed secp256k1 public key.  Lean's
/// `PublicKey` is `ByteArray`-typed (unbounded); the bridge-actor
/// flow always uses 33-byte compressed keys, but the type stays
/// open-ended in this crate to mirror the Lean unbounded form
/// and let test fixtures cover sub-/over-length keys.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct PublicKey(pub Vec<u8>);

impl PublicKey {
    /// Construct from a borrowed byte slice.
    #[must_use]
    pub fn from_bytes(bytes: &[u8]) -> Self {
        Self(bytes.to_vec())
    }

    /// Return the underlying byte slice.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}

/// Knomosis Action — Rust mirror of Lean's `Authority.Action`
/// inductive.  Tag-equivalent: the encoder writes the constructor
/// tag as a CBE uint matching the table above.
///
/// The L1 ingestor only constructs `RegisterIdentity` /
/// `ReplaceKey` variants today; the remaining variants are
/// included so the encoder's match is exhaustive and the type
/// surface mirrors the Lean side exactly.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Action {
    /// `transfer(r, sender, receiver, amount)`.  Tag 0.
    Transfer {
        /// The resource id whose balance map is touched.
        r: ResourceId,
        /// The actor whose balance is debited.
        sender: ActorId,
        /// The actor whose balance is credited.
        receiver: ActorId,
        /// The amount moved.
        amount: Amount,
    },
    /// `mint(r, to, amount)`.  Tag 1.
    Mint {
        /// The resource id whose balance map is touched.
        r: ResourceId,
        /// The actor whose balance is credited.
        to: ActorId,
        /// The amount minted.
        amount: Amount,
    },
    /// `burn(r, fromActor, amount)`.  Tag 2.
    Burn {
        /// The resource id whose balance map is touched.
        r: ResourceId,
        /// The actor whose balance is debited.
        from_actor: ActorId,
        /// The amount burned.
        amount: Amount,
    },
    /// `freezeResource(r)`.  Tag 3.
    FreezeResource {
        /// The resource id to mark frozen.
        r: ResourceId,
    },
    /// `replaceKey(actor, newKey)`.  Tag 4.
    ReplaceKey {
        /// The actor whose key is being rotated.
        actor: ActorId,
        /// The new public key.
        new_key: PublicKey,
    },
    /// `reward(r, to, amount)`.  Tag 5.
    Reward {
        /// The resource id whose balance map is credited.
        r: ResourceId,
        /// The actor whose balance is credited.
        to: ActorId,
        /// The amount rewarded.
        amount: Amount,
    },
    /// `distributeOthers(r, excluded, amount)`.  Tag 6.
    DistributeOthers {
        /// The resource id whose balance map is touched.
        r: ResourceId,
        /// The actor whose balance is unchanged.
        excluded: ActorId,
        /// The per-recipient amount.
        amount: Amount,
    },
    /// `proportionalDilute(r, excluded, totalReward)`.  Tag 7.
    ProportionalDilute {
        /// The resource id whose balance map is touched.
        r: ResourceId,
        /// The actor whose balance is unchanged.
        excluded: ActorId,
        /// The total reward to distribute proportionally.
        total_reward: Amount,
    },
    /// `registerIdentity(actor, pk)`.  Tag 12.  Emitted by the
    /// ingestor on first-time `RegisteredECDSA` events.
    RegisterIdentity {
        /// The newly-assigned actor id.
        actor: ActorId,
        /// The actor's initial public key.
        pk: PublicKey,
    },
    /// `deposit(r, recipient, amount, depositId)`.  Tag 13.
    /// Emitted by the ingestor for `DepositInitiated` events when
    /// deposit materialisation is enabled (`--materialise-deposits`,
    /// Workstream SB.9); `NoAction` otherwise.
    Deposit {
        /// The resource id being credited.
        r: ResourceId,
        /// The recipient on L2.
        recipient: ActorId,
        /// The amount deposited.
        amount: Amount,
        /// The L1 deposit id.
        deposit_id: DepositId,
    },
    /// `withdraw(r, sender, amount, recipientL1)`.  Tag 14.  The
    /// L1 ingestor does *not* emit this; included for encoder
    /// completeness.
    Withdraw {
        /// The resource id being debited.
        r: ResourceId,
        /// The L2 sender being debited.
        sender: ActorId,
        /// The amount withdrawn.
        amount: Amount,
        /// The L1 recipient.
        recipient_l1: EthAddress,
    },
    /// `revokeLocalPolicy`.  Tag 16.  No fields.
    RevokeLocalPolicy,
    /// `depositWithFee(recipient, userAmount, poolAmount, depositId,
    /// seedAmount)`.  Tag 19.  An ETH deposit that buys action budget:
    /// `user_amount` credits the recipient, `pool_amount` pays the gas
    /// pool, and the recipient receives one budget unit per gwei of
    /// `pool_amount - seed_amount`.  Emitted for
    /// `DepositWithFeeInitiated` events when deposit materialisation
    /// is enabled (`--materialise-deposits`); `NoAction` otherwise.
    DepositWithFee {
        /// The L2 actor receiving the credit and the budget.
        recipient: ActorId,
        /// The portion credited to the recipient.
        user_amount: Amount,
        /// The portion paid to the gas pool, seed included.
        pool_amount: Amount,
        /// The L1 deposit id.
        deposit_id: DepositId,
        /// The slice of the pool leg seeded into the AMM reserve
        /// actor (`seed_amount <= pool_amount`, by the law's
        /// precondition).
        seed_amount: Amount,
    },
    /// `topUpActionBudget(recipient, units)`.  Tag 20.  The signer
    /// pays the gas pool one gwei of L2 ETH per unit, and the recipient
    /// (the signer or anyone else) receives the units.  Not emitted by
    /// the ingestor; included for encoder completeness.
    TopUpActionBudget {
        /// The L2 actor whose budget is credited.
        recipient: ActorId,
        /// The number of budget units bought.
        units: u64,
    },
    /// `reclaimAmmReserves(r, amount, reserveActor, poolActor)`.
    /// Tag 24 (Workstream GP.11.10).  Bridge-attested EXACT SWEEP of
    /// the disabled AMM's frozen L2 reserve balance at one resource
    /// into the gas-pool actor (admissible only once the L1
    /// `emergencyDisableAmm()` kill switch is mirrored on L2).
    /// Never an L1-ingested event (the sequencer materialises it
    /// after observing the L1 `AmmDisabled` event); included for
    /// `Action`-mirror completeness + cross-stack CBE
    /// byte-equivalence.
    ReclaimAmmReserves {
        /// The swept resource.
        r: ResourceId,
        /// The swept amount (the reserve actor's ENTIRE balance,
        /// by the law's exact-sweep precondition).
        amount: Amount,
        /// The AMM reserve actor being drained (canonically 3).
        reserve_actor: ActorId,
        /// The gas-pool actor being credited (canonically 1).
        pool_actor: ActorId,
    },
    /// `reserveSwap(fromResource, toResource, user, amountIn,
    /// minAmountOut, reserveActor)`.  Tag 25 (Workstream SB).  The
    /// USER-SIGNED L2 swap against the reserve actor's live balances,
    /// priced in-kernel by `AmmMath.getAmountOut` — the one-AMM
    /// L2-primary topology's user swap.  Never an L1-ingested event;
    /// included for `Action`-mirror completeness + cross-stack CBE
    /// byte-equivalence (the Lean->Rust differential pins it).
    ReserveSwap {
        /// The resource being swapped in.
        from_resource: ResourceId,
        /// The resource being swapped out.
        to_resource: ResourceId,
        /// The swapping user (bound `user = signer` at the
        /// AuthorityPolicy on the Lean side).
        user: ActorId,
        /// The input amount.
        amount_in: Amount,
        /// The user's slippage floor: the kernel-computed quote must
        /// be at least this (and at least 1).
        min_amount_out: Amount,
        /// The AMM reserve actor whose balances price and fund the
        /// swap (canonically 3).
        reserve_actor: ActorId,
    },
}

impl Action {
    /// The constructor tag (frozen index) for this action.
    /// Matches Lean's `Encoding.Action.encode`'s first CBE uint.
    #[must_use]
    pub fn tag(&self) -> u64 {
        match self {
            Self::Transfer { .. } => 0,
            Self::Mint { .. } => 1,
            Self::Burn { .. } => 2,
            Self::FreezeResource { .. } => 3,
            Self::ReplaceKey { .. } => 4,
            Self::Reward { .. } => 5,
            Self::DistributeOthers { .. } => 6,
            Self::ProportionalDilute { .. } => 7,
            Self::RegisterIdentity { .. } => 12,
            Self::Deposit { .. } => 13,
            Self::Withdraw { .. } => 14,
            Self::RevokeLocalPolicy => 16,
            Self::DepositWithFee { .. } => 19,
            Self::TopUpActionBudget { .. } => 20,
            // 21 to 23 are permanent holes.
            Self::ReclaimAmmReserves { .. } => 24,
            Self::ReserveSwap { .. } => 25,
        }
    }
}

/// Hex nibble (0..=15 → '0'..='9' | 'a'..='f').  Standalone helper
/// so neither `format!` nor `to_string` is on the hot path of
/// the `to_hex` printer.
fn hex_nibble(n: u8) -> char {
    match n {
        0..=9 => (b'0' + n) as char,
        10..=15 => (b'a' + (n - 10)) as char,
        _ => '?', // unreachable: `n` is constructed as `byte & 0x0f` or `byte >> 4`
    }
}

#[cfg(test)]
mod tests {
    use super::Amount;
    use super::{Action, EthAddress, PublicKey};

    /// Tag indices match the frozen Lean table.
    #[test]
    fn tags_match_lean_frozen_table() {
        // Each constructor's expected index from `Encoding/Action.lean`.
        assert_eq!(
            Action::Transfer {
                r: 0,
                sender: 0,
                receiver: 0,
                amount: Amount::from_u64(0),
            }
            .tag(),
            0
        );
        assert_eq!(
            Action::Mint {
                r: 0,
                to: 0,
                amount: Amount::from_u64(0)
            }
            .tag(),
            1
        );
        assert_eq!(
            Action::Burn {
                r: 0,
                from_actor: 0,
                amount: Amount::from_u64(0)
            }
            .tag(),
            2
        );
        assert_eq!(Action::FreezeResource { r: 0 }.tag(), 3);
        assert_eq!(
            Action::ReplaceKey {
                actor: 0,
                new_key: PublicKey::from_bytes(&[])
            }
            .tag(),
            4
        );
        assert_eq!(
            Action::Reward {
                r: 0,
                to: 0,
                amount: Amount::from_u64(0)
            }
            .tag(),
            5
        );
        assert_eq!(
            Action::DistributeOthers {
                r: 0,
                excluded: 0,
                amount: Amount::from_u64(0)
            }
            .tag(),
            6
        );
        assert_eq!(
            Action::ProportionalDilute {
                r: 0,
                excluded: 0,
                total_reward: Amount::from_u64(0)
            }
            .tag(),
            7
        );
        assert_eq!(
            Action::RegisterIdentity {
                actor: 0,
                pk: PublicKey::from_bytes(&[])
            }
            .tag(),
            12
        );
        assert_eq!(
            Action::Deposit {
                r: 0,
                recipient: 0,
                amount: Amount::from_u64(0),
                deposit_id: 0
            }
            .tag(),
            13
        );
        assert_eq!(
            Action::Withdraw {
                r: 0,
                sender: 0,
                amount: Amount::from_u64(0),
                recipient_l1: EthAddress::ZERO
            }
            .tag(),
            14
        );
        assert_eq!(Action::RevokeLocalPolicy.tag(), 16);
        assert_eq!(
            Action::DepositWithFee {
                recipient: 0,
                user_amount: Amount::from_u64(0),
                pool_amount: Amount::from_u64(0),
                deposit_id: 0,
                seed_amount: Amount::from_u64(0),
            }
            .tag(),
            19
        );
        assert_eq!(
            Action::TopUpActionBudget {
                recipient: 0,
                units: 0,
            }
            .tag(),
            20
        );
        assert_eq!(
            Action::ReclaimAmmReserves {
                r: 0,
                amount: Amount::from_u64(0),
                reserve_actor: 3,
                pool_actor: 1,
            }
            .tag(),
            24
        );
        assert_eq!(
            Action::ReserveSwap {
                from_resource: 0,
                to_resource: 1,
                user: 9,
                amount_in: Amount::from_u64(0),
                min_amount_out: Amount::from_u64(0),
                reserve_actor: 3,
            }
            .tag(),
            25
        );
    }

    /// `EthAddress::from_bytes` rejects non-20-byte inputs.
    #[test]
    fn eth_address_from_bytes_rejects_wrong_length() {
        assert!(EthAddress::from_bytes(&[]).is_none());
        assert!(EthAddress::from_bytes(&[0u8; 19]).is_none());
        assert!(EthAddress::from_bytes(&[0u8; 20]).is_some());
        assert!(EthAddress::from_bytes(&[0u8; 21]).is_none());
        assert!(EthAddress::from_bytes(&[0u8; 32]).is_none());
    }

    /// `EthAddress::from_bytes` round-trips through `as_bytes`.
    #[test]
    fn eth_address_roundtrip() {
        let bs: [u8; 20] = [
            0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e,
            0x0f, 0x10, 0x11, 0x12, 0x13, 0x14,
        ];
        let addr = EthAddress::from_bytes(&bs).unwrap();
        assert_eq!(addr.as_bytes(), &bs);
    }

    /// `EthAddress::to_hex` produces 40-character lowercase hex.
    #[test]
    fn eth_address_hex_format() {
        let addr = EthAddress::from_bytes(&[
            0x00, 0xff, 0xab, 0xcd, 0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef, 0xde, 0xad,
            0xbe, 0xef, 0xca, 0xfe, 0xba, 0xbe,
        ])
        .unwrap();
        let hex = addr.to_hex();
        assert_eq!(hex.len(), 40);
        assert_eq!(hex, "00ffabcd0123456789abcdefdeadbeefcafebabe");
        assert!(hex
            .chars()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit()));
    }

    /// `EthAddress::ZERO` is all zero bytes.
    #[test]
    fn eth_address_zero() {
        assert_eq!(EthAddress::ZERO.as_bytes(), &[0u8; 20]);
        assert_eq!(EthAddress::ZERO.to_hex(), "0".repeat(40));
    }

    /// `PublicKey::from_bytes` round-trips through `as_bytes`.
    #[test]
    fn public_key_roundtrip() {
        let bs = [0x02u8, 0x03, 0x04, 0x05];
        let pk = PublicKey::from_bytes(&bs);
        assert_eq!(pk.as_bytes(), &bs);
    }
}
