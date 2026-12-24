// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The message a signature on the ledger is over: EIP-712 typed data,
//! one type per action kind, as a browser wallet signs and shows it.
//!
//! Lean's `Authority.signingInput`
//! (`LegalKernel/Authority/TypedAction.lean`) is the byte authority;
//! `tests/lean_encoders.rs` compares the two on every kind.

use sha3::{Digest, Keccak256};

use crate::action::{Action, Amount, Limits};
use crate::encoding::EncodeError;

/// Length of the signed message: the EIP-712 prefix and two hashes.
pub const SIGNING_INPUT_LEN: usize = 66;

/// The EIP-712 domain type.  The salt is the hash of the deployment id.
const DOMAIN_TYPE: &str = "EIP712Domain(string name,string version,bytes32 salt)";

/// The members every action's type ends in.
const SIGNED_MEMBERS: &str =
    "uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)";

/// One 32-byte member of a struct's pre-image.
type Word = [u8; 32];

fn keccak(bytes: &[u8]) -> Word {
    Keccak256::digest(bytes).into()
}

/// A 64-bit member.
fn id(n: u64) -> Word {
    amount(Amount::from_u64(n))
}

/// An amount member: big-endian, as EIP-712 encodes a `uint256`.
fn amount(n: Amount) -> Word {
    n.to_be_bytes()
}

/// The head of an action's EIP-712 type, up to [`SIGNED_MEMBERS`], and its
/// own members in the type's order.
fn typed_fields(action: &Action) -> (&'static str, Vec<Word>) {
    match action {
        Action::Transfer {
            r,
            sender,
            receiver,
            amount: a,
        } => (
            "Transfer(uint64 resource,uint64 sender,uint64 recipient,uint256 amount",
            vec![id(*r), id(*sender), id(*receiver), amount(*a)],
        ),
        Action::Mint { r, to, amount: a } => (
            "Mint(uint64 resource,uint64 recipient,uint256 amount",
            vec![id(*r), id(*to), amount(*a)],
        ),
        Action::Burn {
            r,
            from_actor,
            amount: a,
        } => (
            "Burn(uint64 resource,uint64 actor,uint256 amount",
            vec![id(*r), id(*from_actor), amount(*a)],
        ),
        Action::FreezeResource { r } => (
            "FreezeResource(uint64 resource",
            vec![id(*r)],
        ),
        Action::ReplaceKey { actor, new_key } => (
            "ReplaceKey(uint64 actor,bytes newKey",
            vec![id(*actor), keccak(new_key.as_bytes())],
        ),
        Action::Reward { r, to, amount: a } => (
            "Reward(uint64 resource,uint64 recipient,uint256 amount",
            vec![id(*r), id(*to), amount(*a)],
        ),
        Action::DistributeOthers {
            r,
            excluded,
            amount: a,
        } => (
            "DistributeOthers(uint64 resource,uint64 excluded,uint256 amount",
            vec![id(*r), id(*excluded), amount(*a)],
        ),
        Action::ProportionalDilute {
            r,
            excluded,
            total_reward,
        } => (
            "ProportionalDilute(uint64 resource,uint64 excluded,uint256 amount",
            vec![id(*r), id(*excluded), amount(*total_reward)],
        ),
        Action::RegisterIdentity { actor, pk } => (
            "RegisterIdentity(uint64 actor,bytes key",
            vec![id(*actor), keccak(pk.as_bytes())],
        ),
        Action::Deposit {
            r,
            recipient,
            amount: a,
            deposit_id,
        } => (
            "Deposit(uint64 resource,uint64 recipient,uint256 amount,uint64 depositId",
            vec![id(*r), id(*recipient), amount(*a), id(*deposit_id)],
        ),
        Action::Withdraw {
            r,
            sender,
            amount: a,
            recipient_l1,
        } => {
            let mut address = [0u8; 32];
            address[12..].copy_from_slice(recipient_l1.as_bytes());
            (
                "Withdraw(uint64 resource,uint64 sender,uint256 amount,address recipientL1",
                vec![id(*r), id(*sender), amount(*a), address],
            )
        }
        Action::RevokeLocalPolicy => ("RevokeLocalPolicy(", vec![]),
        Action::DepositWithFee {
            recipient,
            user_amount,
            pool_amount,
            deposit_id,
            seed_amount,
        } => (
            "DepositWithFee(uint64 recipient,uint256 userAmount,uint256 poolAmount,uint64 depositId,uint256 seedAmount",
            vec![
                id(*recipient),
                amount(*user_amount),
                amount(*pool_amount),
                id(*deposit_id),
                amount(*seed_amount),
            ],
        ),
        Action::TopUpActionBudget { recipient, units } => (
            "TopUpActionBudget(uint64 recipient,uint64 units",
            vec![id(*recipient), id(*units)],
        ),
        Action::ReclaimAmmReserves {
            r,
            amount: a,
            reserve_actor,
            pool_actor,
        } => (
            "ReclaimAmmReserves(uint64 resource,uint256 amount,uint64 reserveActor,uint64 poolActor",
            vec![id(*r), amount(*a), id(*reserve_actor), id(*pool_actor)],
        ),
        Action::ReserveSwap {
            from_resource,
            to_resource,
            user,
            amount_in,
            min_amount_out,
            reserve_actor,
        } => (
            "ReserveSwap(uint64 fromResource,uint64 toResource,uint64 actor,uint256 amountIn,uint256 minAmountOut,uint64 reserveActor",
            vec![
                id(*from_resource),
                id(*to_resource),
                id(*user),
                amount(*amount_in),
                amount(*min_amount_out),
                id(*reserve_actor),
            ],
        ),
    }
}

/// The message a signature is over: `0x19 0x01`, the domain separator
/// and the struct hash.  The signer hashes it once more.
///
/// # Errors
///
/// `EncodeError::FieldExceedsBound` if `nonce >= 2^64`.
pub fn signing_input(
    action: &Action,
    signer: u64,
    nonce: u128,
    limits: Limits,
    deployment_id: &[u8],
) -> Result<[u8; SIGNING_INPUT_LEN], EncodeError> {
    let nonce =
        u64::try_from(nonce).map_err(|_| EncodeError::FieldExceedsBound { value: nonce })?;
    let domain = [
        keccak(DOMAIN_TYPE.as_bytes()),
        keccak(b"Knomosis"),
        keccak(b"1"),
        keccak(deployment_id),
    ];
    let (head, fields) = typed_fields(action);
    let comma = if fields.is_empty() { "" } else { "," };
    let mut members = vec![keccak(format!("{head}{comma}{SIGNED_MEMBERS}").as_bytes())];
    members.extend(fields);
    members.extend([
        id(signer),
        id(nonce),
        id(limits.max_charge),
        id(limits.last_turn),
        id(limits.relay_only.into()),
    ]);

    let mut out = [0u8; SIGNING_INPUT_LEN];
    out[..2].copy_from_slice(&[0x19, 0x01]);
    out[2..34].copy_from_slice(&keccak(&domain.concat()));
    out[34..].copy_from_slice(&keccak(&members.concat()));
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::{signing_input, EncodeError};
    use crate::action::{Action, Limits};

    /// The action, signer, nonce, limits and deployment each change the message.
    #[test]
    fn every_argument_is_bound() {
        let base =
            signing_input(&Action::FreezeResource { r: 0 }, 1, 1, Limits::NONE, b"d").unwrap();
        let with =
            |limits| signing_input(&Action::FreezeResource { r: 0 }, 1, 1, limits, b"d").unwrap();
        let others = [
            signing_input(&Action::FreezeResource { r: 1 }, 1, 1, Limits::NONE, b"d").unwrap(),
            signing_input(&Action::RevokeLocalPolicy, 1, 1, Limits::NONE, b"d").unwrap(),
            signing_input(&Action::FreezeResource { r: 0 }, 2, 1, Limits::NONE, b"d").unwrap(),
            signing_input(&Action::FreezeResource { r: 0 }, 1, 2, Limits::NONE, b"d").unwrap(),
            signing_input(&Action::FreezeResource { r: 0 }, 1, 1, Limits::NONE, b"e").unwrap(),
            with(Limits {
                max_charge: 1,
                ..Limits::NONE
            }),
            with(Limits {
                last_turn: 1,
                ..Limits::NONE
            }),
            with(Limits {
                relay_only: true,
                ..Limits::NONE
            }),
        ];
        for other in others {
            assert_ne!(base, other);
        }
    }

    /// A nonce past the ledger's 64-bit counter has no message.
    #[test]
    fn oversized_nonce_is_refused() {
        assert!(matches!(
            signing_input(&Action::RevokeLocalPolicy, 1, 1 << 64, Limits::NONE, b""),
            Err(EncodeError::FieldExceedsBound { .. })
        ));
    }
}
