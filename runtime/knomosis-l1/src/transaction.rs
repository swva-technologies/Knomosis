// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! Signed L1 transactions, with blobs (EIP-4844, in the form of EIP-7594)
//! or without (EIP-1559).

use knomosis_action::key::ActionKey;
use knomosis_blob::{BlobProver, ProofError};

use crate::inbox::Address;

/// The most a transaction pays, in wei.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Fees {
    /// For a unit of gas, to the block's proposer.
    pub tip: u128,
    /// For a unit of gas, in all.
    pub gas: u128,
    /// For a unit of blob gas.
    pub blob_gas: u128,
}

/// A call of a contract.
#[derive(Clone, Debug)]
pub struct Transaction {
    /// The chain.
    pub chain_id: u64,
    /// How many transactions the sender has sent before.
    pub nonce: u64,
    /// What it pays.
    pub fees: Fees,
    /// How much gas it may use.
    pub gas_limit: u64,
    /// The contract.
    pub to: Address,
    /// How much ether it sends, in wei.
    pub value: u128,
    /// The call.
    pub data: Vec<u8>,
}

/// A length, as RLP writes it after a byte that says what follows.
fn rlp_head(short: u8, length: usize) -> Vec<u8> {
    // No item of a transaction is 2^32 bytes long.
    let length = u32::try_from(length).unwrap_or(u32::MAX);
    match u8::try_from(length) {
        Ok(length) if length < 56 => vec![short + length],
        _ => {
            let bytes = trimmed(&length.to_be_bytes()).to_vec();
            // At most four bytes.
            let count = bytes.len().to_be_bytes()[7];
            [vec![short + 55 + count], bytes].concat()
        }
    }
}

/// A number's bytes without the zeros before it.
pub(crate) fn trimmed(bytes: &[u8]) -> &[u8] {
    let zeros = bytes.iter().take_while(|byte| **byte == 0).count();
    &bytes[zeros..]
}

/// A string in RLP.
pub(crate) fn string(bytes: &[u8]) -> Vec<u8> {
    match bytes {
        [byte] if *byte < 0x80 => vec![*byte],
        _ => [&rlp_head(0x80, bytes.len()), bytes].concat(),
    }
}

/// A number in RLP.
fn number(n: u128) -> Vec<u8> {
    string(trimmed(&n.to_be_bytes()))
}

/// A list in RLP, of items that are.
pub(crate) fn list(items: &[Vec<u8>]) -> Vec<u8> {
    let body = items.concat();
    [rlp_head(0xc0, body.len()), body].concat()
}

impl Transaction {
    /// The transaction with `blobs`, signed, as a node takes it.
    ///
    /// # Errors
    ///
    /// The KZG library fails.
    pub fn signed(&self, key: &ActionKey, blobs: &[BlobProver]) -> Result<Vec<u8>, ProofError> {
        let kind = if blobs.is_empty() { 2 } else { 3 };
        let mut fields = vec![
            number(self.chain_id.into()),
            number(self.nonce.into()),
            number(self.fees.tip),
            number(self.fees.gas),
            number(self.gas_limit.into()),
            string(&self.to),
            number(self.value),
            string(&self.data),
            list(&[]),
        ];
        if !blobs.is_empty() {
            let hashes: Vec<_> = blobs.iter().map(|b| string(&b.versioned_hash())).collect();
            fields.extend([number(self.fees.blob_gas), list(&hashes)]);
        }
        let signature = key.sign_keccak256(&[vec![kind], list(&fields)].concat());
        let (r, rest) = signature.split_at(32);
        let (s, v) = rest.split_at(32);
        fields.extend([
            number(u128::from(v[0] - 27)),
            string(trimmed(r)),
            string(trimmed(s)),
        ]);
        let mut out = list(&fields);
        if !blobs.is_empty() {
            let mut proofs = Vec::new();
            for blob in blobs {
                proofs.extend(blob.cell_proofs()?.iter().map(|proof| string(proof)));
            }
            out = list(&[
                out,
                // The sidecar's version: a proof for each cell.
                number(1),
                list(&blobs.iter().map(|b| string(b.blob())).collect::<Vec<_>>()),
                list(
                    &blobs
                        .iter()
                        .map(|b| string(&b.commitment()))
                        .collect::<Vec<_>>(),
                ),
                list(&proofs),
            ]);
        }
        out.insert(0, kind);
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::{Fees, Transaction};
    use crate::inbox::{call_data, word};
    use knomosis_action::key::ActionKey;
    use knomosis_blob::{BlobProver, BLOB_BYTES};
    use sha3::{Digest, Keccak256};

    /// The bytes are those of `cast mktx` (Foundry 1.7.1) for the same call
    /// and key, with `--blob` and without.
    #[test]
    fn transactions_are_casts() {
        let key = ActionKey::from_private_bytes(&[0x42; 32]).unwrap();
        let transaction = Transaction {
            chain_id: 11_155_111,
            nonce: 7,
            fees: Fees {
                tip: 1_000_000_000,
                gas: 3_000_000_000,
                blob_gas: 5_000_000_000,
            },
            gas_limit: 250_000,
            to: [0xab; 20],
            value: 0,
            data: call_data("post(uint256,uint256)", &[word(124), word(1)]),
        };
        assert_eq!(
            hex::encode(transaction.signed(&key, &[]).unwrap()),
            "02f8b383aa36a707843b9aca0084b2d05e008303d09094abababababababababababababababababababab80b844e9545797000000000000000000000000000000000000000000000000000000000000007c0000000000000000000000000000000000000000000000000000000000000001c001a0947f0eeefb8450211d49217b9decc216e354f9e06b20203d30b623c822c183e4a04ab337f05442678c7c93abb98e15dd198c29b940e338d7c39f7477933833dc1d"
        );
        // Cast writes the data's length into the blob's first element.
        let mut blob = vec![0; BLOB_BYTES];
        blob[8] = 10;
        blob[33..43].copy_from_slice(b"hello blob");
        let raw = transaction
            .signed(&key, &[BlobProver::new(&blob).unwrap()])
            .unwrap();
        assert_eq!(raw.len(), 137_631);
        assert_eq!(
            hex::encode(Keccak256::digest(&raw)),
            "9e50f14e55ef462cf1b86e663ae7515aa2140364be5c1542b8971242f3905e6b"
        );
    }
}
