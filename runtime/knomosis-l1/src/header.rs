// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! The header of an L1 block, as its hash is taken.  `KnomosisInbox.draw`
//! reads L1's randomness from it.

use serde_json::Value;
use sha3::{Digest, Keccak256};

use crate::rpc::bytes;
use crate::transaction::{list, string, trimmed};

/// A header's fields in their order.  The later ones came with L1's upgrades,
/// up to Glamsterdam.
const FIELDS: [&str; 23] = [
    "parentHash",
    "sha3Uncles",
    "miner",
    "stateRoot",
    "transactionsRoot",
    "receiptsRoot",
    "logsBloom",
    "difficulty",
    "number",
    "gasLimit",
    "gasUsed",
    "timestamp",
    "extraData",
    "mixHash",
    "nonce",
    "baseFeePerGas",
    "withdrawalsRoot",
    "blobGasUsed",
    "excessBlobGas",
    "parentBeaconBlockRoot",
    "requestsHash",
    "blockAccessListHash",
    "slotNumber",
];

/// Those that are numbers.
const NUMBERS: [&str; 9] = [
    "difficulty",
    "number",
    "gasLimit",
    "gasUsed",
    "timestamp",
    "baseFeePerGas",
    "blobGasUsed",
    "excessBlobGas",
    "slotNumber",
];

/// The header of a block as a node shows it, or nothing where the block's hash
/// is not that header's.  So it is after an upgrade of L1 that adds a field.
pub(crate) fn header(block: &Value) -> Option<Vec<u8>> {
    let field = |name: &&str| {
        let value = &block[*name];
        if value.is_null() {
            return Some(Vec::new());
        }
        if !NUMBERS.contains(name) {
            return Some(string(&bytes(value)?));
        }
        // A number has no zeros in front, so it may have an odd digit.
        let digits = value.as_str()?.strip_prefix("0x")?;
        let even = format!("{}{digits}", "0".repeat(digits.len() % 2));
        Some(string(trimmed(&hex::decode(even).ok()?)))
    };
    let items: Vec<_> = FIELDS.iter().map(field).collect::<Option<_>>()?;
    let header = list(&items);
    (bytes(&block["hash"])? == Keccak256::digest(&header)[..]).then_some(header)
}

#[cfg(test)]
mod tests {
    use super::header;
    use serde_json::{json, Value};

    /// The header that `KnomosisInbox.t.sol` draws from, as the node that made
    /// it shows its block.
    #[test]
    fn a_nodes_header() {
        let raw = include_str!("../../../solidity/test/CrossCheck/fixtures/l1_header.txt");
        let mut block: Value =
            serde_json::from_str(include_str!("../tests/l1_block.json")).unwrap();
        let made = header(&block).unwrap();
        assert_eq!(format!("0x{}", hex::encode(made)), raw.trim());
        block["gasUsed"] = json!("0x1");
        assert_eq!(header(&block), None);
    }
}
