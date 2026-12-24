// SPDX-License-Identifier: GPL-3.0-or-later
// Knomosis  - A Societal Kernel
// Copyright (C) 2026  Adam Hall
// This program comes with ABSOLUTELY NO WARRANTY.
// This is free software, and you are welcome to redistribute it
// under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE

//! `GET /v1/addresses/{address}` and `GET /v1/actors/{actor}` — what a
//! wallet needs before it can sign: its account, the address whose
//! signatures that account accepts now, and the next nonce.
//!
//! The address asked for and the signer differ after a key replacement:
//! the account registered for an address stays its account, but answers
//! to the new key.

use knomosis_indexer::account::{address_key, address_of, nonce_key, public_key_key};
use knomosis_storage::storage::StorageSnapshot;
use serde_json::{json, Value};

use crate::events::decode::hex;
use crate::http::RouteOutcome;
use crate::index::Index;
use crate::reads::{absent, cell, u64_cell, view};

/// `GET /v1/actors/{actor}`.  An account without a key has no signer, and
/// one that has not acted yet starts at nonce `"0"`.
#[must_use]
pub fn actor_account(index: &Index, actor: u64) -> RouteOutcome {
    view(index, |snap, _| account(snap, actor))
}

/// `GET /v1/addresses/{address}` — the account registered for an L1
/// address, or `404` while there is none.
#[must_use]
pub fn address_account(index: &Index, address: &[u8; 20]) -> RouteOutcome {
    view(index, |snap, _| {
        let owner = address_key(address);
        if cell(snap, &owner)?.is_none() {
            return Err(absent(format!(
                "no account is registered for {}",
                hex(address)
            )));
        }
        account(snap, u64_cell(snap, &owner)?)
    })
}

/// The OpenAPI `Account` schema.
fn account(snap: &dyn StorageSnapshot, actor: u64) -> Result<Value, RouteOutcome> {
    let key = cell(snap, &public_key_key(actor))?;
    Ok(json!({
        "actorId": actor.to_string(),
        "signerAddress": key.as_deref().and_then(address_of).map(|a| hex(&a)),
        "nextNonce": u64_cell(snap, &nonce_key(actor))?.to_string(),
    }))
}

#[cfg(test)]
mod tests {
    use super::{actor_account, address_account};
    use crate::reads::testing::{body, index};
    use knomosis_indexer::account::{address_key, nonce_key, public_key_key};
    use serde_json::json;

    /// The generator, which is the public key of private key 1.
    const KEY: [u8; 33] = [
        0x02, 0x79, 0xbe, 0x66, 0x7e, 0xf9, 0xdc, 0xbb, 0xac, 0x55, 0xa0, 0x62, 0x95, 0xce, 0x87,
        0x0b, 0x07, 0x02, 0x9b, 0xfc, 0xdb, 0x2d, 0xce, 0x28, 0xd9, 0x59, 0xf2, 0x81, 0x5b, 0x16,
        0xf8, 0x17, 0x98,
    ];

    #[test]
    fn an_address_finds_its_account_and_who_signs_for_it() {
        let (_dir, _writer, reads) = index(&[
            (&address_key(&[7; 20]), &4u64.to_be_bytes()),
            (&public_key_key(4), &KEY),
            (&nonce_key(4), &12u64.to_be_bytes()),
        ]);
        let account = json!({
            "actorId": "4",
            "signerAddress": "0x7e5f4552091a69125d5dfcb7b8c2659029395bdf",
            "nextNonce": "12",
            "seq": "42", "finalSeq": "42", "confirming": false,
        });
        assert_eq!(body(&address_account(&reads, &[7; 20])), account);
        assert_eq!(body(&actor_account(&reads, 4)), account);
        assert_eq!(
            body(&actor_account(&reads, 5)),
            json!({"actorId": "5", "signerAddress": null, "nextNonce": "0", "seq": "42", "finalSeq": "42", "confirming": false})
        );
        let o = address_account(&reads, &[8; 20]);
        assert_eq!(o.status, 404);
        assert!(o.body.contains("no account is registered for 0x0808"));
    }
}
