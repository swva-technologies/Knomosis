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
//! L1's inbox gives an address its account, so L1 is asked for it.  The
//! ledger's keys do not say whose an account is: its owner can have any key
//! sign for it, a stranger's public one included.

use knomosis_indexer::cells::{decode_count, decode_signer, nonce_key, signer_key};
use knomosis_l1::inbox::InboxReader;
use knomosis_storage::storage::StorageSnapshot;
use serde_json::{json, Value};

use crate::events::decode::hex;
use crate::http::RouteOutcome;
use crate::index::Index;
use crate::ledger::address_of;
use crate::problem::Problem;
use crate::reads::{absent, value, view};

/// `GET /v1/actors/{actor}`.  An account without a key has no signer, and
/// one that has not acted yet starts at nonce `"0"`.
#[must_use]
pub fn actor_account(index: &Index, actor: u64) -> RouteOutcome {
    view(index, |snap, _| account(snap, actor))
}

/// `GET /v1/addresses/{address}` — the account of an L1 address, `404`
/// while L1's inbox has given it none, or `503` if L1 does not say.
#[must_use]
pub fn address_account(
    index: &Index,
    l1_inbox: Option<&InboxReader>,
    address: &[u8; 20],
) -> RouteOutcome {
    let unavailable = |detail: String| {
        Problem::new("accounts-unavailable", "Accounts Unavailable", 503)
            .with_detail(detail)
            .into_outcome()
    };
    let Some(l1_inbox) = l1_inbox else {
        return unavailable("the gateway was started without --l1-rpc and --inbox".to_owned());
    };
    match l1_inbox.of(address) {
        Ok(Some(actor)) => actor_account(index, actor),
        Ok(None) => absent(format!("{} has no account", hex(address))),
        Err(e) => {
            tracing::warn!(error = %e, "L1 does not say which account an address has");
            unavailable("the L1 node does not answer".to_owned())
        }
    }
}

/// The OpenAPI `Account` schema.
fn account(snap: &dyn StorageSnapshot, actor: u64) -> Result<Value, RouteOutcome> {
    let key = value(snap, &signer_key(actor), |key| {
        Some(decode_signer(key)?.to_vec())
    })?;
    Ok(json!({
        "actorId": actor.to_string(),
        "signerAddress": address_of(&key).map(|a| hex(&a)),
        "nextNonce": value(snap, &nonce_key(actor), decode_count)?.to_string(),
    }))
}

#[cfg(test)]
mod tests {
    use super::{actor_account, address_account};
    use crate::mock_l1::MockL1;
    use crate::reads::testing::{body, index};
    use knomosis_indexer::cells::{encode_count, encode_signer, nonce_key, signer_key};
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
            (&signer_key(4), &encode_signer(&KEY)),
            (&nonce_key(4), &encode_count(12)),
            (&signer_key(6), &encode_signer(&[2; 5])),
        ]);
        let account = json!({
            "actorId": "4",
            "signerAddress": "0x7e5f4552091a69125d5dfcb7b8c2659029395bdf",
            "nextNonce": "12",
            "seq": "42", "finalSeq": "42", "confirming": false,
        });
        let l1 = MockL1::start(&[([7; 20], 4)], &[]).unwrap();
        let ask = |address| address_account(&reads, Some(l1.reader()), &address);
        assert_eq!(body(&ask([7; 20])), account);
        assert_eq!(body(&actor_account(&reads, 4)), account);
        assert_eq!(
            body(&actor_account(&reads, 5)),
            json!({"actorId": "5", "signerAddress": null, "nextNonce": "0", "seq": "42", "finalSeq": "42", "confirming": false})
        );
        // A key that is no point of the curve is nobody's.
        let odd = body(&actor_account(&reads, 6));
        assert_eq!(odd["signerAddress"], serde_json::Value::Null);
        let o = ask([8; 20]);
        assert_eq!(o.status, 404);
        assert!(o.body.contains("0808 has no account"));
        // Without L1 there is no answer.
        assert_eq!(address_account(&reads, None, &[7; 20]).status, 503);
        let gone = l1.reader().clone();
        drop(l1);
        assert_eq!(address_account(&reads, Some(&gone), &[7; 20]).status, 503);
    }
}
