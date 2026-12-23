<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# What the Rust crates are checked against

Every Rust implementation of something Lean defines answers to bytes Lean
wrote, and each of the two cryptographic primitives answers to vectors a
third party published.  No corpus is written by the code it tests.

## Lean-authored corpora

They live in
[`solidity/test/CrossCheck/fixtures/`](../../../solidity/test/CrossCheck/fixtures),
because the forge suites read most of them too.

| Corpus | Lean author (`LegalKernel/Test/Bridge/CrossCheck/`) | Rust reader |
|---|---|---|
| `signing_input.json`: CBE actions, sign-inputs and signed actions of every live kind, hand-written and generated | `SigningInput.lean` | `knomosis-l1-ingest/tests/lean_encoders.rs` |
| `l1_ingest.json`: generated runs of L1 events through `Bridge.ingest` | `Ingest.lean` | `knomosis-l1-ingest/tests/lean_ingest.rs` |
| `policy_table.json` | `PolicyTable.lean` | `knomosis-l1-ingest/tests/cross_stack_policy_table.rs` |
| `event_subscribe_cbe.json` | `EventCbe.lean` | `tests/cross_stack_lean_event.rs` in `knomosis-event-subscribe`, `knomosis-indexer` and `knomosis-gateway` |
| `room_records.json` | `RoomRecords.lean` | `tests/lean_rooms.rs` in `knomosis-indexer` |
| `observer_game_traces.json` | `ObserverGameTraces.lean` | `knomosis-faultproof-observer/tests/observer_game_traces.rs` |

`lake test` fails when a committed corpus differs from what Lean writes
today.  To regenerate, run it with `KNOMOSIS_FIXTURES_OVERWRITE=1`, or run
`./scripts/verify_keccak_crossstack.sh` for the corpora that hold keccak
digests.

## Published vectors, in this directory

| File | Source | Reader |
|---|---|---|
| `ecdsa_secp256k1_sha256_p1363_test.json` | [Project Wycheproof](https://github.com/C2SP/wycheproof), `testvectors_v1/`, unchanged (Apache-2.0) | `knomosis-verify-secp256k1/tests/wycheproof.rs` |
| `ShortMsgKAT_256.txt` | The Keccak team's SHA-3 submission known answers, byte-aligned entries, as packaged by [nim-eth](https://github.com/status-im/nim-eth) (`tests/keccak/`) | `knomosis-hash-keccak256/tests/keccak_kat.rs` |

Wycheproof accepts high-s signatures and this project refuses them; the
test allows that one difference and no other.

## Generated from Solidity

`method_selectors.json` holds the L1 contracts' method selectors, written
by `solidity/scripts/export_method_selectors.py` from the compiled
artifacts and read by `knomosis-faultproof-observer`'s `src/submitter.rs`.
