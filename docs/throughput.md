# Throughput

What limits the number of actions per second, measured where it can be
and modelled where it cannot yet (plan unit CK.4).  A deployment gets the
lowest of three figures:

| Limit | Actions per second | Basis |
|---|---|---|
| Execution: the Lean kernel | 1,500 to 2,200 | measured, below |
| Ethereum's target blob space, shared by all rollups | about 640 to 910 | model, below |
| **One posting per turn of the adopted design** | **about 9** | model, below |

So the figure to quote for Knomosis is **about 9 actions per second**,
and data availability sets it, not execution.

## Execution

One `knomosis serve` process linked against keccak-256 and secp256k1, on
a 4-core Intel Xeon at 2.10 GHz.  100 accounts send signed transfers to
recipients spread over a million accounts, so the state grows with the
log; the last row's state holds about 630,000 balances.

| Log entries | Actions per second | Median | 99th percentile | Slowest | Old state root | Restart |
|---|---|---|---|---|---|---|
| 1,000 | 2,220 | 0.45 ms | 0.73 ms | 1.3 ms | 17.1 ms | 118 ms |
| 100,000 | 1,820 | 0.54 ms | 0.86 ms | 2.9 ms | 27.4 ms | 2.4 s |
| 1,000,000 | 1,510 | 0.62 ms | 2.3 ms | 10.9 ms | 575 ms | 23.1 s |

"Actions per second" is over 1,000 consecutive transfers sent one at a
time; each includes the signature check, the new state root and the
append to the log.  "Old state root" is the mean over 32 indices spread
through the log.  "Restart" is a new process's time to its first answer:
it reads the whole log and resumes from the last snapshot.  A process
keeps states only from the snapshot it started from, so the first
question about an older entry replays from genesis; the last row's mean
includes that, once.

**Memory.**  At a million entries the process held 5.3 GB, and 1.9 GB
right after its restart.  The difference is the states it keeps every 256
entries to answer questions about old ones, about 4 KB per log entry; the
rest is the log and the state.  When L1 has settled a period's claims,
`knomosis-l1` tells the process, which then drops the states from before
its end.  So it keeps those of about the last week.

To repeat it, build a binary with both production adaptors (step 4 of
`scripts/verify_release_crypto.sh`, which refuses the fallback hash as
this tool does), then:

```bash
cd runtime
cargo run --release -p knomosis-bench --bin knomosis-kernel-bench -- \
    /path/to/knomosis 1000 100000 1000000
```

`knomosis-bench` measures something else: the host's framing, queue and
workers over a kernel that says yes to everything.  Its 7,500 requests
per second are a **transport-only** figure.

## Data availability

Since the second blob-parameter fork (January 2026) Ethereum targets 14
blobs per 12-second slot and allows 21.  A blob holds 4,096 field
elements of 31 usable bytes, 126,976 bytes.  Re-read the parameters
before a deployment; they change by fork.

Bytes per signed action as the encoder writes it today, from the
Lean-written cases in
`solidity/test/CrossCheck/fixtures/signing_input.json`.  The signature
is 65 of them.

| Action | Bytes | Actions per blob if packed end to end | All rollups together at the target, per second |
|---|---|---|---|
| `revokeLocalPolicy` | 102 | 1,244 | 1,452 |
| `replaceKey` | 121 | 1,049 | 1,224 |
| `transfer`, `topUpActionBudget`, a swap's `settle` | 162 | 783 | 914 |
| `withdraw` | 182 | 697 | 814 |
| a swap's `order` | 186 | 682 | 796 |
| a deal's `accept` | 155 | 819 | 955 |
| a deal's `ballot` | 251 | 505 | 589 |
| a deal's `openDeal` | 331 | 383 | 446 |
| largest accepted action | 2,048 | 62 | 72 |

DA.0 sets the byte targets of the compact encoding (a transfer at 100
bytes or less) and this table then takes its figures.

**What the design allows.**  Actions go into slots of fixed size, and a
turn of about 6 minutes has one posting of at most 3,272 slots: at about
230 bytes a slot, the 6 blobs that one transaction may carry (EIP-7594)
(`docs/planning/remediation_plan.md` §10, DA.0).  With one slot per
action:

- per turn: 3,272 / 360 s = 9.1 actions per second;
- per blob: 3,272 / 6 = 545 actions, so a chain that filled the whole
  target would reach 545 x 14 / 12 = 636 per second.

Shorter encodings do not raise the first figure, since an action takes at
least one slot.  Only more slots per turn, or shorter turns, do.

**Blob fee.**  Under EIP-7918 a blob costs at least 8,192 gas at the L1
base fee.  In a full posting that is 8,192 / 545 = 15 gas per action,
75 gwei of ETH at an L1 base fee of 5 gwei.  The fixed cost of posting
and claiming is far larger at low volume; the plan's §2.3 has it.
