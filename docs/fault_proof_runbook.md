<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Disputes on L1: operator runbook

How to deploy, use and watch the contracts that record the L2's actions and
settle its state roots.  The rules and the reasons for them are in
[`planning/refutation_protocol_design.md`](planning/refutation_protocol_design.md),
the byte formats in [`abi.md`](abi.md).

`knomosis-l1` posts, claims and watches.  The bridge pays withdrawals from the
roots that these contracts settle, and from nothing else.

## 1. The contracts

| Contract | Does |
|---|---|
| `KnomosisInbox` | Records what each turn posted, draws the holders of the turns, and takes blobs again |
| `KnomosisClaimChain` | Bonds, claims, rivals, settled roots, and the closing of the chain |
| `KnomosisRefuter` | Re-runs a disputed segment of four slots |
| `KnomosisAdmission` | Says whether the ledger admits an action |
| `KnomosisStepVMRoot` | The state root after an admitted action |
| `KnomosisStepLaws` | The laws of rooms, swap rounds and deals, for the contract above, which is given its address |
| `BlobActionSource` | Opens slots out of a blob |

None has an owner, a pause or an upgrade.  `script/DeploySepolia.s.sol`
deploys them in this order: laws, step, admission, source, inbox, refuter, claim
chain.  The inbox names the claim chain, so its address is predicted and
checked.

## 2. Before deploying

- [ ] `KNOMOSIS_GENESIS_STATE_COMMIT` is what `knomosis genesis-root` prints
      under the genesis flags of the L2 host, from a release binary.
- [ ] `KNOMOSIS_POLICY_TABLE` is what `knomosis policy-table` prints under the
      same flags.  The refuter admits nothing under another table.
- [ ] `KNOMOSIS_CLAIM_BOND` is at least the most gas a transaction may use at
      the highest gas price the deployment allows for.  The default of 17 ETH
      covers 1,013 gwei.  `scripts/economic_simulation.py` (IC-7) shows what
      an attack costs at that size.
- [ ] Somebody will buy a seat in `KnomosisSequencerBond`.  Without one no
      turn has a holder, and actions reach L1 by the queue and by relays alone.
- [ ] The three stacks agree under keccak-256:
      `./scripts/verify_keccak_crossstack.sh`.

## 3. The clock

Every length counts L1 blocks from the inbox's deployment block, `START()`.
A turn has 30 blocks and a period 60 turns, 1,800 blocks or about 6 hours.
Turn `t` can be posted from the block after its opening block until 25 blocks
after its end.

**The first period has no holders.**  The holders of a period are drawn from
the randomness of one fixed block of the period before it, its 300th, once
anyone shows the inbox that block's header (`draw`).  A node that posts for a
seat does so by itself in every period, one to three hours after its start, so run one
from the deployment on.  A period nobody drew for stays empty and settles by
itself.

## 4. Posting a turn

The holder, `seats.holder(turn, draw)`, sends one transaction with up to four
blobs and calls `post(turn, segments)`.  `segments` is the number of segments
of four slots in them, at most 818, and every blob but the last is full.

| Revert | Meaning |
|---|---|
| `NotOpen` | The turn has not opened, or has closed |
| `Paused` | The oldest unsettled period is nine days old: settle or claim it first |
| `NotHolder` | Somebody else holds the turn, or its period was never drawn |
| `AlreadyPosted` | A turn is posted once |
| `WrongBlobs` | The blobs do not match the number of segments |

Keep the `Posted` event.  L1 stores only the hash of the record, and whoever
opens a slot has to show it.

**Posting again.**  A period can be claimed while its data is younger than
ten days.  After that anybody may post the same blobs again with `repost`, in
several transactions if needed; the ten days then count from the first of them.

## 5. Claiming a period

Claim only what you have replayed: one false root burns the whole bond and
removes every claim under it.  `knomosis-l1 --watch --claim` (§6) does steps 2
to 4 for every period.  The bond is locked and taken back by hand:

```bash
bond=$(cast call "$CLAIM_CHAIN" 'BOND()(uint256)' --rpc-url "$RPC" | cut -d' ' -f1)
cast send "$CLAIM_CHAIN" 'lockBond()' --value "$bond" --rpc-url "$RPC" --interactive
# The second topic of `BondLocked` in its receipt is the bond's number.
# At the end, a day after the last claim has settled:
cast send "$CLAIM_CHAIN" 'release(uint256)' "$number" --rpc-url "$RPC" --interactive
```

1. `lockBond()` with exactly `BOND`.
2. Once the last turn of the period has closed, send the roots in one to six
   blobs: `claim(bond, period, start, number, named, last)`.  `number` and
   `named` are a block after the period closed and its hash, which ties the
   claim to that L1 history.  Further blobs go with `addBlobs`.
3. If somebody's true claim is already there, `join` it and pay for no blob.
4. After seven days, `settle`.  Periods settle in order, and an empty one
   with `settleEmpty`.
5. A day after a period has settled, `collect` pays for the claims of it that
   were complete within 600 blocks, two hours, of its close: a share of what
   the queue and the deposits brought in, and its cost to the first.  The
   record lasts some three weeks.
6. A day after the last period claimed under the bond has settled, take the
   bond back.  `collect` first, for without the bond nothing is paid.

## 6. Watching

Run this beside a node of your own, whose `knomosis-l1` follows L1:

```bash
knomosis-l1 --watch --l1-rpc "$RPC" --l1-beacon "$BEACON" --inbox "$INBOX" \
    --host-socket /run/knomosis/l1.sock --key-file watcher.key \
    --claim --private-rpc "$PRIVATE_RPC"
```

It compares every claimed root with the node's own once L1 has finalised it,
and refutes, claims and settles.  Each transaction is tried on the L1 node
before it is sent, and gets a higher fee while it is not included.  Without
`--key-file` it only logs a warning, `a false claim`.

- **The key** belongs to this program alone, or their transactions take each
  other's place.  It needs ether for gas: a refutation takes up to 16.8
  million.
- **The refund.**  `refute`, `burnStart` and `burnSettled` pay the caller its
  gas out of the bond they burn: what the call used and its data, at the
  block's base fee plus 2 gwei, and at most the bond of 17 ETH.  That covers a
  refutation of 16.8 million gas up to a base fee of 1,011 gwei.  A tip above
  2 gwei is the watcher's own cost, and so is a refutation that comes second.
  `slash` on `KnomosisSequencerBond` pays by the same rule out of 4 ETH.
- **`--claim`** needs a bond (§5).  Without it the watcher refutes, and leaves
  claiming to others.
- **Its pay** the watcher collects by itself, every other week.  To stop, start
  it once more without `--claim`: then it collects as soon as it can, and nine
  days later all of it is there and the bond can go back.
- **`--private-rpc`** is a block builder's private endpoint.  A refutation
  that loses the race there costs nothing.
- **The node** should not be a sequencer's.  To refute something from before
  its last restart it runs its log again, and answers nothing else until then.

The rules it follows, for whoever acts by hand:

| Event | What to do |
|---|---|
| `Claimed` | Compare its roots. If one is false, refute the first false one with `refute`: the root before it is true, so you have the state it follows from |
| A claim whose start root is not the settled one | `burnStart` once the marker reaches its period |
| A claim unlike the settled roots, within a day of settling | `burnSettled` |
| `ChainClosed` | The chain is over. False claims can be burned for a day, then bonds are free |

If the refuter itself fails, because L1 changed, show the false claim and a
true one as rivals with `showRival`, at the latest a day before the end of the
seven days.  Neither settles while both live.

Several independent watchers should run.  The design is safe while one of them
is honest and can get one transaction into L1 within seven days.

## 7. When settlement is late

| Days after the start of the oldest unsettled period | What happens | What to do |
|---|---|---|
| 9 | Turns that open from now on cannot be posted | Claim and settle |
| 10 | The period can no longer be claimed | `repost` its blobs, then claim |
| 31, after its end | Anyone may call `close()`, for good | Settle whatever can settle in the day before |

## 8. Buying withdrawals

The bridge pays a withdrawal about a week after it was made.  Whoever has the
money can pay its owner at once, for a fee, and take the bridge's payment
(`docs/abi.md` §13.3).  Run this beside a node of your own, whose `knomosis-l1`
follows L1:

```bash
knomosis-l1 --buy 0:50000000000000000000:20000000000000000:1000 \
    --max-base-fee 20000000000 --l1-rpc "$RPC" --inbox "$INBOX" \
    --host-socket /run/knomosis/l1.sock --key-file buyer.key
```

It ties up at most 50 ether, for a fee of 0.02 ether and a thousandth of the
amount or more, and sends nothing while L1's base fee is over 20 gwei.  A
second `--buy` gives the terms for another resource.

- **What it buys** its own node has run, in turns that L1 has finalised.  It
  names a finalised block, so a purchase fails on a chain that has another past.
- **The fee** a buyer may take rises for an hour after the turn has closed, up
  to what the owner signed.  The program buys as soon as that is what you ask
  for.  Another buyer who asks for less is faster.
- **The two transactions** take up to some 400,000 gas together: the fee's
  fixed part should pay for that at the highest base fee you allow.
- **The key** belongs to this program alone.  It needs the money it is to tie
  up, and ether for gas.  Of a token, let the bridge take it first:
  `cast send "$TOKEN" 'approve(address,uint256)' "$BRIDGE" "$MOST"`.
- **The risk** is that the period never settles, because a false claim did or
  because the chain was closed (§7).  Run the watcher of §6 as well.

## 9. Bulk laws

`distributeOthers` and `proportionalDilute` cannot be re-run on L1
([`fault_proof_design.md`](fault_proof_design.md) §2).  The policy table of a
deployment is fault-proof-only and so refuses them.
