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

**What is missing.**  The programs that post, claim and watch are units DG.4
and SQ.4 of the plan, and the bridge pays withdrawals from attested roots
until BF.6.  So these contracts can be deployed and exercised, but nothing of
value rests on them yet.

## 1. The contracts

| Contract | Does |
|---|---|
| `KnomosisInbox` | Records what each turn posted, draws the holders of the turns, and takes blobs again |
| `KnomosisClaimChain` | Bonds, claims, rivals, settled roots, and the closing of the chain |
| `KnomosisRefuter` | Re-runs a disputed segment of eight slots |
| `KnomosisAdmission` | Says whether the ledger admits an action |
| `KnomosisStepVMRoot` | The state root after an admitted action |
| `BlobActionSource` | Opens slots out of a blob |

None has an owner, a pause or an upgrade.  `script/DeploySepolia.s.sol`
deploys them in this order: step, admission, source, inbox, refuter, claim
chain.  The inbox names the claim chain, so its address is predicted and
checked.

## 2. Before deploying

- [ ] The genesis state has a price for an action and one account with a key.
      Without both the claim chain refuses its root.
- [ ] `KNOMOSIS_GENESIS_STATE_COMMIT` is what `knomosis genesis-root` prints
      under the genesis flags of the L2 host, from a release binary.
- [ ] `KNOMOSIS_POLICY_TABLE` is what `knomosis policy-table` prints under the
      same flags.  The refuter admits nothing under another table.
- [ ] `KNOMOSIS_CLAIM_BOND` is at least the most gas a transaction may use at
      the highest gas price the deployment allows for.  The default of 17 ETH
      covers 1,013 gwei.  `scripts/economic_simulation.py` (IC-7) shows what
      an attack costs at that size.
- [ ] The sequencer has deposited its stake.  Without a stake no turn has a
      holder and nobody can post.
- [ ] The three stacks agree under keccak-256:
      `./scripts/verify_keccak_crossstack.sh`.

## 3. The clock

Every length counts L1 blocks from the inbox's deployment block, `START()`.
A turn has 30 blocks and a period 60 turns, 1,800 blocks or about 6 hours.
Turn `t` can be posted from the block after its opening block until 25 blocks
after its end.

**The first period has no holders.**  The holders of a period are drawn from
L1's randomness in the period before it, by the first posting of that period
or by anyone who calls `draw()`.  So call `draw()` once after deploying, and
again in any period in which nobody posts.  A period nobody drew for stays
empty and settles by itself.

## 4. Posting a turn

The holder, `seats.holder(turn, draw)`, sends one transaction with up to four
blobs and calls `post(turn, segments)`.  `segments` is the number of segments
of eight slots in them, at most 409, and every blob but the last is full.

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
removes every claim under it.

1. `lockBond()` with exactly `BOND`.
2. Once the last turn of the period has closed, send the roots in one to six
   blobs: `claim(bond, period, start, number, named, last)`.  `number` and
   `named` are a block after the period closed and its hash, which ties the
   claim to that L1 history.  Further blobs go with `addBlobs`.
3. If somebody's true claim is already there, `join` it and pay for no blob.
4. After seven days, `settle`.  Periods settle in order, and an empty one
   with `settleEmpty`.
5. A day after the last period claimed under the bond has settled, take the
   bond back.

## 6. Watching

Watch these events and compare every claimed root with your own replay.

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

## 8. Bulk laws

`distributeOthers` and `proportionalDilute` cannot be re-run on L1
([`fault_proof_design.md`](fault_proof_design.md) §2).  The policy table of a
deployment is fault-proof-only and so refuses them.
