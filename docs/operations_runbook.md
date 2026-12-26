<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Running a node: what to watch and how to keep the keys

This is for whoever operates a sequencer, a watcher or a plain node, once the
stack of `docs/sepolia_deployment_runbook.md` §6 is up.  What a watcher does,
and what to do by hand when it cannot, is in `docs/fault_proof_runbook.md`.

## 1. One command

```bash
knomosis-l1 --check --l1-rpc "$RPC" --inbox "$INBOX" \
    --host-socket "$RUNDIR/l1.sock" --promises "$RUNDIR/promises" \
    --purse "$SEQUENCER:500000000000000000" --purse "$WATCHER:1000000000000000000"
```

It looks once, prints a line for whatever somebody has to look at, and ends
with status 0 if there is nothing.  It needs no key and changes nothing.
`--purse` names an address that one of your programs pays from and the least
wei it should have, and may be repeated.  If one of them has a seat, the check
also looks at whether L1 has what it promised.

The stack script runs it every five minutes and tells `ALERT_CMD` what it finds
(`docs/sepolia_deployment_runbook.md` §6.2).  Without that script, have the
machine do it:

```ini
# /etc/systemd/system/knomosis-check.service
[Unit]
OnFailure=tell-the-operator.service
[Service]
Type=oneshot
ExecStart=/usr/local/bin/knomosis-l1 --check ...

# /etc/systemd/system/knomosis-check.timer
[Timer]
OnCalendar=*:0/5
[Install]
WantedBy=timers.target
```

A machine that is down tells nobody.  So also have something elsewhere, such as
a dead man's switch that expects a call after each check, or a second node by
another operator.

## 2. What the lines mean

| Line | Act within | What to do |
|---|---|---|
| `bond … claims other roots of period … than the ledger's` | a day; it settles after seven | Either the claim is false or your ledger is wrong. Ask another operator for the root. If the claim is false, see that a watcher with a key runs and has ether: it burns the bond by itself. If yours is wrong, stop your watcher at once, before it claims, and start a new node from L1 |
| `the chain is closed for good` | now | Nothing settles any more. Everybody is paid by the exit (§5), and bonds are free after a day (`docs/fault_proof_runbook.md` §7) |
| `period … began … days ago and has not settled` | a day | On the ninth day posting stops. See who claims, and settle (`docs/fault_proof_runbook.md` §5 and §7) |
| `nobody claims period …` | a day | Start `knomosis-l1 --watch --claim` with a bond, or find out why yours does not claim |
| `… posted nothing of what it promised in turn …` | now | Whoever has the promise can take the bond. Find out why the posting did not land: no ether, a stopped `knomosis-l1`, an L1 node that is behind |
| `… has … wei, and should have …` | an hour | Send it ether |
| `the ledger wants turn …`, `the ledger is final up to turn …` | an hour | `knomosis-l1` does not follow: read its log. Users' actions are answered `Busy` meanwhile |
| `the L1 node's newest block is … old` | an hour | Repair the L1 node, or use another one |
| `L1 has not finalised its last … blocks` | a day | If other L1 nodes say so too, L1 itself has trouble. Withdrawals and claims wait for it |
| `the bridge has … of resource … locked, and takes …` | a week | Deposits of it are soon refused. The limit rises with each block, and nobody can move it (`docs/deployment_parameters.md` §4) |
| `the bridge has … of resource …, and owes …` | now | This cannot happen while the contract does what it should. Tell the public and the developers |
| `cannot check …` | an hour | What it names does not answer |

The programs' logs have more.  `ERROR` always needs a person; the watcher's `a
false claim` comes sooner than the check's line, and names the segment.

The gateway is asked over HTTP: `curl -fsS http://$GATEWAY/readyz` fails if the
host, the event stream or the index does not answer
(`docs/gateway_runbook.md` §9).  An index that is stuck shows in `finalSeq` of
any read, which grows with every turn that has an action.

On mainnet, also watch whether Liquity shuts a branch down
(`docs/gas_pool_runbook.md` §1).

## 3. The keys

Nobody can give a lost key's money back, and no contract has an administrator
who could help.  Each key holds only what it needs:

| Key | What it can lose | Where it is |
|---|---|---|
| Sequencer (`--key-file`) | its ether and its seat's bond of 4 ETH | on the sequencer's machine |
| Watcher (`--key-file` with `--watch`) | its ether and, if it claims, its bond of 17 ETH | on another machine, not a sequencer's |
| Buyer (`--key-file` with `--buy`) | what it has to buy with | on a machine of its own |
| Gateway tokens | access to the gateway, no money | with the gateway and its clients |

The deployer's key has no power once the contracts are deployed.

**Making one.**  On the machine that will use it:

```bash
umask 077
openssl rand -hex 32 > sequencer.key
cast wallet address --private-key "$(cat sequencer.key)"
```

The programs refuse a file that others can read.  Keep one copy offline: a bond
goes back only to the address that locked it, by a call from that key.

- Use a key for one program and nothing else.  Two programs with one key take
  each other's transactions' place, and two sequencers with one key promise
  different things, which costs the bond.
- Run each program as a user of its own, on an encrypted disk.
- Keep little ether on the address: what `--purse` asks for, and as much again.
  A posting costs up to 300,000 gas and its blobs, a refutation up to 16.8
  million gas.

**Replacing one.**  A seat and a bond belong to their key for good, so a new key
gets new ones.

- *Sequencer.*  Buy a seat with the new key and announce its node.  Then
  `giveUp(place)` with the old one, and keep its program running: it has turns
  until the end of the next period, 6 to 12 hours.  A week after its last turn
  `release(place)` pays its 4 ETH back.
- *Watcher.*  Lock a bond with the new key and start a watcher with it.  Then
  stop the old one.  A day after its last claim has settled, about eight days
  later, `release(bond)` pays its bond back.
- *Gateway token.*  Write the new one into the token file, restart the stack,
  and change the clients.

**When one may have leaked.**

1. Stop the program that uses it.
2. *Sequencer.*  Call `giveUp(place)` at once.  Whoever has the key can still
   break a promise, and so burn the bond, or take the money when it is free:
   call `release(place)` in the first block in which it can be, through a
   private endpoint, and move the ether on.
3. *Watcher.*  Whoever has the key can make a false claim under the bond.  Have
   another watcher running that burns it, and `release(bond)` as soon as it is
   free.
4. Move the ether that is left to a new address, start with a new key, and find
   out how the old one got out.

**When the promises are lost** (`--promises`, the disk of a sequencer): do not
start that seat's program again before the turn it held last has closed, 11
minutes after it began.  Otherwise it promises something else for the same
slots.

## 4. After an incident

Write down when it began, which line told you, what you did, and how long it
took, and add it to `docs/audits/register.yaml` with an owner if something has
to change.

## 5. When the chain is closed

A period with a batch that has not settled 31 days after its end cannot settle
any more.  Anybody can then call `close()` on `KnomosisClaimChain`, for good:

```bash
cast send "$CLAIM_CHAIN" 'close()' --rpc-url "$RPC" --private-key "$KEY"
```

From then on the bridge pays everybody what the last settled state owes them,
and gives back the deposits that it does not credit.  What the ledger did after
it is undone.  There is no hurry: the exit has no end, and it always holds
enough for the last to come.

A node that has followed the ledger to that state writes the calls.  A new one
gets there from L1 and the blobs that somebody has kept
(`docs/sepolia_deployment_runbook.md` §6).  For an address, or for a room by
its number:

```bash
knomosis-l1 --exit 0x… --l1-rpc "$RPC" --inbox "$INBOX" --host-socket "$RUNDIR/l1.sock"
knomosis-l1 --exit room:7 --l1-rpc "$RPC" --inbox "$INBOX" --host-socket "$RUNDIR/l1.sock"
```

It prints each payment the bridge still owes, its balances, budget, swap
orders, deposits and withdrawals, with the data of the call.  Send each to the
bridge, from any wallet:

```bash
cast send "$BRIDGE" 0x… --rpc-url "$RPC" --private-key "$KEY"
```

The money goes to its owner whoever sends the call: an account's to the L1
address that has it, a room's to the address in its charter, a withdrawal that
was sold to its buyer, who gets it listed too.  So keep a node
running and send the calls of users who have none.  Whoever has no account
number at all can still be owed withdrawals, and those are listed too.
