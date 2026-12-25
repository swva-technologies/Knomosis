<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->
# A node: design (OP.0)

Remediation-plan unit OP.0 (`docs/planning/remediation_plan.md` §10.6).
It fixes how a node keeps its log now that L1 decides what the ledger
runs, and so what OP.1 (posting), DA.5 (reading blobs), DA.6c (queue and
deposits) and SQ.4 (many sequencers) build.

**Status: approved by the owner on 2026-12-24.**

## 1. In one paragraph

L1 has the list of what the ledger runs.  A node's log is its copy of
that list, with the state root after each action.  A node may run ahead
of L1, and whoever holds a turn has to.  When a turn closes, the node
compares what it ran with what L1 has.  If they differ it drops its own
version and runs L1's.  That one rule covers every other case: a posting
that did not land, another sequencer's turn, a reorganisation of L1, and
a node that starts from nothing.

## 2. What is wrong today

| Today | Why it has to change |
|---|---|
| The log is a sequence: entry 5 follows entry 4 | Every turn takes 3,272 positions, used or not.  A withdrawal's record and a room's clock contain the position, so a node that counts entries computes other roots than the refuter |
| The log holds signed actions only | Queued actions and deposits have no signature |
| An entry is never taken back | What a node ran ahead of L1 may not land |
| `knomosis-l1-ingest` signs deposits with the bridge's key | A deposit comes from L1's record, and the bridge has no key |
| A turn has no poster | OP.1 |

## 3. The log

An entry holds the hash of the entry before it, its **position**, the
action with where it came from, and the state root after it.

- The position is `turn * 3272 + slot`, and grows from entry to entry.
- Only an action that ran has an entry.  A refused one, an empty slot and
  padding have none, because they change nothing.  The root after any
  segment is that of the last entry before the segment's end.
- The log format becomes version 3.  No deployment exists, so there is no
  migration.

**What the kernel process takes** is Lean's `ListEntry` at a position: slots
of a blob, a queued action with its account, or a deposit.  Lean reads the
slots (`slotStep`), so no other program decides what a slot means.  A new
request gives it a closed turn's list.  It cuts the log where the two part,
runs the rest of the list, and runs again what it had after the turn
(`History.follow`).  The state kept every 256 entries makes that cheap.  A
crash between the cut and the writing loses what followed the turn, so a
holder keeps its promises apart from the log until L1 has them (SQ.4).

## 4. A turn, seen by a node

| When | Every node | The holder |
|---|---|---|
| The turn opens | Runs the turn's queue and deposits.  They were fixed 64 blocks before | Learns its first slot |
| Blocks 0 to 29 | Passes signed actions on to the holder | Runs each at the next free slot, and answers with a promise |
| Block 30 | The next turn opens | Posts its actions, and pays more if the transaction does not land |
| Block 55 | The turn is closed.  Reads L1's list, compares, and runs L1's if it differs | The same.  What did not land goes into its next turn, or back to its sender |

**Passing an action on.**  A client may send its action to any node.  One
that does not hold the turn sends it straight to the holder's node, which
answers for it, and an action that came from a node goes no further.  If the
holder cannot be reached the client is told so: it can try again, or use the
queue on L1.

**The comparison** is over the actions of the turn's entries.  Equal lists
give equal roots, because a root is a function of the root before the turn
and the list.

**Two turns overlap.**  Turn `t` may be posted until block 25 of turn
`t + 1`.  The holder of `t + 1` runs on its best guess of `t`: what is
posted, or else its entries alone.  A wrong guess costs a replay, and
never a promise, because a promise names the action and its slot and says
nothing about the result (`open_sequencing_design.md` §4).

**Reorganisations.**  If L1 drops the block that recorded something, the
node reads the turns from there again, and the same comparison applies.

## 5. What readers see

**Everybody sees an action as soon as it has run**, about a second after it
was sent.  It is marked *confirming* until L1 has finalised its turn, 13 to
25 minutes later, and then *final*.  A final event is never taken back.

An action that is confirming can still change, in three cases: its turn's
posting does not land, L1 reorganises, or the holder posts something else
than it said.  The action then disappears, until its sender sends it again
and it goes into a later turn.  Licio does that by itself, so a user sees
the mark for longer.

**The event stream** carries every event at once, with its position, and
two marks:

- `final P`: everything before position `P` is final.
- `back to P`: forget everything from `P` on.  What replaces it follows.
  `P` is never before the last `final`.

**No reader undoes an event.**  A reader has two parts:

| Part | What it holds | On `back to P` |
|---|---|---|
| Stored | Final events only.  It only appends | Nothing |
| Live | The events since the last `final`, applied over the stored part, in memory | Thrown away, and built again from the stored part and the events before `P` |

The live part is at most about five turns of events, so building it again
is quick, and it is the same code that a start runs every time.

| Reader | What it does |
|---|---|
| Indexer | Stores final events.  Keeps the live part over them, and answers from it |
| Gateway | Every answer is the live one, with the position that is final.  The stream passes both marks on |
| Licio | Shows live votes, payments and balances with the mark.  Its database takes final ones only |
| Whatever cannot be taken back outside the ledger, such as a withdrawal's payment | Waits for *final* |

**From one node to the others.**  The holder of a turn runs its actions
first, and signs a promise for each.  The other nodes ask it for these
promises (`docs/abi.md` §11B), check the signature and that no slot is
promised twice, and run the actions ahead of L1, as the holder does.
Section 4 corrects all of them in the same way.  So a user sees the same on
every node, and a node that gets no promises shows the actions when they are
posted.

**The holder posts what it promised**, whatever its log says by then.  It
writes a promise to disk before another node sees it, so neither a crash nor
a reorganisation of L1 makes it break its word.

"Final" means that L1's finalised block is past the turn's closing block.
The kernel process keeps that position beside the log, and never drops an
entry before it.

## 6. The programs

| Program | Today | After |
|---|---|---|
| `knomosis` (Lean) | Runs signed actions in sequence | Runs list entries at positions, and drops the newest ones |
| `knomosis-host` | Admits signed actions | The same.  A second, local socket takes L1's lists from `knomosis-l1` |
| `knomosis-l1-ingest` | Turns L1 events into signed deposits | Becomes **`knomosis-l1`**: follows the inbox, reads blobs from a beacon node, gives the host each turn's list, and posts the turns its seat holds |
| `knomosis-batch-poster` | Planned as a crate of its own | A part of `knomosis-l1`.  Both need the same clock, the same L1 connection and the same view of the inbox |

The host still links no KZG library, and `knomosis-l1` still holds the
only L1 key.  The bridge key, the ingestor's address book and its
translation of events into signed actions are deleted: the inbox hands out
the account numbers, and deposits are not signed.

**What a fault in `knomosis-l1` can do.**  It is not trusted for safety.
A node that gives its kernel a wrong list computes roots that L1's
refuter would not, so its claims are false and it loses its bond.  To
keep that from happening, the program's lists are held to Lean's
`turnList` over random histories of L1 calls, as the contracts are.

## 7. Order of work

| Step | Unit | What |
|---|---|---|
| 1 | OP.0 | Log version 3 in Lean: positions, origins, dropping entries, the new requests |
| 2 | DA.6c | `knomosis-l1` follows the inbox: queue and deposits reach the ledger; the bridge key goes |
| 3 | OP.1 | It posts the turns of its seat |
| 4 | DA.5 | It reads blobs, compares closed turns, and corrects the log |
| 5 | OP.1b | The event stream gets its two marks.  The indexer's live part; the gateway answers from it; Licio shows the mark |
| 6 | SQ.4 | Several sequencers: promises between the nodes, forwarding to the holder |

After step 3 one sequencer runs the whole path.  After step 4 a stranger's
node reaches the same roots from L1 alone.

**Finding the holder.**  `KnomosisSequencerBond` keeps the address where a
seat's owner takes actions, as the owner announced it.  It is stored and not
logged, so a node that has just started reads it with one call and searches
no old logs.  Nothing rests on it.

## 8. What the owner chose

1. **Everybody sees actions at once**, marked as confirming until they are
   final, and only final ones are stored (section 5).
2. **One program follows and posts** (section 6), instead of a crate for
   posting.
3. **The log keeps only actions that ran** (section 3).
