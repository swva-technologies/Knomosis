<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Data availability in blobs: design (DA.0)

Remediation-plan unit DA.0 (`docs/planning/remediation_plan.md` §10.1).
It fixes how actions are written into EIP-4844 blobs, how large a slot
and a turn are, what opening a slot costs on L1 and which library makes
the proofs, before any Lean is written.  Figures marked *measured* were
measured for this note or in the refutation trial of 2026-12-22; the
others are arithmetic or estimates and say so.  Facts about Ethereum
were checked on 2026-12-23.

## 1. In one paragraph

A blob is a row of 1,024 slots of 124 bytes.  The first byte of a slot
says how many slots its action takes, or zero.  A transfer takes one
slot and the largest legal action takes ten.  A turn has 3,272 slots, in
818 segments of four, and every batch starts on a segment boundary.  So
re-running a segment opens at most one blob, in at most two cells of
64 elements, for about 0.95M gas.  Everything a dispute needs is a
function of the slot itself and the nine after it.

## 2. What Ethereum gives us today

| Parameter | Value | Where it comes from |
|---|---|---|
| Blobs in a transaction | 6 | EIP-7594, live since Fusaka (2025-12-03) |
| Blobs in a block | target 14, maximum 21 | second blob-parameter fork, 2026-01-07; no third one is scheduled on mainnet |
| Execution gas in a transaction | 16,777,216 | EIP-7825 |
| Transaction data that nodes relay | 128 KB | node policy, not a protocol rule |
| Lowest blob price | the base fee divided by 16, so a blob costs at least as much as 8,192 gas | EIP-7918 |
| Blob retention | 4,096 epochs, 18.2 days | consensus specification |

The blobs-per-block numbers are never compiled in: the poster reads them
from its L1 node.  The 6-blob limit is an upper bound in the inbox, and a
claim may spread its blobs over several transactions (§10.2 of the plan),
so a lower limit slows it but does not stop it.

### 2.1 The next fork, Glamsterdam

It runs on Sepolia and Hoodi.  Client teams have set mainnet for
2027-01-26, which the Ethereum Foundation has not announced yet, so M4
and M5 fall after it.  Four changes matter here.

| Change | Effect on us |
|---|---|
| EIP-7976: transaction data costs at least 64 gas a byte | None on a refutation: its 110 KB set a floor of 7.0M gas, below the 8.2M it uses.  A transaction of 128 KB has a floor of 8.4M |
| EIP-8037: a new storage slot costs 97,920 gas for its state | Rings that are reused pay it once.  It is charged from a budget of its own first, outside the EIP-7825 cap |
| EIP-8038: writing an existing slot costs about 7,200 gas more | About 7,200 gas more for each storage slot a posting overwrites.  Section 6 therefore keeps a record in one slot |
| EIP-7954: contracts may be 64 KB | The refuter would no longer have to be split, but its code costs 1,530 gas a byte to deploy.  RF.0 decides |

No change to the blob limits, the EIP-7825 cap or the price of the
BLS12-381 precompiles is on the fork's list (EIP-7773).  DG.7 measured
under the rules before the fork and added the new prices by hand.  Since
Foundry 1.11.0 the tests and the whole-system runs use the fork's own.

## 3. The blob

**Elements.**  A blob holds 4,096 field elements.  Each carries 31 bytes,
big-endian, below a zero top byte.  Every such value is a legal element.
An element whose top byte is not zero is legal in a blob but is not ours:
the slot that holds it does nothing.

**Order.**  Element `i` of the blob is the value of its polynomial at the
root of unity whose index is `i` with its 12 bits reversed.  That is
EIP-4844's own order.  Cell `c` is elements `64c` to `64c + 63`, one after
the other, and it is a coset of the 64th roots of unity, which is what
makes one proof cover it.  Only cells 0 to 63 hold data; cells 64 to 127
are PeerDAS's extension, and an index above 63 is refused.

**Slots.**  Slot `s` is elements `4s` to `4s + 3`: 124 bytes, 1,024 slots
in a blob, 16 in a cell.

### 3.1 The first byte

| First byte | Meaning |
|---|---|
| 0 | This slot starts nothing.  It is empty, or it continues an action before it |
| 1 to 10 | An action starts here and takes this many slots, this one included |
| 11 to 255 | Nothing |

The other 123 bytes of each slot are content.  An action's bytes run
through the slots it declares, and zeros fill the rest.  The action does
nothing if

- one of its continuation slots has a first byte other than 0,
- it would run past the end of its blob or of its batch,
- its bytes are not exactly one projection (section 4) followed by zeros,
  or
- it could have been written in fewer slots.

These are not four checks.  The reader decodes the action, writes it out
again and compares the slots (`headResult` in
`LegalKernel/Encoding/BlobSlots.lean`).  The L1 reader refuses the same
things one by one (`solidity/src/lib/SlotReader.sol`), because writing
the action out again would cost more; a corpus of spoiled slots holds it
to Lean.

A slot that starts with 0 does nothing, whether some action claims it or
not.  So the result of slot `s` depends on slots `s` to `s + 9` and on
nothing before them.  This is `slot_result_local` with 9 as its fixed
number.  Because a start is always read as a start, a poster cannot hide
somebody's action inside a longer one: the longer one is what fails.

### 3.2 Why 124 bytes

| Slot | Slots in a blob | A transfer | A full turn | Verdict |
|---|---|---|---|---|
| 93 bytes, 3 elements | 1,365 | does not fit | 2.4 blobs | Every action that moves money takes two slots.  Three does not divide 64, so slots straddle cells |
| **124 bytes, 4 elements** | **1,024** | **fits with 25 to spare** | **3.2 blobs** | **Every common action fits one slot** |
| 248 bytes, 8 elements | 512 | wastes 149 | 6.4 blobs | A full turn does not fit the 6 blobs of one transaction |

A smaller slot would save almost nothing.  At the lowest blob price a
slot of 124 bytes costs the same as 8 gas.  What limits a turn is the
number of its roots, not its bytes (section 5).

## 4. What an action looks like on the wire

The projection leaves out what the verifier already knows, and writes
each number in as few bytes as it needs
(`LegalKernel/Encoding/PostedAction.lean`).

| Field, in this order | Form |
|---|---|
| Signer | Short number |
| Signature | The 65 bytes, as they are |
| The signer's limits: relay only, the most it may cost, its last turn | 1 byte, 1 or 0, then two short numbers |
| Kind | 1 byte, the frozen `Action` index |
| The action's fields | Accounts, resources, counts and amounts as short numbers; a key as one byte for its length, 33 or 0, then its bytes; an L1 address as 20 bytes; a policy in the CBE encoding the ledger stores |
| Chain, deployment, nonce | Not written |

A **short number** is one byte that says how many bytes follow, then those
bytes, lowest first.  Zero is the single byte 0.  An identifier has at
most 8 bytes and an amount at most 32.

**One form for each action.**  The reader does not check each number for
its shortest form.  It rebuilds the slots the action would have been
written to and compares them with the ones it read.  A long form of a
number, a stray byte in the padding, a wrong slot count and a missing
continuation all fail that one comparison.

**What was left out on purpose.**  The plan asked to omit a field equal to
the signer, and a signature could shed its last byte.  Together they
would save 5 bytes, and no common action would take fewer slots, so
neither is worth a rule that three stacks have to agree on.

**The nonce.**  `expandProjection` takes it from the signer's nonce cell,
which every step opens anyway.  An action signed for another nonce then
fails its signature check and does nothing, as it does today.  A replayed
action fails the same way.  A queued action has no signature, nonce,
limits on the wire: its origin says who sent it.

### 4.1 Byte targets

Assumed: account numbers below 2^24, amounts below 2^64 wei (18 ETH).
The limits take 9 of the bytes, with a cost and a turn number of 3 bytes
each.  A test pins the second column.

| Kind | CBE, signed | Projection | Slots |
|---|---|---|---|
| `transfer` | 188 | 98 | 1 |
| `withdraw` | 208 | 114 | 1 |
| a swap's `order` | 212 | | 1 |
| `replaceKey` | 179 | 117 | 1 |
| `topUpActionBudget` | 146 | 87 | 1 |
| `revokeLocalPolicy` | 128 | 79 | 1 |
| `declareLocalPolicy`, policy of P bytes | 128 + P | 79 + P | 1 up to P = 44 |
| `declareLocalPolicy`, largest policy (1,024 bytes) | 1,152 | 1,103 | 9 |
| `castVote` (GL.2a, estimate) | | about 90 | 1 |
| `openRoom`, `propose` (estimate) | | 115 to 175 | 1 or 2 |

With every number at its longest, the largest action is 1,118 bytes: ten
slots.  That is well inside `MAX_SIGNED_ACTION_BYTES`, because the
2,048-byte limit was set above what the width gate lets through.
`posted_fits_slots` proves that no admissible action needs more than ten.
The plan's target of 100 bytes for a transfer is met.

## 5. A turn

**The limit.**  A claim lists 60 turns of roots in 12 blobs of 4,096
elements: 49,152 roots, of which 818 for each turn are used.  One root covers
4 slots, so a turn has **3,272 slots**.  That is 9 actions a second when every
slot holds one.  The limit comes from the claim and not from L1's blob
space.  L1 takes six blobs in a transaction, so the claim of a busy period
takes two.  The first plan had segments of 8 slots and claims of 6 blobs;
DG.7 found that refuting 8 slots does not always fit a transaction.

**Log positions.**  Every turn takes 3,272 positions in the log, used or
not.  The governance clock (`governance_laws_design.md`) relies on it.

**Every batch starts on a segment boundary.**  The slot count of a batch
is rounded up to a multiple of four, and the padding belongs to the
batch and does nothing.  This is a new rule.  Without it, four relayed
batches of one slot each would share a segment, and the refutation would
have to open four blobs with four pairings.  With it a segment lies in
one batch, a refutation opens one record and one commitment, and the
openings always cover the same two cells or fewer.  A relayer pays for
its padding.  Queue entries and deposits are read from calldata and need
no blob, so they share segments: each of these two ranges is rounded up
as a whole.

**Ranges.**  SQ.0 fixes these.  This note proposes the following split,
because the sizes come from the layout.

| Range | Slots | Segments | What it carries |
|---|---|---|---|
| Queue entries | 104 | 26 | 25,000 slots a day |
| Deposits | 96 | 24 | 23,000 deposits a day |
| Relayed batches | 1,024 | 256 | One full blob: 2.8 actions a second with every sequencer silent |
| Holder | 2,048 | 512 | Two full blobs, and whatever the ranges before it leave unused |

The first three are fixed before the turn opens, so the holder knows its
first slot and its limit from the start.  With nothing queued, it may use
all 3,272.

## 6. The record of a batch

DG.2 should keep **one storage slot per batch**: the keccak hash of its
record.  The record itself goes out in an event, and a refutation carries
it in calldata and checks it against the hash.  It holds the turn, first
slot, slot count, sender, versioned hashes, base fee, blob base fee and,
for a posting, the hash of the turn's opening block.  A record spread
over three slots would cost about 10,000 gas more per posting now and
24,000 more after Glamsterdam.  This is an estimate from the write
prices.

A relayed batch has a record of its own, with one blob, its relayer's
account and the fee that its place cost.

## 7. What it costs

### 7.1 Opening a segment

A segment of 4 slots is 16 elements, a quarter of a cell.  The last action
may run on for nine more slots.  That is at most 52 elements, and because
segments start at element 0, 16, 32 or 48 of a cell, they always lie in
**two cells**.

| Cells opened in one check | Execution gas, measured |
|---|---|
| 1 | 691,319 |
| 2 | 786,506 |
| 4 | 977,819 |
| 8 | 1,372,150 |

This is `BlobActionSource` on real proofs from `c-kzg` 2.1.8 under the
Osaka gas schedule (`test_gas_of_openings`); the trial's prototype needed
854,087 for two cells.  With its transaction data, two cells cost about
0.9M, or 5.3% of the EIP-7825 cap.  The largest legal action costs no more to open than
two transfers side by side.

The prototype had two faults, and DA.3's tests cover both.  It compressed
the commitment of an all-zero blob wrongly, and it accepted a cell index
past the end of the blob.

### 7.2 Posting an action

L1 gas per action, blob gas converted at the lowest blob price.  A
posting takes 54,485 gas (measured, DG.7), and a turn carries one sixtieth of
its period's claim and settlement, 163,206 gas and the claim's own blobs.
Glamsterdam adds 7,200 gas for every storage slot that is overwritten, two
in a posting and four in a claim and its settlement.

| Actions in the turn | Actions a second | Blobs | Gas per action now | After Glamsterdam |
|---|---|---|---|---|
| 1 | 0.003 | 1 | 65,534 | 80,947 |
| 4 (about 1,000 a day) | 0.01 | 1 | 16,383 | 20,237 |
| 36 | 0.1 | 1 | 1,820 | 2,249 |
| 360 | 1 | 1 | 182 | 225 |
| 1,024 | 2.8 | 1 | 64 | 79 |
| 2,048 | 5.7 | 2 | 37 | 44 |
| 3,272 | 9.1 | 4 | 28 | 33 |

Blob gas is 128 per slot in a full blob.  The blob itself is dear only in
an almost empty turn.

### 7.3 Flooding the queue

**Delay.**  An entry waits D = **64 blocks**, about 13 minutes, and then
for the next turn to open, so 13 to 19 minutes in all when nobody else is
queuing.  Two epochs is about when L1 finalises a block, so a
reorganisation that moves an entry after its turn has opened is a failure
of L1 itself.

**Price.**  A queue slot costs a floor that covers its processing.  The
price grows by one eighth for each full turn of backlog, and the part
above the floor is burned.  With a floor of 20,000 gas at a base fee of
1 gwei:

| Everyone waits | Price per slot, times the floor | Holding it there for a day costs the attacker |
|---|---|---|
| 1 hour | 3.2 | 1.6 ETH |
| 2 hours | 10.5 | 5.3 ETH |
| 4 hours | 111 | 56 ETH |
| 6 hours | 1,173 | 585 ETH |

A user behind a two-hour flood pays 0.0002 ETH for the slot.  Without a
flood it pays the floor.  Deposits and relayed batches use the same curve
on their own ranges, and nothing is accepted for a turn more than 60
turns ahead.  The floor of a relayed slot is 2,000 gas, a tenth of the
queue's, because that range has ten times the slots: to fill either costs
the same (`open_sequencing_design.md` §9).

## 8. Data has to outlive the dispute

| Step | Longest |
|---|---|
| Age of the data when the period is claimed | 10 days |
| The claim's own time | 7 days |
| Total | 17 days |
| Ethereum keeps blobs for | 18.2 days |

About 1.2 days remain.  A node that syncs later than 18 days needs an
archive (DA.8).  When a claim is late, anyone may post the period's blobs
again under the rules of §10.1 of the plan.

## 9. The KZG library

**Choice: `c-kzg` 2.1.8** for the poster and the watcher.  Tests check it
against `rust_eth_kzg` 0.10.0, which is a dev-dependency only.

| | `c-kzg` 2.1.8 | `rust_eth_kzg` 0.10.0 | `kzg-rs` 0.2.9 |
|---|---|---|---|
| Can commit, prove elements and prove cells | Yes | Yes | No, it only verifies |
| Licence | Apache-2.0 | MIT | MIT |
| Last release | 2026-07-10 | 2025-10-27 | 2026-10-23 |
| Audit | zkSecurity for the Ethereum Foundation, 2025: the cell code; findings of low severity or below, all fixed | The same audit, at version 0.7.1: one medium finding, in the C# binding, fixed | None found |
| Advisories in the OSV database on 2026-12-23 | None | None | None |
| `unsafe` and foreign code | C behind a Rust binding, on `blst` (C and assembly) | None in the crate itself; its curve crate sits on `blst` too | None |
| Used by | `alloy` and `revm` | Ethereum consensus clients | Zero-knowledge verifiers |

- `c-kzg` wins because it is the reference code, it is the most widely
  used, and it is maintained.  `alloy` already builds blob transactions
  with it, so the poster carries one library and not two.
- **Both audits predate the versions named here.**  The audit covers a
  2025 commit of `c-kzg`.  DA.4 read every change to the C code between
  the commit that fixed the audit's findings (`cd73526`) and 2.1.8, whose
  published crate matches its tag in the five files that make commitments
  and proofs.  In what a prover runs there are three: points at infinity
  are left out before the multi-scalar multiplication, proofs are
  converted to bytes in one batch, and the scaling step of the inverse
  transform moved from the points to the coefficients.  The other
  changes are renames, recovery and batch verification, which this design
  does not use.  Tests compare the results with `rust_eth_kzg`.
- Both libraries stand on `blst`, so agreement between them does not test
  the curve arithmetic.  The EVM precompiles in DA.3's tests do.
- `blst` had one medium and two low findings in that audit, fixed since.
  DA.4 requires 0.3.16 or later, as `c-kzg` does.
- The licences are already allowed by `runtime/deny.toml`.
- The library is linked by the poster and the watcher only, in the
  `knomosis-blob` crate.  The kernel and the host do not see it.

**Trusted setup.**  `c-kzg` ships the file.  The SHA-256 of the one in
2.1.8 is

    d39b9f2d047cc9dca2de58f264b6a09448ccd34db967881a6713eacacf0f26b7

The Rust binding compiles in the same points as three binary files, and
`Cargo.lock` pins the crate that holds them by its SHA-256.  DA.4 compared
the text file and the three binary files with
`presets/mainnet/trusted_setups/trusted_setup_4096.json` in
`ethereum/consensus-specs`: every point is the same.  `rust_eth_kzg`
carries that JSON file byte for byte, so the test that compares the two
libraries' commitments and proofs also guards the setup.  The 64 points and
the one G2 point the L1 contract holds are derived from the same file by
a script, and DA.3's tests check them.

**Tools.**  Foundry sends blob transactions in the PeerDAS format
(`cast send --blob`), and `anvil --hardfork osaka` accepted one in a test
for this note.  `alloy` builds the same format with
`BlobTransactionSidecarEip7594`.

## 10. What is trusted

- **KZG position binding** on the blobs that were opened, stated in Lean
  as the hypothesis `PositionBindingOn` (DA.1b).
- **The Ethereum trusted setup:** at least one of its contributors
  destroyed their secret.
- **The precompiles** for point evaluation and BLS12-381.
- **The batching of cell proofs** under a challenge hashed from every
  input: a forged cell passes with probability about 2^-128 per attempt.
- **L1's data availability** for 18 days, and one honest archive after
  that.

## 11. What changes in the plan

| Unit | Change |
|---|---|
| DA.1a | Slot of 124 bytes, first byte as in §3.1, run-on of 9.  Short numbers in place of varints, and nothing omitted for being equal to the signer |
| DA.3 | At most two cells per segment; one commitment per refutation |
| DA.6a | A batch's slot count is a multiple of four.  `batch_slots_disjoint` is unchanged, because the padding belongs to the batch |
| DA.6b | D = 64 blocks, and the price curve of §7.3 |
| DG.2 | One storage slot per batch record |
| SQ.0 | Starts from the ranges of §5 |

## 12. Sources

EIPs 4844, 7594, 7773, 7825, 7918, 7954, 7976, 8037 and 8038 at
`eips.ethereum.org`; the zkSecurity report "Audit of PeerDAS KZG
libraries" (2025-09-09); the crates.io entries of the three libraries;
the OSV export for crates.io of 2026-12-22; RockLogic on the Glamsterdam
mainnet date (2026-12-20).
