<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Knomosis ABI: On-Disk and On-Wire Contracts

This document specifies the byte-level contracts the Knomosis runtime
and its mirrors depend on.  An external implementer (e.g. the Rust
network adaptor in `runtime/`) can reproduce a compatible client by
following this document alone.

It began as the Phase-5 runtime ABI (WU 5.10) and has since grown to
cover every on-disk / on-wire surface added through Workstream GP
(§15E): the transition log and snapshot formats, the CBE `Action` /
`Event` / `SignedAction` encodings, the runtime and network CLIs, the
event-subscription and indexer ABIs, and the Ethereum / fault-proof
cross-stack surfaces.  The authoritative source for any contract is
the cited Lean / Solidity / Rust code; this document tracks it.

> **Audit-3.1 ABI break.**  Pre-Audit-3 logs and snapshots
> (produced before commit `50abca7`, which landed
> "Audit-3.1: hash swap-point and fixed 32-byte width") embedded
> 8-byte `prevHash` and `postStateHash` fields.  Post-Audit-3
> binaries expect 32-byte hashes throughout.  The migration path
> for any pre-Audit-3 data is "throw away the old log file and
> bootstrap fresh"; for research-stage software this is acceptable
> and was the explicit choice in the audit-3 plan.

> **Log format version 4 (remediation plan SQ.6).**  The fourth byte of a
> frame's magic is the log format version, and it is `0x04`.  A signed
> action has with it what it pays for its slots.  Version 3 entries did not
> have that, and version 2 entries had no position in L1's list either.
> Every reader refuses the earlier formats without changing the file (Lean:
> `FrameError.version`; Rust: `TailError::BadMagic`).  Migration: no
> deployment exists, so discard the old log and its sidecars and
> bootstrap fresh; an old snapshot fails to restore
> (`hashMismatch`) and is discarded too.

> **256-bit amount ABI break (finding C-3).**  Value-carrying fields
> — balances, transfer / mint / burn / reward amounts, deposit and
> withdrawal amounts, fee splits and gas amounts — ride a 33-byte CBE **amount** head (`0x06` + 32 LE).  The
> `actionFieldsForL1` layout the L1 step VM reads made the same move,
> `uint64BE → uint256BE`, and so did the fault-proof balance *cell
> values*.
>
> **This is the SECOND widening of these fields.**  They went `0x00`
> + 8 LE → `0x01` + 16 LE first, then `0x01` + 16 LE → `0x06` + 32 LE.
> The tag moved with the width the second time so a stale peer fails
> closed on an unexpected tag rather than reading 17 of 33 bytes and
> mis-parsing the rest of the stream; the first widening reused
> `0x01` and had no such guard.
>
> **Why twice.**  The first widening moved the ceiling without
> establishing it, so the same defect recurred one modulus up: a
> balance at a nonzero multiple of the head's range encodes exactly
> as `encodeAmount 0`, which IS the canonically-absent cell value, so
> the state root cannot see the balance at all.  Two states differing
> only there share a root and reach different post-roots — the
> pre-state root stops being a sufficient statistic for the
> transition.
>
> **Why this is the last one.**  `2^256` is the EVM word, so no
> mirrored L1 surface can hold a value the head cannot carry, and the
> ceiling is now *enforced* (`Laws.AmountBounded`, a precondition
> conjunct on every crediting law) and *proved unreachable*
> (`FaultProof.canonicalBounds_base_amt_of_reachable`) rather than
> assumed.  On the Solidity side the conjunct is exactly "the
> `uint256` sum does not wrap", which is why no `MAX_AMOUNT` constant
> appears — it would not be representable.
>
> **Rust decoders narrow deliberately.**  `knomosis-indexer`,
> `knomosis-host` and `knomosis-action` represent an `Amount` as
> `u128`, so they REJECT a wire value whose high 16 bytes are
> non-zero (`AmountTooWide`) rather than truncating.  Truncation is
> the defect being removed; a read view that says it cannot read a
> balance is strictly better than one that silently halves it.
>
> **Why.**  The 8-byte head truncates modulo `2^64`, which a
> wei-denominated balance crosses at ~18.45 ETH — and balances
> accumulate, so bounding individual action amounts could not keep a
> stored balance in range.  `State.encode` was therefore
> non-injective on ordinary reachable states: two states whose
> balances differed by exactly `2^64` produced byte-identical
> encodings, and `commitState` hashes exactly those bytes, so they
> shared one L1 state root.  The commitment stopped binding the
> balance ledger — the assumption a refutation rests on.
>
> **What did NOT move.**  Identifiers (`ActorId`, `ResourceId`,
> `DepositId`, `WithdrawalId`), log indices, nonces, constructor tags,
> length prefixes, and budget **unit counts** (an actor's budget, the
> units a top-up buys, what an action pays for its slots).
> These are counters or `UInt64`-typed at the source and cannot
> exceed the narrow range.
>
> Every decoder is exact-width and tag-dispatched: a value on the
> narrow head, or an amount head of the wrong length, is REJECTED
> rather than truncated.  Accepting either width would give one
> logical value two byte forms and reintroduce the collision.
>
> The migration path is the same as Audit-3.1's — throw away the old
> log file and bootstrap fresh.  Every cross-stack fixture corpus was
> regenerated.

## 1. Scope

The Phase-5 ABI covers three boundaries:

  1. **The on-disk transition log format** (WU 5.2).
  2. **The on-disk snapshot format** (WU 5.12).
  3. **The on-wire `SignedAction` and `LogEntry` formats** (the
     same as their on-disk forms; the Phase-5 implementation does
     not yet wire a network adaptor, but documents the formats so
     WU 5.4's Rust adaptor can be a drop-in.)

All multi-byte integers are encoded **little-endian** unless
otherwise noted.  The CBE (Knomosis Binary Encoding) format used
inside payloads is documented in `LegalKernel/Encoding/CBOR.lean`
and Genesis Plan §8.8.

## 2. The Transition Log Format

A Knomosis log file is a sequence of **frames**, each containing one
`LogEntry`.

### 2.1 Frame structure

```
+---------+------------+----------------------+----------+
| MAGIC   | LENGTH     | PAYLOAD (LogEntry)   | TRAILER  |
| 4 bytes | 8 LE bytes | LENGTH bytes         | 8 LE bytes|
+---------+------------+----------------------+----------+
```

Field details:

  * **MAGIC** (4 bytes): the ASCII string `"KNO"` and the log format
    version, `4`.  Byte values: `0x4B 0x4E 0x4F 0x04`.  Exact match
    required.
  * **LENGTH** (8 LE bytes): the byte count of the PAYLOAD, encoded
    as an unsigned little-endian 64-bit integer.
  * **PAYLOAD**: the canonical CBE encoding of one `LogEntry` (see
    §3 below).
  * **TRAILER** (8 LE bytes): FNV-1a-64 of the PAYLOAD bytes,
    encoded as an unsigned little-endian 64-bit integer.

### 2.2 FNV-1a-64

The FNV-1a-64 hash is computed over the PAYLOAD bytes only (NOT
over the magic / length / trailer):

```
h = 0xcbf29ce484222325
for each byte b in payload:
    h = (h XOR b.to_u64()) * 0x100000001b3   (mod 2^64)
output: h.to_le_bytes()  -- 8 bytes
```

Production deployments may replace the FNV-1a-64 trailer with
BLAKE3-256 (the first 8 bytes thereof, or the full 32 bytes — both
are documented as future migration paths).  The Phase-5 reference
implementation (`knomosis` / `knomosis-replay`) uses FNV-1a-64.

### 2.3 Validation

A reader MUST validate frames in this order:

  1. **MAGIC check.**  Reject with `badMagic` if the first 3 bytes
     are not `"KNO"`, and with `version` if the fourth is not `0x03`.
  2. **LENGTH bound.**  Reject with `truncated` if fewer than
     `LENGTH + 8` bytes remain after the length field (need
     enough for payload + trailer).
  3. **PAYLOAD parse.**  Decode the payload as a `LogEntry`;
     surface the `DecodeError` directly.
  4. **TRAILER check.**  Compute FNV-1a-64 of the payload bytes
     and compare against the trailer; reject with `badTrailer`
     on mismatch.
  5. **Trailing-byte check.**  The payload decoder MUST consume
     exactly `LENGTH` bytes; surface `trailingBytes` if fewer were
     consumed.

### 2.4 Atomicity

The frame layout's design intent is *atomic-or-detectable*:

  * A complete write produces a frame that passes all five checks.
  * A torn write (writer crash mid-flush) leaves a frame that
    fails one of: MAGIC (if the crash happened before the magic
    was flushed), LENGTH (if the crash was in the length bytes),
    PAYLOAD (if the crash was inside the payload — the trailer
    won't match), or TRAILER (if the crash was inside the
    trailer).

The runtime's startup reader, `loadAndTruncate`, walks the file
frame-by-frame and stops at the first failure.  If the failure is a torn
append, it truncates the file to the byte offset of that frame.  A torn
append is a frame cut short by the end of the file with no complete
frame after it, or a frame written up to some byte with nothing but zeros
from there to the end, because the filesystem extended the file and
never wrote the data.  Any
other bad frame is corruption, or a log of another version, and may have
accepted entries after it: the log is refused and the file is left as it
is (`BootstrapError.logCorrupt`, with the offset).  The commands that
only read a log apply the same rule without truncating.  Crash-consistency
acceptance: 1000 randomized crash points → 1000 successful
recoveries.

## 3. The `LogEntry` CBE Encoding

```
LogEntry := [prevHash, position, action, postStateHash]
```

Encoded as the concatenation of:

  1. **prevHash** (CBE bytestring): the previous frame's
     `LogEntry.hash` output, OR the 32-byte `zeroHash` (32 zero
     bytes) for the very first frame's `prevHash`.  **Audit-3.1
     fixed-width contract:** all `LogEntry` hashes are exactly
     32 bytes regardless of which hash implementation is linked.
     The Lean fallback emits FNV-1a-64 (8 bytes) zero-padded to
     32; production deployments link a BLAKE3-256 implementation
     under the `knomosis_hash_bytes` / `knomosis_hash_stream` C ABI
     symbols, producing 32 bytes directly.  CBE-encoded as
     `0x02 :: <8 LE bytes length=32> :: <32 hash bytes>`.
  2. **position** (CBE uint, 9 bytes): the slot the action has in L1's
     list, `3272 * turn + slot`.  Positions grow from entry to entry.  Only
     an action that ran has an entry, so some positions have none.
  3. **action**: its origin (CBE uint), then for origin `0` the
     `SignedAction` of §4 below and what it pays for its slots: the budget
     units taken from the signer, the account of whoever posted it and the
     units that account gets (three CBE uints; §10.2.3).  Origin `2` is the
     same for an action from a relayed batch.  For origin `1`, an
     action from the L1 inbox, the action (§5) and the account it runs under
     (CBE uint); it pays nothing.
  4. **postStateHash** (CBE bytestring): the 32-byte state root of
     the post-application `ExtendedState` (`commitExtendedState`, the
     root submitted to L1).  A replay recomputes and checks it.  Same
     fixed-width contract as `prevHash`.

## 4. The `SignedAction` CBE Encoding

```
SignedAction := [action, signer, nonce, maxCharge, lastTurn, relayOnly, sig]
```

Encoded as the concatenation of:

  1. **action** (CBE Action; see §5).
  2. **signer** (CBE uint, 9 bytes): the actor ID as
     `0x00 :: <8 LE bytes>`.
  3. **nonce** (CBE uint, 9 bytes): the nonce as
     `0x00 :: <8 LE bytes>`.
  4. **maxCharge**, **lastTurn** and **relayOnly** (CBE uints, 9 bytes
     each): the signer's limits (§7).  `relayOnly` is 0 or 1.
  5. **sig** (CBE bytestring): the deployment-specific signature
     bytes.  For the production ECDSA secp256k1 scheme this is the
     65-byte Ethereum WIRE signature `(r ‖ s ‖ v)` — low-s `(r, s)`
     plus the recovery byte `v ∈ {27, 28}` (§7.1).  The CBE layer
     itself is length-agnostic (a deployment supplying a different
     `Verify` adaptor may carry a different width), but a slot read on
     L1 holds exactly 65 bytes, so an EVM-adjudicated deployment uses
     exactly this form.

## 5. The `Action` CBE Encoding

Actions have 22 kinds at frozen tags between 0 and 32.
The wire tag is `Action.tag`
(`LegalKernel/Authority/LocalPolicySemantics.lean`), mirrored
constructor-for-constructor by the CBE encoder; it is not the inductive
position.  Tags 8 to 12, 17, 18 and 21 to 24 belonged to deleted actions and
are permanent holes: every decoder refuses them like a never-assigned
tag, and they are never reused.  A new kind takes the next free tag, 33.

```
Action.transfer            := 0
Action.mint                := 1
Action.burn                := 2
Action.freezeResource      := 3
Action.replaceKey          := 4
Action.reward              := 5
Action.distributeOthers    := 6
Action.proportionalDilute  := 7
-- 8 to 11 are RETIRED (the adjudicated dispute pipeline), and so is 12
-- (a key registration only the bridge could make).
Action.deposit             := 13  -- Workstream C (bridge L1 → L2)
Action.withdraw            := 14  -- Workstream C (bridge L2 → L1)
Action.declareLocalPolicy  := 15  -- Workstream LP (actor-scoped policies)
Action.revokeLocalPolicy   := 16  -- Workstream LP (actor-scoped policies)
-- 17 and 18 are RETIRED (the fault-proof record actions).
Action.depositWithFee       := 19 -- Workstream GP (fee-split ETH deposit)
Action.topUpActionBudget    := 20 -- Workstream GP (buy action budget with L2 ETH)
-- 21 and 22 are RETIRED (a second top-up kind, budget refunds).
-- 23 is RETIRED (the excised L1-AMM ammSwap mirror), and so is 24 (a
-- sweep of the swap reserves), and 25 (a swap priced on its own).
-- 26 to 31 act on a governed room (Genesis Plan §8.11).  Lean holds them
-- in one constructor, `Action.room`; on the wire each is a kind of its own.
RoomAction.openRoom         := 26
RoomAction.setRole          := 27
RoomAction.propose          := 28
RoomAction.castVote         := 29
RoomAction.cancelProposal   := 30
RoomAction.enact            := 31
Action.sellBudget           := 32 -- turn action budget back into L2 ETH
-- 33 and 34 act on a swap round (Genesis Plan §8.12).  Lean holds them in
-- one constructor, `Action.swap`; on the wire each is a kind of its own.
SwapAction.order            := 33
SwapAction.settle           := 34
-- 35 to 42 act on a pool of jurors or a deal (Genesis Plan §8.13).  Lean
-- holds them in one constructor, `Action.deal`; on the wire each is a kind
-- of its own.
DealAction.openPool         := 35
DealAction.setPlace         := 36
DealAction.openDeal         := 37
DealAction.accept           := 38
DealAction.offer            := 39
DealAction.ballot           := 40
DealAction.appeal           := 41
DealAction.close            := 42
```

Each Action is encoded as `<constructor uint> :: <fields>`.  For
example:

```
Action.transfer r sender receiver amount  →
  CBE-uint(0) ++ CBE-uint(r) ++ CBE-uint(sender) ++
  CBE-uint(receiver) ++ CBE-amount(amount)
```

(The tag and the three identifier fields are 9-byte CBE uints; the
value-carrying `amount` is a 33-byte CBE amount — the `cbeTagAmount`
type byte `0x06` plus 32 little-endian body bytes — so the total
transfer encoding is `9 * 4 + 33 = 69` bytes.)

The full per-constructor table is in
`LegalKernel/Encoding/Action.lean`.

### 5.1 Field encodings

The layouts of the constructors after tag 7:

```
Action.deposit r recipient amount depositId  →
  CBE-uint(13) ++ CBE-uint(r) ++ CBE-uint(recipient) ++
  CBE-amount(amount) ++ CBE-uint(depositId)

Action.withdraw r sender amount recipientL1 maxFee  →
  CBE-uint(14) ++ CBE-uint(r) ++ CBE-uint(sender) ++
  CBE-amount(amount) ++ CBE-bstr(recipientL1) ++ CBE-amount(maxFee)

Action.declareLocalPolicy policy  →
  CBE-uint(15) ++ CBE-encode(policy : LocalPolicy)

Action.revokeLocalPolicy  →
  CBE-uint(16)

Action.depositWithFee recipient userAmount poolAmount depositId seedAmount  →
  CBE-uint(19) ++ CBE-uint(recipient) ++ CBE-amount(userAmount) ++
  CBE-amount(poolAmount) ++ CBE-uint(depositId) ++ CBE-amount(seedAmount)

Action.topUpActionBudget recipient units  →
  CBE-uint(20) ++ CBE-uint(recipient) ++ CBE-uint(units)

Action.sellBudget units  →
  CBE-uint(32) ++ CBE-uint(units)

openRoom room registrar steward charterHash exitAddress charterRule payoutRule  →
  CBE-uint(26) ++ CBE-uint(room) ++ CBE-uint(registrar) ++ CBE-uint(steward) ++
  CBE-bstr(charterHash) ++ CBE-bstr(exitAddress) ++ rule(charterRule) ++
  rule(payoutRule)
setRole room actor member           →  CBE-uint(27) ++ CBE-uint(room) ++
                                       CBE-uint(actor) ++ CBE-uint(member: 0 or 1)
propose room proposal effect        →  CBE-uint(28) ++ CBE-uint(room) ++
                                       CBE-uint(proposal) ++ effect
castVote room proposal choice       →  CBE-uint(29) ++ CBE-uint(room) ++
                                       CBE-uint(proposal) ++ CBE-uint(choice)
cancelProposal room proposal        →  CBE-uint(30) ++ CBE-uint(room) ++
                                       CBE-uint(proposal)
enact room proposal effect          →  CBE-uint(31) ++ CBE-uint(room) ++
                                       CBE-uint(proposal) ++ effect

rule    →  CBE-uint of quorumBps, thresholdBps, minApprovals, window, delay, grace
order round fromResource amount minOut      →  CBE-uint(33) ++ CBE-uint(round) ++
                                               CBE-uint(fromResource) ++
                                               CBE-amount(amount) ++ CBE-amount(minOut)
settle round fromResource account out       →  CBE-uint(34) ++ CBE-uint(round) ++
                                               CBE-uint(fromResource) ++
                                               CBE-uint(account) ++ CBE-amount(out)

openPool pool resource maxDeal      →  CBE-uint(35) ++ CBE-uint(pool) ++
                                       CBE-uint(resource) ++ CBE-amount(maxDeal)
setPlace pool place juror           →  CBE-uint(36) ++ CBE-uint(pool) ++
                                       CBE-uint(place) ++ CBE-uint(juror; 0 for nobody)
openDeal number terms               →  CBE-uint(37) ++ CBE-uint(number) ++ terms
accept deal                         →  CBE-uint(38) ++ deal
offer deal share file resource deposit  →
  CBE-uint(39) ++ deal ++ CBE-amount(share) ++ CBE-bstr(file) ++
  CBE-uint(resource) ++ CBE-amount(deposit)
ballot deal pool onAppeal seat place period random choice resource pay  →
  CBE-uint(40) ++ deal ++ CBE-uint(pool) ++ CBE-uint(onAppeal: 0 or 1) ++
  CBE-uint(seat) ++ CBE-uint(place) ++ CBE-uint(period) ++ CBE-uint(random) ++
  CBE-uint(choice: 0 payer, 1 payee) ++ CBE-uint(resource) ++ CBE-amount(pay)
appeal deal resource bond           →  CBE-uint(41) ++ deal ++ CBE-uint(resource) ++
                                       CBE-amount(bond)
close deal resource payee appellant toPayer toPayee toAppellant  →
  CBE-uint(42) ++ deal ++ CBE-uint(resource) ++ CBE-uint(payee) ++
  CBE-uint(appellant) ++ CBE-amount(toPayer) ++ CBE-amount(toPayee) ++
  CBE-amount(toAppellant)

deal    →  CBE-uint(payer) ++ CBE-uint(number)
terms   →  CBE-bstr(text) ++ CBE-uint(resource) ++ CBE-uint(payer) ++
             CBE-uint(agent) ++ CBE-uint(payee) ++ CBE-uint(pool) ++
             CBE-amount(amount) ++ CBE-amount(fallback) ++ CBE-uint(last) ++
             CBE-amount(minPay)

choice  →  0 approve, 1 reject, 2 abstain
effect  →  CBE-uint(0) ++ CBE-bstr(charterHash) ++ CBE-bstr(exitAddress) ++
             rule(charterRule) ++ rule(payoutRule)
        |  CBE-uint(1) ++ CBE-uint(registrar) ++ CBE-uint(steward)
        |  CBE-uint(2) ++ CBE-uint(resource) ++ CBE-uint(recipient) ++
             CBE-amount(amount)
        |  CBE-uint(3) ++ terms
```

A charter hash is exactly 32 bytes and an exit address 20; anything else
is refused.  The bytes after the tag are also the form a room action
takes in a blob slot and in its fault-proof leaf, where `RoomFields.sol`
reads them.

`Action.depositWithFee` is ETH (resource 0) only.  `poolAmount` includes
`seedAmount`, the bridge-attested slice the L2 law credits to the AMM
reserve actor; the gas pool keeps the rest, which buys the recipient one
budget unit per whole gwei.  `Action.topUpActionBudget` moves
`units × 10^9` wei of L2 ETH from the signer to the gas pool and credits
`recipient`, who must either be the signer or have consented to it with
an `allowTopUpFrom` policy clause.  `Action.sellBudget` is the reverse: it
takes `units` from the signer's budget, which has to hold them on top of
what the action's slots cost, and moves `units × 10^9` wei of L2 ETH from
the gas pool to the signer.

`order` pays `amount` of ETH (0) or BOLD (1) into the swap round that runs
now, for at least `minOut` of the other; `settle` pays an account what its
order of a finished round gets, and its `out` has to be exactly that.
Anybody may sign a `settle`.  The bytes after the tag are also the form a
swap action takes in a blob slot.  In its fault-proof leaf the numbers are
big-endian and have no heads: `round(8) resource(8) amount(32) minOut(32)`
and `round(8) resource(8) account(8) out(32)`.

A deal is named by its payer's account and that account's number for it.
`text` and `file` are hashes of 32 bytes, and nothing on the ledger reads
what they are of.  `fallback` is the payee's part if nobody decides, `last`
the turn from which the deal ends without a case, and `minPay` the least that a
juror of the first jury gets for a ballot.  An `openDeal` holds the amount and the dearest
first jury in the court, whose account is 2.  A deal that a room pays for is
opened by enacting a proposal with effect 3, and its payer is the room's
treasury.  Every amount a deal action moves is one of its fields, and has to
be exactly what the rules give: the state only says whether the action
applies.  The bytes after the tag are also the form a deal action takes in a
blob slot and in its fault-proof leaf, where `DealSteps.sol` reads them.

A `ballot` names what L1 drew for the period that its jury is drawn by:
`random` is the lowest 8 bytes of `KnomosisInbox.drawOf(period)`.  An entry
of L1's list whose ballot names another number, a period without a draw or
one 48 or more periods before the entry's own holds no action.

The `Action.withdraw` `recipientL1` field is encoded as a
**lossless 20-byte CBE bytestring** (the big-endian byte form of
`EthAddress = Fin (2^160)`).  An earlier draft truncated to a
9-byte CBE uint, which let two distinct EthAddresses sharing low
64 bits collide on `signingInput`; the audit-2 fix preserves the
full 160-bit address in the signed payload.  See
`Bridge/AddressBook.lean:EthAddress.{toBytes,ofBytes}` for the
big-endian conversion and the `EthAddress.ofBytes_toBytes`
round-trip lemma.

### 5.2 Keys

`Action.replaceKey` is the only action that writes a key.  An account's
first one comes from the L1 address the account belongs to, which queues a
`replaceKey` in `KnomosisInbox`; a later one is signed with the key it
replaces, or queued too.  Nobody else can set, replace or disable it
(`Runtime.key_changes_only_by_owner`).

### 5.3 The `Event` constructors

Event tags run from 0 to 34.  Tags 5 to 7, 13 to 15, 18, 19 and 21 to 23 belonged to
deleted events and are permanent holes, refused by every decoder and
never reused.  Tags 16 and up are in §5.4:

```
Event.balanceChanged       := 0
Event.nonceAdvanced        := 1
Event.identityRegistered   := 2
Event.identityRevoked      := 3
Event.timeRecorded         := 4
-- 5 to 7 are RETIRED (the adjudicated dispute pipeline).
Event.rewardIssued         := 8  -- Phase-6 incentive amendment
Event.withdrawalRequested  := 9  -- Workstream C (bridge)
Event.depositCredited      := 10 -- Workstream C (bridge)
Event.localPolicyDeclared  := 11 -- Workstream LP (actor-scoped policies)
Event.localPolicyRevoked   := 12 -- Workstream LP (actor-scoped policies)
-- 13 to 15 are RETIRED (the fault-proof game events).
```

`Event.rewardIssued (resource, recipient, amount)` is emitted
by `actionEvents` for every `Action.reward _ _ _` (in addition
to the kernel-level `balanceChanged` event, which is delta-
filtered).  Indexers that subscribe to deployment-level reward
semantics filter on `rewardIssued`; indexers that observe
kernel-level balance deltas use `balanceChanged`.

### 5.4 Workstream-GP `Event` Inductive Extension

The unified-gas-pool workstream (§15E) and Workstream SB add:

```
Event.depositWithFeeCredited     := 16 -- GP §15E v1.0 (fee-split deposit)
Event.actionBudgetTopUp          := 17 -- GP §15E v1.0 (budget top-up)
-- 18 is RETIRED (a claim on the gas pool), and so is 19 (the second top-up
-- kind).
Event.budgetConsumed             := 20 -- GP.6.4 (per-action charge)
-- 21 (the excised L1-AMM mirror's ammSwapExecuted), 22 (a sweep of the
-- swap reserves) and 23 (a swap priced on its own) are RETIRED: permanent
-- holes the decoder refuses like a never-assigned tag.
Event.reserveSeeded              := 24 -- Workstream SB (deposit seed leg)
-- 25 to 30 record a governed room's actions (one Lean constructor, `room`).
roomOpened                       := 25
roleSet                          := 26
proposalOpened                   := 27
voteCast                         := 28
proposalCancelled                := 29
proposalEnacted                  := 30
Event.posterPaid                 := 31 -- what an action paid whoever posted it
Event.budgetSold                 := 32 -- budget turned back into L2 ETH
-- 33 and 34 record the swap actions (one Lean constructor, `swap`).
swapOrdered                      := 33
swapSettled                      := 34
-- 35 to 42 record the deal actions (one Lean constructor, `deal`).
poolOpened                       := 35
placeSet                         := 36
dealOpened                       := 37
dealAccepted                     := 38
offerFiled                       := 39
ballotCast                       := 40
dealAppealed                     := 41
dealClosed                       := 42
```

Field layouts (mirrored from `LegalKernel/Events/Types.lean`; amounts
ride a CBE amount head, every other field a CBE uint head):

| Tag | Constructor                  | Fields                                                                       |
|-----|------------------------------|------------------------------------------------------------------------------|
| 16  | `depositWithFeeCredited`     | `recipient, userAmount, poolAmount, units, depositId`                         |
| 17  | `actionBudgetTopUp`          | `recipient, signer, units, amount`                                           |
| 18  | RETIRED (`gasPoolClaim`)     | a permanent hole; never reuse                                                |
| 19  | RETIRED (`delegatedActionBudgetTopUp`) | a permanent hole; never reuse                                      |
| 20  | `budgetConsumed`             | `actor, amount`                                                              |
| 21  | RETIRED (`ammSwapExecuted`)  | the excised L1-AMM mirror's event — a permanent hole; never reuse            |
| 22  | RETIRED (`ammReservesReclaimed`) | a permanent hole; never reuse                                            |
| 23  | RETIRED (`reserveSwapExecuted`) | a permanent hole; never reuse                                             |
| 24  | `reserveSeeded`              | `resource, amount, reserveActor, depositId`                                  |
| 25 to 30 | the room events         | `signer`, then the fields of the action with tag + 1 (§5.1)                  |
| 31  | `posterPaid`                 | `poster, units`                                                              |
| 32  | `budgetSold`                 | `seller, units, amount`                                                      |
| 33, 34 | the swap events           | `signer`, then the fields of the action with the same tag (§5.1)             |
| 35 to 42 | the deal events         | `signer`, then the fields of the action with the same tag (§5.1)             |

`depositWithFeeCredited` (16) is emitted in addition to the
`balanceChanged` (0) events of a fee-split deposit.  `poolAmount` is what
the gas pool kept, without the seed (`reserveSeeded` carries that), and
`units` is the budget it bought `recipient`.  `actionBudgetTopUp` (17)
reports `units` bought for `recipient` with `amount` wei of `signer`'s
ETH.

`budgetConsumed` (20) says what a signed action paid for its slots, and
`posterPaid` (31) how much of that went to whoever posted it (§10.2.3).  An
action from the L1 inbox pays nothing and has neither.  `budgetSold` (32)
reports `units` of `seller`'s budget turned into `amount` wei of L2 ETH.  A
purchase is credited before the action is charged, and the events come in
that order; a sale's event comes before `budgetConsumed`.  Tags 16, 17, 20,
31 and 32 are the only ways a budget moves
(`Authority.budget_changes_only_by_grant_or_charge`), so an indexer that
applies them holds the kernel's budget exactly (§11A.4).

Tag 21 belonged to the bridge-attested L1-AMM swap mirror and was
RETIRED with the embedded L1 AMM: the decoders on every stack refuse
it like a never-assigned tag, and it must never be reused.  Views of what
is swapped ride `swapOrdered` (33) and `swapSettled` (34).

These tags change nothing in the frames of §11: every event starts with
the same 9-byte CBE tag head.

### 5.6 Workstream-LP `LocalPolicy` CBE Encoding

Workstream LP (actor-scoped policies) introduces a
`LocalPolicy` first-order data type that on-chain actors can
declare via `Action.declareLocalPolicy` (frozen index 15) to
constrain their *own* outgoing actions.  The `LocalPolicy`
encoding:

```
LocalPolicy := { clauses : List LocalPolicyClause }
LocalPolicy.encode lp  →  CBE-array of CBE-encode(clauses[i])
```

The `LocalPolicyClause` inductive has 4 frozen-index variants —
the three restrictive MVP clauses (LP §3.6) plus the GP.3.4
positive `allowTopUpFrom` clause (consulted against the
*recipient*'s policy by the delegated top-up's default-deny
consent gate, not against the signer's):

```
LocalPolicyClause.denyTags          := tag 0
LocalPolicyClause.requireRecipientIn := tag 1
LocalPolicyClause.capAmount         := tag 2
LocalPolicyClause.allowTopUpFrom    := tag 3   -- GP.3.4
```

Per-clause field encodings:

```
LocalPolicyClause.denyTags tags  →
  CBE-uint(0) ++ CBE-array(CBE-uint(t) for t in tags)

LocalPolicyClause.requireRecipientIn r allowed  →
  CBE-uint(1) ++ CBE-uint(r) ++ CBE-array(CBE-uint(a) for a in allowed)

LocalPolicyClause.capAmount r max  →
  CBE-uint(2) ++ CBE-uint(r) ++ CBE-amount(max)   -- 33-byte amount head

LocalPolicyClause.allowTopUpFrom delegates  →
  CBE-uint(3) ++ CBE-array(CBE-uint(d) for d in delegates)
```

The `ExtendedState.localPolicies` field is encoded as a sorted-
key CBE map of `(ActorId, encoded-policy-bytes)` pairs, mirroring
the `KeyRegistry` and `BridgeState.consumed` patterns.  The
post-LP `ExtendedState.encode` appends a 5th segment to the
existing 4-segment encoding (`base ++ nonces ++ registry ++
bridge ++ localPolicies`).  Pre-LP snapshots cannot be decoded
by the post-LP `ExtendedState.decode`; operators upgrade by
re-snapshotting under the post-LP build (see Workstream-LP plan
§4.5 / §12.4).

#### 5.6.1 Size limit (frozen)

```
MAX_POLICY_ENCODE_BYTES     := 1024
```

The limit is on the whole encoded policy, and is part of the on-wire
ABI contract.  A dispute opens the signer's stored policy on L1 for
every later action of that signer, so the limit keeps such a step
inside one transaction.  All three stacks refuse a larger policy:
`LocalPolicy.fieldsBounded` fails, so the runtime's width gate refuses
the declaration and `LocalPolicy.decode` returns
`DecodeError.invalidLength`; the L1 step verifier treats the
declaration as a no-op.  The lists inside a policy have no limits of
their own.  An allowlist of 64 addresses takes 612 bytes.  Loosening
the limit requires the §13.6 two-reviewer gate.

#### 5.6.2 Admissibility extension (LP.7)

The `Admissible` predicate gains a 5th top-level conjunct (the
6th condition in §8.2):

```
Admissible P es st  ↔  ... ∧ localPolicyPermits es st.signer st.action
```

where `localPolicyPermits` is:

```
localPolicyPermits es signer action  ↔
  isMetaPolicyAction action = true ∨
  (es.localPolicies.lookup signer).permits signer action
```

`isMetaPolicyAction` returns `true` for `declareLocalPolicy` and
`revokeLocalPolicy` only; this is the structural lockout-
prevention exemption.  Actors with no declared policy see no
admissibility narrowing (the `LocalPolicy.empty.permits` is
vacuously `True`).

#### 5.6.3 Future Solidity-port shape

The Solidity-side mirror of LP is documented in
`solidity/README.md`'s "Future: actor-scoped policies" section.
It will require:

  1. A CBE decoder in `solidity/src/lib/CBEDecode.sol` for the
     `LocalPolicy` and `LocalPolicyClause` types (mirroring the
     Lean codec line-for-line, with the same DoS bounds).
  2. An admissibility-check call in
     `KnomosisBridge.depositETH` / `depositERC20` that consults the
     depositor's L2 `localPolicies` lookup before crediting (a
     defensive layer; the L2 admissibility check already enforces
     this — the Solidity-side check is for fast L1 user feedback).
  3. Two new event-listener mappings for `LocalPolicyDeclared` /
     `LocalPolicyRevoked` in the indexer.

## 6. The `Snapshot` Encoding

```
Snapshot := [stateHash, encodedState, logIndex, seedHash]
```

Encoded as the concatenation of:

  1. **stateHash** (CBE bytestring, 32 bytes payload): the state
     root (`commitExtendedState`) of the encoded state.
  2. **encodedState** (CBE bytestring, variable length): the CBE
     encoding of the `ExtendedState`, length-prefixed as a
     bytestring (so a snapshot reader can skip past it without
     parsing).
  3. **logIndex** (CBE uint, 9 bytes).
  4. **seedHash** (CBE bytestring, 32 bytes payload after
     Audit-3.1).

Snapshots are written to a single file with no framing; readers
parse the entire file as one `Snapshot` record.

## 7. The Signed Message (§8.8.5)

What a user signs to act on the ledger is EIP-712 typed data, so a
browser wallet shows the action's fields and signs it with
`eth_signTypedData_v4`.  Each action kind has its own type:

```
message(action, signer, nonce, limits, deploymentId) :=
  0x19 0x01 ‖ keccak256(domain) ‖ keccak256(struct)

domain :=
  keccak256("EIP712Domain(string name,string version,bytes32 salt)") ‖
  keccak256("Knomosis") ‖ keccak256("1") ‖ keccak256(deploymentId)

struct :=
  keccak256(type of the action's kind) ‖
  one 32-byte word per member of that type
```

Numbers are 32-byte big-endian words, an address is left-padded, and a
`bytes` member is its keccak-256 hash.  The message is 66 bytes, and the
signature is over its keccak-256 hash, which is the digest EIP-712
defines.

| Kind | Type (every one ends with `,uint64 signer,uint64 nonce,uint64 maxCharge,uint64 lastTurn,bool relayOnly)`) |
|---|---|
| 0 | `Transfer(uint64 resource,uint64 sender,uint64 recipient,uint256 amount` |
| 1 | `Mint(uint64 resource,uint64 recipient,uint256 amount` |
| 2 | `Burn(uint64 resource,uint64 actor,uint256 amount` |
| 3 | `FreezeResource(uint64 resource` |
| 4 | `ReplaceKey(uint64 actor,bytes newKey` |
| 5 | `Reward(uint64 resource,uint64 recipient,uint256 amount` |
| 6 | `DistributeOthers(uint64 resource,uint64 excluded,uint256 amount` |
| 7 | `ProportionalDilute(uint64 resource,uint64 excluded,uint256 amount` |
| 13 | `Deposit(uint64 resource,uint64 recipient,uint256 amount,uint64 depositId` |
| 14 | `Withdraw(uint64 resource,uint64 sender,uint256 amount,address recipientL1,uint256 maxFee` |
| 15 | `DeclareLocalPolicy(bytes policy` (the policy's CBE bytes) |
| 16 | `RevokeLocalPolicy(` (its members are the ending alone) |
| 19 | `DepositWithFee(uint64 recipient,uint256 userAmount,uint256 poolAmount,uint64 depositId,uint256 seedAmount` |
| 20 | `TopUpActionBudget(uint64 recipient,uint64 units` |
| 26 | `OpenRoom(uint64 room,uint64 registrar,uint64 steward,bytes charterHash,address exitAddress,` *rules* |
| 27 | `SetRole(uint64 room,uint64 actor,bool member` |
| 28 | `ProposeCharter(`, `ProposeOfficers(`, `ProposePayout(` or `ProposeDeal(`, then `uint64 room,uint64 proposal,` *effect* |
| 29 | `CastVote(uint64 room,uint64 proposal,string choice` (`approve`, `reject` or `abstain`) |
| 30 | `CancelProposal(uint64 room,uint64 proposal` |
| 31 | `EnactCharter(`, `EnactOfficers(`, `EnactPayout(` or `EnactDeal(`, then as for 28 |
| 32 | `SellBudget(uint64 units` |
| 33 | `SwapOrder(uint64 round,uint64 fromResource,uint256 amount,uint256 minAmountOut` |
| 34 | `SwapSettle(uint64 round,uint64 fromResource,uint64 account,uint256 amountOut` |
| 35 | `OpenPool(uint64 pool,uint64 resource,uint256 largestDeal` |
| 36 | `SetPlace(uint64 pool,uint64 place,uint64 juror` |
| 37 | `OpenDeal(uint64 deal,` *terms* |
| 38 | `AcceptDeal(uint64 payer,uint64 deal` |
| 39 | `OfferSplit(uint64 payer,uint64 deal,uint256 payeeShare,bytes file,uint64 resource,uint256 deposit` |
| 40 | `CastBallot(uint64 payer,uint64 deal,uint64 pool,bool onAppeal,uint64 seat,uint64 place,uint64 period,uint64 random,string choice,uint64 resource,uint256 pay` (`payer` or `payee`) |
| 41 | `AppealRuling(uint64 payer,uint64 deal,uint64 resource,uint256 bond` |
| 42 | `CloseDeal(uint64 payer,uint64 deal,uint64 resource,uint64 payee,uint64 appellant,uint256 toPayer,uint256 toPayee,uint256 toAppellant` |

*rules* is `uint64 charterQuorumBps,uint64 charterThresholdBps,uint64
charterMinApprovals,uint64 charterWindow,uint64 charterDelay,uint64
charterGrace` and the same six
with `payout` for `charter`.  *effect* is `bytes charterHash,address
exitAddress,` *rules* for a charter, `uint64 registrar,uint64 steward` for
officers, `uint64 resource,uint64 recipient,uint256 amount` for a
payout, and *terms* for a deal.  *terms* is `bytes agreement,uint64
resource,uint64 payer,uint64 agent,uint64 payee,uint64 pool,uint256
amount,uint256 fallbackShare,uint64 contestBefore,uint256 minJurorPay`.

The last three members are the signer's limits:

| Member | The action does nothing |
|---|---|
| `maxCharge` | if it would cost more budget units than this, all its slots together (§10.2.3) |
| `lastTurn` | after this turn |
| `relayOnly` | in the posting of a turn's holder, if true |

An action that does nothing for its limits costs nothing and leaves its nonce
free.  `GET /v1/limits` of the gateway proposes the first two.

The domain has no `chainId`.  A wallet refuses typed data whose
`chainId` is not the network it is on, and the ledger is not a network a
wallet can be on.  The salt does that work: the deployment id already
commits to the L1 chain and the bridge's address, so a signature for one
deployment is good in no other.

Lean's `Authority.signingInput` (`LegalKernel/Authority/TypedAction.lean`)
is the byte authority.  `signingInputWith_injective` proves that one
message names one action, signer, nonce, set of limits and deployment.  The corpus
`signing_input.json` holds the Rust and Solidity encoders to it, and
compares it with Foundry's own EIP-712.

The admission gate passes the 66 bytes to `Verify`; the adaptor hashes
them.

### 7.1 The production signature convention (ECDSA secp256k1, v2)

One convention across every stack — the L2 signer, the admission
gate, the batch actions-root leaf and L1 adjudication:

```
digest := keccak256(message(action, signer, nonce, deploymentId))
sig    := (r ‖ s ‖ v)          -- 65 bytes: 32 + 32 + 1
```

  * `(r, s)` is low-s (EIP-2 / BIP-62); the signer normalises and
    the verifier rejects high-s.
  * `v ∈ {27, 28}` is the Ethereum recovery byte (`27 + recovery
    id`).  It is VALIDATED, not decorative: the off-chain adaptor
    (`knomosis-verify-secp256k1`'s `verify_signed_message`, the
    production semantics of the Lean `Verify` opaque) verifies by
    RECOVERY — `recover(digest, r, s, v)` must equal the presented
    33-byte SEC1-compressed key — so a signature whose `v` names
    the wrong candidate point is refused off-chain exactly as L1
    `ecrecover` would refuse it when the slot is run.  A signer whose low-s normalisation negates `s` flips the
    recovery parity in lockstep (`knomosis-action`'s
    `ActionKey::sign_keccak256`).
  * The adaptor hashes the message's bytes ITSELF (no
    length-based raw-vs-prehash branching), so the Lean conjunct
    composes with the signer with no convention seam.  (The v1
    adaptor demanded a 32-byte pre-hashed message and a 64-byte
    `(r ‖ s)` — shapes the admission conjunct never produces — so
    a production-linked deployment rejected every signed action;
    the v2 identifier `ecdsa-secp256k1-low-s/EVM-compatible/v2`
    marks the corrected contract.)

## 8. The Runtime CLI (`knomosis`) ABI

The `knomosis` binary multiplexes eleven subcommands plus a `help`
alias.  The canonical list is the binary's own `knomosis help` output
(`Main.lean`, `cmdHelp`); this section must stay in sync with it:

```
knomosis [GLOBAL_FLAGS] info
knomosis hash-check
      (deployment gate: exit 0 iff a production-grade hash
       is linked; exit 1 on the FNV-1a-64 fallback — F-1)
knomosis verify-check
      (deployment gate: exit 0 iff a production-grade
       signature verifier is linked; exit 1 on the
       Lean-opaque fallback — F-2)
knomosis [GLOBAL_FLAGS] serve                   LOG
knomosis [GLOBAL_FLAGS] replay                  LOG
knomosis [GLOBAL_FLAGS] bootstrap               LOG
knomosis [GLOBAL_FLAGS] snapshot                LOG SNAP_PATH
knomosis [GLOBAL_FLAGS] replay-up-to            LOG POSITION
knomosis [GLOBAL_FLAGS] policy-table
knomosis [GLOBAL_FLAGS] genesis-root
knomosis help
```

Global flags (recognised anywhere in the argument list and stripped
before subcommand dispatch):

  * `--allow-fallback-hash`  — suppress the WARN-on-startup line
                               emitted when the binary is running
                               with the Lean fallback hash
                               (FNV-1a-64 padded to 32 bytes).
                               Use only for explicit test runs.
  * `--deployment-id <hex>`  — AR.2.6 / M-1.  The deployment's
                               32-byte content identifier (the
                               production-hash digest of the
                               deployment's genesis state).
                               Threaded into every `signInput`
                               computation as the
                               cross-deployment-replay-protection
                               domain prefix.  Absent → `knomosis`
                               emits a stderr warning and uses
                               the empty sentinel
                               (`ByteArray.empty`) for back-compat
                               with single-deployment dev mode;
                               `knomosis-replay` REFUSES to start
                               without this flag (see §9).

Every deployment runs one genesis and one policy table, but for the keys
that exist from the start:

  * `--genesis-key <ACTOR:PUBKEYHEX>` (repeatable) — register ACTOR's
        33-byte SEC1-compressed secp256k1 key in the genesis key
        registry.  Every other account sets its key through
        `KnomosisInbox`.  A malformed entry, a repeated actor or actor 0,
        the bridge, which has no key, exits 2.  Persisted to the
        `<LOG>.genesiskeys` sidecar: a later command on the log repeats the
        same keys or none, and then reads them back from there.  Other keys
        than the sidecar's exit 2.
        `knomosis-host --genesis-key` forwards the entries.

Argument semantics:

  * `LOG`        — path to the append-only log file.
  * `SNAP_PATH`  — path to write or read the `Snapshot` encoding.
  * `ID`         — a `WithdrawalId` (Nat) to look up in the
                   snapshot's `bridge.pending` map (Workstream D.2).
  * `POSITION`   — a position in L1's list (Nat) for `replay-up-to`.

Exit codes:

  * `0` — success.
  * `1` — runtime error (bootstrap failed, parse error, replay
          failed, snapshot load/decode error, etc.).
  * `2` — argument error: an unrecognised subcommand, a malformed
          global flag, genesis keys other than the log's, or a
          non-Nat positional argument (`ID`, `POSITION`).

Output format (stdout):

  * `knomosis info` — five lines (Audit-3.1): name, build tag, a
    one-line status descriptor, `hash: <implementation-identifier>`,
    `hash-grade: <production|fallback>`.
  * `knomosis replay-up-to` — replays the log entries before
    `POSITION` and prints the state root
    (`FaultProof.commitExtendedState`, 64 hex chars) they reach, which is
    the `postStateHash` of the last of them.
  * `knomosis genesis-root` — the state root before the first action
    under the given genesis flags, as `0x` and 64 hex chars: the claim
    chain's `KNOMOSIS_GENESIS_STATE_COMMIT`.  Exit 1 on the fallback
    hash unless `--allow-fallback-hash` is given.
  * `knomosis policy-table` — the policy table's canonical encoding
    (`encoding 0x…`) and its hash (`hash 0x…`): the deployment's
    `KNOMOSIS_POLICY_TABLE`.  Exit 1 on the fallback hash, as for
    `genesis-root`.
  * `knomosis serve` — the framed protocol of §8.2.
  * `knomosis replay` — one line `parsed N entries`, then either
    `final state root: <hex>` on success or `replay failed:
    <repr>` on stderr with exit 1.
  * `knomosis bootstrap` — diagnostic block including log index,
    prev hash, state root; optionally a `warning: truncated
    partial tail` line on stderr when the log was torn.
  * `knomosis snapshot` — diagnostic block including state root, log
    index, and confirmation of the snapshot file write.

### 8.2 The kernel process (`knomosis serve`)

`knomosis serve LOG` replays `LOG` once, keeps the state in
memory and answers requests until stdin closes, so the cost of an action
does not grow with the log (`LegalKernel/Runtime/Serve.lean`; the Rust
client is `runtime/knomosis-kernel-process`).

**Frames.**  Both directions carry frames: a 4-byte big-endian length,
then that many bytes.  The process first sends one **ready** frame:
status `0`, the number of log entries and the sequence number of the last
of them (§11.1; 0 if there is none; both u64 BE).  Each request
then gets exactly one reply, in order.  Diagnostics go to stderr, which
the client must drain.

| Request byte | Body (integers are u64 BE) | Answer on success |
|---|---|---|
| `0` submit | CBE `SignedAction` | the sequence number of the action's entry, in decimal; it is on disk |
| `1` state root | `POSITION` | the output of `replay-up-to` |
| `2` follow | a turn (u64), a slot and a lease (u32 each), the posting's number of slots (u32), its poster's account, base fee and blob base fee (u64 each), then what L1 drew: how many draws (u32, at most 32), and each period with its number (u64 each), then the turn's list before that slot | the turn to send next, the first turn that is not settled and the number of log entries, in decimal |
| `3` posting | a turn (u64), the first slot its holder posts in (u32) and how many slots from there to leave out (u32) | what the holder's blobs hold behind those: 4 field elements of 32 bytes for each slot, in hex, to the end of the last action |
| `4` settle | a turn (u64) | the same as `follow` |
| `5` events | a position (u64); or a number of entries (u64) and the hash of the last of them (32 bytes) | the events of the next entries, at most 64 of them |
| `9` relay | a turn, how many turns the batch waits for its place, the relayer's account, base fee and blob base fee (u64 each), then signed actions, each a length (u32) and CBE | the numbers of the actions to relay, counted from 0 in the order of the request, then the field elements of their slots in hex, with spaces between |
| `11` roots | a turn (u64) that has been followed | the state root before the turn and the ones after each of its 818 segments, in hex as a claim has them (§15), with spaces between |
| `12` steps | as `follow`, for a whole turn that has been followed, with a segment's number in the place of the lease | the deployment's policy table in hex, then a line for each action of the segment whose cells L1 asks for: its slot in the turn, a space, and its ABI-encoded `KnomosisRefuter.Step` (§15) in hex |
| `13` confirmed | how many periods L1 has settled (u64) | the same as `follow` |
| `14` withdrawal | a withdrawal's number (u64) | the call of `withdrawWithProof` (§13.3) that has L1 pay it, in hex |
| `15` made | a withdrawal's number (u64) | the withdrawals from that one on whose turns are settled, at most 256: each the six words of the bridge's `PendingWithdrawal` (§13.3), in hex |
| `16` owed | an account (u64, 0 for none), how many payments to leave out (u64), the account's owner (20 bytes), then deposits, each a turn (u64), its slot there (u64), and the action, a length (u32) and its bytes in the short form | the root of the last settled state in hex, then a line for each of the next 32 payments of the exit (§13.4), or none if there are no more; those for deposits come last: `balance`, `budget`, `order`, `deal` or `deposit`, the resource, the amount, and the bridge's whole call in hex, with spaces between |
| `17` outlook | CBE `SignedAction`, whose signature may be 65 zero bytes | whether it would run now, as JSON (below) |

A reply is one status byte, then UTF-8 text: `0` success, `1` refused,
`2` malformed request, `3` not now: no action can be placed, or the events
asked for are still being worked out.  A refused submission's text is
`NonceSpent`, `InsufficientBudget`, `PastLimits` (§10.2.2), `FalseDraw` (§5.1) or `NotAdmissible`, or, with
status `3`, `NoTurnOpen`, `TurnFull` or `RelayOnly`.  A request frame longer
than 512 KiB ends the process with exit 1.

**Whether an action would run.**  `outlook` runs nothing and logs nothing
(`LegalKernel/Runtime/Question.lean`).  Its answer is
`{"runs", "turn", "charge", "conditions"}`: whether every condition holds, the
open turn, and what the action would be charged, in budget units.  A condition is `{"name", "text", "holds", "values", "change"}`: the name of
one check of the ledger, its sentence in English, whether it holds, the values
that it compares, each `{"label", "value"}` with a decimal string or `null` for
something that never happened, and the values with which it would hold, empty if
it does or if no single value does it.  `question_right` proves that `runs`, for
an action whose signature is good, says what running it then does.  While no turn is open to the action, the reply is that of a submission: status
`3` with `NoTurnOpen` or `TurnFull`.  An action that has to be relayed needs no
open turn, and is answered as if a relayer had sent it.  Of a kind that the
ledger does not take, the only condition given is `takesIt`.  The signature is not
judged, so whoever is about to sign can ask first, with 65 zero bytes in its
place.

**Following L1.**  `follow` gives the process everything L1 has of a turn
before a slot (`LegalKernel/Runtime/Follow.lean`).  When a turn opens that
is the inbox's entries, and the slot is the first one a holder can post in.
Behind them comes what the turn's holder has promised (§11B), and the slot
is the one after that.  When the turn is posted or has closed, it is the
whole turn.  The list is a sequence of parts, in the order of their slots:

| Part | Bytes |
|---|---|
| posted slots | `0`, the first slot (u64), their number (u32), 4 field elements of 32 bytes each |
| an inbox entry | `1`, its slot (u64), its account (u64), a length (u32), the action in its short form |
| a relayed batch | `2`, its first slot (u64), the number of slots that its actions fill (u32), its relayer's account, base fee and blob base fee (u64 each), the fee for its place in wei (u128), 4 field elements of 32 bytes for each slot |

The first slot of a run of posted slots is the first of a blob, and the
blobs follow each other from there.  An element that is not in the range of
a slot's elements makes its slot empty, as it does for the refuter on L1.

The posting's slots, poster and fees fix what a slot costs in it
(§10.2.3).  Before the turn is posted the number of slots is 0: the process
then takes every action to be the last one of the posting, and the client
gives the account of whoever has the turn and the fees of the block that
opened it.  When L1 has the posting, the turn runs again at the real price.

A deposit is an entry of account 0.  An entry whose bytes are not one
action does nothing.  Where the log says something else than the list, it
is cut there, the rest of the list runs, and what the log held after that
slot runs again behind it, as far as the ledger still accepts it.  Saying
the same again only renews the lease.

Turns are followed in order.  The answer names the turn the process wants
next, and a turn past that one does nothing, so a client starts with any
turn and goes where the answers send it.  After a restart the process wants
the turn of its last entry again.

The draws are those that a ballot of the turn may name: of the turn's period
and the 31 before it, where L1 made one, each with its lowest 8 bytes.  A
ballot that names another number does nothing, whichever part of the list it is
in, and one that is submitted is refused.

**Settling.**  `settle` says that L1 has finalised what it has of every turn
before this one.  The process then keeps its entries of those turns for good:
following one of them does nothing.  It settles no turn that it has not
followed, and `settle 0` only asks where the log stands.  `<LOG>.settled`
keeps the turn, with the deployment and the hash of the last entry before it;
a file that does not fit the log is reported and ignored.

**Judging claims.**  `roots` is what a true claim says of a turn, straight
from the log.  `steps` is what the refuter on L1 has to see of the state to
run a segment (`LegalKernel/Runtime/Disputed.lean`).  The log does not hold
the actions that the ledger refused, which L1 runs all the same, so the
request brings the turn's list.  Both are refused for a turn that has not
been followed.  Neither changes the log.  `knomosis-l1`'s `refutation.rs`
puts the rest of the witness together, from what L1 has, and its
`watcher.rs` sends it.

For `steps` the process keeps the state after every 256 entries.
`confirmed` says how many periods L1 has settled.  The process then keeps
the state after the last of them, for the withdrawals, and drops the states
that only the turns before needed.  A question about one of those turns is
still answered, by running the log again from its start.

**Withdrawals.**  `withdrawal` is refused while the state after the last
settled period does not have the withdrawal.  Otherwise the answer is the
whole call, with the period, the record and the proof
(`LegalKernel/Runtime/Withdrawal.lean`), and anybody may send it.  `made`
tells whoever buys withdrawals (§13.3) which ones L1 cannot take back.

**Submitted actions** take the slots after the last one, in the newest
turn followed.  An action goes behind the turn's entries, so none is
taken before they are known: the lease is the number of seconds for which
actions may still go into that turn, and past it the process answers
`NoTurnOpen` until the client follows a turn again.  An action whose signer
wants it relayed is not taken at all, and the answer is `RelayOnly`.

An action takes slots of one blob.  Where it does not fit into what is left
of a blob, it starts the next one.

**Relaying.**  `relay` says which of some signed actions can share a batch
(`LegalKernel/Runtime/Relay.lean`).  All those it picks run, one behind the
other, on the state after the newest entry, at the price that they have
together, and they fit one blob.  Bytes that are no action are never picked.

**Posting.**  `posting` gives what the holder of a turn posts, as far as it
is known (`LegalKernel/Runtime/Posting.lean`).  When the next turn has been
followed, nothing more goes into the one before.  Whoever reads those blobs runs what
the log ran (`postedSlots_run`).  A blob is 1,024 slots.

**Events.**  A log entry records an action and not what came of it, so the
events are read off the states before and after it
(`LegalKernel/Runtime/EventStream.lean`).  A reader either names a position,
and gets the entries from there on, or from the first one that is not final
if that comes before; or it says how many entries it has read and the hash of
the last, and gets what follows.  If the log has another entry there, because
it now follows another list of L1's, the answer starts at the first entry
that is not final.  Its first line is

```text
<entries before the answer> <first position that is not final> <hash of the last entry before the answer>
```

and each entry adds a line: its position, its hash, and its events, each the
hex of its CBE bytes, with commas between them.  The process keeps the states
of its last 4 readers.  One that starts far from any state gets status `3`
until the process has replayed the log up to there, a piece with each request.

**The log.**  The process holds an exclusive lock on the log; a second one
refuses to start.  Every 256 entries it keeps
the state, so a query about an old position replays at most 255 entries,
and writes `<LOG>.snapshot`.  A restart loads the snapshot and replays
the entries after it, at least one, which checks that the snapshot
belongs to this log and configuration; an unusable snapshot is reported
and the log is replayed from genesis.  `<LOG>.confirmed` is the same for
the state kept nearest before the end of the last settled period, so that a
restart does not replay the log for the withdrawals.

## 9. The Audit CLI (`knomosis-replay`) ABI

The `knomosis-replay` audit binary (`Replay.lean` /
`LegalKernel/Runtime/ReplayCli.lean`) re-executes a log against the
genesis (or a snapshot's) starting state and prints the final state
hash:

```
knomosis-replay [--allow-fallback-hash] --deployment-id <hex>
                [--require-attestation <pk-hex>] LOG [SNAPSHOT]
```

Global flags (Audit-3.1 + AR.2.6 + AR.3.2):

  * `--allow-fallback-hash`  — required to run with the Lean
                               fallback hash.  Without it,
                               `knomosis-replay` exits non-zero with
                               `FALLBACK_HASH_NOT_PERMITTED`
                               (the auditor's reproduction
                               guarantee is meaningless under a
                               non-cryptographic hash).
  * `--deployment-id <hex>`  — AR.2.6 / M-1: REQUIRED.
                               `knomosis-replay` exits non-zero with
                               `DEPLOYMENT_ID_MISSING` if absent
                               (the audit binary's
                               cross-deployment-replay-rejection
                               guarantee is meaningless under the
                               empty default; production replay
                               must supply the deployment's
                               canonical identifier explicitly).
  * `--require-attestation <pk-hex>` — AR.3.2: require `SNAPSHOT`
                               to be an attested-snapshot envelope
                               signed by the attestor holding the
                               public key `<pk-hex>` over
                               `(snapshot, deploymentId)`.  Under
                               the flag a bare `Snapshot` frame is
                               REJECTED outright
                               (`ATTESTATION_DECODE_ERROR`): the
                               bare frame's own hash check merely
                               re-derives the hash from the
                               supplied state, so an adversarial
                               supplier passes it trivially — the
                               envelope is the point.

Output format (one or two lines):

  * `OK <64-hex-chars> via=<implementation-identifier>` on a clean
    replay (Audit-3.1 fixed 32-byte width × 2 hex chars per byte =
    64 hex chars).  `via=fnv1a64-padded-32` for the Lean fallback;
    for a production adaptor `via=` reports that adaptor's own
    identifier — e.g. `blake3-256` (the Genesis Plan §8.8.4 target),
    or `keccak256/EVM-compatible/v1` under the keccak-linked
    cross-stack build (`KNOMOSIS_HASH_BACKEND=keccak256`).
  * `CONFIG_ERROR <msg>` (exit 1) when the genesis-key sidecar
    `<LOG>.genesiskeys` fails to load or parse.  `knomosis-replay`
    takes no config flags and reads the genesis keys from there, so a
    corrupt sidecar fails loudly rather than auditing under the wrong
    keys.
  * `FALLBACK_HASH_NOT_PERMITTED` (Audit-3.1) on the fallback hash
    without `--allow-fallback-hash`.
  * `DEPLOYMENT_ID_MISSING` (AR.2.6) when `--deployment-id <hex>`
    is absent from the argument list.  Emitted before any other
    diagnostic; `knomosis-replay` refuses to proceed without an
    explicit deploymentId.
  * `REPLAY_ERROR <repr>` on a replay-time failure.
  * `SNAPSHOT_ERROR <repr>` when a requested snapshot fails to
    restore (decoded but `stateHash` did not match the recomputed
    root, etc.).
  * `SNAPSHOT_DECODE_ERROR <repr>` when the snapshot bytes don't
    parse (corrupt / truncated / wrong type / missing file).
  * `SNAPSHOT_INDEX_OVERRUN snap_index=N log_entries=M` when the
    snapshot's `logIndex` exceeds the log file's entry count
    (deployment-level inconsistency: snapshot taken at a point
    the log no longer covers).
  * `LOG_CORRUPT offset=<byte> <repr>` (exit 1) when a frame that is
    not a torn append is bad (§2.4).
  * `LOG_TRUNCATED entries=<count>` (info line, written before
    the success / error line) when the log file had a partial
    tail; replay still proceeds against the recovered prefix.
  * `FLAG_ERROR` (exit 1) on a malformed or unrecognised flag.
  * `USAGE_ERROR` (exit 1) on a wrong positional-argument count.
  * `ATTESTATION_INVALID` (exit 1) under `--require-attestation`
    when the envelope's signature does not verify against the
    supplied attestor key.
  * `ATTESTATION_DECODE_ERROR <repr>` (exit 1) under
    `--require-attestation` when the snapshot file is not an
    attested-snapshot envelope (a bare `Snapshot` frame lands
    here).
  * `ATTESTATION_DEPLOYMENT_MISMATCH` (exit 1) when the envelope
    is validly signed but for a DIFFERENT deployment id — exactly
    the cross-deployment replay the `--deployment-id` gate exists
    to refuse.

**Snapshot+log semantics (Genesis Plan §13.2).**  When a snapshot
is provided, the LOG file is the *full* log (not pre-sliced).
`knomosis-replay` slices the log to entries `[snap.logIndex..)` to
apply "only subsequent log entries".  The tool refuses to produce
an `OK` line if the snapshot fails to restore or if the
`logIndex` is inconsistent with the log file.

**Security contract.**  The tool refuses to print an `OK <hash>`
line when a requested snapshot fails to restore.  Earlier drafts
silently fell back to the empty genesis state, producing a
hash-of-empty-state line that masked the snapshot failure.  The
current implementation exits 1 without proceeding to replay if the
snapshot was requested but cannot be recovered.

Exit codes: `0` on `OK`, `1` on any failure (snapshot or replay).

## 10. Network ABI (Workstream RH-C)

The Rust network adaptor (`runtime/knomosis-host/`, RH-C) exposes a
TCP / Unix-socket service that accepts CBE-framed `SignedAction`
requests and forwards them to a configured `Kernel` implementation.
The wire format below is the canonical contract between
`knomosis-host` and any client that submits actions to it
(the gateway, `knomosis-bench`, deployment-supplied sequencers, etc.).

### 10.1 Wire-frame layout

**Request:**

```text
offset  size  field
------  ----  -------------------------------------------------
    0    4    payload length N (big-endian u32; 1 ≤ N ≤ 2,048)
    4    N    payload (CBE-encoded SignedAction; cross-reference §3)
```

**Response:**

```text
offset  size  field
------  ----  -------------------------------------------------
    0    1    verdict byte (see §10.2)
    1    4    reason length M (big-endian u32; 0 ≤ M)
    5    M    UTF-8 reason payload (may be empty); for `Ok`, the sequence
              number of the action's entry (§11.1), in decimal
```

Two length-prefix conventions: the request uses a 4-byte BE u32
followed by exactly N payload bytes; the response uses a 1-byte
verdict followed by a 4-byte BE u32 reason length and then M
reason bytes.  Symmetric framing in both directions keeps the
protocol self-delimiting and parser-friendly.

The host does **not** parse the CBE payload — every admissibility
decision happens inside the kernel implementation.  The host's
only frame-level invariant is "length matches".

A request longer than `MAX_SIGNED_ACTION_BYTES` (2,048) is refused on
its declared length, before anything is allocated.  The limit is the
protocol's, not the operator's: Lean proves that every action admission
accepts, with its 65-byte signature, encodes to no more than that
(`Encoding.signedAction_encode_length_le`), and that a longer one is a
no-op (`Runtime.runtimeFold_skips_oversized`).

The layout above is the **v1** (legacy) framing and remains the default.
Since the FQ Rung-1 amendment (`PROTOCOL_VERSION == 2`) a client may
optionally opt into a per-frame **signer hint** by opening the connection
with a 4-byte magic preamble; this is an additive superset (v1 clients are
unaffected and keep working) specified in §10.4.2.

### 10.2 Verdict byte table

| Byte | Variant         | Semantics                                                       |
|------|-----------------|-----------------------------------------------------------------|
| `0`  | `Ok`            | Kernel admitted the action; L2 state advanced.                  |
| `1`  | `NotAdmissible` | Kernel rejected the action (precondition false, policy denied). |
| `2`  | `ParseError`    | Host or kernel could not decode the CBE bytes.                  |
| `3`  | `Busy`          | Host's worker queue full, or no turn open (§8.2); client should retry with backoff. |

### 10.2.1 What `Verdict::Ok` says

This node has run the action and has given it a place in its log.  L1 may
still have something else for that turn: an earlier inbox entry, or a turn
that was never posted.  The action then moves behind what L1 has, if it still
applies there.  It is final when L1 has its turn for good, 13 to 25 minutes
later (`docs/planning/node_design.md` §5).  The event stream shows an action
at once and says when it is final (§11).

The answer names the entry's sequence number.  Once the final mark has passed
it, the action is among the final entries up to there, or it has moved behind
them, or the ledger does not have it any more.

A client that lost an answer sends the same bytes again.  If the ledger has
the action, the answer is `NotAdmissible` with the reason `NonceSpent`, which
says only that some action spent the nonce: the final entry with that nonce
says which.  With any other reason the action is not in the log.

### 10.2.2 Reasons to pay or to sign again (Workstream GP.6.2 / OQ-GP-3)

The per-actor budget admission gate (Workstream GP) rejects an
action whose signer cannot pay for its slots.  Per the OQ-GP-3
wire-format-stability decision, this rejection does NOT add a new
verdict byte: it FOLDS under the existing `NotAdmissible` (`1`)
verdict, carrying the canonical reason string

```text
    InsufficientBudget
```

in the response's UTF-8 reason field (§10.1).  An action that would cost
more than its signer agreed to, or that comes after its last turn (§7),
gets the reason `PastLimits` in the same way: signed again with other
limits it may run.  A client distinguishes these from any other
`NotAdmissible` purely by the reason string; the verdict byte is
unchanged, so `PROTOCOL_VERSION` is unchanged and pre-GP clients keep
working.

The reason string is emitted by the Lean kernel reached through
`PersistentKernel`, the only budget gate (`apply_bridge_admissible_with_budget`).  The gate chain opens with the
width gate (`Authority.widthGate`), which refuses an action whose
fields, credited budget or withdrawal id would overflow the
fixed-width heads the state root commits to.  Its `none` outcome surfaces as
`ProcessError.budgetRejected` (`LegalKernel/Runtime/Loop.lean`),
and that of the limits gate (`Authority.limitsGate`) as
`ProcessError.pastLimits`; `knomosis serve` answers each as a refusal with
its text (§8.2) and the host passes it on unchanged.  Base-admissibility failures
(`ProcessError.notAdmissible`) carry the reason `NotAdmissible`.

The host keeps no budget ledger of its own and re-implements no part
of the gate: the in-memory `MockKernel` enforces no budget.  The
end-to-end test of this path drives a secp256k1-linked `knomosis`
binary with a key and a budget that came from L1's inbox
(`runtime/knomosis-l1/tests/production_kernel.rs`, run by
`scripts/e2e.sh`).

### 10.2.3 What an action pays

A posting has one price a slot, which L1's record of it fixes
(`LegalKernel/Runtime/SlotPrice.lean`, `solidity/src/lib/SlotPrice.sol`;
`docs/planning/slot_price_design.md`).  For a posting of `n` slots in `b`
blobs, in a block with these fees in wei:

```text
cost  = 80000 * baseFee + b * 131072 * blobBaseFee
price = max(1, ceil(11 * cost / (10 * n * 10^9)))    budget units
pay   = floor(11 * cost / (10 * n * 10^9))           budget units
```

An action that runs and fills `k` slots takes `k * price` units from its
signer's budget and gives `k * pay` of them to the poster's.  `k * price` is
what the signer's `maxCharge` limits.  An action that does not run pays
nothing.  Queued actions and deposits were paid for on L1.

The slots of a relayed batch are priced in the same way, by the batch's own
record: `b` is 1, the poster is whoever relayed it, the gas is 110000 in
place of 80000, and the fee that the inbox took for its place is added to
`cost`.

A budget unit is 1 gwei of ETH in the gas pool, which holds one for every
unit there is (`pool_covers_unspent_budget`).  `topUpActionBudget` buys
units and `sellBudget` turns them back.

### 10.3 Transport

  * **Plain TCP.**  `--listen <ADDR>` (e.g. `127.0.0.1:7654`).
    Default address `127.0.0.1:7654` (loopback) so a
    misconfigured deployment cannot accidentally expose the
    daemon to the public internet.
  * **TLS-on-TCP.**  `--tls-listen <ADDR>` plus `--tls-cert
    <PATH>` and `--tls-key <PATH>` (both PEM-encoded).  TLS 1.3
    is the default minimum protocol version; `rustls` (with the
    `ring` cryptographic backend) terminates TLS at the TCP
    boundary.
  * **Unix domain socket.**  `--unix-socket <PATH>`.  Socket
    file created with mode `0600` (owner read/write only).
    Filesystem permissions are the only authentication boundary;
    a client at the same UID needs no network listener.

`knomosis-host` has one more socket, `--l1-socket <PATH>`, also of mode
`0600`.  It carries the requests of §8.2 and their replies between `knomosis-l1`
and the kernel process, all but `submit`, `state root` and `events`, past the
submission queue, and
what `knomosis-l1` tells the host itself (§11B).  `--peer-listen <ADDR>` opens a
listener for the other sequencers' nodes (§11B).

Multiple transports may be configured simultaneously; the daemon
runs one acceptor thread per transport and shares a single
worker queue across them.

Five further flags complete the daemon's CLI surface
(`runtime/knomosis-host/src/config.rs`):

  * `--connection-timeout <SECONDS>` — both the per-connection
    socket read/write timeout AND the end-to-end per-request
    frame-read deadline (the slow-loris bound; default 10 s).  The
    two compose: the socket timeout bounds each individual read,
    the deadline bounds the whole request, so a trickling client
    that keeps resetting the socket timer is still cut off.
  * `--mock` — serve the in-memory `MockKernel` (tests / demos).
    Mutually exclusive with `--knomosis-binary`.
  * `--knomosis-binary <PATH>` + `--knomosis-log <PATH>` — serve
    the `PersistentKernel`: one `knomosis serve` process of the
    binary at `<PATH>`, holding the log's state (§8.2; both flags are
    required together).  Before serving, the host runs the binary's
    `hash-check` and `verify-check` deploy gates and exits non-zero
    if either fails, so a binary built on the fallback hash or the
    reject-all verifier never serves a deployment.
  * `--insecure-allow-fallback-crypto` — skip that start-up check and
    pass `--allow-fallback-hash` to the kernel (tests and local
    development only).

### 10.4 Backpressure

`knomosis-host` maintains a bounded mpsc queue of pending requests
(default depth 256, configurable via `--max-queue-depth <N>`).
When the queue is full, the listener thread returns the new
`Busy = 3` verdict **immediately**, without blocking and without
spawning additional work.  Memory usage is bounded by
`max_queue_depth × 2,048` bytes.

A second DoS defence caps the **number of simultaneously active
connection handler threads** (default 1024, configurable via
`--max-concurrent-connections <N>`).  When the cap is reached,
new TCP connections receive `Busy` immediately and are closed;
new Unix connections receive `Busy` and are closed; new TLS
connections are closed without a TLS handshake (since writing
a plaintext byte to a TLS-expecting client is meaningless).
This bound complements the queue depth bound — without it, an
attacker opening 100 000 simultaneous TCP connections could
exhaust the host's thread + FD budget even though the queue
itself stays small.

The recommended client policy on `Busy`:

  1. Sleep with exponential backoff (e.g. 100 ms × 2^n, capped
     at 5 s).
  2. Re-submit the same `SignedAction` bytes.  The action's
     idempotency follows from the kernel's nonce gate
     (`expectsNonce_strict_mono`, `nonce_never_reused`) — duplicate
     submissions of the same `(signer, nonce)` pair after a
     successful prior admission are rejected as
     `NotAdmissible`, not silently accepted.

#### 10.4.1 Optional fair scheduling (Workstream GP.8 / FQ — Rung 0)

By default the worker drains the bounded queue strictly FIFO.  Under
`--scheduler drr` it instead runs a work-conserving
**Deficit-Round-Robin** scheduler keyed by the connection id, so that
under contention for the single serial worker no one connection can
monopolise it (a flooding connection delays only itself; an honest
connection keeps its share and its enqueue capacity).  The DRR caps
are `--per-flow-cap <N>` (per-connection backlog, default 64),
`--max-flows <N>` (distinct active connections, default 4096), and the
existing `--max-queue-depth <N>` (reused as the global cap).

**Rung 0 introduces NO wire-format change.**  It is host-internal: the
request/response layout (§10.1), the verdict byte table (§10.2), and
the default v1 framing are all unchanged, so no client needs any
modification.  (`PROTOCOL_VERSION` is `2` since the Rung-1 amendment,
but the bump belongs to Rung 1's opt-in signer-hint preamble —
§10.1, §10.4.2 — not to the scheduler.)  The scheduler choice CAN, however, change observable
*behaviour*: under `--scheduler drr` a request may be served in a
different order than FIFO, and a new connection may receive `Busy` (the
`--max-flows` / `--per-flow-cap` caps) where FIFO — bounded only by the
shared `--max-queue-depth` — would still enqueue it.  What the scheduler
never changes is **admissibility**: for any action the kernel admits, the
`Ok` / `NotAdmissible` verdict is identical on both paths.  The connection
id is a classification hint that influences ordering and `Busy`-drop
only, never the kernel's verdict (`GP.8` §2.6 invariant 1).
The Rung-1 extension (§10.4.2) adds an optional, version-gated per-frame
signer hint; it is the inner DRR tier layered on top of this same core.
See `docs/dev_history/GP.8_SEQUENCER_INTEGRATION_PLAN.md` §2.3–§2.8 for the
design.

Because the *default* (one-shot) connection lifecycle holds one frame per
connection, connection-keyed fairness is meaningful only when a connection
carries multiple in-flight requests — which is exactly what the
`--persistent-connections` pipelined mode provides (§10.5).  Under one-shot
every connection is a single-request flow and DRR coincides with FIFO;
under `--scheduler drr --persistent-connections` a connection can hold
multiple simultaneously-queued requests and DRR genuinely arbitrates them
(an honest connection is not buried behind a flooder).  This is a
deployment-topology property, not a wire-format one — the v1 wire format
is unchanged either way.

#### 10.4.2 Rung-1 signer hint (Workstream GP.8 / FQ — `PROTOCOL_VERSION 2`)

Rung 1 refines the fair scheduler into **two tiers**: the unspoofable
connection id (the outer tier, as in Rung 0) and an optional, advisory
per-frame **signer hint** (the inner tier).  The host buckets a
connection's requests by hint, so even when many distinct actors
multiplex one upstream connection, no one actor's burst starves the
others — and a connection that spams many (possibly forged) hints is
confined to its own single outer share (`GP.8` §2.6 invariant 2).

**Opt-in negotiation (a strict superset).**  A Rung-1 (v2) client opens
the connection by sending the 4-byte magic preamble

```text
    b"KNH2"   (= 0x4B4E4832 big-endian; "KNomosis Host, protocol 2")
```

The host peeks the first 4 bytes of every connection exactly once:

  * **equal to the preamble** ⇒ a **v2 connection**; the preamble is
    consumed and every subsequent request is

    ```text
    offset  size  field
    ------  ----  -------------------------------------------------
        0    8    signer hint (big-endian u64; advisory routing only)
        8    4    payload length N (big-endian u32; 1 ≤ N ≤ 2,048)
       12    N    payload (CBE-encoded SignedAction; opaque to the host)
    ```

  * **not equal to the preamble** ⇒ a **legacy (v1) connection**; those
    4 bytes ARE the v1 length prefix (§10.1) and are read intact.

A connection's v1/v2 classification is fixed for its lifetime (no
mid-connection renegotiation).  The response framing (§10.1) is
**unchanged** in both directions for both generations.

**Collision-proof disambiguation (the load-bearing correctness claim).**
The peek is sound — a *valid* v1 length can never equal the preamble —
because the magic (`0x4B4E4832` ≈ 1.18 GiB) is far above the longest
request, `MAX_SIGNED_ACTION_BYTES`.  A `const` assertion in
`runtime/knomosis-host/src/frame.rs` pins it.  A v1 client that sends a
longer length is already an oversize-frame protocol error, so at worst a
misbehaving client turns one error into another — never a misadmission.

**Advisory + untrusted (safety boundary).**  The hint influences
*scheduling order and `Busy`-drop only*, never admissibility.  The kernel
authoritatively reads the real signer from the CBE body and verifies the
signature, so a **forged or wrong hint is a fairness-only concern**
(`GP.8` §2.6 invariants 1 & 2): a connection that lies about its hint can
only sub-divide its OWN outer share among its fakes (self-harm), never
steal another connection's share (the unspoofable connection-id outer
tier confines it).  A legacy connection (no hint) is treated as a single
implicit flow — exactly Rung-0 behaviour (§2.6 invariant 3).

**Bounded scheduler state (Rung-1 DoS surface).**  The inner per-tier map
is bounded by `--max-signers-per-conn <N>` (default 256): a connection's
`(N+1)`-th distinct hint receives a targeted `Busy`, confining a
hint-spamming connection to a bounded slice of the scheduler's memory
(`GP.8` §2.6 invariant 4).  The outer `--max-flows` and leaf
`--per-flow-cap` caps are as in Rung 0.

**Per-connection aggregate backlog (`--max-conn-backlog <N>`).**  Because
the two-tier split lets one connection own several signer leaves, a
hint-rotating connection could otherwise buffer up to
`max_signers × per_flow` requests — relaxing the Rung-0 per-connection
bound (which was exactly one `per_flow`, the connection's single leaf).
`--max-conn-backlog` restores it: it caps a connection's *aggregate*
backlog summed across ALL its hints, and **defaults to `--per-flow-cap`**
(so out of the box a connection is confined to one `per_flow`'s worth no
matter how it spreads its hints — spoofed hints stay self-confined).
The cap is checked AFTER the leaf `--per-flow-cap` (so a single-leaf
flood is still attributed to `per_flow`) and BEFORE a new hint is
admitted, so the two counters stay distinct even when they coincide at
the default.  An operator who genuinely multiplexes many signers behind
one persistent / sequencer-fronted connection RAISES it (up to
`--max-queue-depth`, which it must not exceed under `--scheduler drr`).
Like the other DRR caps it is ignored under `--scheduler fifo` and never
affects admissibility — only ordering and `Busy`-drop.

**Interop.**  v1 and v2 clients interoperate against the same host
instance, on BOTH the FIFO and DRR schedulers — the negotiation is a wire
concern, not a scheduler one, so a v2 client works against a FIFO host
(de-framed correctly, gaining no fairness).  This is exercised
end-to-end by `runtime/knomosis-host/tests/wire_compat.rs`.

**Client encoders.**  `knomosis_host::frame::encode_frame` (v1) and
`encode_hinted_frame` (v2) are the canonical client-side encoders — the
single source of truth for the wire layout.  `knomosis-bench
--emit-hints` calls them.

### 10.5 Connection lifecycle

There are two connection modes, selected by `--persistent-connections`.

**One-shot (default).**  Each connection handles exactly one
request/response cycle, then closes (HTTP-style).  A Rung-1 (v2)
connection (§10.4.2) performs its one-time magic-peek negotiation at the
start of the connection, then reads its single hinted frame — so on a v2
connection the bytes on the wire are `KNH2` preamble + `[8-byte
hint][4-byte length][payload]`, one request, then close.  Under the
one-shot lifecycle each connection holds at most one in-flight request,
which is why two-tier DRR and FIFO coincide end-to-end (§10.4.1) — the
fairness signal needs a connection multiplexing several simultaneously-
queued requests.

**Persistent + pipelined (`--persistent-connections`).**  A TCP / Unix
connection may send many frames back-to-back (pipelined) — it does NOT
wait for each verdict before sending the next — and the host replies with
one verdict per request **in submission order** (the §10.1 response frame
is unchanged).  The host negotiates once (the v2 preamble is read once per
connection, not per frame — `ConnReader`), then reads successive frames
per the fixed v1/v2 classification.  Internally a dedicated writer thread
delivers responses in order while a reader thread keeps reading.  The
reader→writer hand-off is a **bounded** channel sized to the queue's
per-connection in-flight capacity (`--max-conn-backlog` on the DRR path,
`--max-queue-depth` on the FIFO path): when it fills — e.g. a client that
pipelines frames but never reads its responses, so the writer blocks on
`write_all` — the reader BLOCKS on the channel, OS receive-buffer fill
plus TCP flow control then bound total memory.  (Without that bound, the
reader would keep buffering responses while the writer stalled — an OOM
DoS.)  A well-behaved client half-closes its write side after its last
frame (immediate clean EOF).  This is the mode under which **fair scheduling
under contention is exercised over the wire**: a single connection can now
hold multiple queued requests, so with `--scheduler drr` a flooding
pipelined connection no longer buries an honest connection — the honest
connection's requests are interleaved into the dispatch stream (the outer
round-robin across connections).  TLS connections are always one-shot
(the rustls session is single-owner and cannot be split across a
reader/writer pair).  A one-shot client (one frame, then close) is a
degenerate subset and works unchanged against a persistent host.

### 10.6 Exit codes

The `knomosis-host` binary uses the workspace-shared
`OperatorExitCode` discipline (`runtime/knomosis-cli-common/src/exit.rs`):

  * `0` — clean exit (stop flag flipped, every thread joined).
  * `1` — general failure (CLI parse error, tracing init failure).
  * `2` — operator-actionable failure (invalid config, listener
    bind error, TLS config load error, kernel construction error).

The binary does NOT install custom SIGINT/SIGTERM handlers;
Ctrl-C delivers the default libc behaviour (immediate process
termination).  Cooperative shutdown is plumbed internally via
the `Arc<AtomicBool>` stop flag; a future `signal-hook`-backed
handler can flip the flag for graceful drain.

### 10.7 Cross-reference

  * Frame parser: `runtime/knomosis-host/src/frame.rs`.
  * Wire-format verdict / response: `runtime/knomosis-host/src/verdict.rs`.
  * Engineering plan: `docs/dev_history/rust_host_runtime_plan.md`
    §RH-C.
  * Kernel abstraction: `runtime/knomosis-host/src/kernel.rs`
    (`Kernel` trait; `MockKernel` for tests, `PersistentKernel` over
    `knomosis serve` (§8.2) for deployments).

## 11. The event stream

`knomosis-host --events-listen <ADDR>` serves the events of the log over TCP
(`runtime/knomosis-host/src/events.rs`; the frames and a client are
`runtime/knomosis-event-stream`).  It carries every entry within about a
second of its action, and it says which of them are final.  It has no
encryption and no password, so it belongs on the loopback interface or behind
a tunnel; the public surface is the gateway.

### 11.1 Sequence numbers

An entry's **sequence number** is its position in L1's list (§2) plus one, so
that 0 is "before the first entry".  All events of an entry have its number,
in the order of `Events.extractEvents`.  Numbers rise along the log and have
gaps, since most of a turn's 3,272 slots are empty.  The **final mark** is the
number of settled turns times 3,272: every entry up to it is final.

An entry past the final mark can be taken back, together with everything
after it, when L1's list of its turn turns out to be another one.

### 11.2 Frames

A subscriber sends one message and nothing after it.  Integers are big-endian.

```text
offset  size  field
------  ----  -------------------------------------------------
    0    1    0: every entry at once (live); 1: final entries only
    1    8    from: the sequence number it has read up to; 0 for nothing
```

With 2 in the first byte the other 8 are a withdrawal's number: the host then
sends one `WITHDRAWAL` frame and closes the connection.  With 3 they are the
length of a CBE `SignedAction`, at most 2,048, whose bytes follow; its signature
may be 65 zero bytes.  The host then sends one `OUTLOOK` frame and closes the
connection.  Everybody else gets frames until they leave:

```text
offset  size  field
------  ----  -------------------------------------------------
    0    4    length N of the rest, at most 1 MiB
    4    1    kind
    5    8    seq
   13   N-9   body
```

| Kind | Name | `seq` | Body |
|---|---|---|---|
| `0` | `ENTRY` | the entry's number | its events, each behind its 4-byte length; empty if it has none |
| `1` | `FINAL` | the final mark: everything up to it has been sent and is final | empty |
| `2` | `BACK` | forget everything after it; what replaces it follows | empty |
| `3` | `TURN` | the number of the open turn, in place of an entry | what an action costs that is alone in the turn's posting, in budget units (8 bytes), 0 if nobody can post in it.  Live streams alone have it: at their start and whenever it changes |
| `4` | `WITHDRAWAL` | the withdrawal's number, in place of an entry | the call that has L1 pay it (§13.3); empty while no settled period has it |
| `5` | `OUTLOOK` | 0, in place of an entry | whether the action would run now, as JSON (§8.2); empty if the bytes are no action |

An event is a CBE uint head with its constructor tag, then its fields in
declaration order (`LegalKernel/Encoding/Event.lean`; tags in §5.3).  Tag 11
(`localPolicyDeclared`) has its policy as one byte string.  A new
constructor takes a new tag at the end, so a reader passes over tags it does
not know.  `event_cbe.json` holds one vector of each constructor, against
which the indexer and the gateway decode.

### 11.3 What a subscriber can rely on

  * It gets every entry after `from`, in order, each with all of its events.
  * `BACK` never names a number before a `FINAL` it was sent.
  * A stream of final entries never has a `BACK`.
  * To go on after a break, a subscriber names the last `FINAL` it was sent.
  * A live stream whose `from` is past the final mark starts with a `BACK` to
    the mark, because the entries after it may have changed meanwhile.
  * There is no history to fall out of: the stream reads from the log, back to
    its first entry.  A slow reader delays only itself.

The first `FINAL` comes when the stream has caught up, then with every change
of the mark, and at least every 5 seconds.  A client that has heard nothing
for 20 seconds gives the connection up and connects again.

### 11.4 Limits

A subscriber sends its message within 30 seconds, and a write to it that takes
longer ends its stream.  The host serves 32 subscribers at a time and closes the connection
of any further one.  It keeps the newest 4,096 entries in memory, so that the
kernel process works each of them out once however many read them.

### 11.5 Recipients of a bulk action

A **recipient** is an actor holding a *positive* balance of the resource
other than the excluded one (`Laws.bulkRecipients`).  Actors
with no entry, and actors whose entry is present but zero, are not
credited and so produce no event — the latter because a zero-valued
balance cell is canonically absent from the state commitment, so
crediting it would make a bulk step's post-root depend on something the
pre-root does not observe (finding C-2 in
`docs/audits/19-findings-and-followups.md`).  `Laws.BulkBounded` caps them at
`maxRecipientsPerBulkAction` (256).

## 11A. Indexer Storage Layout (Workstream RH-E)

The Rust SQLite indexer (`runtime/knomosis-indexer/`, RH-E.1)
maintains a per-(actor, resource) balance view in a
`knomosis-storage` (RH-E.0) database.  This section documents the
on-disk key schema so operator tools (queries, dashboards,
audits) can read the indexer's database directly without
re-deriving keys from the source.

### 11A.1 Storage layout

The indexer's state is the `kv` table under these reserved key prefixes:

| Prefix | Length    | Content                                | Value format          |
|--------|-----------|----------------------------------------|-----------------------|
| `b/`   | 18 bytes  | balance for `(actor, resource)`        | 32-byte BE integer    |
| `u/`   | 10 bytes  | action budget for `actor`              | 32-byte BE integer    |
| `n/`   | 10 bytes  | next nonce of `actor`                  | 8-byte BE integer     |
| `k/`   | 10 bytes  | public key of `actor`                  | the key's bytes       |
| `r/`   | 10 bytes  | a governed room                        | the kernel's cell value |
| `p/`   | 18 bytes  | a proposal of a room, `(room, number)` | the kernel's cell value |
| `s/`   | 6 bytes   | the swap pool, under `s/pool`          | the kernel's cell value |
| `w/`   | 10 bytes  | a swap round with unpaid orders        | the kernel's cell value |
| `o/`   | 26 bytes  | an unpaid order, `(account, round, resource)` | the kernel's cell value |
| `j/`   | 10 bytes  | a pool of jurors                       | the kernel's cell value |
| `l/`   | 18 bytes  | a place of a pool, `(pool, place)`     | the kernel's cell value |
| `t/`   | 10 bytes  | how many deals an account has opened   | the kernel's cell value |
| `d/`   | 18 bytes  | an open deal, `(payer, number)`        | the kernel's cell value |
| `v/`   | 26 bytes  | a juror's ballot, `(payer, number, juror)` | the kernel's cell value |
| `m/`   | 26 bytes  | an open deal of an account, `(account, payer, number)` | empty |
| `e/`   | 10 bytes  | the events of the entry `seq`          | each event behind its 4-byte BE length |
| `c/`   | varies    | indexer control cells                  | UTF-8 or fixed-width  |

### 11A.2 Balance key layout

Each balance cell is keyed by the fixed-width 18-byte string:

```text
offset  size  field
------  ----  -------------------------------------------------
    0    2    prefix: ASCII "b/" = 0x62 0x2f
    2    8    actor id (big-endian u64)
   10    8    resource id (big-endian u64)
```

The value is exactly 32 bytes: the balance encoded big-endian.  An absent cell means "balance is zero" (per
the kernel's no-cell-means-zero convention).

The fixed-width BE encoding ensures `scan(b"b/" + actor(8BE))`
enumerates a single actor's resources in resource-id order,
and `scan(b"b/")` enumerates all (actor, resource, balance)
tuples in lex order.

### 11A.3 Control keys

| Key             | Value type           | Content                                  |
|-----------------|----------------------|------------------------------------------|
| `c/cursor`      | 8-byte BE u64        | Last successfully-processed event seq   |
| `c/identifier`  | UTF-8 text           | Indexer identifier (e.g. `knomosis-indexer/v4`) |
| `c/genesis_keys` | 41 bytes a key: 8-byte BE account, 33-byte key, by account | The genesis key registry the index started from |

The cursor advances atomically with each batch's balance
updates inside a single `Storage::transaction`.  On restart,
the indexer reads `c/cursor` and subscribes to the final entries
after it (§11.2).

The identifier cell is initialised on first open.  Opening a
database whose identifier disagrees with the binary's
[`knomosis_indexer::INDEXER_IDENTIFIER`] returns a typed
`IdentifierMismatch` error rather than silently corrupting
the database.

### 11A.4 Action budgets

The key is `"u/"` followed by the actor id (8 bytes, big-endian); an
absent cell is zero.  A cell holds the units of budget the actor has
left, exactly as the kernel does: the five events of §11A.5 that move it
are the only ways the kernel moves it
(`Authority.budget_changes_only_by_grant_or_charge`).

Arithmetic is checked.  A credit past the cell's range or a charge past
zero cannot come from a truthful stream, so it halts the batch
(§11A.6a) instead of publishing a wrong budget.

A gas pool's balance is its ordinary ledger cell,
`balance_key(1, resource)`, which `BalanceChanged` keeps exact through
every payment in and out.

### 11A.5 Event dispatch table

For each `Event` (§5.3–5.4), the indexer applies the following, all
inside one transaction (§11A.6).

**Balance view (`b/` kv keyspace):**

| Tag | Event                  | Balance-view effect                            |
|-----|------------------------|------------------------------------------------|
| 0   | `BalanceChanged`       | `set(actor, resource, new_value)` (authoritative) |
| 8   | `RewardIssued`         | `credit(recipient, resource, amount)` (saturating, skipped if BalanceChanged covers same key) |
| 9   | `WithdrawalRequested`  | `debit(sender, resource, amount)` (rejects on underflow, skipped if BalanceChanged covers same key) |
| 10  | `DepositCredited`      | `credit(recipient, resource, amount)` (saturating, skipped if BalanceChanged covers same key) |
| all other tags         | no-op (balance view unaffected)                |

**Budgets (`u/` kv keyspace):**

| Tag | Event                    | Effect                      |
|-----|--------------------------|-----------------------------|
| 16  | `depositWithFeeCredited` | `budget[recipient] += units` |
| 17  | `actionBudgetTopUp`      | `budget[recipient] += units` |
| 20  | `budgetConsumed`         | `budget[actor] -= amount`   |
| 31  | `posterPaid`             | `budget[poster] += units`   |
| 32  | `budgetSold`             | `budget[seller] -= units`   |

**Accounts (`n/`, `k/` and `a/`):**

| Tag | Event                | Effect                                               |
|-----|----------------------|------------------------------------------------------|
| 1   | `nonceAdvanced`      | `nonce[actor] = newNonce`                            |
| 2   | `identityRegistered` | `key[actor] = key`; an actor's first key also sets `account[address of key] = actor`, unless that address has an account |
| 3   | `identityRevoked`    | `key[actor]` is removed                              |

Only a first key names an address: a holder may replace its key by
anyone's public key, and must not take that person's place by it.

**Rooms (`r/` and `p/`):** tags 25 to 30 replay `RoomAction.apply` over
the records, with the turn read off the sequence number.  The cells are
the bytes the kernel holds (`getCellValue`), which
`room_records.json` checks.

**Swap rounds (`s/`, `w/` and `o/`):** tags 33 and 34 replay `SwapAction.apply` over the
pool, the rounds and the orders, with the turn read off the sequence
number and the reserve's balances off the balance view.
`swap_records.json` checks the cells.

**Deals (`j/`, `l/`, `t/`, `d/`, `v/` and `m/`):** tags 35 to 42 replay
`DealAction.apply` over the pools, the places and the deals, with the turn read
off the sequence number, and so does the event of an enacted proposal that
opens a deal.  `deal_records.json` checks the cells.  `m/` lists a deal for its
payer, whoever acts for the payer, and its payee, until the deal is closed.

The balance dispatch is **idempotent under `BalanceChanged`
priority**: if a single batch contains both a typed event (e.g.
`RewardIssued`) and a `BalanceChanged` for the same key, the
`BalanceChanged.new_value` wins.  This matches the kernel's
convention of emitting `BalanceChanged` for every
balance-affecting action.

### 11A.5b Mathematical invariant

For any event stream `[e_1, e_2, ..., e_n]` extracted from a
canonical log, after the indexer applies the stream to a
fresh database, the balance view's `get(actor, resource)`
MUST equal the kernel's `getBalance(actor, resource)` for
every `(actor, resource)` pair.  This is the load-bearing
correctness property of the indexer; the
`--verify-against-knomosis` CLI flag is plumbed for future
verification work against a running `knomosis-host`.

### 11A.6 Atomicity contract

Each event-batch (one log frame's worth of events, all
sharing the same seq) commits atomically inside a single
`Storage::transaction`.  `Indexer::apply_batch`
(`knomosis-indexer/src/indexer.rs`) applies, in that transaction:

  1. **Balance semantic events** — `RewardIssued` /
     `WithdrawalRequested` / `DepositCredited` for pairs NOT
     covered by a `BalanceChanged` in the same batch.
  2. **Balance authoritative sets** — `BalanceChanged`
     applied as authoritative `set`s (overrides the semantic
     pass for the same `(actor, resource)`).
  3. **Budgets** — tags 16, 17 and 20, in log order.
  4. **Cursor advance** — `c/cursor`, last.

`tx.commit()` then makes every update visible at once.

On any per-event error (balance underflow, budget over/under-flow,
corrupt cell, etc.), the transaction rolls back; the
cursor does NOT advance; the indexer's next subscribe re-delivers
the failing batch (so an operator can intervene before progress
resumes).  On a `commit()` error, the in-memory cursor is re-synced
from disk: a `disk_cursor >= seq` surfaces `CommitAmbiguous`
(recoverable — the commit landed); a failed re-read poisons the
indexer with `CursorRecoveryFailed` (restart required).

### 11A.6a Halt-on-overflow / -underflow discipline

The balance view's credits saturate; the `BalanceChanged` of the same
batch is authoritative.  Budgets use checked arithmetic: a credit or a
charge that leaves the cell's range returns a typed `BudgetError` and
rolls the whole batch back.  It means the view has missed or invented an
event, not that a user did something unusual.

### 11A.7 SQLite schema

The underlying `knomosis-storage` schema is built by an
append-only `MIGRATIONS` list
(`knomosis-storage/src/migration.rs`), one entry per schema
version.  **Schema version 1** (`migration_001_initial_kv_table`)
creates the kv + meta tables:

```sql
CREATE TABLE kv(
    key BLOB PRIMARY KEY NOT NULL,
    value BLOB NOT NULL
) WITHOUT ROWID;

CREATE TABLE _meta(
    key TEXT PRIMARY KEY NOT NULL,
    value TEXT NOT NULL
);
```

Versions 2 to 4 widened the amount cells to 32 bytes and created, then
dropped, separate budget tables; a current database holds only the two
tables above.  `_meta` carries the schema version (`schema_version`
key).  Migrations are append-only: once published, a migration body is
never modified.

The database is opened in WAL mode (`journal_mode = WAL`) with
`synchronous = NORMAL` by default.  Operators wanting strict
durability override via `SqliteOpenOptions::with_synchronous`.

### 11A.8 Indexer CLI

The `knomosis-indexer` binary exposes one daemon and two
one-shot query subcommands:

  * `knomosis-indexer daemon` — long-running daemon that
    subscribes to the final entries of `knomosis-host
    --events-listen` and maintains the views.  Required flag:
    `--storage <PATH>`.  Optional flags: `--subscribe <ADDR>`,
    `--genesis-key <ACTOR:PUBKEYHEX>` (repeatable, the same as
    `knomosis-host`'s: no event announces these keys, so without them
    the gateway does not know the accounts; an index built from other
    ones is refused with exit 2),
    `--reconnect-backoff-ms <MS>`,
    `--max-reconnects <N>`, `--verify-against-knomosis <URL>`
    (reserved; setting it aborts the daemon at startup with
    `OperatorExitCode::NotImplemented`, exit 3),
    and `--verify-budget-against-knomosis <URL>`
    (reserved; setting it likewise aborts the daemon with
    `OperatorExitCode::NotImplemented`, exit 3).

  * `knomosis-indexer query <actor> <resource>` — one-shot
    balance lookup.  Output: `<actor> <resource> <balance>\n`.

  * `knomosis-indexer query-budget <actor>` — one-shot budget
    lookup.  Output: `<actor> <units>\n`.

  All subcommands exit 0 on success, except that `daemon` exits 3
  (`OperatorExitCode::NotImplemented`) at startup when either
  verify flag is set.

### 11A.9 Cross-reference

  * Storage trait surface: `runtime/knomosis-storage/src/storage.rs`.
  * SQLite implementation: `runtime/knomosis-storage/src/sqlite.rs`.
  * Migrations: `runtime/knomosis-storage/src/migration.rs`.
  * Indexer library: `runtime/knomosis-indexer/src/lib.rs`.
  * Event decoder: `runtime/knomosis-indexer/src/decoder.rs`.
  * Balance view: `runtime/knomosis-indexer/src/balance.rs`.
  * Budget view:
    `runtime/knomosis-indexer/src/budget_view.rs`.
  * Cursor: `runtime/knomosis-indexer/src/cursor.rs`.
  * Indexer orchestration: `runtime/knomosis-indexer/src/indexer.rs`.
  * Client of the event stream: `runtime/knomosis-event-stream/src/lib.rs`.
  * Engineering plan:
    `docs/dev_history/rust_host_runtime_plan.md` §RH-E and
    `docs/dev_history/unified_gas_pool_plan.md` §GP.6.4.

## 11B. Between the sequencers' nodes

Whoever holds a turn runs its actions first, and the other nodes run them
right after it.  An action that a client sends to another node goes on to the
holder's.

**The address.**  The owner of a seat calls
`KnomosisSequencerBond.announce("192.0.2.1:7656")` with the address its host
listens on with `--peer-listen`: an IP address and a port.  `nodes(address)`
returns it.  A node does not connect to an address that is not public, unless
`knomosis-l1` runs with `--allow-local-nodes`.

**A promise** is the holder's signed word that some slots of its turn will
hold one action.  Its bytes, with integers in big-endian order:

| Field | Bytes |
|---|---|
| the hash of the L1 block that opened the turn | 32 |
| the first slot, counted from the turn's | 4 |
| the number of slots, 1 to 10 | 4 |
| the signature `r ‖ s ‖ v` | 65 |
| 4 field elements for each slot | 128 each |

The signature is over the EIP-712 `Promise` of `KnomosisSequencerBond`, whose
`content` is the keccak-256 of the elements, with the key of the seat.  A
promise that the holder's posting breaks costs the seat its bond.

**The listener** takes the frames of §8.2, any number of them on one
connection:

| Request byte | Body | Answer |
|---|---|---|
| `0` submit | CBE `SignedAction` | as the host answers a client (§10.2), in a reply frame of §8.2 |
| `6` promises | a turn (u64), a slot (u32) | the promises of the turn from that slot on, at most 1,024 slots of them, in hex.  It waits up to 10 seconds for the first |

An action that comes this way goes into the host's own queue and never to a
third node.  A host has the promises of the newest two turns that it held.
It serves 256 connections of other nodes at once, and closes one that is
silent for a minute.  Nothing is encrypted, because all of it becomes public
on L1.

**What `knomosis-l1` tells its host**, over `--l1-socket`:

| Request byte | Body | Meaning |
|---|---|---|
| `7` publish | a turn (u64), promises | give these to whoever asks, in place of those from their first slot on |
| `8` holder | a number of seconds (u32), a turn (u64), what an action alone in its posting costs (u64), an address as text or nothing | send clients' actions there for so long; without an address, take them here.  The turn and the cost go to the live streams (§11.2) |

| `10` waiting | nothing | which actions have come since the last such question that this node's own ledger did not run?  The answer has each behind its length (u32), in hex |

A client whose action cannot reach the holder gets `Busy` with the reason
`HolderUnreachable`.  It can send the action again, or queue it on L1.

**Relaying.**  With `--relay`, `knomosis-l1` asks for the waiting actions with
every block, and the host keeps them only while somebody asks at least once a
minute, the newest 256 KiB of them.  They are those the host sent to a
holder, and those it answered with `Busy`.  What has not run when the next
turn opens goes to L1 in a relayed batch
(`docs/planning/open_sequencing_design.md` §9).

**Kept promises.**  `knomosis-l1 --promises <DIR>` writes each promise to a
file for the turn before any other node sees it, and posts what is in the
file.  So a node that stops, or whose log is cut by a reorganisation of L1,
still posts what it promised.  A promise names the block that opened the
turn: when L1 replaces that block the promise is void, and the holder
promises again.

## 12. Hash Swap-Point ABI (Audit-3.1)

The runtime's content-hash function is defined in
`LegalKernel/Runtime/Hash.lean` with three documented swap-point
symbols.  Production deployments override these via link-time
substitution to a vetted BLAKE3-256 implementation; the Lean
fallback (FNV-1a-64 zero-padded to 32 bytes) is the test-build
default.

Documented C ABI symbol names:

  * `knomosis_hash_bytes`        — `ContentHash f(ByteArray bs)`.
                                Hashes a byte array; returns a
                                32-byte content hash.
  * `knomosis_hash_stream`       — `ContentHash f(List<UInt8> s)`.
                                Hashes a byte stream (list); same
                                32-byte width.
  * `knomosis_hash_identifier`   — `String f(Unit)`.  Returns the
                                implementation identifier.  Lean
                                fallback returns
                                `"fnv1a64-padded-32"`; BLAKE3-256
                                deployment returns `"blake3-256"`.

Theorems about these functions reason about the Lean body, not
the linked implementation.  Production-grade implementations
must respect the same width / purity contract: deterministic
across invocations, exactly 32 bytes output, no IO side effects.

`isProductionHash : Bool` is the runtime-introspectable flag
derived from the identifier (`true` iff the identifier ≠
`"fnv1a64-padded-32"`).  The CLI binaries (`knomosis`,
`knomosis-replay`) read it at startup to decide whether to emit
the fallback warning or fail-fast.

## 13. Solidity-side ABI surface (Workstream E)

The L1 contracts are those of `solidity/src/contracts/`.  This section is
the bridge's surface; §15 is that of the contracts for actions, claims and
refutations.

### 13.1 The deployment's identifier

`KnomosisBridge.deploymentId()` is `keccak256(abi.encode(block.chainid,
address(this), knomosisVersionTag))`, the `deploymentId` of §8.8.5 of the
Genesis Plan.  It is computed in the constructor and immutable.

### 13.2 Custom errors

Every revert path uses a typed custom error (no string reverts), and its
name and parameter types are part of the frozen surface.  Those of
`KnomosisBridge`, all of them:

  * *Deposits*: `UnsupportedResource`, `ZeroDeposit`,
    `EthValueMismatch(uint256 expected, uint256 actual)`,
    `ValueTooLow(uint256 needed)`, `FeeBpsBelowMin(uint16 chosenFeeBps)`,
    `FeeBpsAboveMax(uint16 chosenFeeBps)`,
    `TransferAmountMismatch(uint256 declared, uint256 received)` (a token
    that takes a fee or rebases), `LimitReached(uint256 limit)`,
    `BoldDepositPaused`.
  * *Withdrawals and their sale*: `InvalidRecipient`, `AlreadyRedeemed`,
    `InvalidProof`, `NotOnSale`, `AlreadySold`,
    `FeeTooHigh(uint256 highest)`, `WrongBlock`, and
    `BridgeAccountingMismatch(uint256 locked, uint256 amountRequested)`, which only a bug can raise.
  * *The exit* (§13.4): `ChainIsOpen`, `NothingOwed`, `NotTheOwner`,
    `NoSuchDeposit`, `WrongOpenings(uint256 expected)`, and `ChainIsClosed`,
    which a sale raises from then on.
  * *The end of BOLD deposits*: `NoLiquityBranchShutdown`,
    `LiquityV2ReadFailed`.
  * *The constructor*: `ZeroInbox`,
    `DuplicateResourceToken(address token)`,
    `MinFeeBpsExceedsMax(uint16 minFeeBps, uint16 maxFeeBps)`,
    `MaxFeeBpsExceedsCap(uint16 maxFeeBps)`,
    `AmmSeedRatioExceedsMax(uint16 ammSeedRatioBps)`,
    `BoldTokenAddressMismatch(address provided)`,
    `BoldTokenSymbolMismatch(string actualSymbol)`,
    `BoldTokenSymbolUnavailable`, `BoldResourceReserved`,
    `LiquityOracleHasNoCode(address troveManager)`.

### 13.3 Withdrawals

`KnomosisBridge.withdrawWithProof(uint256 period, PendingWithdrawal wd,
SmtMultiVerifier.Proof proof)` pays a withdrawal to its buyer, or to its
recipient if nobody bought it.  Anybody may call it.

  * `period` — a settled period whose root `KnomosisClaimChain` still has
    (`confirmedStateRoot`): one of the last 128.  A withdrawal stays in the
    ledger, so every settled period after the one that made it shows it.
  * `wd` — the record, as the ledger has it: `(uint64 resourceId, address
    recipientL1, uint256 amount, uint256 maxFee, uint64 position, uint64
    wdId)`.  `maxFee` is the highest fee the recipient gives up to be paid
    before the period settles, and `position` is the L1 position of the slot
    that made the withdrawal, so its turn is `position / 3272`.
  * `proof` — the opening of one cell of the state tree (§15.2), the cell
    `(5, wdId, 0)`.  Its value is the CBE encoding of the record, 122 bytes:

      uint   resource    (9 bytes)
      bytes  recipient   (9-byte head + 20 bytes)
      amount amount      (1 tag + 32 LE bytes)
      amount maxFee      (1 tag + 32 LE bytes)
      uint   position    (9 bytes)
      uint   wdId        (9 bytes)

The contract makes the check `FaultProof.withdrawalOpens`, and
`withdrawal_claim.json` holds the two to each other.  Each `wdId` is paid
once (`isRedeemed`).  A node makes the whole call (§8.2), and the gateway
answers `GET /v1/withdrawals/{withdrawal}` with it.

`KnomosisBridge.buyWithdrawal(PendingWithdrawal wd, uint256 fee, uint256
number, bytes32 named)` buys a withdrawal while the bridge cannot pay it yet.
The recipient gets `amount - fee` in the same transaction, in ether that comes
with it or in a token that the caller has approved.

  * A withdrawal is on sale from the closing of its turn until the first block
    in which its period could settle.  `highestFee(wd)` is the most a buyer may
    keep in the current block.  With `limit = min(maxFee, amount)`, and blocks
    counted from the inbox's `START`:

      opens = turnCloses(position / 3272)
      ends  = periodCloses(turn / 60) + 50,400
      limit * (block - opens) / 300                     before opens + 300
      limit * (ends - block) / (ends - opens - 300)     after

  * `number` and `named` are a block of the last 256, no older than the one
    before `opens`, and its hash.  The call fails on a chain that has another.
  * The sale is recorded under `recordOf(wd)`, the hash of what the cell holds,
    and `buyerOf(record)` is the buyer.  **The bridge does not know whether the
    ledger has the withdrawal**: a buyer has to replay the ledger from L1's
    blobs first, and pays for nothing if the record is not the ledger's.
  * `WithdrawalSold(uint64 wdId, address buyer, bytes32 record, uint256 price)`,
    the first three indexed.

Lean's model is `FaultProof.PayoutBook`, and `withdrawal_sale.json` holds the
contract to it.

### 13.4 The exit

Once `KnomosisClaimChain.closed()` is not 0 the bridge pays what the last
settled state owes, against `KnomosisClaimChain.lastStateRoot()`.  Anybody may
make the calls, and the money goes to its owner.

  * `exitBalance(uint64 resourceId, uint64 account, address owner, Opening[]
    openings)` — an account's balance.
  * `exitBudget(uint64 account, address owner, Opening[] openings)` — its
    unspent budget, a gwei for each unit.
  * `exitOrder(uint64 round, uint64 from, uint64 account, address owner,
    Opening[] openings)` — what the round pays an unsettled swap order that
    gave the resource `from`.
  * `exitDeal(uint64 payer, uint64 number, uint8 party, uint64 account, address
    owner, Opening[] openings)` — what the payer (0), the payee (1) or whoever
    appealed (2) gets of an open deal: by its result, if that was final when
    the settled turns ended, and else as if nobody had decided.
  * `exitDeposit(uint256 turn, uint256 first, Deposit d, address owner,
    Opening[] openings)` — a deposit that the state does not credit, all of
    what came in for it but the inbox's fee.  `d` is what the inbox recorded:
    `(uint64 id, uint64 account, uint64 resource, uint256 forOwner, uint256
    forPool, uint256 seed)`.

`withdrawWithProof` goes on paying the withdrawals of a settled period, and
`buyWithdrawal` reverts with `ChainIsClosed`.

An `Opening` is `(bytes value, SmtMultiVerifier.Proof proof)`, one cell of the
state tree (§15.2).  The first is the cell that says what is owed:
`(0, resourceId, account)`, `(13, account, 0)`, `(21, round << 64 | from,
account)`, `(25, payer << 64 | number, 0)` or, for a deposit, the empty `(4, d.id, 0)`.  An order's second is its
round's cell, `(20, round, 0)`.  Then comes whose the account is:

  * Below 2^63 it is `owner`'s if `KnomosisInbox.accountOf(owner)` says so, and
    no more openings follow.
  * From 2^63 on it is a room's.  `owner` says nothing, the last opening is the
    room's cell, `(15, room, 0)`, and its money goes to the address in its charter.

Each cell pays once, and a deal's each party once (`exitPaid`), and `ExitPaid(bytes32 cell, address to, uint64
resourceId, uint256 amount)`, the first three indexed, says so.  Lean's model is
`Runtime.ExitBook`, and `exit_claim.json` holds the contract to it.
`knomosis-l1 --exit` prints the calls for an owner
(`docs/operations_runbook.md` §5).

## 14. References

  * `LegalKernel/Encoding/CBOR.lean` — CBE primitive layer.
  * `LegalKernel/Encoding/Action.lean` — Action encoding.
  * `LegalKernel/Encoding/SignedAction.lean` — SignedAction
    encoding.
  * `LegalKernel/Encoding/State.lean` — State / ExtendedState
    encoding.
  * `LegalKernel/Encoding/LocalPolicy.lean` — Workstream-LP
    LocalPolicy / LocalPolicies CBE codec.
  * `LegalKernel/Runtime/LogFile.lean` — frame layout +
    crash-consistency.
  * `LegalKernel/Runtime/Snapshot.lean` — snapshot format.
  * `solidity/README.md` — Workstream E developer guide.
  * `solidity/src/contracts/*.sol` — `KnomosisBridge`,
    `BlobActionSource`, which reads slots out
    of blobs, `KnomosisAdmission`, which judges an action,
    `KnomosisStepVMRoot`, which works out the state root after one,
    `KnomosisInbox`, which records what was posted,
    `KnomosisSequencerBond`, which says who may post,
    `KnomosisClaimChain`, which settles state roots, and
    `KnomosisRefuter`, which re-runs a disputed segment
    (`docs/planning/refutation_protocol_design.md`).
  * `solidity/src/lib/*.sol` — the cross-cutting libraries:
    `ActionSignature`, `Admission`, `BlobDomain`, `CBEDecode`, `CBEEncode`, `CellOpening`,
    `ClaimClock`, `DealSteps`, `ElementOpening`, `KzgSetup`, `L1Root`, `LedgerAction`,
    `PolicyTableDecode`, `RoomFields`, `RoomSteps`, `Secp256k1`, `SignInput`,
    `SlotPrice`, `SlotReader`, `SmtMultiVerifier`, `StepPlan`, `StepWrites`,
    `SwapSteps`.
  * Genesis Plan §8.7 (Persistence and Logging)
  * Genesis Plan §8.8 (Canonical Encoding)
  * Genesis Plan §13.2 (Repository Layout — for the file paths above)
  * `docs/dev_history/ethereum_integration_plan.md` §9 (Workstream E spec).
  * `docs/dev_history/ethereum_integration_plan.md` §20 (Immutability amendment).
  * `docs/dev_history/actor_scoped_policies_plan.md` (Workstream LP — adds the
    `declareLocalPolicy` / `revokeLocalPolicy` Action ctors at
    frozen indices 15 / 16 and the matching `localPolicyDeclared` /
    `localPolicyRevoked` Event ctors at indices 11 / 12).
  * `docs/fault_proof_design.md` — the state tree and the step contract.

## 15. Actions, claims and refutations on L1

The contracts are `KnomosisInbox`, `KnomosisSequencerBond`,
`KnomosisClaimChain`, `KnomosisRefuter`, `BlobActionSource`, `KnomosisAdmission` and
`KnomosisStepVMRoot`.  `docs/planning/refutation_protocol_design.md` is
their specification, with `docs/planning/open_sequencing_design.md`, and `docs/fault_proof_runbook.md` says how to operate
them.

### 15.1 Constants

`solidity/src/lib/ClaimClock.sol` holds the lengths, in L1 blocks unless
the name says otherwise.

| Constant | Value | Meaning |
|----------|------:|---------|
| `TURN_BLOCKS` | 30 | a turn, 6 minutes |
| `PERIOD_TURNS` | 60 | turns in a period, 6 hours |
| `CLOSING_BLOCKS` | 25 | after a period's end, before it can be claimed |
| `STAND_BLOCKS` | 50,400 | how long a claim stands before it settles, 7 days |
| `CUTOFF_BLOCKS` | 7,200 | how long before that it takes no new rival, 1 day |
| `DATA_BLOCKS` | 72,000 | how long blobs count as available, 10 days |
| `PAUSE_BLOCKS` | 64,800 | an unsettled period this old stops postings, 9 days |
| `EXIT_BLOCKS` | 216,000 | an unsettled period this old lets L1 close, 30 days |
| `NOTICE_BLOCKS` | 7,200 | the notice before L1 closes, 1 day |
| `RELEASE_BLOCKS` | 7,200 | how long after a close a bond stays locked, 1 day |
| `PAID_BLOCKS` | 600 | a claim that is complete so soon after its period closed is paid, 2 hours |
| `OPEN_PERIODS` | 128 | a period this far past the oldest unsettled one records nothing |
| `DRAW_BLOCK` | 300 | the block of a period whose randomness draws for the next one |
| `DRAW_PERIODS` | 48 | the draws a ballot may name: of its own period and the 47 before |
| `RING_PERIODS` | 176 | periods whose records L1 keeps, the sum of those two |
| `SEGMENT_SLOTS` | 4 | slots one refutation runs |
| `TURN_SLOTS` | 3,272 | slots of a turn |

`KnomosisInbox` has those of its queue, its deposits and its relayed
batches.  They are Lean's (`LegalKernel/Bridge/Inbox.lean`,
`LegalKernel/Runtime/ActionList.lean`), held by the `inbox_queue.json` and
`inbox_log.json` corpora, but for `SLOT_GAS`.

| Constant | Value | Meaning |
|----------|------:|---------|
| `QUEUE_SLOTS` | 104 | slots a turn has for queued actions |
| `DEPOSIT_SLOTS` | 96 | slots a turn has for deposits, one each |
| `RELAY_SLOTS` | 1,024 | slots a turn has for relayed batches |
| `DELAY_BLOCKS` | 64 | an entry waits at least this long for its turn to open |
| first account | 4 | the first number an address gets |
| `HORIZON_TURNS` | 60 | how many turns ahead an entry may be placed |
| `SLOT_GAS` | 20,000 | L1 gas a slot costs, times `(9/8)` for every turn the entry waits because of those before it |
| `RELAY_SLOT_GAS` | 2,000 | the same for a slot of a relayed batch |
| `POT_SLOT_GAS` | 10,000 | what of `SLOT_GAS` goes to the pot that pays claimants |

`KnomosisSequencerBond` has those of its seats.  The last two are Lean's
(`LegalKernel/Bridge/Seats.lean`), held by the `sequencer_seats.json`
corpus.

| Constant | Value | Meaning |
|----------|------:|---------|
| `BOND` | 4 ETH | what a seat locks |
| `DRAW_TRIES` | 32 | places a draw looks at before a turn has no holder |
| `EXIT_PERIODS` | 28 | periods after a seat's last one until its bond is free, 7 days |

`MAX_RECIPIENTS_PER_BULK_ACTION` is 256 (`LegalKernel/Laws/BulkBound.lean`).

### 15.2 Entry points

`KnomosisInbox` (one per deployment; it has no owner):

  * `post(uint256 turn, uint256 slots)` — records the blobs of the
    transaction as the turn's posting of `slots` slots, with the fees of the
    block and the account of the caller, who is paid from the actions'
    budgets (§10.2.3).  A caller without an account is not paid.  Only the
    turn's holder, only in the turn, once.
  * `enqueue(bytes action, uint256 latest) payable` — queues an action, in
    the short form of `docs/planning/blob_da_design.md` §4 and at most ten
    slots long (1,230 bytes), for the caller's own account.  It runs in the
    first turn that opens 64 blocks later and has room for it.  Reverts with `NoPlace` if
    that turn is after `latest` or more than 60 turns ahead, and with
    `FeeTooLow(fee)`; what the call brings above the fee goes back.  The
    action needs no signature, nonce or budget.
  * `relay(uint256 slots, uint256 latest) payable` — puts the one blob of the
    transaction in line: `slots` slots of anybody's signed actions, which
    take whole segments.  They run in the first turn that opens 64 blocks
    later and has room for them, and pay the caller's account for the
    transaction and the fee (§10.2.3).  Reverts like `enqueue`, with
    `WrongBlobs` if there is not exactly one blob or it is too small, and
    with `Paused` if that turn takes no blobs.
  * `deposit(address owner, uint64 resource, uint256 forOwner, uint256 forPool, uint256 seed) payable`
    — records a deposit.  Only the bridge, whose deposit functions call it.
  * `quote(uint256 slots, uint256 baseFee) view returns (uint256 turn, uint256 first, uint256 fee)`,
    `relayQuote(uint256 slots, uint256 baseFee)` with the same results,
    `depositFee(uint256 baseFee) view returns (uint256)` (name the next
    block's base fee: a node runs a call without a gas price at zero),
    `accountOf(address) view returns (uint64)`,
    `hasDeposit(uint256 turn, uint256 first, Deposit) view returns (bool)` (§13.4)
  * `draw(bytes header)` — draws for the next period: `header` is the RLP
    header of block 300 of this one, whose `prevrandao` is the draw.  Anybody
    may call it once that block is there; it reverts with `WrongHeader` for
    any other block (L1 keeps block hashes for it, EIP-2935) and with
    `NothingToDraw` where the draw is made.
  * `repost(uint256 period, bool restart, Relay[] relays, Posting[] postings)` — proves the
    blobs of the transaction are the ones a period posted, so that it can
    be claimed again after its blobs expired.
  * `batch(uint256 turn, uint256 slot, bytes record) view`,
    `slots(uint256 turn) view`, `hasBatch(uint256 period) view`,
    `reposted(uint256 period) view`, `drawOf(uint256 period) view`,
    `pot() view` (in gwei) — what
    the claim chain, the refuter and the seats read.  `record` is the ABI
    encoding of the `Entry`, `Relay` or `Posting` that holds the slot; what is stored
    commits to it.  A turn has the queue's slots first, then the deposits',
    then the relayed batches', each rounded up to a whole segment, then the
    posting's.

`KnomosisSequencerBond` (one per deployment; it has no owner):

  * `enter(uint256 place) payable returns (uint256)` — takes a seat for the
    bond, in a free place, or in a new one if `place` is past the end.  It
    is in the draw of the second period from now.
  * `giveUp(uint256 place)` — ends the caller's seat after the next period.
    `release(uint256 place)` frees the place 28 periods after that and pays
    the bond back, unless it was lost.  Anyone may call it.
  * `holder(uint256 turn, uint256 draw) view returns (address)` — whose turn
    it is.  Try `i` of 32 looks at place `keccak256(abi.encode(draw, turn, i))`
    modulo the length of the list; the first seat found that counts in the
    period has the turn, or nobody has it if that one was slashed.
  * `slash(Promise p, bytes signature, bytes record, bytes opening)` — burns
    the bond of the seat that held a turn, if the turn has closed without
    what its holder promised.  A
    `Promise(uint256 turn, bytes32 opening, uint32 first, uint32 slots, bytes32 content)`
    names the hash of the L1 block that opened the turn, and
    `keccak256` of the field elements of the slots, 32 bytes each.  The
    holder signs it with EIP-712 under the name `Knomosis sequencer`,
    version 1, the L1's chain id and this contract; `promiseHash(Promise)
    view returns (bytes32)` is the digest.  `record` is as for `batch`, and
    `opening` as for `BlobActionSource`.  It works for 8,191 blocks after
    the turn opened, because L1 forgets the block's hash then.
  * `seats(uint256 place) view`, `places() view returns (uint256)`

`KnomosisClaimChain` (one per deployment; it has no owner).  A `Claim` is
the calldata of a claim, which the stored hash commits to:

  * `lockBond() payable returns (uint256 bond)`, `release(uint256 bond)`
  * `claim(uint256 bond, uint256 period, bytes32 start, uint256 number, bytes32 named, bool last)`
    — `number` and `named` are an L1 block and its hash, so a re-org that
    changes the data removes the claim.  `addBlobs(Claim, bool last)` adds
    the blobs a transaction could not carry.
  * `join(uint256 bond, bytes32 start, Claim other, uint256 number, bytes32 named)`
    — claims the same blobs as another claim.
  * `refute(Claim, Segment, bytes pre, bytes post, bytes witness)` — burns
    the bond when the refuter says the segment does not lead from the root
    `pre` opens to the one `post` opens.
  * `showRival(Claim, Claim rival, Segment, bytes opening, bytes rivalOpening)`,
    `clearRivals(uint256 bond, uint256 period, uint256[] dead)`
  * `burnStart(Claim)`, `burnSettled(Claim, Segment, bytes opening, bytes32[] settledBlobs, bytes settledOpening)`
    — burn the bond of a claim that contradicts a settled period.
    These two and `refute` pay the caller its gas out of the bond, at the
    base fee plus 2 gwei (`solidity/src/lib/Refund.sol`); so does `slash` on
    `KnomosisSequencerBond`.
  * `settle(Claim, bytes opening, uint256[] dead)`, `settleEmpty()`, `close()`
  * `collect(Claim[])` — pays the caller for its claims that were complete
    within 600 blocks of their period's close, a day after the period settled
    (`docs/planning/watcher_pay_design.md`).  The money is the inbox's pot, and
    `payFromPot` there answers this contract alone.
  * `lastStateRoot() view returns (bytes32)` — the root of the last settled
    period, or the genesis root before one has settled.
  * `confirmedStateRoot(uint256 period) view returns (bytes32)`,
    `paused(uint256 turn) view returns (bool)`,
    `rivalCount(uint256 bond, uint256 period) view returns (uint256)`,
    `isClaim(Claim) view returns (bool)`

`KnomosisAdmission` (one per deployment; it holds no state and has no owner):

  * `policyTableHash() view returns (bytes32)` and `deploymentId() view returns (bytes32)` — fixed at construction.
  * `admits(bytes policyTable, LedgerAction action, Approval approval, uint256 logIndex, OpenedCell[] opened) view returns (bool)` — whether the ledger admits the action, a `LedgerAction(uint8 kind, bytes fields, uint64 signer, bool queued, uint256 charge, uint64 poster, uint256 pay)`, whose last three members are what it pays (§10.2.3): Lean's `FaultProof.verifierAdmissible`.  `approval` is `Approval(bytes signature, Limits limits)` with the signer's `Limits(uint64 maxCharge, uint64 lastTurn, bool relayOnly)`.  A queued action came through the L1 inbox, whose caller is its signer: nobody reads its approval, and it pays nothing.  The caller has proved `opened` against the root before the action, as the cells the step opens, and `fields` are those `SlotReader` yields.  A table that is not the deployment's reverts (`PolicyTableMismatch`).

`KnomosisRefuter` (one per deployment; it has no owner):

  * `refuted(uint256 turn, uint256 segment, bytes32 pre, bytes32 post, bytes witness) view returns (bool)` — whether the four slots of a segment, run from `pre`, reach another root than `post`: Lean's `FaultProof.refuteSegment`.  A claimed root is a state root with its last byte moved to the front (`L1Root.sol`): that byte is 0, 1 or 2, so the word fits a field element of a blob.  `witness` is the ABI encoding of a `Witness(uint256 from, bytes policyTable, Shown[] batches, Step[] steps)`: the batches that hold the slots, each a `Shown(bytes record, bytes data)` with the opening of its blob slots, up to nine past the last one run, or the queued action in its short form; and for each action a `Step(OpenedCell[] opened, Proof proof)`, except one of the two bulk kinds.  Whatever does not open reverts, so it is never a verdict.
  * `advance(uint256 turn, uint256 segment, bytes32 pre, uint256 to, Witness w)` — runs the first `to` slots, from `w.from` on, and keeps the root they reach; `reached(uint256 turn, uint256 segment, bytes32 pre, uint256 slots) view returns (bool found, bytes32 root)` reads it.  A `Witness` whose `from` is not 0 goes on from there.

`KnomosisStepVMRoot`, which was deployed with the address of `KnomosisStepLaws`,
the laws of rooms, swap rounds and deals (`laws()`):

  * `executeStepToRootMulti(bytes32 preStateRoot, LedgerAction action, uint256 position, OpenedCell[] opened, Proof proof) view returns (bytes32 postStateRoot, bool applies)` — a queued action leaves its signer's nonce and budget alone, and a signed one moves `action.charge` and `action.pay` budget units; `action.kind` is the frozen `Action` dispatcher index (`0..42`; `StepWrites.isAdjudicable` refuses the retired kinds like a never-assigned one AND the two bulk variants 6 / 7 — `distributeOthers` / `proportionalDilute` are non-adjudicable on L1, their write set being a resource's actor set, which a pre-root holder cannot enumerate; the byte mirrors `actionKindByte` / the frozen kind-byte mapping — production Solidity carries no `ActionKind` enum); `action.fields` is the per-variant `actionFieldsForL1` byte layout; `action.signer` is the action signer's `ActorId`; `position` is the slot's position on L1, which `withdraw`'s pending-withdrawal record carries and which gives a room or swap action its turn.
  * `widestFrontier(bytes probeFields) pure returns (uint256)` — the
    largest frontier any adjudicable action produces, derived from
    `StepWrites.deriveWriteSet` and `deriveReadSet` rather than
    restated.  `assertConsistent`
    requires the opening cap to exceed it.

  **The bundle is a DEDUPLICATING PRE-ROOT MULTIPROOF.**  `opened` is
  the step's FRONTIER — every cell it writes or reads, opened ONCE against
  `preStateRoot` — and `proof` is the one proof all of them share.

  `OpenedCell` is the ABI tuple
  `(uint8 cellKind, uint256 keyA, uint256 keyB, bytes preValue)`.

  * `preValue` — the cell's CBE-encoded PRE-state value.  Not trusted:
    it enters the verifier's PRE-side fold, whose aggregate must
    reproduce `preStateRoot`, so a lie moves the aggregate off it.
    There is no per-opening verdict to fail; that single aggregate
    check is the point.

  Some cells are read and not written: the cells that decide whether the action is
  admissible, namely the signer's key `(2, signer, 0)` and policy
  `(3, signer, 0)`, and the recipient's policy for `topUpActionBudget`
  (Lean `Action.readCells`).  They keep the value they were
  opened with, unless the action writes them too.  A frontier without one
  fails the shape check.  An actor's budget is the cell `(13, actor, 0)`, one
  CBE uint.  Every step writes the poster's, which is account 0's for a
  queued action, and a signed one writes its signer's.  Cell kinds 7 to 12 and
  14 are permanent holes.  The swap cells are the pool `(19, 0, 0)`, a round
  `(20, round, 0)` and an order `(21, round · 2^64 + resource, account)`.
  Those of deals are a pool `(22, pool, 0)`, a place `(23, pool · 2^64 + place,
  0)`, how many deals an account has opened `(24, account, 0)`, a deal `(25,
  payer · 2^64 + number, 0)` and a ballot `(26, payer · 2^64 + number, juror)`.

  **Order carries no information.**  Every cell is opened against the
  same root, so the verifier SORTS the frontier by path index
  (`pathIndex(key) = bitreverse(key)`, which makes the tree's
  root-first reading order a plain unsigned compare).  Any permutation
  of a valid bundle yields the identical post-root.  Two consequences,
  both accepted deliberately: a bundle cannot lose on a formatting
  question, and two calldata encodings are valid for one step —
  harmless, since nothing signs the bundle and only the resulting root
  is kept.

  **A duplicate is not representable.**  Strict ascent after the sort
  is the distinctness check, so a bundle naming one cell twice fails
  before any hashing.

  `Proof` is `SmtMultiVerifier.Proof`, the ABI tuple
  `(bytes gapMask, bytes32[] siblings, (bytes32 key, bytes32 valueHash)[] witnesses)`.
  A GAP is a level where only one half of the tree holds an opened cell;
  the other half's root comes from the proof.

  * `gapMask` — one bit per gap in walk order, LSB-first within each
    byte, set iff the gap's sibling is not an empty subtree.
  * `siblings` — those siblings, in gap order.
  * `witnesses` — neighbours opened beside absent cells: a lone leaf
    next to an empty opened half could be the leaf of the very cell
    claimed absent, so the walk refuses it as a sibling
    (`MultiProofLoneLeaf`) and the proof opens it by key instead.  A
    witness counts against the cap on opened cells.

  The number of gaps follows from the opened keys, so the walk knows the
  proof's exact shape: a mask that is not `ceil(gaps / 8)` bytes, a set
  bit past the last gap, or a sibling count other than the number of set
  bits reverts (`MultiProofMaskLength`, `MultiProofPadding`,
  `MultiProofSiblingCount`).

  The cross-stack corpora spell
  the fields `gapMaskHex`, `siblingsHex` and `witnessesHex`,
  `0x`-prefixed.

### 15.3 Events

`KnomosisInbox`:
  * `Posted(uint256 indexed turn, Posting posting)`
  * `Queued(uint256 indexed turn, uint64 indexed account, Entry entry, bytes action)`
  * `Deposited(uint256 indexed turn, uint64 indexed id, Entry entry, bytes action)`
    — `id` is the deposit's number on the ledger, and `action` the
    `deposit` or `depositWithFee` that credits it.
  * `Relayed(uint256 indexed turn, Relay batch)`
  * `AccountGiven(address indexed owner, uint64 indexed account)`
  * `Drawn(uint256 indexed period, uint256 draw)`
  * `Reposted(uint256 indexed period, uint256 since)`

`KnomosisClaimChain`:
  * `BondLocked(uint256 indexed bond, address indexed owner)`
  * `BondReleased(uint256 indexed bond)`
  * `BondBurned(uint256 indexed bond)`
  * `Claimed(uint256 indexed bond, uint256 indexed period, Claim claim)`
  * `RivalShown(uint256 indexed bond, uint256 indexed period, uint256 rival)`
  * `PeriodSettled(uint256 indexed period, bytes32 root)`
  * `ChainClosed()`

## 16. Workstream E — Ethereum Integration ABI Surface (cross-reference)

This section is the **canonical cross-reference** for every Ethereum-
integration ABI surface (Workstream E — A through G).  The wire-
format spec for each surface lives in a more specific section above;
§16 catalogues the surfaces and points to the canonical authority for
each.  WG.3 of `docs/dev_history/ethereum_workstream_g_plan.md` produces
this section.

### 16.1 Action constructor encodings (Workstream E indices)

| Index | Constructor          | Workstream | Field layout |
|-------|----------------------|------------|--------------|
| 13    | `deposit`            | E-C        | §5.1         |
| 14    | `withdraw`           | E-C        | §5.1         |

  * The `Action.withdraw` `recipientL1` field is a **lossless 20-byte
    CBE bytestring** (big-endian byte form of
    `EthAddress = Fin (2^160)`).  Audit-2 fixed an earlier
    truncating 8-byte uint encoding that let two distinct
    EthAddresses sharing low 64 bits collide on `signingInput`.
  * `Action.replaceKey actor newKey` encodes `newKey` as a CBE
    bytestring of exactly 33 bytes, the SEC1-compressed secp256k1
    key, or of none.  The empty one switches the actor's signing off: no signature is good under
    it, and the actor then acts through the L1 inbox alone.  Admission
    refuses any other length (`Authority.widthGate`).

Constructor indices are pinned by the AR.5 regression tests
(`LegalKernel/Test/Encoding/Action.lean` and
`LegalKernel/Test/Authority/Action.lean`); no rename can
regroup them silently.

Workstream GP appends `Action` indices 19..24 (`depositWithFee`,
`topUpActionBudget`; 21 to 25 are permanent holes); their field layouts
live in §5 / §5.1 and the L1-side `actionFieldsForL1` byte layouts
in §15.2.

### 16.2 Event constructor encodings (Workstream E indices)

| Index | Constructor             | Workstream | Field layout |
|-------|-------------------------|------------|--------------|
| 9     | `withdrawalRequested`   | E-C        | §5.3         |
| 10    | `depositCredited`       | E-C        | §5.3         |

Both events are emitted by `applyActionToBridgeState` (the L2-side
event extractor); the indexer
(`knomosis-indexer`, RH-E.1) reads them from the
event stream (§11).  Event indices are pinned
by AR.6 regression tests and the `Event.tag` projection
(`LegalKernel/Events/Types.lean`).

Workstream GP appends `Event` indices 16..20 (21 and 22 are permanent
holes) and Workstream SB appends 24 (23 is a hole); their field
layouts live in the §5.4 Workstream-GP subsection.

### 16.3 BridgeState CBE encoding

`Bridge.BridgeState.encode` (defined in
`LegalKernel/Encoding/State.lean`) concatenates three segments:

```
BridgeState.encode bs =
  encodeConsumed bs ++       -- consumed: TreeMap DepositId DepositRecord
  encodePending  bs ++       -- pending:  TreeMap WithdrawalId PendingWithdrawal
  CBE-uint(bs.nextWdId)
```

Where:

  * `encodeConsumed` is the canonical sorted-pair encoding
    (`encodeSortedPairs`) of `[(DepositId, DepositRecord.encodeAsBytes)]`.
  * `encodePending` is the canonical sorted-pair encoding of
    `[(WithdrawalId, PendingWithdrawal.encodeAsBytes)]`.
  * Each `DepositRecord` encodes as
    `CBE-uint(resource.toNat) ++ CBE-amount(amount)`, where `amount`
    is everything the deposit added to the ledger (for a fee-split
    deposit, the user's share and the pool fee together).
  * Each `PendingWithdrawal` encodes as
    `CBE-uint(resource.toNat) ++ CBE-bstr(EthAddress.toBytes recipient) ++
     CBE-amount(amount) ++ CBE-amount(maxFee) ++ CBE-uint(position) ++
     CBE-uint(wdId)`.

`BridgeState.decode` is the strict inverse (rejects malformed inputs,
out-of-bound resource ids, sub-20-byte EthAddress strings, etc.).  The injectivity theorems
`Bridge.BridgeState.encodeConsumed_injective`,
`encodePending_injective`, and `encode_injective` (Workstream EI.6 /
EI.7, in
`LegalKernel/Encoding/BridgeInjective.lean`) ship under
`#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`.

**Wire-format note.**  Snapshots and state commitments produced under a
different segment set are not byte-compatible with this encoder;
re-snapshot from genesis (or replay the log).

### 16.5 Bridge-actor ActorId 0 reservation

`ActorId 0` is **reserved** for the bridge: the account that L1's records
of deposits act for.  It has no key and signs nothing, and no policy names
it:

  * `Bridge.AddressBook.empty.nextActorId = 4` (post-GP.11.5) —
    assigned ids start at 4, reserving `ActorId`s 0 / 1 / 2 / 3 for the
    bridge actor, the `gasPoolActor`, a permanent hole, and the
    `ammReserveActor` respectively (pinned by
    `addressBook_empty_nextActorId`).
  * `bridgeActor : ActorId := 0` (`LegalKernel/Bridge/AddressBook.lean`,
    alongside `gasPoolActor` / `ammReserveActor`).

A deposit runs with `bridgeActor` as its signer, no signature and the
origin `deposited`: what admits it is the inbox's record of it (§8.2).
A deposit of any other origin, or anything else with that one, is refused.

### 16.6 keccak256 trailer format

In production deployments where `Runtime.Hash.hashBytes` is linked
to `runtime/knomosis-hash-keccak256` (the Workstream RH-A.2 keccak
adaptor), the log-file frame trailer (§2.1, §2.2) is **still
FNV-1a-64** — the trailer's job is crash-consistency on the
sequencer's own disk, not cross-stack collision resistance.

The 32-byte hash *outputs* (state commits, sign-input hashes,
EIP-712 digests, SMT root hashes) DO swap to keccak256 in
production.  The identifier string
`hashImplementationIdentifier ()` returns `"keccak256/EVM-compatible/v1"`
under the production binding (`"fnv1a64-padded-32"` under the
fallback); the `knomosis-replay` CLI's `--allow-fallback-hash` flag
(see §9) is the operator's opt-in to run audit cycles under the
fallback.

The `Bridge.HashAdaptor.isKeccak256Linked : Bool` flag
(`LegalKernel/Bridge/HashAdaptor.lean`) is the runtime-introspectable
gate the cross-stack test suites use to skip per-entry assertions
under the fallback (see §16.8 for the cross-stack hash-binding
gate).

### 16.7 What L1 logs for the ledger

`KnomosisInbox` logs every entry of a turn's queue and every deposit, in
one shape:

```solidity
event Queued(uint256 indexed turn, uint64 indexed account, Entry entry, bytes action);
event Deposited(uint256 indexed turn, uint64 indexed id, Entry entry, bytes action);
struct Entry { uint256 turn; uint256 first; uint256 slots; uint64 account; bytes32 content; }
```

`action` is in its short form (`docs/planning/blob_da_design.md`).  `first`
counts from the start of the queue's part of the turn, or of the
deposits', which begins where the queue ends, rounded up to a segment of 8
slots.  The relayed batches' part begins where the deposits end, rounded up
in the same way, and the holder's where that part ends.  A deposit's action is `deposit` or `depositWithFee`,
and its `id` is the deposit's number on the ledger.

An entry is fixed at least 64 blocks before its turn opens.  `knomosis-l1`
reads a turn's logs when it opens, checks that the entries follow each
other without a gap, and gives them to the ledger (§8.2).  `inbox_log.json`
holds Lean, the contract and `knomosis-l1` to the same logs.

A relayed batch has its slots in a blob, and L1 logs its record:

```solidity
event Relayed(uint256 indexed turn, Relay batch);
struct Relay {
    uint256 turn; uint256 first; uint256 slots; uint64 relayer; bytes32 blob;
    uint256 baseFee; uint256 blobBaseFee; uint256 placeFee;
}
```

`slots` is how many slots the actions fill.  The next batch begins at the
next segment.

The holder of turn `t` calls `post(t, slots)` in a transaction with the
turn's blobs, in the 25 blocks after turn `t + 1` opens.  `knomosis-l1` does
that with the key of a seat (`--key-file`), and does not start with a key
whose address has no account to be paid into.  The contract logs what it
recorded:

```solidity
event Posted(uint256 indexed turn, Posting posting);
struct Posting {
    uint256 turn; uint256 first; uint256 slots; uint64 poster;
    bytes32[] blobs; uint256 baseFee; uint256 blobBaseFee; bytes32 opening;
}
```

`poster` is an account of the ledger, or 0 for an address without one.

`knomosis-l1` reads the blobs of every posting and of every relayed batch from
a beacon node, with
`GET /eth/v1/beacon/blobs/{root}?versioned_hashes={hash}`, and takes one only
if its commitment hashes to what L1 recorded.  A node that keeps the blobs it
read (`--blobs-listen`) answers the same request for one hash, whatever the
`root`, with `{"data": ["0x…"]}`, or 404 if it does not have it.  `root` is the
`parentBeaconBlockRoot` of the L1 block after the one that has the blob.  It gives the
ledger the turn as soon as it is posted, or without a posting when it closes.
Until L1's finalised block is past a turn's closing it reads the turn again
with every new block, so a reorganisation of L1 is followed too.

Between a turn and 16 turns after block 300 of a period, so that not every
seat pays for it, it calls `draw` with that block's header,
if nobody has, because turns of a period without a draw have no holder.

An account's number is handed out by the inbox to an L1 address.  The
account sets, replaces or disables its key by queueing a `replaceKey` from
that address; the empty key disables.

### 16.8 Cross-stack hash-binding gate

The `Bridge.HashAdaptor.isKeccak256Linked` boolean is the
load-bearing gate that the cross-stack test suites
(`LegalKernel/Test/Bridge/CrossCheck/*`,
`solidity/test/CrossCheck/*`) consult to decide whether per-entry
byte-equivalence assertions can run.  Semantics:

  * `false` (default in `lake test`): `hashBytes` is the
    FNV-1a-64 zero-padded fallback.  Solidity's `keccak256` (EVM
    opcode) cannot agree with FNV; the cross-stack suites skip the
    per-entry verdict assertions and emit a `SKIP` line.
    Header-shape, byte-size, and structural-invariant assertions
    still run.
  * `true` (production with `runtime/knomosis-hash-keccak256`
    linked): both sides walk keccak256 and the per-entry verdicts
    match byte-for-byte.

The gate is co-located with the hash adaptor identifier (§16.6) so
operators flip both bits atomically by switching the linked C-ABI
library.

### 16.9 Cross-reference

  * Genesis Plan §15D (Workstream E Amendment: Ethereum Integration).
  * `docs/dev_history/ethereum_integration_plan.md` (Workstreams E-A
    through E-F engineering plan).
  * `docs/dev_history/ethereum_workstream_g_plan.md` (this WG.3
    deliverable's engineering plan).
  * `docs/extraction_notes.md` §2 (Ethereum trust assumptions
    TA-2.1 – TA-2.4).
  * `solidity/README.md` (operator-facing developer guide for the
    L1 contracts).
  * `LegalKernel/Bridge/*.lean` (Lean-side surfaces).
  * `solidity/src/contracts/*.sol` (the L1 contracts; the libraries are in §14).
