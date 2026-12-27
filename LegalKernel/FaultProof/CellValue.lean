-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.CellValue — reading and writing one cell of
an `ExtendedState`.

## Why this is its own module

`getCellValue` and `canonicalAbsentValue` lived in `Verify.lean`,
which imports `Commit.lean` for `commitExtendedState`.  That
ordering is fine for a root that hashes seven sub-state ENCODINGS,
and impossible for a root over CELLS: the cell root is built from
`getCellValue`, so defining `commitExtendedState` that way with the
reader above it is a cycle.

Splitting the reader/writer out below `Commit.lean` removes the
obstacle without moving a single value — `verifyCellProof` and
everything that needs the commit stay in `Verify.lean`, which now
imports this.  Nothing here depends on how the state root is
computed, which is exactly the property that makes the split
possible and the swap tractable.

`docs/dev_history/state_root_merkleisation_plan.md` §3.
-/

import LegalKernel.Authority.LocalPolicy
import LegalKernel.Bridge.Eip712
import LegalKernel.Encoding.State
import LegalKernel.FaultProof.Cell

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.Governance

/-! ## Canonical absent values (§12.3.4 / WU H.3.4)

The canonical "absent" value for each cell type is the value
that `getCellValue` returns when the underlying sub-state has no
entry for the cell key. -/

/-- The canonical "absent" value for each cell type:
    * `balance`: a CBE `0` on the 33-byte amount head — the same
      head a present balance uses, so absent and present cells are
      read by one decoder path.
    * `nonce`, `bridgeNextWdId`: a CBE `0` on the 9-byte uint head
      (counters, not wei).
    * `registry`, `localPolicy`, `bridgeConsumed`, `bridgePending`:
      empty bytes.
    * The bridge scalars and the flags: a CBE `0` on the head their present form uses (amount head for
      the value-carrying ones, uint head for counters and flags), so
      absent and present are read by one decoder path.
    * `budget`: a CBE `0` on the uint head.
    * `room`, `role`, `proposal`, `vote`: empty bytes. -/
def canonicalAbsentValue : CellTag → ByteArray
  | .balance _ _                => ByteArray.mk (Encoding.encodeAmount 0).toArray
  | .nonce _                    => ByteArray.mk (Encodable.encode (T := Nat) 0).toArray
  | .registry _                 => ByteArray.empty
  | .localPolicy _              => ByteArray.empty
  | .bridgeConsumed _           => ByteArray.empty
  | .bridgePending _            => ByteArray.empty
  | .bridgeNextWdId             => ByteArray.mk (Encodable.encode (T := Nat) 0).toArray
  | .budget _                   => ByteArray.mk (Encodable.encode (T := Nat) 0).toArray
  | .room _ | .role _ _ | .proposal _ _ | .vote _ _ _
  | .swapPool | .swapRound _ | .swapOrder _ _ _
  | .juryPool _ | .juryPlace _ _ | .dealCount _ | .deal _ | .ballot _ _ => ByteArray.empty

/-! ## Map entries

A governance, swap or deal cell is one entry of a map: its encoding if it is
there, nothing if it is not.  Writing nothing removes the entry, so reading and
writing need no side condition. -/

/-- The bytes of an entry that may be absent. -/
def entryCellValue {α : Type} [Encodable α] : Option α → ByteArray
  | some v => ByteArray.mk (Encodable.encode v).toArray
  | none   => ByteArray.empty

/-- Write an entry's bytes: nothing removes it, and bytes that do not
    decode leave the map alone. -/
def writeEntry {κ α : Type} {cmp : κ → κ → Ordering} [Encodable α]
    (m : Std.TreeMap κ α cmp) (k : κ) (value : ByteArray) : Std.TreeMap κ α cmp :=
  if value.size = 0 then m.erase k
  else match Encodable.decode value.data.toList with
    | .ok (v, _) => m.insert k v
    | .error _   => m

/-- The same for the one entry that has no key. -/
def writeOption {α : Type} [Encodable α] (o : Option α) (value : ByteArray) : Option α :=
  if value.size = 0 then none
  else match Encodable.decode value.data.toList with
    | .ok (v, _) => some v
    | .error _   => o

/-! ## `getCellValue` (§12.1.2 helper) -/

/-- Read a single cell's CBE-encoded value from an
    `ExtendedState`.  Total: absent cells return
    `canonicalAbsentValue tag`.

    The byte form matches the encoder's per-cell value layout: the
    CBE amount head for balances, the CBE uint head for nonces and
    the next-withdrawal id, a CBE byte string for keys / policies /
    bridge records. -/
def getCellValue (es : ExtendedState) (tag : CellTag) : ByteArray :=
  match tag with
  | .balance r a =>
    -- A balance is value-carrying, so it rides the 33-byte amount
    -- head rather than the 9-byte identifier head.  The nonce and
    -- next-withdrawal-id cells below keep the narrow head: they are
    -- counters, not wei.
    ByteArray.mk
      (Encoding.encodeAmount (LegalKernel.getBalance es.base r a)).toArray
  | .nonce a =>
    ByteArray.mk
      (Encodable.encode (T := Nat) (Authority.expectsNonce es a)).toArray
  | .registry a =>
    -- Routed through the CBE byte-string encoder, NOT emitted raw.
    -- `PublicKey` is a bare `ByteArray` and `replaceKey` accepts the
    -- EMPTY key, which disables signing and would otherwise read
    -- exactly like an absent one.  The
    -- CBE head is 9 bytes even for a zero-length payload, so
    -- present-empty and absent are now distinguishable.
    match es.registry[a]? with
    | some pk => ByteArray.mk (Encodable.encode (T := ByteArray) pk).toArray
    | none    => ByteArray.empty
  | .localPolicy a =>
    -- Keyed off the MAP, not `lookup`.  `lookup` defaults an absent
    -- actor to `LocalPolicy.empty`, so the old `if p.clauses.isEmpty`
    -- form collapsed "declared a policy with no clauses" onto
    -- "declared nothing" — two different map states with the same
    -- cell value, which a cell root must not do.  The encoding of a
    -- clause-less policy still carries its CBE array head, so it is
    -- non-empty and distinguishable from the absent marker.
    match es.localPolicies[a]? with
    | some p => ByteArray.mk
                  (Encodable.encode (T := Authority.LocalPolicy) p).toArray
    | none   => ByteArray.empty
  | .bridgeConsumed d =>
    if es.bridge.consumed.contains d then
      -- Encode the deposit-record bytes (an opaque marker is enough
      -- for cell-value comparison; canonical is the encoded record).
      match es.bridge.consumed[d]? with
      | some rec => ByteArray.mk (Bridge.DepositRecord.encode rec).toArray
      | none     => ByteArray.empty
    else ByteArray.empty
  | .bridgePending wd =>
    match es.bridge.pending[wd]? with
    | some pw => ByteArray.mk (Bridge.PendingWithdrawal.encode pw).toArray
    | none    => ByteArray.empty
  | .bridgeNextWdId =>
    ByteArray.mk
      (Encodable.encode (T := Nat) es.bridge.nextWdId).toArray
  | .budget a =>
    ByteArray.mk (Encodable.encode (T := Nat) (es.budgets.balance a)).toArray
  | .room r         => entryCellValue (es.governance.room? r)
  | .role r a       => entryCellValue (es.governance.role? r a)
  | .proposal r n   => entryCellValue (es.governance.proposal? r n)
  | .vote r n a     => entryCellValue (es.governance.vote? r n a)
  | .swapPool       => entryCellValue es.swaps.pool
  | .swapRound n    => entryCellValue (es.swaps.round? n)
  | .swapOrder n r a => entryCellValue (es.swaps.order? n r a)
  | .juryPool p     => entryCellValue (es.deals.pool? p)
  | .juryPlace p i  => entryCellValue (es.deals.place? p i)
  | .dealCount a    => entryCellValue (es.deals.count? a)
  | .deal d         => entryCellValue (es.deals.deal? d)
  | .ballot d a     => entryCellValue (es.deals.ballot? d a)

/-! ## `isCellAbsent` (§12.3.4 helper) -/

/-- Decidable predicate: a cell is "absent" iff its current
    value at the state equals `canonicalAbsentValue tag`. -/
def isCellAbsent (es : ExtendedState) (tag : CellTag) : Prop :=
  getCellValue es tag = canonicalAbsentValue tag

/-- Decidability of `isCellAbsent`.  Reduces to `ByteArray`
    equality (decidable). -/
instance instDecidableIsCellAbsent
    (es : ExtendedState) (tag : CellTag) :
    Decidable (isCellAbsent es tag) := by
  unfold isCellAbsent
  exact inferInstance

/-! ## `setCell` (§12.1.2 helper) -/

/-- Write a single cell's value into an `ExtendedState`.  The
    `value` argument is the CBE-encoded post-cell value.  The
    function decodes the bytes and inserts the result; on a
    decode failure (which shouldn't happen if the verifier is
    composed correctly), returns the original state unchanged.

    This is the L1 step VM's per-cell write primitive.  The
    semantic-correctness theorem `updateCommitment_agrees_with_setCell`
    establishes the agreement with `commitExtendedState`. -/
def setCell (es : ExtendedState) (tag : CellTag) (value : ByteArray) :
    ExtendedState :=
  match tag with
  | .balance r a =>
    -- Decode the value off the amount head — the symmetric inverse of
    -- `getCellValue`'s balance arm.  Reading it on the narrow uint
    -- head would fail closed on the tag rather than silently truncate,
    -- but it would still leave every balance write a no-op.
    match Encoding.decodeAmount value.data.toList with
    | .ok (v, _) => { es with base := LegalKernel.setBalance es.base r a v }
    | .error _   => es
  | .nonce a =>
    -- Inverse of `getCellValue`'s nonce arm, which reads
    -- `Authority.expectsNonce` off `es.nonces.next`.
    --
    -- This used to be a no-op, on the reasoning that nonces are
    -- bumped by `advanceNonce` and not arbitrarily set.  That is the
    -- right rule for the KERNEL, and the wrong one here: this
    -- function is the L1 step VM's per-cell write primitive, and
    -- every one of the 25 actions writes `.nonce signer`.  A no-op on
    -- the single most common write meant the primitive could not
    -- express a step at all — a state reached by replaying a step's
    -- proven writes would carry the PRE-state's nonce, and so a
    -- different root from the one the sequencer published.
    --
    -- Arbitrariness is not a hazard the primitive has to defend
    -- against: it writes the value the opening proved, and what
    -- constrains that value to `old + 1` is the per-variant handler
    -- that computes it, verified against the pre-state cell.
    match Encodable.decode (T := Nat) value.data.toList with
    | .ok (n, _) => { es with nonces := { es.nonces with next := es.nonces.next.insert a n } }
    | .error _   => es
  | .registry a =>
    -- Inverse of `getCellValue`'s registry arm: the value is a CBE
    -- byte string wrapping the key, not the raw key.  Decoding it is
    -- what lets a registration with an empty public key round-trip
    -- instead of being read back as a no-op.
    if value.size = 0 then es  -- absent marker ⇒ no change
    else
      match Encodable.decode (T := ByteArray) value.data.toList with
      | .ok (pk, _) => { es with registry := es.registry.insert a pk }
      | .error _    => es
  | .localPolicy a =>
    if value.size = 0 then
      -- Empty bytes ⇒ revoke the policy.
      { es with localPolicies := es.localPolicies.revoke a }
    else
      -- Decode the policy bytes; on success, declare; on failure no-op.
      match Encodable.decode (T := Authority.LocalPolicy) value.data.toList with
      | .ok (p, _) => { es with localPolicies := es.localPolicies.declare a p }
      | .error _   => es
  | .bridgeConsumed d =>
    if value.size = 0 then es  -- empty ⇒ no change
    else
      match Bridge.DepositRecord.decode value.data.toList with
      | .ok (rec, _) => { es with bridge := es.bridge.markConsumed d rec }
      | .error _     => es
  | .bridgePending wd =>
    -- Inverse of `getCellValue`'s arm, which encodes
    -- `es.bridge.pending[wd]?` through `PendingWithdrawal.encode`.
    --
    -- This was a no-op on the reasoning that pending withdrawals are
    -- appended via `appendWithdrawal`, which assigns the id, so an
    -- arbitrary-key write is a runtime concern.  That confuses two
    -- questions: `appendWithdrawal` is how the KERNEL allocates an
    -- id, and this is how a verifier REPLAYS a write whose key the
    -- opening already fixed.  `withdraw` writes
    -- `bridgePending <nextWdId>`, so leaving the arm inert made that
    -- action's post-state unreachable from its own proven writes.
    --
    -- Empty ⇒ no change, matching `bridgeConsumed`: removal happens
    -- at finalisation, not inside a step.
    if value.size = 0 then es
    else
      match Bridge.PendingWithdrawal.decode value.data.toList with
      | .ok (pw, _) =>
        { es with bridge := { es.bridge with pending := es.bridge.pending.insert wd pw } }
      | .error _ => es
  | .bridgeNextWdId =>
    match Encodable.decode (T := Nat) value.data.toList with
    | .ok (n, _) =>
      { es with bridge := { es.bridge with nextWdId := n } }
    | .error _   => es
  | .budget a =>
    match Encodable.decode (T := Nat) value.data.toList with
    | .ok (n, _) => { es with budgets := es.budgets.insert a n }
    | .error _   => es
  | .room r =>
    { es with governance.rooms := writeEntry es.governance.rooms r value }
  | .role r a =>
    { es with governance.roles := writeEntry es.governance.roles (r, a) value }
  | .proposal r n =>
    { es with governance.proposals := writeEntry es.governance.proposals (r, n) value }
  | .vote r n a =>
    { es with governance.votes := writeEntry es.governance.votes ((r, n), a) value }
  | .swapPool => { es with swaps.pool := writeOption es.swaps.pool value }
  | .swapRound n =>
    { es with swaps.rounds := writeEntry es.swaps.rounds n value }
  | .swapOrder n r a =>
    { es with swaps.orders := writeEntry es.swaps.orders ((n, r), a) value }
  | .juryPool p => { es with deals.pools := writeEntry es.deals.pools p value }
  | .juryPlace p i => { es with deals.places := writeEntry es.deals.places (p, i) value }
  | .dealCount a => { es with deals.counts := writeEntry es.deals.counts a value }
  | .deal d => { es with deals.deals := writeEntry es.deals.deals d value }
  | .ballot d a => { es with deals.ballots := writeEntry es.deals.ballots (d, a) value }

end FaultProof
end LegalKernel
