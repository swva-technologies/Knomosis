-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.FaultProof.CellStore — the store laws for `CellValue`'s
reader/writer pair.

`getCellValue` and `setCell` are documented as a cell reader and "the
L1 step VM's per-cell write primitive".  Nothing said they behave like
a *store*, and the step VM cannot use them until they provably do:

  * **Locality.**  Writing one cell must leave every other cell's
    value exactly as it was.  This is what discharges the off-cell
    hypothesis the retired chained fold asked of
    each link — via `dropKey_stateCellEntries_perm_of_agree_off`,
    whose hypothesis is stated over cell VALUES, which is precisely
    what locality supplies.

  * **Read-back.**  A written value must read back.  This one is not
    unconditional and the exceptions are load-bearing rather than
    incidental: `setCell` decodes the bytes it is handed, so a value
    outside the arm's encoder image is a no-op, and at the three
    "append-only within a step" kinds (`registry`, `bridgeConsumed`,
    `bridgePending`) the canonical ABSENT marker is a no-op too —
    no action removes a registry entry, un-consumes a deposit, or
    retires a pending withdrawal inside a single step.  The read-back
    laws below are therefore stated per kind over the canonical
    constructors, which is exactly the form the write set produces.

Both are stated over the canonical value constructors named here
(`amountCellValue` and friends) rather than over raw bytes, because
that is the form `getCellValue` itself emits — so a write set built
from them is closed under the reader.

`docs/dev_history/state_root_merkleisation_plan.md` §4.
-/

import LegalKernel.FaultProof.CellValue
import LegalKernel.Meta.Attributes

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.Governance

/-! ## Canonical cell-value constructors

`getCellValue` builds each cell's bytes inline.  Naming the seven
shapes lets the write set produce values in exactly the reader's form,
which is what makes the read-back laws below statable at all. -/

/-- The byte form of a value-carrying cell: the 33-byte CBE amount
    head.  The balances. -/
def amountCellValue (n : Nat) : ByteArray :=
  ByteArray.mk (Encoding.encodeAmount n).toArray

/-- The byte form of a counter cell: the 9-byte CBE uint
    head.  Nonces, the next-withdrawal id and the budgets. -/
def natCellValue (n : Nat) : ByteArray :=
  ByteArray.mk (Encodable.encode (T := Nat) n).toArray

/-- The byte form of a registry cell: the public key wrapped in the
    CBE byte-string encoder.  The 9-byte head is present even for a
    zero-length key, which is what keeps present-empty distinct from
    absent. -/
def keyCellValue (pk : Authority.PublicKey) : ByteArray :=
  ByteArray.mk (Encodable.encode (T := ByteArray) pk).toArray

/-- The byte form of a local-policy cell. -/
def policyCellValue (p : Authority.LocalPolicy) : ByteArray :=
  ByteArray.mk (Encodable.encode (T := Authority.LocalPolicy) p).toArray

/-- The byte form of a consumed-deposit cell. -/
def depositCellValue (rec : Bridge.DepositRecord) : ByteArray :=
  ByteArray.mk (Bridge.DepositRecord.encode rec).toArray

/-- The byte form of a pending-withdrawal cell. -/
def withdrawalCellValue (pw : Bridge.PendingWithdrawal) : ByteArray :=
  ByteArray.mk (Bridge.PendingWithdrawal.encode pw).toArray

/-! ## Reader reductions

One equation per cell kind, naming the constructor the reader emits.
All `rfl`; they exist so downstream proofs rewrite by kind instead of
unfolding the fifteen-arm match. -/

/-- A balance cell reads the amount head over `getBalance`. -/
theorem getCellValue_balance (es : ExtendedState) (r : ResourceId) (a : ActorId) :
    getCellValue es (.balance r a) = amountCellValue (LegalKernel.getBalance es.base r a) := rfl

/-- A nonce cell reads the uint head over `expectsNonce`. -/
theorem getCellValue_nonce (es : ExtendedState) (a : ActorId) :
    getCellValue es (.nonce a) = natCellValue (Authority.expectsNonce es a) := rfl

/-- A registry cell reads the wrapped key, or the absent marker. -/
theorem getCellValue_registry (es : ExtendedState) (a : ActorId) :
    getCellValue es (.registry a) =
      (match es.registry[a]? with
       | some pk => keyCellValue pk
       | none    => ByteArray.empty) := rfl

/-- A local-policy cell reads the encoded policy, or the absent
    marker.  Keyed off the map, not `lookup`. -/
theorem getCellValue_localPolicy (es : ExtendedState) (a : ActorId) :
    getCellValue es (.localPolicy a) =
      (match es.localPolicies[a]? with
       | some p => policyCellValue p
       | none   => ByteArray.empty) := rfl

/-- The next-withdrawal-id cell reads the uint head over the
    counter. -/
theorem getCellValue_bridgeNextWdId (es : ExtendedState) :
    getCellValue es .bridgeNextWdId = natCellValue es.bridge.nextWdId := rfl

/-- A budget cell reads the uint head over the balance. -/
theorem getCellValue_budget (es : ExtendedState) (a : ActorId) :
    getCellValue es (.budget a) = natCellValue (es.budgets.balance a) := rfl

/-- The consumed-deposit cell's `contains` guard is redundant: a key
    the map does not hold reads `none` through `getElem?` anyway.
    Stated so the diagonal locality case reasons about one lookup
    rather than a lookup and a membership test that must agree. -/
theorem getCellValue_bridgeConsumed (es : ExtendedState) (d : DepositId) :
    getCellValue es (.bridgeConsumed d) =
      (match es.bridge.consumed[d]? with
       | some rec => depositCellValue rec
       | none     => ByteArray.empty) := by
  show (if es.bridge.consumed.contains d then _ else _) = _
  rw [Std.TreeMap.contains_eq_isSome_getElem?]
  cases h : es.bridge.consumed[d]? <;> simp [depositCellValue]

/-- A pending-withdrawal cell reads the encoded payload, or the
    absent marker. -/
theorem getCellValue_bridgePending (es : ExtendedState) (w : WithdrawalId) :
    getCellValue es (.bridgePending w) =
      (match es.bridge.pending[w]? with
       | some pw => withdrawalCellValue pw
       | none    => ByteArray.empty) := rfl

/-! ## What a cell holds

`getCellValue` gives a cell's bytes.  `cellDatum` gives what they
encode, which is what a predicate over the state reads: two states with
the same datum at a cell cannot be told apart there. -/

/-- What one cell holds, by the shape of its encoding. -/
inductive CellDatum where
  /-- A value in wei, under the amount head. -/
  | amount (n : Nat)
  /-- A counter, a cost or a budget, under the uint head. -/
  | counter (n : Nat)
  /-- A registered key, if any. -/
  | key (pk : Option Authority.PublicKey)
  /-- A declared policy, if any. -/
  | policy (p : Option Authority.LocalPolicy)
  /-- A consumed deposit's record, if any. -/
  | deposit (rec : Option Bridge.DepositRecord)
  /-- A pending withdrawal, if any. -/
  | withdrawal (pw : Option Bridge.PendingWithdrawal)
  /-- A room, if any. -/
  | room (r : Option Room)
  /-- The turn a member's role was written, if it is a member. -/
  | role (since : Option Turn)
  /-- A proposal, if any. -/
  | proposal (p : Option Proposal)
  /-- A vote, if any. -/
  | vote (c : Option Choice)
  /-- The swap pool, if it had an order. -/
  | pool (p : Option Swaps.Pool)
  /-- A swap round, if it has unpaid orders. -/
  | round (r : Option Swaps.RoundRecord)
  /-- A swap order, if any. -/
  | order (o : Option Swaps.Order)
  /-- A record, if there is one. -/
  | record (k : RecordKey) (v : Option k.Value)

/-- Two records at one key are one. -/
theorem CellDatum.record_inj {k : RecordKey} {v w : Option k.Value}
    (h : CellDatum.record k v = .record k w) : v = w :=
  eq_of_heq (CellDatum.record.inj h).2

/-- The bytes that encode a datum; an absent entry has none. -/
def CellDatum.value : CellDatum → ByteArray
  | .amount n      => amountCellValue n
  | .counter n     => natCellValue n
  | .key pk        => pk.elim .empty keyCellValue
  | .policy p      => p.elim .empty policyCellValue
  | .deposit rec   => rec.elim .empty depositCellValue
  | .withdrawal pw => pw.elim .empty withdrawalCellValue
  | .room r        => entryCellValue r
  | .role since    => entryCellValue since
  | .proposal p    => entryCellValue p
  | .vote c        => entryCellValue c
  | .pool p        => entryCellValue p
  | .round r       => entryCellValue r
  | .order o       => entryCellValue o
  | .record _ v    => Records.bytes v

/-- What a state holds at a cell. -/
def cellDatum (es : ExtendedState) : CellTag → CellDatum
  | .balance r a                => .amount (LegalKernel.getBalance es.base r a)
  | .nonce a                    => .counter (Authority.expectsNonce es a)
  | .registry a                 => .key es.registry[a]?
  | .localPolicy a              => .policy es.localPolicies[a]?
  | .bridgeConsumed d           => .deposit es.bridge.consumed[d]?
  | .bridgePending w            => .withdrawal es.bridge.pending[w]?
  | .bridgeNextWdId             => .counter es.bridge.nextWdId
  | .budget a                   => .counter (es.budgets.balance a)
  | .room r                     => .room (es.governance.room? r)
  | .role r a                   => .role (es.governance.role? r a)
  | .proposal r n               => .proposal (es.governance.proposal? r n)
  | .vote r n a                 => .vote (es.governance.vote? r n a)
  | .swapPool                   => .pool es.swaps.pool
  | .swapRound n                => .round (es.swaps.round? n)
  | .swapOrder n r a            => .order (es.swaps.order? n r a)
  | .record k                   => .record k (es.records.get k)

/-- A cell's bytes encode what it holds. -/
theorem getCellValue_eq_value (es : ExtendedState) (t : CellTag) :
    getCellValue es t = (cellDatum es t).value := by
  cases t with
  | registry a => rw [getCellValue_registry]; simp only [cellDatum]; cases es.registry[a]? <;> rfl
  | localPolicy a =>
    rw [getCellValue_localPolicy]; simp only [cellDatum]; cases es.localPolicies[a]? <;> rfl
  | bridgeConsumed d =>
    rw [getCellValue_bridgeConsumed]; simp only [cellDatum]; cases es.bridge.consumed[d]? <;> rfl
  | bridgePending w =>
    rw [getCellValue_bridgePending]; simp only [cellDatum]; cases es.bridge.pending[w]? <;> rfl
  | _ => rfl

/-- A partial reader of a bundle's proven pre-values, keyed by cell.

    PARTIAL is the load-bearing half: a derivation reading a cell the
    bundle does not open must produce nothing rather than a default, so
    an omitted opening cannot be passed off as a zero. -/
abbrev CellValueReader := CellTag → Option ByteArray

/-! ## Locality

The store law the fold consumes.  Note the hypothesis is tag
disequality, not key disequality: `smtCellKey t ≠ smtCellKey t₀`
implies `t ≠ t₀` by congruence, so a caller holding the key form can
use this without any injectivity assumption. -/

/-- Writing one entry leaves the others alone. -/
theorem getElem?_writeEntry_ne {κ α : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp]
    [Std.LawfulEqCmp cmp] [Encodable α] (m : Std.TreeMap κ α cmp) {k k' : κ} (value : ByteArray)
    (h : k' ≠ k) : (writeEntry m k' value)[k]? = m[k]? := by
  have hc : cmp k' k ≠ .eq := fun he => h (Std.LawfulEqCmp.eq_of_compare he)
  unfold writeEntry
  split
  · rw [Std.TreeMap.getElem?_erase, ite_eq_right hc]
  · split
    · rw [Std.TreeMap.getElem?_insert, ite_eq_right hc]
    · rfl

set_option linter.unusedSimpArgs false in
/-- **Writing one cell leaves what every other cell holds alone.**

    Off the diagonal the write lands on a sub-state component the read
    does not look at; along it, the underlying map's
    write-at-another-key equation does the work.  The bridge kinds all
    read `es.bridge`, so the case analysis runs at the granularity of
    the cell, not of the `ExtendedState` field.

    The linter option is scoped to this proof and is about the shared
    automation, not the statement: one argument list serves every tag
    pair, so some argument is necessarily idle in some of them. -/
theorem cellDatum_setCell_ne (es : ExtendedState) (t t₀ : CellTag) (v : ByteArray)
    (h : t ≠ t₀) :
    cellDatum (setCell es t₀ v) t = cellDatum es t := by
  -- A record leaves the other records alone, and everything else.
  by_cases hr₀ : ∃ k, t₀ = .record k
  · obtain ⟨k₀, rfl⟩ := hr₀
    cases t with
    | record k => exact congrArg _ (Records.get_write_ne _ _ fun he => h (congrArg _ he))
    | _ => rfl
  by_cases hr : ∃ k, t = .record k
  · obtain ⟨k, rfl⟩ := hr
    cases t₀ <;> first
      | rfl
      | exact absurd ⟨_, rfl⟩ hr₀
      | (simp only [setCell]; repeat' first | rfl | split)
  by_cases hk : t₀.kindIndex = t.kindIndex
  · -- Same kind: the mismatched pairs die on the index, the singleton
    -- kinds on `h`, and the seven keyed kinds are the map lemmas.
    cases t <;> cases t₀ <;> simp only [CellTag.kindIndex] at hk <;>
      first
        | exact absurd ⟨_, rfl⟩ hr₀
        | exact absurd ⟨_, rfl⟩ hr
        | omega
        | exact absurd rfl h
        | skip
    next r a r' a' =>
      have hne : r' ≠ r ∨ a' ≠ a := by
        by_cases hr : r' = r
        · exact Or.inr (fun ha => h (by rw [hr, ha]))
        · exact Or.inl hr
      simp only [setCell]
      split
      · simp only [cellDatum, LegalKernel.getBalance_setBalance_other _ _ _ _ _ _ hne]
      · rfl
    next a a' =>
      have hne : a' ≠ a := fun he => h (by rw [he])
      simp only [setCell]
      split
      · simp only [cellDatum, Authority.expectsNonce,
          LegalKernel.RBMap.find?_insert_other _ a' a _ hne]
      · rfl
    next a a' =>
      have hne : a' ≠ a := fun he => h (by rw [he])
      simp only [setCell]
      split
      · rfl
      · split
        · simp only [cellDatum, LegalKernel.RBMap.find?_insert_other _ a' a _ hne]
        · rfl
    next a a' =>
      have hne : a' ≠ a := fun he => h (by rw [he])
      have : compare a' a ≠ .eq := fun he => hne (Std.LawfulEqCmp.eq_of_compare he)
      simp only [setCell]
      split
      · simp [cellDatum, Authority.LocalPolicies.revoke, Std.TreeMap.getElem?_erase, this]
      · split
        · simp only [cellDatum, Authority.LocalPolicies.declare,
            LegalKernel.RBMap.find?_insert_other _ a' a _ hne]
        · rfl
    next d d' =>
      have hne : d' ≠ d := fun he => h (by rw [he])
      simp only [setCell]
      split
      · rfl
      · split
        · simp only [cellDatum, Bridge.BridgeState.markConsumed,
            LegalKernel.RBMap.find?_insert_other _ d' d _ hne]
        · rfl
    next w w' =>
      have hne : w' ≠ w := fun he => h (by rw [he])
      simp only [setCell]
      split
      · rfl
      · split
        · simp only [cellDatum, LegalKernel.RBMap.find?_insert_other _ w' w _ hne]
        · rfl
    next a a' =>
      have hne : a' ≠ a := fun he => h (by rw [he])
      simp only [setCell]
      split
      · simp only [cellDatum, BudgetState.balance_insert, ite_eq_right hne]
      · rfl
    all_goals
      refine congrArg _ (getElem?_writeEntry_ne _ _ fun he => h ?_)
      simp_all
  · -- Different kind: after both tags are concrete the write is a
    -- record update of one component and the read a projection of a
    -- different one, so each pair reduces.
    cases t <;> cases t₀ <;> simp only [CellTag.kindIndex] at hk <;>
      first
        | exact absurd ⟨_, rfl⟩ hr₀
        | exact absurd ⟨_, rfl⟩ hr
        | exact absurd trivial hk
        | rfl
        | (simp only [setCell]; split <;> first | rfl | (split <;> rfl))

/-- **Writing one cell leaves every other cell's value alone.** -/
@[headline "B-3" "Writing one cell leaves the rest"]
theorem getCellValue_setCell_ne (es : ExtendedState) (t t₀ : CellTag) (v : ByteArray)
    (h : t ≠ t₀) :
    getCellValue (setCell es t₀ v) t = getCellValue es t := by
  rw [getCellValue_eq_value, getCellValue_eq_value, cellDatum_setCell_ne es t t₀ v h]

end FaultProof
end LegalKernel
