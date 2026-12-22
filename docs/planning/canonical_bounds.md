# Canonical bounds: what bounds each field (BD.1)

`ExtendedState.CanonicalBounds` (`LegalKernel/FaultProof/CanonicalBounds.lean`)
has 13 fields.  Each says one encoded width fits its CBE head: `< 2^64`
for the 9-byte uint head (sizes, identifiers, counters) and
`< 2^256` for the 33-byte amount head (wei amounts).  Every
cell-determination and terminal-step theorem carries the bundle as a
hypothesis.  `Runtime.canonicalBounds_of_runtimeReachable` (BD.3)
discharges it for every state a runtime trace reaches from a canonical
start with room for the trace (`Runtime.HeadRoom`).  This table says,
field by field, what keeps the field inside its head.

It was compiled from the tree at v0.14.6, and updated by BD.2a at
v0.14.13, by reading every writer of
each component: `Laws/*`, `Bridge/Admissible.lean` (deposit, withdraw,
top-up, budget gates), `Bridge/State.lean` (`markConsumed`,
`appendWithdrawal`), `Disputes/Evidence.lean` and
`Authority/SignedAction.lean` (registry and local-policy writes),
`Authority/Nonce.lean` (`advanceNonce`, `advanceEpoch`) and
`Authority/ActorBudget.lean`.

## The four answers

* **Law** — a conjunct of a law's `pre` keeps the field under its
  head, so `step_impl` is a no-op on a crossing.  Discharged for
  reachable states by a preservation lemma.
* **Trace** — each admitted step grows the field by at most a constant
  (one nonce, one epoch, one log index), so after `n`
  steps it is at most a constant times `n` plus its genesis value.  The
  honest statement is step-indexed, as
  `FaultProof.expectsNonce_le_of_reachableIn` already is: the bound
  holds for traces shorter than about `2^64 / k`, never
  unconditionally.
* **Genesis** — no action writes the field; it keeps its genesis value,
  so a bounded genesis bounds it.
* **Gate** — `Authority.widthGate` refuses the action before anything
  is applied.  It runs first in the budget gate chain, which both the
  runtime (`apply_bridge_admissible_with_budget`) and the fault-proof
  core (`budgetGateAdmits`) evaluate, and the adjudicated step evaluates
  it too, so a crossing write is a no-op
  (`Runtime.runtimeFold_skips_crossing`,
  `FaultProof.stepFunction_of_crossing`) and a sequencer that skips the
  check loses the dispute.  BD.2a added it for the fields nothing
  bounded.

## The table

| # | Field | Bound | What bounds it today | Register |
|---|---|---|---|---|
| 1 | `base_amt` | Law | `Laws.AmountBounded` (`< maxAmount = 2^256`) on every crediting law; DISCHARGED by `FaultProof.canonicalBounds_base_amt_of_reachable` | closed |
| 2 | `nonces_val` | Trace | Each step advances one nonce by one: `expectsNonce_le_of_reachableIn` (step-indexed, owed a witness by CB.5) | A19-canonical-bounds |
| 3 | `registry_size` | Gate | `registeredKeyFits`: `registerIdentity` and `replaceKey` admit only a 33-byte compressed key, the check the genesis-key sidecar makes | A19-canonical-bounds |
| 4 | `lp_pol` | Gate | `declareLocalPolicy` requires `LocalPolicy.fieldsBounded` (through `Action.fieldsBounded`): at most 1,024 bytes encoded, and every count and field under its head; `capAmount`, a wei amount, rides the 33-byte amount head | A22-13 closed |
| 5 | `bs_cons_id` | Gate | `Action.fieldsBounded` requires `depositId < 2^64` | A19-canonical-bounds |
| 6 | `bs_cons_rec` | Law and gate | `resource` is a `UInt64`, so it is bounded by type.  `userAmount` is bounded by the law (`AmountBounded` on the recipient's credit) and, with `poolAmount < 2^256` and `budgetGrant < 2^64`, by `Action.fieldsBounded` | A19-canonical-bounds |
| 7 | `bs_pend_id` | Trace | Keys are `nextWdId` values (field 9) | A19-canonical-bounds |
| 8 | `bs_pend_wd` | Law and trace | `resource` is bounded by type; `amount <= getBalance < 2^256` by `withdraw`'s `pre` and `BalancesBounded`; `l2LogIndex` is the log position (trace); `wdId` is overwritten with the key by `appendWithdrawal` (trace) | A19-canonical-bounds |
| 9 | `bs_nxt` | Gate | `withdrawalIdFits`: a withdrawal is refused when the bumped counter would reach `2^64` (`runtimeStep_nextWdId_fits`) | A19-canonical-bounds |
| 10 | `bs_tvlCap` | Genesis | No action writes it (`Bridge/Admissible.lean`: the mirror fields are constant under every action) | A19-canonical-bounds |
| 11 | `bs_totalLocked` | Genesis | Same as 10 | A19-canonical-bounds |
| 12 | `eb_val` | Trace (epoch), Gate (balance) | `lastSeenEpoch` is the current epoch, which `advanceEpoch` raises by at most one per step (trace).  `budgetCreditFits` refuses a grant that would lift the credited balance to `2^64`, on all three granting actions; preserved by every accepted step from a genesis whose free tier fits (`runtimeStep_budgetsFit`) | A22-14, A22-15, A22-46 closed |
| 13 | `bp_val` | Genesis and trace | `freeTier` and `actionCost` keep their genesis values (`mkBounded` clamps the cost to at least 1); `currentEpoch` rises by at most one per step | A19-canonical-bounds |

The first draft had twelve more fields, for the length of each map and
the framed size of each inner map and record.  Only the injectivity of
the whole-map encodings needed them, and nothing commits to those
encodings since the cell root replaced the concatenated commitment
(deleted 2026-12-22 with the fields).

## Totals

* Law: 1 field fully (`base_amt`), plus the amount parts of 6 and 8.
* Trace: 2 fields (2, 7), plus the index part of 8, the epoch part of
  12 and the epoch part of 13.
* Genesis: 2 fields (10, 11), plus the policy scalars of 13.
* Gate: 4 fields (3, 4, 5, 9), plus `poolAmount` and
  `budgetGrant` in 6 and `budgetBalance` in 12.

## Where the gate runs

The gate is BD.2a and the theorem is BD.3, which takes the "Trace" rows
from `HeadRoom`, the "Gate" and "Law" rows from admission, and the
"Genesis" rows from the canonical start.  BD.2b put the gate in the
adjudicated step: `stepFunction` leaves the state alone where
`widthGate` refuses (`stepFunction_of_crossing`), the Lean verifier
evaluates the same `widthGateAt` on the cells its bundle opens, and
`KnomosisStepVMRoot._writesFit` mirrors it, checked by the generated
step corpus on every kind that can cross.  The Rust runtime evaluates no
step, so it has nothing to mirror.
