# Canonical bounds: what bounds each field (BD.1)

`ExtendedState.CanonicalBounds` (`LegalKernel/FaultProof/Commit.lean`)
has 25 fields.  Each says one encoded width fits its CBE head: `< 2^64`
for the 9-byte uint head (lengths, sizes, identifiers, counters) and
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
  (one nonce, one map entry per touched key, one epoch), so after `n`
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
  core (`budgetGateAdmits`) evaluate, so a crossing write is a no-op
  (`Runtime.runtimeFold_skips_crossing`) and a sequencer that skips the
  check loses the dispute.  BD.2a added it for the seven fields nothing
  bounded.

## The table

| # | Field | Bound | What bounds it today | Register |
|---|---|---|---|---|
| 1 | `base_outer_len` | Trace | One new resource key per credited resource per step; the bulk laws only credit existing holders | A19-canonical-bounds |
| 2 | `base_inner_len` | Trace | A step credits a constant number of new actors (transfer receiver, mint/deposit recipient, the pool and reserve legs of `depositWithFee`, the swap legs); `distributeOthers` and `proportionalDilute` credit only actors already present, at most `maxRecipientsPerBulkAction` | A19-canonical-bounds |
| 3 | `base_amt` | Law | `Laws.AmountBounded` (`< maxAmount = 2^256`) on every crediting law; DISCHARGED by `FaultProof.canonicalBounds_base_amt_of_reachable` | closed |
| 4 | `base_inner_size` | Trace | Follows from 2: each entry is a fixed-width actor head plus an amount head, so the framed size is a constant times the entry count | A19-canonical-bounds |
| 5 | `nonces_len` | Trace | `advanceNonce` adds at most the signer per step | A19-canonical-bounds |
| 6 | `nonces_val` | Trace | Each step advances one nonce by one: `expectsNonce_le_of_reachableIn` (step-indexed, owed a witness by CB.5) | A19-canonical-bounds |
| 7 | `registry_len` | Trace | `registerIdentity` / `replaceKey` insert one key per step | A19-canonical-bounds |
| 8 | `registry_size` | Gate | `registeredKeyFits`: `registerIdentity` and `replaceKey` admit only a 33-byte compressed key, the check the genesis-key sidecar makes | A19-canonical-bounds |
| 9 | `lp_len` | Trace | `declareLocalPolicy` adds at most the signer per step | A19-canonical-bounds |
| 10 | `lp_size` | Gate | Follows from 11: a `fieldsBounded` policy encodes to at most `MAX_POLICY_ENCODE_BYTES` (`LocalPolicy.encode_size_bound`) | A19-canonical-bounds |
| 11 | `lp_pol` | Gate | `declareLocalPolicy` requires `LocalPolicy.fieldsBounded` (through `Action.fieldsBounded`): clause count `<= 64` and every clause field under its head; `capAmount`, a wei amount, rides the 33-byte amount head | A22-13 closed |
| 12 | `bs_cons_len` | Trace | One `markConsumed` per deposit | A19-canonical-bounds |
| 13 | `bs_cons_id` | Gate | `Action.fieldsBounded` requires `depositId < 2^64` | A19-canonical-bounds |
| 14 | `bs_cons_size` | follows | Fixed-width record, so it follows from 15 | A19-canonical-bounds |
| 15 | `bs_cons_rec` | Law and gate | `resource` is a `UInt64`, so it is bounded by type.  `userAmount` is bounded by the law (`AmountBounded` on the recipient's credit) and, with `poolAmount < 2^256` and `budgetGrant < 2^64`, by `Action.fieldsBounded` | A19-canonical-bounds |
| 16 | `bs_pend_len` | Trace | One `appendWithdrawal` per withdrawal | A19-canonical-bounds |
| 17 | `bs_pend_id` | Trace | Keys are `nextWdId` values (field 20) | A19-canonical-bounds |
| 18 | `bs_pend_size` | follows | Fixed-width record, so it follows from 19 | A19-canonical-bounds |
| 19 | `bs_pend_wd` | Law and trace | `resource` is bounded by type; `amount <= getBalance < 2^256` by `withdraw`'s `pre` and `BalancesBounded`; `l2LogIndex` is the log position (trace); `wdId` is overwritten with the key by `appendWithdrawal` (trace) | A19-canonical-bounds |
| 20 | `bs_nxt` | Gate | `withdrawalIdFits`: a withdrawal is refused when the bumped counter would reach `2^64` (`runtimeStep_nextWdId_fits`) | A19-canonical-bounds |
| 21 | `bs_tvlCap` | Genesis | No action writes it (`Bridge/Admissible.lean`: the mirror fields are constant under every action) | A19-canonical-bounds |
| 22 | `bs_totalLocked` | Genesis | Same as 21 | A19-canonical-bounds |
| 23 | `eb_len` | Trace | A step touches at most the signer's and one recipient's budget | A19-canonical-bounds |
| 24 | `eb_val` | Trace (epoch), Gate (balance) | `lastSeenEpoch` is the current epoch, which `advanceEpoch` raises by at most one per step (trace).  `budgetCreditFits` refuses a grant that would lift the credited balance to `2^64`, on all three granting actions; preserved by every accepted step from a genesis whose free tier fits (`runtimeStep_budgetsFit`) | A22-14, A22-15, A22-46 closed |
| 25 | `bp_val` | Genesis and trace | `freeTier` and `actionCost` keep their genesis values (`mkBounded` clamps the cost to at least 1); `currentEpoch` rises by at most one per step | A19-canonical-bounds |

## Totals

* Law: 1 field fully (`base_amt`), plus the amount parts of 15 and 19.
* Trace: 11 fields (1, 2, 4, 5, 6, 7, 9, 12, 16, 17, 23), plus the
  index parts of 19, the epoch part of 24 and the epoch part of 25.
* Genesis: 2 fields (21, 22), plus the policy scalars of 25.
* Gate: 5 fields (8, 10, 11, 13, 20), plus `poolAmount` and
  `budgetGrant` in 15 and `budgetBalance` in 24.
* Fields 14 and 18 follow from 15 and 19.

## What is left

The Lean side is complete: the gate is BD.2a and the theorem is BD.3,
which takes the "Trace" rows from `HeadRoom`, the "Gate" and "Law" rows
from admission, and the "Genesis" rows from the canonical start.  BD.2b
mirrors the gate in Solidity and Rust; until then the L1 step VM does
not check the widths itself.
