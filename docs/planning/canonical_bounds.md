# Canonical bounds: what bounds each field (BD.1)

`ExtendedState.CanonicalBounds` (`LegalKernel/FaultProof/Commit.lean`)
has 25 fields.  Each says one encoded width fits its CBE head: `< 2^64`
for the 9-byte uint head (lengths, sizes, identifiers, counters) and
`< 2^256` for the 33-byte amount head (wei amounts).  Every
cell-determination and terminal-step theorem carries the bundle as a
hypothesis; BD.3 (`canonicalBounds_of_reachable`) is to discharge it
for reachable states.  This table says, field by field, what in the
tree today keeps the field inside its head, which is what BD.2a and
BD.3 start from.

It was compiled from the tree at v0.14.6 by reading every writer of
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
* **Nothing** — only the submitted payload limits the field, and no
  admission gate checks it.  `Action.fieldsBounded`
  (`Encoding/Action.lean`) states the right widths, and the CBE
  decoder cannot produce a wider number, but no theorem says a decoded
  action satisfies it and no admission gate requires it, so in Lean a
  crossing write is admitted.  These are BD.2a's work.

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
| 8 | `registry_size` | Nothing | The key is the action's payload; `registerIdentity` and `replaceKey` have `pre = True` and admission checks no length.  Only the genesis-key sidecar (`Runtime/GenesisKeySidecar.lean`) insists on a 33-byte compressed key | A19-canonical-bounds |
| 9 | `lp_len` | Trace | `declareLocalPolicy` adds at most the signer per step | A19-canonical-bounds |
| 10 | `lp_size` | Nothing | The policy is the action's payload; `declareLocalPolicy` checks neither its clause count nor its encoded size | A19-canonical-bounds |
| 11 | `lp_pol` | Nothing | `LocalPolicy.fieldsBounded` (clause count `<= 64`, every clause field under its head) is never checked at admission; `capAmount` is a wei amount on the 8-byte head | A22-13 |
| 12 | `bs_cons_len` | Trace | One `markConsumed` per deposit | A19-canonical-bounds |
| 13 | `bs_cons_id` | Nothing | `depositId` is the relayed L1 deposit id; admission checks only that it is fresh (`depositId ∉ consumed`).  The L1 counter makes a real id small, but Lean does not know it | A19-canonical-bounds |
| 14 | `bs_cons_size` | follows | Fixed-width record, so it follows from 15 | A19-canonical-bounds |
| 15 | `bs_cons_rec` | Partly law, partly nothing | `resource` is a `UInt64`, so it is bounded by type.  `userAmount` is bounded by the law (`AmountBounded` on the recipient's credit).  `poolAmount` is NOT: `depositWithFee`'s `pre` bounds `poolAmount - seedAmount` and `seedAmount` separately, so `poolAmount` can reach `2 * maxAmount - 2`.  `budgetGrant` is bounded by nothing (the L1's `MAX_BUDGET_PER_DEPOSIT` clamp has no Lean counterpart) | A19-canonical-bounds |
| 16 | `bs_pend_len` | Trace | One `appendWithdrawal` per withdrawal | A19-canonical-bounds |
| 17 | `bs_pend_id` | Trace | Keys are `nextWdId` values (field 20) | A19-canonical-bounds |
| 18 | `bs_pend_size` | follows | Fixed-width record, so it follows from 19 | A19-canonical-bounds |
| 19 | `bs_pend_wd` | Law and trace | `resource` is bounded by type; `amount <= getBalance < 2^256` by `withdraw`'s `pre` and `BalancesBounded`; `l2LogIndex` is the log position (trace); `wdId` is overwritten with the key by `appendWithdrawal` (trace) | A19-canonical-bounds |
| 20 | `bs_nxt` | Trace | `appendWithdrawal` increments it by one | A19-canonical-bounds |
| 21 | `bs_tvlCap` | Genesis | No action writes it (`Bridge/Admissible.lean`: the mirror fields are constant under every action) | A19-canonical-bounds |
| 22 | `bs_totalLocked` | Genesis | Same as 21 | A19-canonical-bounds |
| 23 | `eb_len` | Trace | A step touches at most the signer's and one recipient's budget | A19-canonical-bounds |
| 24 | `eb_val` | Trace (epoch), Nothing (balance) | `lastSeenEpoch` is the current epoch, which `advanceEpoch` raises by at most one per step (trace).  `budgetBalance` is raised by `topUp` with no ceiling: the grant (`budgetIncrement`, or a deposit's `budgetGrant`) is any `Nat`, and repeated top-ups add without limit, so the cell truncates mod `2^64` | A22-14, A22-15, A22-46 |
| 25 | `bp_val` | Genesis and trace | `freeTier` and `actionCost` keep their genesis values (`mkBounded` clamps the cost to at least 1); `currentEpoch` rises by at most one per step | A19-canonical-bounds |

## Totals

* Law: 1 field fully (`base_amt`), plus the amount parts of 15 and 19.
* Trace: 12 fields (1, 2, 4, 5, 6, 7, 9, 12, 16, 17, 20, 23), plus the
  index parts of 19, the epoch part of 24 and the epoch part of 25.
* Genesis: 2 fields (21, 22), plus the policy scalars of 25.
* Nothing: 5 fields (8, 10, 11, 13, and `budgetBalance` in 24), plus
  `poolAmount` and `budgetGrant` in 15.
* Fields 14 and 18 follow from 15 and 19.

## What BD.2a has to add

Each "Nothing" row needs a conjunct of `pre` or of admission, so that a
crossing write is a no-op (BD.2a's exit):

1. Key length: `registerIdentity` / `replaceKey` admit only a 33-byte
   compressed key, the same check the genesis sidecar makes (field 8).
2. Policy width: `declareLocalPolicy` requires
   `LocalPolicy.fieldsBounded`, and `capAmount` moves to the amount
   head or is capped below `2^64` (fields 10 and 11, A22-13).
3. Deposit id: `depositId < 2^64` at deposit admission (field 13).
4. Pool amount: `depositWithFee`'s `pre` bounds `poolAmount` itself,
   not only its two legs (field 15).
5. Budget grant and balance: a ceiling on `budgetGrant`, and an
   epoch-budget ceiling so `topUp` cannot lift `budgetBalance` to
   `2^64` (fields 15 and 24, A22-14, A22-15, A22-46).

The simplest uniform fix for items 1 to 3 and the width half of 5 is to
make `Action.fieldsBounded` an admission conjunct; items 4 and the
ceiling half of 5 are value bounds that need their own conjuncts.
BD.3 then discharges the "Trace" rows step-indexed, in the form of
`expectsNonce_le_of_reachableIn`, and the "Genesis" rows from a
bounded genesis.
