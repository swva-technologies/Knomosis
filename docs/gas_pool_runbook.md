<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Knomosis Gas-Pool Operator Runbook

This document is the operator-facing companion to the Genesis-Plan §15E
amendment: what bounds the bridge's exposure to BOLD (§1), what to watch
(§2), the optional fair scheduler of `knomosis-host` (§3), what the L1
operations cost (§4), and what a poster earns (§5).

---

## 1. What bounds a loss in BOLD

Nobody can pause the bridge or change a limit.  Two rules hold on their own,
and neither touches ETH deposits or any withdrawal.

**The limit.**  What is locked in BOLD, `lockedOf(1)` (deposits less
withdrawals), never goes above `limitOf(1)`, which rises by a fixed amount with
each block.  A deposit past it reverts `LimitReached`; a withdrawal, or time,
makes room.  ETH has its own, `limitOf(0)`.

**The end of BOLD deposits.**  Liquity V2 keeps one `TroveManager` for each
collateral, and `shutdownTime` in it is set when that branch is shut down
and never cleared.  From then on no BOLD is lent against that collateral and
its loans are wound up, so what backs BOLD has changed for good.  Anybody may then call `closeBoldCircuitIfAnyLiquityBranchShutdown()`, and
every later deposit of BOLD reverts `BoldDepositPaused`.  It cannot be
undone.  The pinned addresses:

| Branch | `TroveManager` address                       |
|--------|----------------------------------------------|
| ETH    | `0x7bcb64B2c9206a5B699eD43363f6F98D4776Cf5A` |
| wstETH | `0xA2895d6A3bf110561Dfe4b71cA539d84e1928B22` |
| rETH   | `0xb2B2ABEb5C357a234363FF5D180912D319e3e19e` |

  * One branch that is shut down is enough, whatever the others answer.
  * With none shut down the call reverts `NoLiquityBranchShutdown`, or
    `LiquityV2ReadFailed` if one of them could not be read: it reverted, has
    no code, answered in another shape or used more than 100,000 gas.
  * A price of BOLD away from a dollar closes nothing.  A deposit is worth
    what was deposited, and the depositor chose it.
  * On mainnet the constructor refuses to take BOLD unless all three have
    code.  Elsewhere there is no Liquity V2, and only the cap holds.

---

## 2. Monitoring checklist

* `knomosis-l1 --check` (`docs/operations_runbook.md`) reports when more than
  90% of `limitOf(id)` is locked, or the bridge has less than `lockedOf(id)`.
* On mainnet, watch `shutdownTime()` of the three TroveManagers and have a bot
  make the call above at once.  Alert on `BoldCircuitClosed`, which names
  the branch.
* Alert on `LiquityV2ReadFailed` from that bot.
* Watch the depth of the L2 swap pool: a thin side means a small swap moves
  the price far.

---

## 3. Fair sequencing (`knomosis-host`; optional, FQ Rung 0)

The `knomosis-host` admission front-end can run an optional per-actor
**fair scheduler** that bounds, under contention for the single serial
worker, the share any one connection can take of it — so a short-burst
flood delays only itself while honest connections keep their share and
their enqueue capacity, and a productive burst on an idle host is
throttled by nothing.  It is **default-OFF**; FIFO remains the baseline.

**Enabling it.**

```text
knomosis-host --listen 0.0.0.0:7654 --knomosis-binary … --knomosis-log … \
  --scheduler drr \
  --per-flow-cap 64 \      # max queued requests per connection (default 64)
  --max-flows 4096 \       # max distinct active connections (default 4096)
  --max-signers-per-conn 256 \  # Rung 1: distinct signers per connection (default 256)
  --max-conn-backlog 64    # Rung 1.5: per-connection total backlog (default = --per-flow-cap)
```

`--max-queue-depth <N>` (default 256) doubles as the DRR *global* cap
(total buffered requests).  The cap flags are ignored under
`--scheduler fifo`, but a nonsensical value (`--per-flow-cap 0`,
`--max-flows 0`) is rejected at startup regardless; under `--scheduler
drr` the host additionally requires `--per-flow-cap ≤ --max-queue-depth`.

**Observability.**  The fair worker logs an aggregate summary line
(`"fair scheduler summary"`) at shutdown and, while running, at most
once per 30 s when there has been activity — never per request.  Fields:
`dispatched`, `active_flows`, `active_signers`, `queued`, and the
per-reason rejection counters (`rejected_per_flow` / `rejected_max_flows`
/ `rejected_max_signers` / `rejected_conn_backlog` / `rejected_global`).
A rising `rejected_per_flow` indicates a single connection over-submitting
(it is back-pressured to its own share); a rising `rejected_global`
indicates the host is saturated overall.

**Safety + scope.**

  * **No mandatory wire change** and **no admissibility change.**
    `PROTOCOL_VERSION` is `2` (the FQ.9 Rung-1 amendment): v2 clients
    opt in to a per-frame signer hint via the `KNH2` preamble, and v1
    clients are unaffected (v2 is a strict superset).  The connection
    id — or the v2 signer hint — is a fairness routing hint that
    affects *order and `Busy`-drop only*, never which actions the
    kernel admits.
  * **When it bites.**  Fairness is keyed by connection, so it helps when
    distinct actors arrive on distinct connections and a connection
    carries multiple in-flight requests.  In a deployment where each
    request opens its own one-shot connection, every connection is a
    single-request flow and DRR coincides with FIFO; the shipped Rung-1
    signer-hint extension (v2 per-frame hints — the inner DRR tier)
    sharpens fairness for the single-upstream-connection topology.
  * **Reversible.**  Switch back with `--scheduler fifo` (or drop the
    flag) — the FIFO path is byte-for-byte unchanged.

See `docs/dev_history/GP.8_SEQUENCER_INTEGRATION_PLAN.md` §2 (design) and
§2.6 (the trust/safety invariants) for the full treatment.

### 3.1 Action budgets

A signed action pays for its slots from its signer's prepaid budget, and
most of that goes to whoever posted it (§5).  One unit is 1 gwei of ETH.
An actor gets units from an ETH deposit's fee, by signing
`topUpActionBudget`, which pays the gas pool, or by posting.  The credit
lands before the charge, so an empty budget is never stuck while its owner
holds ETH.  An actor who cannot pay is refused with `InsufficientBudget`.
Units do not expire, and `sellBudget` turns them back into L2 ETH.  There
is nothing to configure.

---

## 4. Gas economics (v1.3 L1 operations; WU GP.11.9)

Every v1.3 L1 operation — plus the `withdrawWithProof` exit legs that
complete a user's round trip — has a committed, CI-gated gas baseline
so deployments can budget L1 costs, UIs can quote bridging fees, and
review catches performance regressions mechanically.

### 4.1 Where the numbers come from

The deterministic forge suite
`solidity/test/BenchmarkGasV1_3.t.sol` measures each operation as a
single call from a staged, steady-state scenario (pool pre-warmed, AMM
seeded to a realistic 15 ETH : 45 000 BOLD depth, fee 100 bps, the
production-recommended `ammSeedRatioBps = 3000`, BOLD modelled by the
real vendored OpenZeppelin ERC-20 so allowance semantics carry real
costs).  The suite runs under forge's **isolated mode** (`--isolate`,
enforced by the make targets) — foundry's documented-accurate mode for
the `snapshotGas*` cheatcodes, in which every benchmarked call
executes as its own EVM transaction.  Two values are recorded per
benchmark:

* **User-transaction gas** (`vm.snapshotGasLastCall`) — the FULL
  transaction gas the user pays on L1: 21 000 intrinsic + EIP-2028
  calldata + execution, with EIP-3529 refunds netted and the
  transaction target pre-warmed (EIP-2929).  Test-harness overhead is
  excluded by construction.  This is measured, not modelled — the
  isolated-vs-unisolated deltas decode to the gas as
  `21 000 + calldata − refunds` on every GP.11.9 benchmark (e.g. a BOLD `depositERC20` +14 184 = 21 000 + 784 − 2 800
  reentrancy-guard reset − 4 800 allowance-clear refund).
* **Calldata gas** (`<name>.calldata_gas`) — the exact EIP-2028
  intrinsic cost (16/non-zero byte, 4/zero byte) of the canonical
  calldata the benchmark sent, as a breakdown of the total.  This
  matters: a `withdrawWithProof` carries a proof of about 1.3 kB, whose
  calldata alone costs ~14.4k, two orders of magnitude above the
  small-call rows.

The committed baseline is
`solidity/test/BenchmarkGasV1_3.gas-baseline.json`; the table in §4.2
is **generated from it** — measurement and documentation cannot drift
apart:

```bash
cd solidity
make snapshot-gas           # re-measure; promote the baseline; regenerate §4.2
make snapshot-gas-check     # the CI gate (see below)
make snapshot-gas-selftest  # behavioural self-tests for the gate + generator
```

**The CI gate** (`make snapshot-gas-check`, run by
`.github/workflows/ci-solidity.yml` on every PR touching
`solidity/**`) enforces, per the GP.11.9 plan rule:

* any per-benchmark gas **increase beyond 5% fails** (one-sided —
  exactly the plan's ">5 % increase fails CI");
* benchmark-set drift fails (a benchmark added, removed, or renamed
  without `make snapshot-gas` — stale baselines cannot linger);
* a §4.2 table out of sync with the committed baseline fails;
* improvements beyond 5% **warn** without failing: nobody's unrelated
  PR is blocked by somebody else's optimisation, but the nudge to
  ratchet the baseline (and table) keeps the documented numbers
  honest.

Baselines are stable only for the pinned toolchain (Foundry v1.11.0,
solc 0.8.36, the committed `foundry.toml`) — regenerate with exactly
that toolchain.

**Reading a row.**  The user-tx column is the measured transaction
gas; the only arithmetic left to the reader is pricing:

```text
usd ≈ user-tx gas × gas-price-gwei × eth-usd × 10⁻⁹
```

(To recover the execution component:
`execution ≈ user-tx − 21 000 − calldata + refunds`.)  Worked
examples at 30 gwei and $3 000/ETH: a first-time `depositETHWithFee`
is a measured 143 789 gas ≈ **$12.9** of L1 gas, which the user absorbs
in their bridging UX; the `withdrawWithProof` exit leg is a measured
105 303 gas for ETH and 121 653 for BOLD, ≈ **$9.5–10.9** (see §4.3).

### 4.2 Baseline table

<!-- BEGIN GP.11.9 GENERATED BASELINE TABLE (regenerate: cd solidity && make snapshot-gas) -->
*This table is generated from the committed baseline `solidity/test/BenchmarkGasV1_3.gas-baseline.json` by `solidity/scripts/generate_gas_runbook_table.py`; edit neither by hand.  The user-tx column is the value MEASURED under forge's isolated mode — the full transaction gas (intrinsic + calldata + execution, refunds netted); $ at 30 gwei and $3 000/ETH.*

| Operation (scenario) | User tx (gas, measured) | of which calldata (gas) | $ @ 30 gwei, $3k/ETH |
|---|---:|---:|---:|
| `depositETH` (v1.0 reference, first deposit) | 432 152 | 264 | ~$38.9 |
| `depositETHWithFee` (first deposit) | 435 882 | 404 | ~$39.2 |
| `depositETHWithFee` (repeat deposit) | 227 845 | 404 | ~$20.5 |
| `depositERC20` of BOLD (first deposit) | 465 373 | 912 | ~$41.9 |
| `depositERC20` of BOLD (repeat deposit) | 257 336 | 912 | ~$23.2 |
| `depositERC20` of BOLD with ETH for budget (repeat deposit) | 424 107 | 984 | ~$38.2 |
| BOLD `approve` (prerequisite, fresh allowance) | 127 881 | 644 | ~$11.5 |
| `buyWithdrawal` ETH | 169 838 | 1 756 | ~$15.3 |
| `buyWithdrawal` BOLD | 196 671 | 1 768 | ~$17.7 |
| `withdrawWithProof` ETH (24 siblings) | 117 116 | 14 536 | ~$10.5 |
| `withdrawWithProof` BOLD (24 siblings) | 140 125 | 14 548 | ~$12.6 |
| Auto-trigger close (first branch, ETH, in shutdown) | 136 195 | 64 | ~$12.3 |
| Auto-trigger close (last branch, rETH, in shutdown) | 152 523 | 64 | ~$13.7 |
| Auto-trigger probe (no shutdown — reverts) | 42 678 | 64 | ~$3.8 |
| `executeStepToRootMulti` (one action, 7 distinct cells) | 191 384 | 14 228 | ~$17.2 |
| `executeStepToRootMulti` (one action, one cell deduped, 6 cells) | 175 000 | 13 516 | ~$15.8 |
| `KnomosisInbox.post` (one full blob, after the first lap) | 76 331 | 356 | ~$6.9 |
| `KnomosisInbox.enqueue` (a transfer, after the first lap) | 101 078 | 780 | ~$9.1 |
| `KnomosisInbox.relay` (one full blob, after the first lap) | 100 388 | 356 | ~$9.0 |
| `KnomosisClaimChain.claim` (one blob, after the first lap) | 81 923 | 1 300 | ~$7.4 |
| `KnomosisClaimChain.join` (after the first lap) | 63 253 | 2 712 | ~$5.7 |
| `KnomosisClaimChain.settle` (one claim, no rival) | 128 592 | 3 224 | ~$11.6 |
| `KnomosisClaimChain.refute` (the dearest segment, in a ground state) | 8 262 606 | 1 516 212 | ~$743.6 |
| `KnomosisRefuter.advance` (one swap order, each cell 256 levels deep) | 5 770 247 | 1 523 980 | ~$519.3 |
<!-- END GP.11.9 GENERATED BASELINE TABLE -->

### 4.3 Cost-structure observations

Deltas between rows (useful when judging a future regression; all from
the committed baseline, which is why adjacent variant rows exist):

* **First-interaction premium ≈ 39k gas.**  A depositor's first deposit
  writes a fresh `depositNonce` slot, and the inbox gives the address its
  account number.  Quote first-time users the "first" rows.
* **The inbox is most of a deposit.**  It records each deposit as the
  action that credits it, so that no sequencer can leave it out: about 66k
  of a repeat deposit's gas, 17k of it only until the ring of records has
  gone round once, after 32 days.  Its fee comes on top: 20 000 gas at the base
  fee, more with a backlog.
* **Fee-split machinery overhead ≈ 4k gas.**  `depositETHWithFee`
  (first) minus the plain `depositETH` reference: the fee arithmetic,
  the AMM seed split, the longer action and receipt, and the slightly
  larger calldata, all-in.
* **BOLD premium ≈ 28k gas.**  `depositERC20` of BOLD minus
  `depositETHWithFee`: the `transferFrom` pull, the two `balanceOf`
  delta reads, the allowance write (its clear-to-zero refund already
  netted), and what is counted as locked in BOLD.
* **Budget with a token deposit ≈ 56k gas.**  `forBudget` adds the
  second, all-fee deposit in the same transaction, with its own entry in
  the inbox and its own fee.
* **Exact vs infinite approval: refunds can invert a per-transaction
  story.**  Clearing a BOLD allowance to zero earns a 4 800 EIP-3529
  refund, but per FLOW the exact-approval shape needs a fresh ~46k
  `approve` before every operation while the infinite shape pays its
  ~46k approve once — so infinite approval wins from the second
  operation onward.  The trade applies to BOLD's `depositERC20`.
* **The exit leg costs about what a repeat deposit does.**
  `withdrawWithProof` costs a measured ~105k for ETH and ~122k for BOLD,
  of which ~14.4k is calldata.  The benchmark's proof has 24 siblings,
  what a state of some 16 million cells asks for; each doubling of the
  state adds one more, some 500 gas of calldata and one hash.  Operators
  quoting "bridging cost" should quote deposit + withdrawal.
* **Keeper-probe budgeting.**  The no-shutdown probe row (a measured
  47 400 per probe ≈ $4.3 at the reference prices) is measured through
  a plain low-level call — no test cheatcode interferes with the
  revert — so it is the keeper bot's true recurring cost.

### 4.4 Caveats and calibration notes

* **Mock fidelity.**  BOLD is modelled by `MockBoldOz` — the real
  vendored OpenZeppelin v5 `ERC20` implementation (production BOLD's
  base), so storage-op behaviour including the infinite-approval skip
  is exact, and the benchmark's companion sanity test proves the skip.
  The Liquity TroveManagers are mocks whose `shutdownTime()` is a
  plain storage getter, like the real contracts'.  Residual divergence
  from production bytecode (larger dispatch tables, BOLD's recipient
  checks) is on the order of a few hundred gas per call, not
  thousands.
* **Refunds are netted.**  Under isolated mode each benchmark is its
  own transaction, so EIP-3529 refunds (allowance clears, the
  reentrancy-guard reset) are already
  reflected in the measured numbers — there is no refund correction
  left for the reader to apply.  (The 1/5-of-used-gas refund cap is
  never binding for these shapes.)
* **UI guidance.**  Wallets / bridge UIs should compute the estimate
  at the *current* gas price using the §4.1 formula and display it
  before the user signs — at 100 gwei the typical first fee-split
  deposit is ~$43, the exit leg ~$32, not the reference-price
  figures.

### 4.5 What an action costs on L1

A turn of 6 minutes has one posting, whatever is in it, and a claim covers
60 turns.  So the L1 cost of an action falls with the number of actions that
share the turn.  L1 gas per action, from the measured postings and claims,
blob gas at its lowest price (`docs/planning/blob_da_design.md` §7.2):

| Actions in the turn | Gas per action now | After the Glamsterdam fork |
|---:|---:|---:|
| 1 | 65,534 | 80,947 |
| 4 (about 1,000 a day) | 16,383 | 20,237 |
| 36 | 1,820 | 2,249 |
| 360 | 182 | 225 |
| 3,272 (a full turn) | 28 | 33 |

The measured posting is the `inboxPost_fullBlob` row of §4.2.  It is the
first posting of its period, which also marks the period as used and draws
the holders of the next one; the others of the period write one word less
each.

A refutation is paid only when a claim is false, and the false claim's bond
pays for it (`docs/economic_incentive_analysis.md` §2).

### 4.6 One AMM venue: the L2's swap rounds

The deployment runs **one AMM venue**: the L2's **swap rounds**
(`Action` 33 and 34; `GENESIS_PLAN.md` §8.12) over the reserve actor's
balances.  A round takes orders for two turns, gives all of them one price
with a fee of 30 basis points, and moves that price by at most 2%.  The
pool is funded by the deposit fee-split's seed leg (`ammSeedAmount`
credited on L2; the backing wei stays in the bridge's general escrow).

The embedded L1 AMM that used to sit beside it — `ammSwap`, the
`ammReserveEth` / `ammReserveBold` books, and the L2 bridge-attested
mirror at Action 23 — was **excised before any deployment existed**
(no contract was live, so no liquidity was stranded).  The
excision closes what would otherwise be a standing two-venue price
gap: one pool means one price a round, no arbitrage channel to monitor,
and no L1→L2 swap-mirror pipeline to build.  What an L2 swap costs on L1
is in §4.5; users needing L1-side ETH↔BOLD
conversion use an external DEX.  Action indices 23 and 25 and
Event tags 21 and 23 are permanent holes: the decoders on all three stacks refuse them
like never-assigned tags, and they must never be reused.

---

## 5. What a poster earns

Whoever posts a turn is paid by the ledger, out of the budgets of the
actions it posted (Genesis Plan §15E.6, `abi.md` §10.2.3).  Nobody claims
anything, and no key guards the gas pool.

  * **How much.**  At most 1.1 times what the posting cost on L1, by a
    formula: 80,000 gas at the block's base fee, and the blobs at its blob
    base fee.  The formula has a margin for one sixtieth of a period's
    claims.  A tip to the block's builder is not in it.
  * **What lowers it.**  An action that does not run pays nothing, and its
    slots count.  `knomosis-l1` posts what the ledger ran, so that happens
    only when L1 had something else for the turn.  The pay for a slot is
    rounded down to a whole gwei, so a posting can lose up to one gwei a
    slot.
  * **Into which account.**  The one the inbox gave the address that posts.
    Get it first, by a deposit from that address or an action it queues:
    `knomosis-l1` does not start with a key whose address has none.
  * **Taking it out.**  Pay arrives as budget.  Sign `sellBudget <units>`
    with the account's key for L2 ETH, one gwei a unit, and withdraw that
    like any other balance.  The pool always has it
    (`pool_covers_unspent_budget`).
