# Knomosis — Economic / Incentive Analysis

**Date:** 2026-06-14
**Status:** Workstream P2 deliverable; companion to
`docs/audits/20-production-security-review-and-external-audit-scope.md`
(§4.5 / F-4).  Living document.

> **Scope.**  Knomosis's *safety* properties are mechanised theorems
> (determinism, no-silent-illegality, supply/bridge conservation,
> fault-proof convergence + honest-challenger settlement, etc.).  This
> document analyses the **incentives** those mechanisms create: *given*
> the safety proofs, is **honest behaviour the equilibrium** — i.e. is
> it profitable for honest parties and griefing-resistant against
> dishonest ones?  Mechanism parameters (bonds, stakes, caps, fees) are
> **deployment-immutable constructor values**, so this is a *parametric*
> analysis: it states the conditions a deployment must satisfy for
> incentive-compatibility, not invented numbers.  All mechanism facts
> verified against source on 2026-06-14.

---

## 1. Why safety proofs are not incentive proofs

`anchored_challenger_wins` proves that a sequencer defending an invalid
state root loses the terminal step whatever it submits, and each response
halves the disputed range (`range_halves_on_response_*`), so the game
length is logarithmic in the batch width (the multi-round statement
is workstream RF's).  That
guarantees **safety conditional on someone honest playing**.  It does
**not** establish that anyone *will* play, that playing is profitable,
or that the cost of *defending against frivolous play* is bounded below
the attacker's cost of mounting it.  Those are economic questions, and
they determine whether the safety guarantee is *live* in practice.

## 2. The fault-proof game

**Mechanism (verified — `KnomosisFaultProofGame.sol`).** A challenger
posts `MIN_CHALLENGE_BOND` (immutable) to dispute a state-root claim;
the game bisects with a per-round `BISECTION_RESPONSE_TIMEOUT` and a
`MIN_BISECTION_STEP_INTERVAL_BLOCKS` anti-DoS floor; on resolution the
loser's bond is slashed, with **5 % redistributed to `treasury`** (the
OQ8 resolution) and the remainder to the winner.

**Incentive conditions a deployment must satisfy.**

- **(IC-1) Honest challenging is +EV.**  Let `R` = the winner's share of
  the slashed bond, `G_c` = the challenger's expected L1 gas to play the
  (bounded, `⌈log₂ N⌉`-round) game, `B` = `MIN_CHALLENGE_BOND`.  An
  honest challenger is willing iff `R − G_c ≥ 0` and the at-risk capital
  `B` is recoverable on a win.  Because the honest party *always* wins
  (safety theorem), the win probability is 1, so the binding condition
  is simply `R ≥ G_c`: **the slashed-bond reward must exceed the L1 cost
  of playing.**  Deployments must size `MIN_CHALLENGE_BOND` (and hence
  `R`) against worst-case L1 gas at the target `N` (log-depth) and gas
  price.
- **(IC-2) Frivolous challenging is −EV (griefing deterrence).**  A
  dishonest challenger loses `B` and pays `G_c`; the defender pays `G_d`
  to respond.  Griefing is deterred for the *protocol* iff the attacker
  cannot profit (`B > 0` and the attacker forfeits it) and is bounded
  for the *defender* iff `B`'s slashed share to the defender ≥ `G_d`.
  The `MIN_BISECTION_STEP_INTERVAL_BLOCKS` floor caps the response
  *rate*, bounding the defender's burst cost.
- **(IC-3) Liveness / censorship assumption.**  The whole game presumes
  at least one honest, funded, *watching* party (the
  `knomosis-faultproof-observer` daemon is the reference implementation).
  If no honest party watches within `BISECTION_RESPONSE_TIMEOUT`, an
  invalid root finalises.  This is the standard optimistic-rollup
  watchtower assumption and **must be operationally guaranteed** (run ≥1
  independent observer; see `docs/testnet_readiness.md`).

**Residual economic risk.**  Capital-cost / opportunity-cost of locked
bonds during long disputes; correlated-censorship of the L1 itself
(out of scope — inherited from L1); the 5 % treasury skim must not make
honest challenging −EV at small `R` (re-check IC-1 *after* the skim).

### 2.1 Claims and one-transaction refutations

Workstreams RF and DG replace the game: anybody claims roots under one
bond, and one transaction that shows a false root burns it
(`docs/planning/refutation_protocol_design.md` §6).

- **(IC-7) A false bond costs its owner at least ten times what its
  refutation costs a watcher, and the refutations fit the time there is.**
  The refund is the gas used at the block's base fee and a fixed tip, so a
  watcher loses only the tip above that.  A bond of 17 ETH pays for the
  dearest transaction L1 allows at up to 1,013 gwei.  To outrun one
  refutation in each block an attacker needs 43,200 bonds, 734,400 ETH.
- IC-3 stays: somebody honest has to watch within seven days.  Nobody is
  paid for finding a false claim, because the cheat could collect that
  itself; watchers are paid from fees (plan unit DG.8).

## 3. (Retired)

The adjudicated L2 dispute pipeline and its filing stake are deleted;
IC-4 and IC-5 went with them.

## 4. The gas pool & sequencer reimbursement

**Mechanism (verified — `GasPoolPolicy.lean`, GP.7.3).** Pool outflow is
capped per action (`maxDrainPerAction{Eth,Bold}`) to `sequencerActor`
only, and `pool_drain_bounded_on_runtime_trace` proves the leg-`r`
balance falls by ≤ `n × legCap` across `n` logged steps of any
runtime trace.  The v1
reimbursement is **honour-system**: `amount` is *not* proven to equal
real L1 gas spent (§2.9 of the GP.8 plan).

**Incentive analysis.**

- The **absolute loss is bounded** (per action by the cap, per trace by
  GP.7.3) regardless of operator honesty — this is the load-bearing
  protection and it is *proven*.
- A fully-malicious sequencer can keep claiming up to the cap
  irrespective of real spend; this is accepted because (i) the cap
  bounds it, (ii) the sequencer is *already* trusted for liveness (it
  can censor/stall regardless), and (iii) the claims are
  public, so a sustained over-claim is visible.  **The reimbursement adds no new
  trust beyond the liveness trust already placed in the sequencer.**
- **(IC-6)** A deployment should size `maxDrainPerAction` so that the *honest*
  reimbursement clears but the *worst-case* over-claim, at the claim
  rate its operators would notice and stop, is an acceptable loss.  The v2 path (GP.8.5, receipt-verified) removes
  the honour-system gap and should be prioritised before the pool holds
  significant value.

## 5. The AMM & disaster recovery

- **No extraction beyond fees.**  The L2 AMM is constant-product; the
  reserve actor's balances move *only* as the user-signed
  `reserveSwap`'s counterparty while live (`ammReservePolicy` is
  deny-all on the reserve key's own signatures, GP.11.6) — there is no
  path for an operator to withdraw reserves except the fee accrual and
  the post-disaster sweep.
- **The kill switch is a circuit breaker, not an extraction vector.**
  `ammDisabled` (committed to the state root) is set only by the
  **3-of-N** `KnomosisAmmDisasterRecoveryMultisig` (constructor-enforced
  `MIN_DISABLE_THRESHOLD = 3`); only *after* it fires can
  `reclaimAmmReserves` sweep reserves, and only to the canonical
  reserved actors.  Incentive: a single compromised signer cannot
  trigger recovery; the 7-day group-expiry bounds a stale-quorum attack.
  Deployments must choose `N` and the signer set so collusion of 3 is
  costlier than the reserve value.
- **BOLD circuit breaker + TVL cap** bound the protocol's exposure to a
  single bridged asset; the **user picks the fee** (`MIN_FEE_BPS ≤ fee ≤
  MAX_FEE_BPS`), so the *deployer* cannot extract via a high default and
  a malicious *user* paying a high fee only gifts the sequencer.

### 5.1 One venue (Workstream SB + the L1-AMM excision)

The one-AMM L2-primary topology runs a **single constant-product
venue**: the user-facing L2 `reserveSwap` over the reserve actor's
live balances, funded by the deposit fee-split's seed leg.  The
embedded L1 AMM was excised before any deployment existed, which
*removes* an economic surface rather than adding one:

- **No cross-venue price gap exists.**  One pool means one spot
  price — there is no protocol-internal arbitrage channel, no
  two-venue divergence to monitor, and no L1→L2 swap-mirror
  pipeline whose absence could desynchronise books.  Divergence
  from EXTERNAL market prices is closed by ordinary arbitrage
  through the bridge, and that arbitrage is safe for the protocol:
  `reserveSwap_k_nondecreasing` means an arbitrageur extracts only
  the divergence, never reserves.
- **The swap is cheap where the users are.**  An L2 swap carries
  ≈239 gas of amortised L1 (batched submission, runbook §9.5);
  L1-side ETH↔BOLD conversion uses external DEXes.
- **The swap cannot be delegated or spoofed.**  The
  `AuthorityPolicy` binds `user = signer` for tag 25
  (`reserveSwapUserBinding`), and both deny lists keep the
  pool/reserve keys unable to SIGN a swap — a compromised
  reserve-actor key cannot trade against itself to drain via
  price manipulation.
- **The kill switch is admission-enforced.**  Once `ammDisabled` is
  committed to the state root, the `BridgeAdmissibleWith` gate
  refuses every new `reserveSwap`
  (`reserveSwap_inadmissible_while_amm_disabled`), so the disable
  is not a sequencer courtesy.

## 6. Cross-cutting economic risks & recommendations

| # | Risk | Status / recommendation |
|---|------|--------------------------|
| E-1 | **Parameter sizing is a deployment responsibility, not a proof.** Bonds, stakes, caps, fees are immutable constructor values; incentive-compatibility (IC-1…IC-6) depends entirely on choosing them correctly. | **`docs/deployment_parameters.md`** is the per-parameter sizing guide (every immutable constructor value → its IC condition + guard + guidance); the **calibration harness is shipped** — `scripts/economic_simulation.py` turns IC-1…IC-6 into a swept numeric envelope (min incentive-compatible bond per depth × gas price, v1-vs-v2 pool over-payment). |
| E-2 | **Single-sequencer trust** for liveness + the honour-system reimbursement. | Inherent to the v1 design; the fault-proof game bounds *safety* loss; open sequencing (plan workstream SQ, adopted 2026-12-22) and v2 receipt-verified claims (GP.8.5) are the de-trusting path. |
| E-3 | **Watchtower liveness** (IC-3) — safety degrades to "honest party must watch in time". | Operationally guarantee ≥1 independent observer; monitor `BISECTION_RESPONSE_TIMEOUT` headroom. |
| E-4 | **MEV / ordering.**  The sequencer orders L2 actions; the fair-queuing scheduler (FQ/GP.8 Track A) bounds *burst-starvation*, not value-extractive reordering. | Out of scope for the safety proofs; analyse per-deployment; document the ordering policy. |
| E-5 | **No formal mechanism-design proof.**  IC-1…IC-6 are argued, not mechanised. | **Quantified** by `scripts/economic_simulation.py`: a deterministic simulation of the fault-proof game + gas pool, with a sensitivity sweep over (bond, trace-depth, gas-price) and `--assert` invariant checks (a green run confirms IC-1/IC-2/IC-6 hold across the grid).  Not a *mechanised* proof (it is a numeric model, not a Lean theorem), but it removes the "invented numbers" gap E-1 warned of and is CI-runnable. |

**Bottom line.**  The *safety* economics are sound and proven-bounded
(loss is capped regardless of adversary behaviour).  The *liveness*
economics reduce to standard optimistic-rollup assumptions (a funded,
watching honest party) plus correct deployment-time parameter sizing.
The two concrete pre-value priorities are now both addressed: **(a)** the
deployment parameter envelope encoding IC-1…IC-6 is quantified by
`scripts/economic_simulation.py` (run it against your target gas price /
trace depth to size bonds and caps), and **(b)** the v2
receipt-verified reimbursement (GP.8.5, `LegalKernel.Bridge.ReceiptVerifiedClaim`)
is shipped — prioritise *enabling* it before the gas pool holds material
value.

## 7. Quantitative companion

`scripts/economic_simulation.py` is the numeric counterpart to this
document.  It models the mechanisms above, sweeps the
deployment-immutable parameters, and prints markdown tables (min
incentive-compatible bond per trace-depth × gas-price; the v1-honour-system vs v2-receipt-verified pool
over-payment).  Run with no arguments to also `--assert` that IC-1 /
IC-2 / IC-6 / IC-7 hold across the swept grid (non-zero exit on any
violation).  A representative result: at 50 gwei and a depth-2²⁰ trace,
the min incentive-compatible challenge bond is ≈ 0.115 ETH; the v2 gate
removes up to ~90 % of the v1 worst-case pool over-payment when the
sequencer's real L1 spend is a small fraction of the per-action cap.
