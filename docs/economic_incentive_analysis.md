# Knomosis — Economic / Incentive Analysis

**Date:** 2026-06-14
**Status:** Workstream P2 deliverable; companion to
`docs/audits/20-production-security-review-and-external-audit-scope.md`
(§4.5 / F-4).  Living document.

> **Scope.**  Knomosis's *safety* properties are mechanised theorems
> (determinism, no-silent-illegality, supply/bridge conservation,
> true settled roots, etc.).  This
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

`settled_root_true` proves that every settled root is the true one if
somebody honest refutes each false claim in time, and `refute_complete`
that every false claim can be refuted.  That is **safety conditional on
somebody honest watching**.  It does **not** establish that anyone *will*
watch, or that defending against many false claims costs less than making
them.  Those are economic questions, and they decide whether the safety
guarantee is *live* in practice.

## 2. Claims and one-transaction refutations

**Mechanism (`KnomosisClaimChain.sol`,
`docs/planning/refutation_protocol_design.md` §6).**  Anybody claims state
roots under one bond.  One transaction that shows a false root burns the
whole bond and removes every claim under it.  Nobody is paid out of the
bond.

- **(IC-3) Somebody watches.**  A false claim that nobody refutes for seven
  days settles.  This is the standard assumption of an optimistic rollup
  and **must be guaranteed operationally**: run at least one independent
  watcher.  Nobody is paid for finding a false claim, because the cheat
  could collect that itself; watchers are paid from fees (plan unit DG.8).
- **(IC-7) A false bond costs its owner at least ten times what its
  refutation costs a watcher, and the refutations fit the time there is.**
  The refund (plan unit DG.6) is the gas used at the block's base fee and a
  fixed tip, so a watcher loses only the tip above that.  A bond of 17 ETH
  pays for the dearest transaction L1 allows at up to 1,013 gwei.  To outrun
  one refutation in each block an attacker needs 43,200 bonds, 734,400 ETH.

**Residual economic risk.**  The cost of the ETH locked in bonds, and
censorship on L1 itself, which is inherited from L1.

## 3. (Retired)

IC-4 and IC-5 went with the L2 dispute pipeline and its filing stake, IC-1
and IC-2 with the two-party game.

## 4. The gas pool & what posters earn

**Mechanism (proved in Lean).**  A posting has one price a slot, which L1's
record of it fixes (`Runtime/SlotPrice.lean`).  An action that runs pays it
from its signer's prepaid budget, and the poster gets eleven twelfths of it,
in the same step.  The gas pool's ETH covers every unspent budget at all
times (`pool_covers_unspent_budget`) and leaves it only when somebody sells
budget.  Nobody signs for the pool.

**Incentive analysis.**

- **(IC-6) Posting pays, and never by much.**  A poster gets at most what its
  actions were charged (`poster_pay_le_charges`) and at most 1.1 times what
  the formula says the posting cost (`poster_pay_le_cost_plus_margin`).  When
  every action runs it gets that much, but for rounding: at most one gwei a
  slot.  The price is a function of the posting's own block, so it follows a
  gas spike at once; `scripts/economic_simulation.py` replays one.
- **Filling a posting with one's own actions earns nothing.**  The poster is
  charged 1.2 for every 1.1 it gets back.
- **What the formula leaves out** is the tip to the block's builder, which a
  poster pays itself, out of the tenth above cost.
- **A price can rise between signing and posting.**  Every action names the
  most it may cost and its last turn, and does nothing past either
  (`charge_le_signed_max`, `past_limits_is_noop`).

## 5. The AMM & disaster recovery

- **No extraction beyond fees.**  The L2 AMM is constant-product; the
  reserve actor's balances move *only* as the user-signed
  `reserveSwap`'s counterparty while live (the policy table lets
  the reserve sign nothing, `binaryTable_authorized_iff`) — there is no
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
  a malicious *user* paying a high fee only buys budget.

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
- **The swap is cheap where the users are.**  An L2 swap shares one
  posting with every action of its turn (runbook §9.5);
  L1-side ETH↔BOLD conversion uses external DEXes.
- **The swap cannot be delegated or spoofed.**  The
  `AuthorityPolicy` binds `user = signer` for tag 25
  (`signerBinding`), and the pool and the reserve sign
  nothing — a compromised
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
| E-1 | **Parameter sizing is a deployment responsibility, not a proof.** Bonds, stakes, caps, fees are immutable constructor values; incentive-compatibility depends entirely on choosing them correctly. | **`docs/deployment_parameters.md`** is the per-parameter sizing guide (every immutable constructor value → its IC condition + guard + guidance); the **calibration harness is shipped** — `scripts/economic_simulation.py` turns IC-6 and IC-7 into numbers (what posters earn through a gas spike, what an attack on the claims costs). |
| E-2 | **A turn's holder may be silent or censor.** | Anybody can hold a seat and turns go round; the L1 queue takes an action no holder wants (`forced_included`); one honest watcher bounds *safety* loss.  `live_sequencers.rs` runs both on the real contracts against bad holders. |
| E-3 | **Watchtower liveness** (IC-3) — safety degrades to "honest party must watch in time". | Operationally guarantee ≥1 independent observer; monitor how far settlement is behind. |
| E-4 | **MEV / ordering.**  The sequencer orders L2 actions; the fair-queuing scheduler (FQ/GP.8 Track A) bounds *burst-starvation*, not value-extractive reordering. | Out of scope for the safety proofs; analyse per-deployment; document the ordering policy. |
| E-5 | **No formal mechanism-design proof.**  The conditions are argued, not mechanised. | **Quantified** by `scripts/economic_simulation.py`: a deterministic simulation of the claims with `--assert` invariant checks (a green run confirms that IC-6 and IC-7 hold).  Not a *mechanised* proof (it is a numeric model, not a Lean theorem), but it removes the "invented numbers" gap E-1 warned of and is CI-runnable. |

**Bottom line.**  The *safety* economics are sound and proven-bounded
(loss is capped regardless of adversary behaviour).  The *liveness*
economics reduce to standard optimistic-rollup assumptions (a funded,
watching honest party) plus correct deployment-time parameter sizing.
`scripts/economic_simulation.py` quantifies the bond: run it against your
target gas price.

## 7. Quantitative companion

`scripts/economic_simulation.py` is the numeric counterpart to this
document.  It prints what false claims cost an attacker and a watcher, and
exits non-zero if IC-6 or IC-7 does not hold.
