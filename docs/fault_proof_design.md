<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Knomosis Fault-Proof Design Rationale

This document is the standalone design-rationale companion to
`docs/dev_history/fault_proof_migration_plan.md`.  It explains the *why*
behind the major design decisions of Workstream H, in plain
language, for deployment operators who don't read Lean.

For the *what* (engineering plan + per-WU specs), see
`docs/dev_history/fault_proof_migration_plan.md`.

For the *formal content* (Lean theorems + proofs), see
`LegalKernel/FaultProof/`.

---

## 1. Why interactive fault proofs over validity proofs (ZK)?

Knomosis's roadmap envisions three phases of dispute resolution:

| Phase | Mechanism | Trust assumption | Cost profile |
|-------|-----------|------------------|--------------|
| 1 | Bot-quorum (Phase 6) | M-of-N adjudicators | Cheap on L1; trust-heavy |
| **2** | **Interactive fault proofs (Workstream H)** | **1-of-anyone** | **Moderate L1 gas; honest-challenger trust** |
| 3 | Validity proofs (ZK) | SNARK soundness | Expensive prover; low trust |

Workstream H is Phase 2.  It strikes the best practical
balance between trust strength and L1 cost for Knomosis's current
production volumes.

**Why not ZK?**  Validity proofs (SNARKs / STARKs) are
unconditionally trust-minimal but require expensive prover
infrastructure ($1k+/proof on production circuits).  Knomosis's
small kernel footprint (~hundreds of lines in two TCB files)
makes a fault-proof game tractable; the same footprint *also*
makes the kernel a uniquely tractable target for ZK in a
future Phase 3.  Workstream H neither precludes nor requires
Phase 3.

**Why not stay on bot-quorums?**  The M-of-N trust assumption
is pragmatic but brittle: if all N bots are compromised, wrong
state roots slip through.  Workstream H's "1-of-anyone honest"
assumption is structurally stronger.

---

## 2. Why a macro-step VM (per-Action) over a micro-step VM
(per-EVM-instruction)?

Optimism's Cannon and Arbitrum's BoLD use micro-step VMs:
they run a MIPS or RISC-V interpreter on L1 to execute the L2
program one instruction at a time.  This is necessary because
EVM instructions don't decompose cleanly.

Knomosis's kernel is *much smaller* — a `transfer` action is
already a single semantic step.  We can afford a macro-step
VM that executes one entire Action at a time.

**Tradeoffs.**

  * **+ Simpler L1 contracts.**  No emulator needed; just per-
    variant Solidity step functions.
  * **+ Faster bisection.**  Steps are coarse, so bisection
    converges in fewer rounds.
  * **+ Smaller bundle for cross-stack equivalence.**  ~344
    fixtures (per WU H.10.1) vs ~10k+ for a micro-step VM.
  * **− Bulk actions need sub-step decomposition.**
    `distributeOthers` and `proportionalDilute` write to many
    cells; we decompose them into per-recipient sub-steps
    (per WU H.1.4).
  * **− New laws require new step VM code.**  Each new Action
    constructor needs a per-variant `_step<Variant>` Solidity
    function.

The kernel-size advantage is what makes macro-step viable.

---

## 3. Bond economics rationale

The two bond constants:

  * `STATE_ROOT_SUBMISSION_BOND = 1.0 ETH`
  * `MIN_CHALLENGE_BOND = 0.05 ETH`

**Game-theoretic analysis** (Appendix E of the workstream plan):

A malicious sequencer attempting fraud:
  * Expected payoff: `(1 - P_h) * V - P_h * (1.0 + 0.13)`
  * Where `P_h` is the probability of honest detection,
    `V` is the value extracted, `0.13` is L1 gas.
  * Setting expected payoff = 0: `V_breakeven = P_h * 1.13 / (1 - P_h)`
  * For `P_h = 0.99`: `V_breakeven = 111.87 ETH`

So a sequencer must extract more than 112 ETH per fraud for
the attack to be profitable, given a 99% honest-detection
probability.  Lower-value attacks are economically irrational.

Production deployments with single-state-root value-at-risk
above 100 ETH should scale `STATE_ROOT_SUBMISSION_BOND`
proportionally (e.g., 10 ETH for $1B+ TVL).

**Challenger griefing analysis:**

Each junk challenge costs the attacker
`MIN_CHALLENGE_BOND + L1 gas ≈ 0.18 ETH`.  The sequencer's
defensive cost per game is ≈ 0.13 ETH.  The attacker loses
more per game than the sequencer; griefing is economically
irrational unless the attacker's goal is non-financial
(e.g., reputational damage).

**The 95/5 split** (OQ8 resolution): 95% of slashed bond goes
to the winner, 5% to the deployment treasury.  Aligns
challenger incentives with deployment safety while keeping
the sequencer-side downside concentrated.

---

## 4. Bisection-depth sizing

`MAX_BISECTION_DEPTH = 64`.

Why 64?
  * Covers initial dispute ranges up to `2^64` log entries.
  * `2^64` actions at 100 actions/second = ~5.8 trillion
    seconds = ~185k years.  Effectively unbounded.
  * Worst-case L1 gas per game: 64 rounds × 80k gas/midpoint
    + 64 rounds × 80k gas/response + 8M gas/single-step
    termination = ~18.5M gas.  Comfortably within a single L1
    block.

Could reduce to 32 (covers 2^32 = ~4B entries) and save half
the per-game gas.  But 32 is a hard ceiling; once a
deployment's log exceeds 2^32 entries, fault-proof games
break.  64 is the paranoid choice.

---

## 5. Trust-model upgrade: the precise claim

**Pre-Workstream-H assumption:** "M of N pre-approved
adjudicators are honest at adjudication time."

**Post-Workstream-H assumption:** "At least one party
(adjudicator or non-adjudicator) is willing to play the
fault-proof game with a bond during the dispute window."

Why "strictly weaker":
  * If all M of the original quorum are honest *and* willing
    to play, they satisfy both assumptions.
  * If any subset of the original quorum (≥ 1) is honest and
    willing, the new assumption holds; the old fails if the
    subset is < M.
  * If no original quorum member participates but any non-
    adjudicator with a Knomosis node and 0.05 ETH does, the new
    assumption holds; the old fails entirely.

The new assumption is satisfied in strictly more scenarios.

**The headline theorem (#232 family in `LegalKernel.FaultProof.Honesty`):**
  * `honest_strategy_unique` — uniqueness.
  * `honest_challenger_wins_per_round` — per-step content.
  * `honest_challenger_wins_via_sequencer_timeout` — timeout
    corollary.

The multi-step content (`disagreement_persists_along_trace`) and
the convergence theorem (#231) ranged over the vacuous
`ResponseTrace` and were deleted by remediation unit GM.1; their
replacement is workstream EP's.

**Scope: the bridge ledger is inside the per-step fault proof.**
The per-step reference transition is `stepFunction`
(`FaultProof/ProductionApply.lean`; `recomputeCommitment =
commitExtendedState ∘ stepFunction`): the epoch advance for the log
index, then `productionApplyBudget`, the
production semantics including the bridge ledger: a `deposit` /
`depositWithFee` step marks its `depositId` consumed and a
`withdraw` step creates the pending cell keyed by the pre-state's
`nextWdId` (`productionApplyBudget_bridge`).  The cell space
covers all seven `ExtendedState` fields, so the L1 step VM
(`KnomosisStepVMRoot.executeStepToRootMulti`) re-derives the bridge
cells of a disputed step exactly as it re-derives balances and
nonces (`StepWrites.sol`, pinned by `recordWriteGoldens`).

---

## 6. Why a compressed tree and one proof format?

The L1 holds a 32-byte root and nothing else, so it must recompute the
post-state root from the cells a step writes and a proof.  A hash of the
encoded state cannot be updated that way; a Merkle tree can.

**The keys are hashed cell identities**, 256 bits long, so nobody can
steer two cells into one long shared path cheaply.  A plain sparse tree
over such keys charges 256 hashes per path at any size.  Here a subtree
that holds one entry has that entry's leaf as its hash, so a path costs
about log2 N hashes: the terminal step went from 1 206 501 to 467 416
gas when the tree changed.

**The kind is part of the hash.**  A leaf is
`cut(keccak(key ‖ keccak(value))) ‖ 01`, a node
`cut(keccak(left ‖ right)) ‖ 02`, where `cut` keeps 31 bytes, and the
empty subtree is 32 zero bytes.  A leaf can therefore never be passed
off as a node, and a verifier sees whether a sibling is a leaf that
floated up.

**Absence needs a neighbour.**  A lone leaf floats past empty levels
without recording how far, so next to an empty opened half it could be
the leaf of the cell claimed absent.  The verifier refuses it there and
the prover opens that neighbour by key.

**One proof opens everything.**  The step's cells, the signer's registry
cell and the disputed action all use `SmtMultiProof`.  A single-cell
opening is the case of one cell.

The proofs are `SmtMultiProof.root_proveCells` (an honest proof walks to
the root), `opens_of_root` (a proof that does so opens the tree's own
cells), `opened_unique` and `root_of_agree` (the same proof yields the
post-state root), in `LegalKernel/FaultProof/SmtProof.lean`.

---

## 7. Operator-facing decisions

When deploying Workstream H, deployment operators must
configure:

  * **`STATE_ROOT_SUBMISSION_BOND`** — scale to your value-
    at-risk per state-root window (recommended: ≥ 1% of VAR).
  * **`MIN_CHALLENGE_BOND`** — 0.05 ETH default; lower for
    high-frequency-low-stakes deployments, higher for value-
    sensitive ones.
  * **`FAULT_PROOF_DISPUTE_WINDOW`** — 30 days default.
    Shorter (e.g., 7 days) trades faster finality for less
    challenger detection time.
  * **`MIN_SUBMISSION_INTERVAL_BLOCKS`** — 100 blocks
    default; throttle submissions to allow detection time.
  * **Sequencer set** — single-sequencer per Workstream-E
    baseline; multi-sequencer is OQ3 (deferred).
  * **Treasury address** — receives the 5% bond redistribution.

See the operator runbook (Appendix K of the workstream plan)
for the full deployment checklist.

---

## 8. Future work

Items originally outside Workstream H's scope.  Two of the three
have since shipped:

  * **Off-chain Rust observer crate (H.10.5)** — **shipped**
    (Workstream RH-G, `runtime/knomosis-faultproof-observer`:
    game state machine, honest strategy, L1 watcher, EIP-1559
    submitter, persistence, chaos suite, 50-trace cross-stack
    corpus; batch-aware since Workstream SB).
  * **Merkle cell proofs** — **shipped** (§6).
  * **Cross-stack fixture corpus expansion** — the seed corpora
    grew into the step-VM, multiproof,
    actions-root / batch-chain corpora; deployment-time runs
    typically extend these with deployment-specific traffic
    patterns.

---

## 9. Batched submission (Workstream SB): the design rationale

The original registry accepted one record per L2 action — one bond,
one chain-link fold, ~239k gas each — which priced an L2 action at
~$21.5 of L1 gas and pinned throughput to the submission cadence.  A
rollup's economics are division; the batching cutover makes the
divisor real:

  * **One record per batch** `[prevEnd, end)`, keyed by `end`, with
    the previous chain hash read STRUCTURALLY from the parent record
    (ruling R5) — the caller cannot mis-link the chain, and the
    genesis anchor is written by the constructor.
  * **The chain folds one `actionsRoot` per batch** (R8) — the
    state tree's format and verifier reused, with the
    leaf binding the action's 65-byte signature (R7) so the terminal
    step authenticates what was actually signed, not just what was
    claimed.
  * **The game bisects INSIDE the batch** (R2): `initiateChallenge`
    anchors at the batch start, and the already-proved
    range-narrowing theorems cover the interior — the intermediate
    per-action roots are never submitted to L1, which is the whole
    point.
  * **Reverts are recoverable** (R1/R3/R4): the retired design's
    reverted range was a dead end.  A revert stamps
    `lastRevertAtBlock` and lowers `canonicalTip` to the batch
    start; a corrected batch resubmits at the same key once the
    bond is out and reads canonical.
  * **A challenger win reaches the bridge** (R6): the game forwards
    settlements to `KnomosisDisputeVerifierV2`, which calls
    `bridge.revertToPriorRoot` as the bridge's
    `faultProofRollbackAuthority` — closing the shipped wiring's
    gap where the registry's revert marking had zero on-chain
    readers.

Measured (`gas_pool_runbook.md` §9.5): 238 963 gas per batch
submission ⇒ ≈239 gas (~2.2¢) of amortised L1 per action at a
batch of 1 000; the dispute path (467 416-gas terminate incl. the
inclusion proof AND the F-A signature check) is paid only when a
batch is disputed, by the party the bond economics already price.

Nothing in the terminal step is deferred any more.  On-chain
signature VERIFICATION landed with Workstream F-A: the "L1
actorId→key surface" the original deferral called missing is the
REGISTRY CELL itself, opened against the state root the game already
anchors.  The terminal step recomputes the §8.8.5 digest from the
packed action fields, resolves the signer's registered key from that
opening, and requires `ecrecover` to land on it — and an entry whose
signature does not verify adjudicates to the PRE-root, because an
inadmissible entry's truthful post-state is the state before it.
The Lean game model mirrors the gate (`applyTransitionWith`).  The Lean game model's actions-root anchor — formerly the
second deferral here (the standing audit-22 MAJOR) — is built:
`GameState.actionsRoot` anchors the disputed batch's root,
`terminateOnSingleStep` carries the responder's inclusion proof and
refuses an unauthenticated step (`.error .actionNotInBatch`,
mirroring the L1 revert), and `anchored_challenger_wins` proves that a
sequencer defending a false root loses whatever it submits, the
responder's action being the batch's by `actionProof_binds_action`.

---

*End of Knomosis Fault-Proof Design Rationale.*
