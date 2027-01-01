<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Remediation plan (post-audit, December 2026)

| | |
|---|---|
| Status | Active.  The single planning index for the project through the production-readiness milestone (M5). |
| Baseline | `main` at `10a6c79`, version 0.14.1 (re-verified 2026-12-14; see Appendix A) |
| Source | The December 2026 full-codebase audit and the 2026-12-11 remediation draft, after an optimisation pass |
| Owner | Adam Hall |
| Supersedes | Every workstream plan now under `docs/dev_history/` (see §16) |

This plan takes Knomosis from v0.14.1 to a state where every public
claim is backed by a theorem or a test that would fail if the claim
were false, then to a Sepolia testnet whose fault proof is the only
thing that protects the bridge, and then to a production-ready, secure
L2.  Publication comes after that and gates nothing.  It is organised
as 26 workstreams in five phases, broken into 245 units of work.  No
unit is larger than one week of effort, every unit has an entry condition and an exit
condition, and every dependency is stated between units rather than
between whole workstreams.

The total is about 127 effort-weeks for one person working with agents.
Because agent-run lanes (mirrors, runtime, documentation, research)
proceed while proof units wait on human statement review, the
calendar estimate is shorter than the effort sum: the testnet
milestone lands around week 56 and production readiness around week
87.  The second date depends on an external auditor's calendar.  The
papers are written after it.

---

## Contents

1. Summary of the audit findings that shape the plan
2. What changed in the optimisation pass
3. Fixed decisions, ground rules and scope freeze
4. How work is sliced: units, sizes, statement packets, pull requests
5. Workstream map and dependency graph
6. Critical path and parallel lanes
7. Phase 0: truth and gates (TR, QG, GM early units)
8. Phase 1a: the fault-proof theorem chain (HP, VS, GM.3)
9. Phase 1b: connecting the proofs to what runs (RX, KR, PT, CB, BD, GL; RX.8 joins Phase 1a)
10. Phase 2: protocol repair (DA, RF, AD, DG, BF, OP, WD, SQ, SR)
11. Phase 3: mirrors and runtime (MX, CK, MV)
12. Phase 4: Licio, production readiness and publication (LI, OP.6 to OP.8, PB), and JL, which lands before the testnet
13. Milestones and schedule
14. Risks
15. Out of scope and open decisions
16. Where the earlier plans went
17. Appendix A: claims re-verified against `main`
18. Appendix B: unit index

---

## 1. Summary of the audit findings that shape the plan

The audit found five central defects.  Every workstream below exists
to close one of them or to keep it closed.

1. **The kernel theorems are definitional and unused.**  `Legal` and
   `CertifiedTransition` (`LegalKernel/Kernel.lean:230`) have no
   production consumer.  Admission checks one transition's
   precondition while execution runs another for the signer-aware
   actions (`Action.compileTransition` sends `topUpActionBudget` to the
   placeholder `Laws.freezeResource 0`).
2. **The game theorems are vacuous and verifier soundness is assumed.**
   `ResponseTrace` (`FaultProof/Convergence.lean:40`) has no inhabitant
   of length 2 or more, so every multi-round convergence theorem is
   vacuous past one round.  `verifierPostRootMulti_complete` proves
   completeness only; `anchored_challenger_wins` takes soundness as the
   hypothesis `h_truthful`, which nothing discharges.
3. **Hash-conditioned theorems are about FNV.**  `hashBytes`
   (`Runtime/Hash.lean:215`) is an `@[extern] def` whose body is
   `hashBytesFallback`, so every `CollisionFreeOn S hashBytes`
   hypothesis is formally a claim about FNV-1a-64.
4. **The L1 design does not put the fault proof on the funds path.**
   `KnomosisBridge` pays withdrawals against roots signed by one
   immutable `attestor`; one game per root admits a spoiler attack;
   terminate adjudicates execution but not admission; there is no data
   availability and no forced inclusion; nothing is deployed.
5. **Mirrors are tested on hand-picked vectors and several CI lanes
   compare nothing.**  `executeStepToRootMulti` is checked against Lean
   on twenty probes; four scheduled workflows are disabled; 23
   Rust-to-Lean tests return early without a Lean binary.

The ordering rule is unchanged: subtract before adding, prove before
building, build before integrating.

---

## 2. What changed in the optimisation pass

The 2026-12-11 draft had 20 workstreams with dependencies stated
workstream to workstream.  Re-reading those dependencies against the
code showed that most of them were really unit to unit, and that
several blocked whole workstreams on one early unit.  The changes:

| Change | Why | Effect |
|---|---|---|
| Dependencies stated per unit, with entry and exit conditions | Workstream-level edges serialised work that can overlap | M4 moves from week 50 to about week 47 despite a larger effort estimate |
| GM.1, GM.2 and GM.4 (delete the vacuous game theory) moved into Phase 0 | Deleting needs no new proof; "subtract before adding" | The vacuity gate goes green at Phase 0 exit with no carve-out |
| VS.9 merged into GM.3 | Both removed `h_truthful` from the same two theorems | One owner, one PR |
| HP.4 split; the generic hash layer (HP.4a) becomes VS's entry condition | VS's walk lemmas should be proved once, over an arbitrary hash | The verifier theorems quantify over `H` without a later restatement |
| RX.3 made an explicit entry condition of VS.4 to VS.6 | RX.3 changes the function VS proves things about | No re-proof of VS after RX.3 |
| RX.3 reclassified from tidy-up to correctness fix | The epoch advance writes the budget-policy cell, which the verifier treats as read-only (Appendix A, item 6) | Regression test required before the fix |
| RX.6 rewritten | `productionApply` is defined through `kernelOnlyApply`, so the latter cannot simply be deleted | Relocate and rename the core; delete only the replay paths |
| New workstream PT (policy as data), taken out of AD.1 | CB.2 in Phase 1 depended on AD.1 in Phase 2 | No backward cross-phase edge |
| QG.0 added: one attribute registry and environment walker | TR.4, QG.1, QG.2, QG.3 and QG.10 each needed the same infrastructure | Built once |
| QG.10 added: approved-statement diff in CI | The draft's risk table relied on it but no unit delivered it | Closes the "weaker statement merged" failure mode mechanically |
| TR.3 and TR.8 split; TR.8 taken off the Phase 0 exit | `GENESIS_PLAN.md` is 7,778 lines, not ~4,200; folding it is two weeks of work that blocks nothing | Phase 0 shortens; TR.8 completes by M2 |
| PB.1 (prior-art search) moved to Phase 0 | EP.0's design and MV.0's spike both depend on it, and the audit's novelty claims were made from memory | Wrong framing caught before proof work starts |
| EP split at EP.3; DG.1 may start once the model is frozen | Contracts follow the executable model, not the safety proof; DG.3's model-based testing catches drift | DG starts about 6 weeks earlier |
| DG depends on DA.2 (the action-source interface), not all of DA | DG needs "the action at index i", not blobs | DA's blob work runs beside DG |
| DA.7 (escape hatch) made dependent on DG.1 and BF.1 | Exit mode pays against a confirmed root, which only exists after DG | A hidden backward edge removed |
| BF split: BF.1 against a mock confirmation interface | Only BF.2 needs the deployed assertion chain | BF.1 runs in parallel with DG |
| BD.2 split into Lean (BD.2a) and mirrors with generated rows (BD.2b) | Mirror rows should come from the MX generator, not by hand | No hand-written corpus rows |
| AD.5 (bulk-action exclusion) may be pulled into Phase 1b | It needs only PT.1 and closes the "honest sequencer loses" defect | Earlier closure of a live defect |
| LI split so only LI.4 waits for the testnet (decided 2026-12-14) | `knomosis-gateway --dev` already exists, so the contract test needs no new protocol | M5 shrinks from about 7 weeks to about 2 |
| Estimates corrected upward for TR, QG, RX and DA | The draft's 1 week for TR could not cover a 7,778-line fold and a 67-entry re-triage | 64 effort-weeks instead of 57 (70 once MV became required, 2026-12-14); earlier calendar milestones despite that |
| Fusaka parameters written into DA.0 and DG.7 | EIP-7825 (live since 2025-12-03) caps every transaction at 2^24 gas; BPO forks move the blob limits | Dispute transactions are sized against the cap from the start |

Facts the draft stated that no longer hold on `main` are corrected in
place and listed in Appendix A.

### 2.1 Revision of 2026-12-14: owner decisions applied

The owner answered every open decision of §15.2 and changed the
primary goal.  The changes to this plan:

| Change | Why | Effect |
|---|---|---|
| Primary goal reversed: a production-ready, secure L2 first, papers only after it | Owner decision | PB.2 to PB.5 take M5 as their entry; M1 is renamed "Verifier core"; M2 no longer carries a submission |
| New milestone M5 (production-ready L2) and units OP.6 to OP.8 | "Production-ready and secure" needs more than a testnet: a soak, an independent audit and a readiness review | The external audit moves from out of scope into the plan (OP.7) |
| New workstream GL (governance laws for Licio), 13 units | Owner chose on-ledger governance at LI.0 | The §3.3 freeze on new laws is lifted for GL only; M2 to M4 move by one to two weeks |
| Eleven decisions moved from §15.2 to §3.1 and written into their owner units | They are settled | HP, RX.3, RX.5, KR.2, PT.2, EP.0, DA.0, DG.6, MX.5 and LI.0 no longer carry an alternative |
| Effort 70 to about 79 weeks; 21 to 22 workstreams; 150 to 166 units | GL (7 weeks) and OP.6 to OP.8 (1.5 weeks) | M4 moves from week 47 to about week 49 |

### 2.2 Revision of 2026-12-17: scale and throughput

A design review against realistic traffic found that the plan fixed
the right protocol defects but left three cost shapes unchosen, each
cheapest to settle before the unit that freezes it.  The owner
approved all of the review's recommendations on 2026-12-17.

| Change | Why | Effect |
|---|---|---|
| CK.5 (incremental root) becomes the entry of RX.5a instead of a measured trigger | `smtRootListAux` rebuilds the tree from its cell list: about N x (256 - log2 N) hashes and 256 list partitions per root, so a per-action SMT root costs an estimated 0.1 to 0.25 s at 10^3 cells and over 10 s at 10^5. The 5 ms trigger would fire at once | RX.5a never ships an O(state) step; the §14 risk row is removed |
| New RX.8a to RX.8c: a path-compressed commitment | With `smtDepth = 256` every written cell costs 256 hashes even incrementally (about 1,200 for a transfer). A subtree holding one entry hashing as that entry's domain-separated leaf stops each walk at the divergence depth, about log2 N levels | About 10x fewer hashes per write and shorter proofs. RX.8a sits between HP.4a and VS.1a so VS and MV prove the final walk once; M1 moves by about a week |
| CK.1 keeps batch-boundary snapshots and serves the exporters | `replay-up-to`, `export-batch` and the terminate-bundle export replay from genesis on every query | A proof query replays at most one batch |
| OP.2 gains CK.2 as an entry | The end-to-end harness must not run on the per-action spawn path | none |
| CK.4 publishes a blob-space model | After BPO2 the network's target blob space is about 148 KB/s, roughly 740 actions per second at 200 bytes for every rollup combined; DA, not execution, is the ceiling | The throughput figure the README quotes is the binding one |
| DA.0 sets byte targets; DA.1a encodes a compact projection | A `SignedAction` transfer is about 165 bytes on the wire (69-byte action, 9-byte signer and nonce, 65-byte signature plus framing); the sender, nonce and fixed-width identifiers are recoverable from cells the verifier already opens | About 85 bytes per transfer, roughly twice the actions per blob, and fewer KZG openings per dispute. DA.1a grows from M to L |
| One-step granularity k becomes an EP.0 parameter | Per-action history leaves are the poster's largest per-action cost after the root | Default k = 1, measured at k = 4 and 16 in DG.7 |
| MV.0 weighs a second target: a Lex-IR interpreter on L1 | Every law GL adds is otherwise a new hand-written derivation in `StepWrites.sol` and a new MV obligation | The go or no-go note compares both targets |
| New workstream BA (bulk distribution as an accumulator), after M5 | `distributeOthers` and `proportionalDilute` are O(recipients), capped at 256 recipients (`maxRecipientsPerBulkAction`) and not adjudicable | They scale and re-enter fault-proof deployments; AD.5's exclusion holds until then |
| Effort about 79 to about 83 weeks; 22 to 23 workstreams; 166 to 172 units | RX.8 (1.6 weeks), BA (1.6 weeks, after M5), DA.1a and CK.1 enlarged | M1 to M5 move by about one week; BA is off every milestone path |
| New unit QG.11 (Phase 0 execution, 2026-12-17) | TR.3a's register gives every open audit-19 tool residual an owner; m-1, m-3, m-12 and m-18 had none | 172 to 173 units; no milestone moves |
| New units CB.6, VS.11, BF.5, CK.6 and CK.7 (TR.3b execution, 2026-12-19) | Audit 22's 67 findings re-triaged against the tree: 28 closed, 3 superseded by the AMM excision, 1 accepted, 35 open; 18 of the open ones fall to existing units (AD.5, VS.6, VS.10, KR.2, CB.1, CB.3, BD.2a, BD.2b, RX.3b, CK.2, DG.1c, DG.4b, BF.1, BA.1), 17 had no owner. `check_audit_register.py` now refuses an open entry whose owner is not a plan unit, and generates the roadmap's AR row | 173 to 178 units; about 83 to about 85 effort-weeks; all five sit off the critical path, so no milestone moves |
| TR.4 execution (2026-12-19): `@[headline_owed tier "property" "UNIT"]` added; 34 headlines whose witness needs a later unit's machinery carry it, listed in a second generated table and as `DEBT-witness-<unit>` register entries; `adjacent_div_ne` (conclusion `False`) gets the satisfiable headline form `adjacent_divBelow_ne` | A headline with no possible witness yet must not hold the vacuity gate red, and must not be dropped from the table either; a `False`-concluding headline has unsatisfiable hypotheses by design | Vacuity gate green in failing mode over 54 headlines; each owed witness closes with its unit (HP.4b, VS.10, CB.4, CB.5, KR.5, AD.2b, GM.3); `adjacent_divBelow_ne` is a new statement for SP1 review |
| SP1 prepared (Phase 0 execution, 2026-12-19): `docs/planning/statements/sp1.md` | The packet makes three choices the sketches in §8 left open: `stepFunction` takes no `RuntimeConfig` (the epoch length is in the committed policy cell, so a `cfg` argument could name one the chain does not commit to); the GM.3 settlement theorems carry `h_admitted` until AD.4 proves the verifier adjudicates `runtimeStep`; the game's signature check is bound to admission by `h_verify` and `h_deployment` | Each is a reviewer question in the packet; AD.4's exit also removes `h_admitted` from the GM.3 theorems |
| SP2 prepared (Phase 1 execution, 2026-12-21): `docs/planning/statements/sp2.md` | `RuntimeReachable` relates replay points, not bare states, because the step reads the log index; KR.4's bridge lemma is one predicate (`AgreeOffBudget`) so a new state field is covered by default; the GP.7.3 headline moves to the priced trace over the runtime (CB.6's bound needs no per-step assumption); `BridgeBackedPolicy` now also refuses `burn` on a bridged resource, which CB.3's equation needs; RX.2 and PT.1 landed before review and are reviewed after the fact | Each is a reviewer question in the packet; no KR, CB or BD.3 proof starts before its entry is approved |
| SP1 and SP2 approved (statement review, 2026-12-21) | Reviewer's answers: `stepFunction` without `RuntimeConfig`; `h_admitted` on GM.3 until AD.4; BD.3 also discharges `StateCellsWellFormed`; `bundleShapeOkWith` and `adjacent_divBelow_ne` as written; the signature-check agreement as hypotheses; `RuntimeReachable` over `ReplayPoint`; a bridged burn is refused; `faultProofOnly` replaces `AdjudicableOnly`; the GP.7.3 headline moves to the runtime trace and the old one is deleted (retired code is removed, never kept as an alias) | HP.4b, VS, GM.3, RX.3a, KR, CB and BD.3 proofs may start; RX.2 and PT.1, merged before review, need no change |
| New unit DG.8 (dispute incentives, 2026-12-22) | Paying a winning challenger any share of the loser's bond lets a cheater challenge its own false root from a second address, first, and recover the share, so the deterrent falls to (1 − s)·B and the reward lands with the cheater; Arbitrum BoLD likewise sweeps losing stakes to a DAO-controlled receiver (`loserStakeEscrow` / `excessStakeReceiver`), not to challengers. The full burn stays, and watcher liveness is paid separately | 178 to 179 units; DG.8 is off the critical path |
| DA.6a to DA.6c widened: the L1 queue authenticates its caller (2026-12-22) | BD.2a's key check exposed that contract-wallet registration and `revoke()` on the L1 registry never took effect on L2. A queue entry already comes from a caller Ethereum has authenticated, a multisig's own rules included, so the caller's address can stand in for a signature. That serves contract wallets without a key or a registration, and gives every user key rotation and revocation; contract-wallet registration is deleted | DA.6a M to L; unit count unchanged at 179; critical path unchanged |
| New units BD.4a and BD.4b: a size limit on every action (2026-12-22) | A one-step proof must open the whole action, at 50,000 gas per 31 bytes, inside one 2^24-gas transaction, so about 10 KB is the most it can ever read. The kernel admits far more: a policy encodes to 38,601 bytes (about 62M gas to open), and `Dispute.evidence`, `Verdict.rationale`, the verdict signature list and the `faultProof*` hashes are bounded only by the 8-byte length head. A sequencer could commit such an action with a false root that nobody could afford to refute. DA.0 was to set a maximum, but nothing in the kernel enforced one | 179 to 181 units; about 85 to about 86 effort-weeks; DA.1a waits on BD.4a, which lands in Phase 1b, so no milestone moves |

Not adopted, by the 2026-12-17 review: parallel execution, a Rust executor
(it would reopen the executor gap the compiled Lean kernel closes) and
sequencer sharding, because blob space binds first.  A validity-proof
backend is revisited after M5; until then `IActionSource` and
the one-step prover stay behind narrow interfaces so it remains possible.

### 2.3 Revision of 2026-12-22: one-transaction refutation, open sequencing, no multisigs

The owner asked for several sequencers, no emergency multisigs and
withdrawals competitive with ZK rollups.  The design that answers this
went through two adversarial reviews and a gas trial, and the owner
adopted it on 2026-12-22.  A third review the same day attacked the
additions for high L1 gas and the last dispute rules; its corrections,
also adopted, are part of what follows.  A fourth asked how the design
stands up to one operator holding many bonds.  A fifth attacked the
whole design as merged and found gaps in the rules that could drain or
freeze the bridge; the owner adopted its fixes, with an exit for a
chain that can no longer settle, and they are part of what follows.
The rows of §2 to §2.2 that mention EP, a
history commitment, k as an EP parameter or exit mode (DA.7) are kept
as history; this section replaces them.

| Change | Why | Effect |
|---|---|---|
| EP (11 units, the BoLD-style edge protocol) replaced by RF (6 units): a false claim is refuted in one L1 transaction that re-runs 8 action slots | With path-compressed proofs and size-limited actions, re-running a whole segment fits one transaction, so there is nothing left to bisect: no edges, no timers, no interactive delay proof | The hardest proof in the plan (EP.6, delay) disappears; DG and the observer shrink |
| Blob data is opened in 64-element cells (1,984 bytes) through the EIP-2537 precompiles, many cells per pairing | Trial, 2026-12-22 (table below): with one `0x0A` call per 31 bytes only 3 maximum-size actions fit in a transaction; with cells, 8 of any kind do | The code that builds the batched KZG check joins what is audited and proved (DA.3, MV.2) |
| Actions sit in small fixed slots, and every slot has exactly one result | A segment has to be locatable from L1 data alone, and an input on which the verifier reverts is a false root nobody can refute | DA.1a drops the offset header; new AD.2c makes every malformed input a no-op (REM-07) |
| DA.7a and DA.7b (exit mode) deleted; the queue joins the action order by itself | Once anyone may post actions and claim roots, no sequencer can hold up the queue, so no separate exit path is needed against censorship; a chain that cannot settle at all gets one in BF.8a and BF.8b | DA.6a and DA.6b lose the "consume or revert" rule |
| New workstream SQ: bonded turns drawn from L1 randomness, enforceable confirmations, and a public way in through the L1 queue | One sequencer key can censor and halt | Sequencer decentralisation moves from out of scope (§15.1) into the plan |
| New workstream WD: a withdrawal can be sold on L1 while it waits for finality | Finality stays at T, near 7 days; a buyer pays the user in about 15 to 60 minutes for an estimated 0.1% to 0.2% | The bridge never pays early, so depositors carry no risk from fast withdrawals |
| New workstream SR: swaps clear in rounds at one price | With several sequencers, whoever orders swaps could sandwich them | `reserveSwap` is retired; SR can be dropped without touching the rest (§10.9) |
| New units BF.6a, BF.6b and BF.7: every privileged role is deleted, and a fixed schedule raises the deposit limit of each asset | The emergency multisigs are trust the refutation makes unnecessary, or powers a fixed rule can replace | Nobody can rescue funds from a bug in the L1 contracts, which is why MV.2 and MV.3 gate M5 |
| MV split: MV.1 as before (M4), new MV.2 (M5) proves the rest of the refutation path, with a verdict on every input and a gas bound | With no admin, a verifier bug is unrecoverable | No real money before MV.2 closes |
| L1 cost control: posting overwrites a reused record instead of storing anything new, claims cover 6 hours with their roots in a blob, and the price of a slot follows L1 gas (new units SQ.7a to SQ.8b) | Nearly all the L1 cost is a fixed charge per posting and per claim (table below). Two other ideas were reviewed and dropped: 30-minute turns at high gas give the holder more power, and in a posting shared by several sequencers a missing part cannot be blamed on anyone | Turns stay at about 6 minutes at every gas price; an unsold withdrawal waits up to 7.25 days |
| Dispute rules repaired after the third review: rivals shown on L1, a claim names its starting root and the posted data, no cascading deletion, a refutation may pause between slots, queue intake is capped, refunds exclude tips | As first written, two true claims could block each other for ever, a flood of queue entries could make a period too large to claim, and a cheat could recover its burned bond through the refund | RF.0 to RF.4, DA.3, DA.6a, DA.6b, DG.1a, DG.1b, DG.6 |
| Rules against one dominant operator, after the fourth review: anyone may put a batch of signed actions in the L1 queue (new unit DA.6d); one posting per turn, by its holder; a closing block per turn; no excuse for a broken promise but an L1 reorganisation; a poster earns its cost and a margin, no more | One record per period let about 3,300 one-slot postings (about $195) push a refutation past the size of a transaction, which would have drained the bridge. The rest removes what a large operator could gain or evade | DG.2, SQ.0, SQ.2, SQ.3, SQ.6, DA.6a, DA.6b, DG.5, DG.8 |
| New unit RX.9: budget epochs and the free allowance deleted | Posters are paid from what users prepaid, and the ledger cannot tell a free unit from a paid one, so the allowance goes; an epoch has no other purpose than to refill it | The clock keyed on the log index goes too, and a budget changes only when it is bought or spent |
| 181 to 200 units after the fourth review, 23 to 26 workstreams, about 84 to about 98 effort-weeks (the total of about 86 quoted before this revision was 2 more than its workstreams summed to) | EP, exit mode and the smaller DG free about 4 weeks; the new work adds about 18 | M4 moves from about week 50 to about week 54 and M5 from about week 62 to about week 67; the third review adds 2 days to the critical path (RF.2a), inside the rounding of those weeks. The design document first guessed a net cost of 1 to 5 weeks; sizing the units gives about 14 |
| Settlement rules repaired after the fifth review: periods settle strictly in order behind one marker, a claim has no end-root field, its roots sit at positions a formula gives, and one bond covers all the claims of a claimant | The end root was not tied to the claimed roots, a period already final could be claimed again, an empty period stopped the next one, and a full period with its table did not fit six blobs. A bond per claim also locked about 235 ETH for one honest claimant at 500 gwei | RF.0 to RF.4, DG.1a, DG.1b, DG.5, DG.6; a claimant locks about 17 ETH once |
| Every batch in the inbox (posting, relayed batch, queue entry, deposit) has one record that is opened alone and holds the L1 prices of its own block; the open fallback goes | The number of relayed batches in a turn was not bounded, so a refutation could outgrow a transaction again. Header proofs failed in a turn's first block and break when the header format changes. Four junk postings could close a turn, and the neighbour could copy its work | DA.6a to DA.6d, DG.2, SQ.0 to SQ.7b |
| Budget becomes prepaid ETH, one unit to the gwei (new unit RX.10); budget refunds, purchases in BOLD, conversion prices, the top-up cap and the pool's subsidy go | Budget bought in BOLD was paid out to posters in ETH; the swap pool's share of a fee was counted as budget too; a queued refund was free; the cap shut users out above about 83 gwei | RX.10, SQ.6, SQ.8a, BF.7 |
| The bridge's L2 key and `registerIdentity` go (new unit AD.8), and so does the deposit reclaim | One key could take any account without a key, and a reclaimed deposit could be paid twice | AD.3, AD.8, DA.6a |
| An exit for a chain that cannot settle (new units BF.8a, BF.8b) | With no role left, nothing else could free the funds of a chain whose refuter or data is lost for good | 31 days after the end of an unsettled period anyone may close the bridge, and each user is paid from the last settled state |
| The other L1 contracts that hold or release funds are proved too (new unit MV.3) | MV.2 covers the refuter; an error in the claim chain, the inbox, the payout, the sale or the exit empties the bridge as well | No real money before MV.2 and MV.3 close |
| 200 to 205 units, about 98 to about 105 effort-weeks | RX.10, AD.8, BF.8a, BF.8b and MV.3 are new; RF.1 and DG.2 grow from M to L | M4 moves from about week 54 to about 55, M5 from about week 67 to about 70 |
| 206 to 213 units, about 105 to about 112 effort-weeks (2026-12-23) | GL.8 (a least number of approvals) comes before the testnet; GL.9a to GL.9f (a voted budget and trades for a room's agent) after it | M4 moves to about week 56. M5 moves to about week 77, because MV.2 proves the step contracts and so waits for the laws they gain |
| 213 to 214 units, the same effort (2026-12-24) | OP.0 (a node's log follows L1's list) is the part that DA.5, DA.6c and OP.1 would each have begun with | none |
| 213 to 214 units, half a week more (2026-12-24) | OP.1b: every user sees an action at once, marked until it is final (`node_design.md` §5) | none |
| 214 to 213 units, the same effort (2026-12-24) | AD.7 (receipt gating) is dropped and its code deleted: SQ.6 pays posters by rule | none |
| 213 to 214 units, half a week more (2026-12-24) | BF.1b: a node serves the proof that BF.1's withdrawal takes | none |
| 214 to 217 units, the same effort (2026-12-24) | MV.1 is split into MV.1a to MV.1d, as MV.0 proposed | none |
| 217 to 218 units, about a week more (2026-12-25) | MV.1e: the laws of rooms and swaps moved to a contract of their own (SR.1), whose bytes need their own proof | none: it runs beside the rest of phase 4 |
| 218 to 229 units, 26 to 27 workstreams, about 112 to about 119 effort-weeks (2026-12-27) | New workstream JL (§12.4): deals whose money the ledger holds, and juries that decide them. The owner first put it after the testnet and, later the same day, before it: §3.3 lifts the freeze for these laws | OP.4 waits for JL, and OP.7 and MV.2 close over the laws; the first estimate, seven weeks, was for people reviewing at the pace of §13 |
| 229 to 227 units, 27 to 26 workstreams, about 119 to about 118 effort-weeks (2026-12-28) | The six action kinds nobody can use are deleted (new unit GL.9g) instead of kept or rebuilt, so workstream BA goes: `mint`, `burn`, `reward` and the bulk pair are refused for every resource, and `freezeResource` freezes nothing. GL.9a also proposes how a room pays all its members | GL.9d and GL.9e wait for GL.9g, so one contract change carries both; no milestone moves by more than the rounding |
| 227 to 237 units, about 118 to about 123 effort-weeks (2026-12-28) | An architecture review of v0.14.68: the watcher asks the deployed refuter about its own roots (DG.9), and the contract changes it proposed land with GL.9's, which redoes the step proofs and redeploys in any case (SQ.9, SQ.10, DG.10, BF.9, BF.10, RX.11a, RX.11b), as does the indexer's (CK.8). Nine units are new; the tenth is a correction, because appendix B counted 10 units of BF and listed 11 | OP.4 is unchanged. OP.6 waits for DG.9, and OP.7, MV.2 and MV.3 for the contract changes; M5 moves from about week 84 to about 87 |
| 237 to 241 units, about 123 to about 125 effort-weeks (2026-12-28) | The Lex language is deleted: no law of the ledger was written in it, nothing checked what it claimed, and its laws saw balances only. A trial of a smaller core kept one half, which writes each encoding once, for the room, swap and deal actions; the half that wrote the laws as tables cost more code than it saved. Four new units say in plain English why an action would be refused: LI.7 and LI.8 now, LI.9 with GL.9's contract change, and LI.10, which has people read the sentences | Findings m-6, m-8 to m-13 and m-18 of audit 19 go with the code; no milestone moves by more than the rounding |
| New units JL.6a and JL.6b (2026-12-28); 241 to 243 units, about 125 to about 127 effort-weeks | A review showed that a stranger could choose the draw of a jury, that a pool's keeper could change a jury after both sides had signed, and that quick bought jurors could overtake honest ones. The owner chose to mend all of it before the testnet | The deployment of OP.4 waits for both, and for the proofs of the changed step contracts |
| 243 to 245 units, about 127 to about 130 effort-weeks (2026-12-31) | The laws for a room's agent come before the testnet, by the owner's decision, and with them the contract changes that were to land in the same change, so the contracts are proved and deployed once and not twice. Two units are new in the design note (GL.9a): one interface for all law families (GL.9h) and a payment to all members (GL.9i) | The deployment of OP.4 waits for both; M4 moves from about week 56 to about 71 and M5 from about 87 to about 90 |

**Trial result.**  Total transaction gas for a segment of 8 slots, on a
prototype contract with real KZG openings, signatures, policy checks
and state proofs, against a modelled state of about 4 billion cells
whose keys an attacker had ground at 2^64 hashes each.  The limits are
16,777,216 gas per transaction (EIP-7825) and 128 KB of transaction
data (the relay limit of Ethereum nodes).

| Every action is | Opened per 31 bytes | Opened in 1,984-byte cells | Most that fit by gas, with cells |
|---|---|---|---|
| `depositWithFee` | 14.2M | 11.9M | 11 |
| `topUpActionBudgetFor` | 12.9M | 11.5M | 11 |
| `reserveSwap` | 12.5M | 10.7M | 12 |
| 2 KB dispute-family action | does not fit (3 at most) | 7.9M | at least 16 |

The dearest segment of the trial, 8 deposits plus two spare cells for an
action that runs past the segment, took 12.2M gas and 114 KB.  The
prototype had neither swap rounds nor the claimed roots.

**Finished path (DG.7, 2026-12-25).**  With the finished contracts, 8
slots of swap orders take up to 205 KB, more than nodes relay, so a segment has **4 slots**
and a claim twice the roots.  Then the dearest segment, four orders at
ground addresses, takes 8.2M gas and 110 KB for its whole transaction.  All
34 cases are under 15M gas and 120 KB
(`refutation_protocol_design.md` §7).

**L1 cost of running the chain.**  At an assumed $3,000 per ETH and 1,000
actions a day, with something posted in every turn and one blob per
posting and per claim at the EIP-7918 floor price (8,192 gas each).
Measured on the finished contracts, whole transactions with their storage
reused: a posting 54,485 gas, a claim 59,879 and its settlement 114,404.
Servers, bonds and watcher funding are left out.

| L1 rules | L1 gas a day | Per action at 5 gwei | Per action at 100 gwei |
|---|---|---|---|
| In force | 15.7M | $0.24 | $4.72 |
| Glamsterdam (mainnet planned for January 2027) | 19.4M | $0.29 | $5.83 |

The estimate before was 12.0M a day, from 40,000 gas for a posting and
100,000 for a claim.  Glamsterdam adds 7,200 gas for every storage slot
that is overwritten (EIP-8038) and a little for each account called.  Its
dearer new storage does not matter once the rings are full.  The second
row adds these prices by hand; since Foundry 1.11.0 the tests run under the
fork's own.  It is live on Sepolia, so M4 runs under it.

---

## 3. Fixed decisions, ground rules and scope freeze

### 3.1 Decisions taken by the owner

These are settled and are not re-opened by this plan.

| Decision | Chosen | Consequence in this plan |
|---|---|---|
| Primary goal (2026-12-14, replaces "paper first" of 2026-12-11) | A production-ready, secure L2 first; papers only after it is complete | Phases 0 to 3 lead to the Sepolia testnet (M4) and then to production readiness (M5); PB.2 to PB.5 start after M5 (§12.3) |
| Unused `Legal` / `CertifiedTransition` layer | Make it load-bearing, without editing `Kernel.lean` | KR routes the runtime step through the certified layer from non-TCB modules |
| One-game-per-root lockout (2026-12-22, replaces the BoLD-style protocol chosen on 2026-12-11) | One-transaction refutation: anyone may claim roots, and anyone may delete a false claim by re-running one segment of 4 slots on L1 (8 until DG.7 measured them, 2026-12-25) | GM retires the two-party theory; RF models and proves the protocol in Lean; DG builds it |
| Data availability | EIP-4844 blobs from the start | DA posts actions in blobs; a refutation opens action bytes with batched KZG cell proofs; KZG binding and the trusted setup become named assumptions |
| Second Lean reviewer | To be recruited | Human statement review gates every Phase 1 and Phase 2 proof; recruiting is a Phase 0 task |
| Licio integration (2026-12-14) | Pull LI.0 to LI.3 and LI.5 forward | Only LI.4, the Sepolia pin, waits for M4 (§12.1) |
| Mechanical mirroring (2026-12-14) | Required before Sepolia, not softened | MV is required for M4; TR.1 keeps the README claim as register debt that MV.1 closes (§11.3) |
| Hash abstraction (2026-12-14) | Opaque constant everywhere; explicit `H` for the modules VS and RF rest on | HP.1 and HP.4a as designed in §8.1 |
| Where `epochLength` lives (2026-12-14) | Committed in the `budgetPolicy` cell | RX.3a; deleted with epochs by RX.9 (2026-12-23) |
| Log commitment (2026-12-14) | `postStateHash` is the SMT root only | RX.5a; the log does not carry a second commitment |
| `compileTransition` (2026-12-14) | Delete it | KR.2 makes every caller use `toTransition`; no agreement theorem is kept |
| Policy-table hash (2026-12-14) | L1 immutable plus the genesis manifest | PT.2; the hash is not a state cell |
| Challenge period and bonds (2026-12-14, amended 2026-12-22) | Derived, with T targeted near 7 days; the bridge itself never pays before T, whatever evidence is offered | RF.0 and RF.4 derive T and bond sizes from the analysis and measured gas; T stays inside the blob-retention window |
| KZG library for Rust (2026-12-14) | Chosen in DA.0 by audit | DA.0 audits the candidates against `deny.toml`; DA.4 uses the result |
| Loser bonds (2026-12-14) | Burned, with the winner's gas refunded | DG.6 |
| Receipt gating (2026-12-24, replaces the decision of 2026-12-14 to wire it) | Delete it | It guards a claim that the gas pool's key signs; SQ.6 pays posters by rule and no key claims. `Bridge/ReceiptVerifiedClaim.lean` and its Rust side are gone, and AD.7 with them |
| Host budget mirror (2026-12-14) | Delete it | MX.5 removes the gate, ledger and wire-view parser from `knomosis-host/src/budget.rs` |
| Licio governance (2026-12-14) | On-ledger: add governance laws | New workstream GL (§9.6); the §3.3 freeze on new laws is lifted for GL only |
| State-root cost (2026-12-17) | Incremental from the first SMT-root log; the tree path-compressed | CK.5 is RX.5a's entry; RX.8a to RX.8c land before VS.1a and MX.2 (§9.1) |
| Bytes per action (2026-12-17) | A design target: blobs carry a compact projection of each signed action | DA.0 sets the targets; DA.1a defines the projection and its soundness theorem |
| Action kinds nobody can use (2026-12-28, replaces the decision of 2026-12-17 to rebuild bulk distribution after M5) | Delete `mint`, `burn`, `freezeResource`, `reward`, `distributeOthers` and `proportionalDilute` on all three stacks with GL.9's contract change; kinds 1, 2, 3, 5, 6 and 7 become permanent holes. What is worth keeping of the bulk pair is a payment to every member of a room, in equal shares, out of its treasury: GL.9a designs it. Rejected: an accumulator (it still mints, which no bridged resource allows), and a real freeze (it needs somebody with power over everyone's money) | GL.9a, GL.9g; closes A22-21; until then AD.5's exclusion holds |
| Cross-leg budget refunds (2026-12-21) | One refund leg: while refunds are on, exactly one gas leg pays them and top-ups are accepted on that leg only | CB.6; refunds and the BOLD leg were deleted by RX.10 (2026-12-23) |
| Unbacked supply movers in the binary (2026-12-22) | Refused on every resource: the binary has no issuer of new supply. The kinds themselves go with GL.9g (2026-12-28), and with them the issuer row once foreseen for a native token: a token is issued on L1 and carried by the bridge | CB.2, GL.9g; the `--allow-bulk-actions` opt-out is deleted |
| Dispute incentives (2026-12-22) | Loser bonds stay fully burned with the winner's gas refunded; no challenger share (self-challenge argument, §3.1 change log); watcher liveness is funded from protocol fees, independent of any dispute | DG.6 keeps the burn; DG.8 funds the watchers |
| Dispute-reward helpers (2026-12-22) | `Disputes/Rewards.lean` and its suites are deleted, not wired in: they minted supply to pay challengers and adjudicators, which the burned-bond L1 game and the binary's refusal of `reward` both rule out | None; DG.8 owns watcher funding |
| Signer binding in the binary's table (2026-12-22) | No law binds an action's principal to its signer, so the table must: the default rule admits transfer, replaceKey and withdraw only from their principal (`signerBinding`), and a ratified table owes the same | None; found by the CB.5 proof, register REM-01 |
| Contract wallets and key revocation (2026-12-22) | Through the L1 queue: an entry is authorised by its caller's L1 address, with no signature. No EIP-1271 check on L2 or in the fault proof (its answer can change between admission and dispute), and no separate wallet registration. A signing key is optional for a contract wallet: a queued `replaceKey` sets, replaces or disables it. Signed L2 actions cost budget only; queued ones cost L1 gas and the queue fee only | DA.6a to DA.6c; `registerEIP1271` is deleted; until the queue ships, contract wallets cannot act on L2 and an L1 revocation has no L2 effect (REM-03) |
| L2 dispute actions (2026-12-22, moved from §15.2) | Deleted now instead of with the adjudicators: kinds 8 to 11, 17 and 18 and their events leave every stack and their indices become permanent holes. L1 alone decides disputes, and the unbounded fields they carried were what broke the action size limit | BD.4a; BF.6b keeps the rest |
| Action size limits (2026-12-22) | A signed action encodes to at most 2,048 bytes and a stored policy to at most 1,024; an oversized action is a no-op, decided from its length alone. Splitting the check over several transactions was rejected (more dispute steps to prove, and later actions by the same account stay expensive); batching the blob openings through the EIP-2537 precompiles does not replace the limit (the design adopted later the same day needs both) | BD.4a, BD.4b, DA.0, DA.1a, AD.2a, DG.7 |
| Early withdrawals (2026-12-22) | By sale only: the owner of a pending withdrawal names the highest fee they accept, and anyone may buy it on L1. No validity proof shortens the bridge's own wait: two reviews showed that a forged proof would drain depositors. Pools that buy on the strength of validity proofs can be built outside the bridge after M5, at their own risk | WD |
| Sequencing (2026-12-22, was out of scope) | Bonded sequencers take turns of about 6 minutes, drawn from L1 randomness shortly ahead over equal bonds fixed beforehand; only the holder posts in its turn, once, and everyone else goes through the L1 queue, alone or in relayed batches; L1 fixes the order. The open fallback of the first version was dropped after the fifth review | SQ, DA.6d |
| L1 cost when gas is high (2026-12-22, revised the same day after the third review) | Turns stay at about 6 minutes at every gas price. Posting is made cheap instead, claims cover 6 hours, and the price of a slot follows L1 gas. Rejected: longer turns at high gas, postings shared by several sequencers, a slowly moving average fee backed by a savings pool, and data availability outside Ethereum | RF.0, DG.1a, DG.2, SQ.0, SQ.2, SQ.6 to SQ.8b |
| Fees (2026-12-22) | A signed action names the most it may cost and the last turn it may run in. The poster of a slot receives what that slot was charged, up to its cost plus a small margin, by rule and not by a signed claim. No free allowance; a top-up is credited before it is charged | RX.9, SQ.6 to SQ.8b |
| One operator with many bonds (2026-12-22) | No seat share is a tipping point, because nothing here votes; the remedy is a way in that no sequencer controls (DA.6d) and a turn that is worth little. Rejected: side batches posted during another's turn (the operator fills them itself, or gets the last word in every turn), a limit on new bonds (it protects whoever is already dominant), penalties that grow when several bonds fail together (the whole bond is already lost, and honest operators sharing a fault would pay), seat caps (an operator splits), seat auctions | DA.6d, SQ.0 to SQ.3, SQ.6 |
| Refutation across transactions (2026-12-22) | A refutation may stop between two slots and continue in a later transaction from a root the contract verified. The check of one slot is still never split | RF.2a, RF.2b, DG.1b, MV.2 |
| Swap ordering (2026-12-22) | Swaps clear in rounds of two turns at one price, p = (Y + 2·Ty) / (X + 2·Tx) over the reserves recorded when the round opens, with orders refused that could move the price more than 2% | SR; the §3.3 freeze on new laws is lifted for these laws only |
| Privileged roles (2026-12-22, reverses "emergency roles stay by design") | None. Every multisig, breaker, admin, adjudicator, attestor and signed migration is deleted; fixed limits and public triggers replace them | BF.2, BF.6a, BF.6b, BF.7 |
| Condition for real money (2026-12-22) | The whole refutation path is proved equal to its Lean specification, including a verdict on every input inside the gas limit, and so are the claim chain, the inbox, the bridge payout, the sale and the exit | MV.2 and MV.3 gate M5 |
| Claim bonds (2026-12-22) | One bond per claimant, about 17 ETH (2^24 gas at 1,000 gwei), covers all its open claims; one refutation burns it and removes them all. Rejected: a bond per claim (about 235 ETH locked at 500 gwei), removing only the refuted claim (28 refutations would share one refund), and longer periods (slower withdrawals for a smaller saving) | RF.0, RF.4, DG.1a, DG.6 |
| Budget (2026-12-22) | Prepaid ETH, one unit to the gwei on L1 and L2, bought in ETH only and never refunded. A BOLD deposit may carry ETH for its budget | RX.10, SQ.6 |
| Exit from a chain that cannot settle (2026-12-22) | 31 days after the end of an active period that has not settled, anyone may close the bridge for good; users are paid from the last settled state and unsettled deposits are returned. Accepted cost: everything after that state is undone, sold withdrawals included | BF.8a, BF.8b |
| Funds with no L1 owner at the exit (2026-12-22) | A room treasury names an L1 address in its charter record and is paid there; the swap pool's reserves and the gas pool's surplus stay locked | BF.8a |
| What a wallet signs (2026-12-23) | The action's own fields, as EIP-712 typed data the wallet shows, with no network to add. Rejected: showing one hash, and a session key kept in the browser | LI.6 |
| Where an account number is tied to its Ethereum address (2026-12-23) | In the L1 inbox contract, at the address's first accepted call.  Rejected: a copy in the ledger's own state, which every dispute over a queued action would have to open | DA.6a, DA.6b |
| Refutation, open sequencing and swap rounds (2026-12-23) | The three design notes as written.  Of them: a batch's slots share its cost in place of a fixed gas per slot, a sequencer's bond is 4 ETH, poster and watchers each get a tenth of the cost, joining a claim has the 10-day limit too, an unused `advance` is not refunded, and the exit pays open swap orders | RF, SQ, SR; BF.8a |
| Rooms where N of M must approve (2026-12-23) | A voting rule names the least number of approvals, beside its quorum and its threshold. Abstentions count toward the quorum, so a quorum alone lets one approval and two abstentions pass in a 2 of 3 room | GL.8 |
| What a room's agent may do with money (2026-12-23) | It may spend within a budget the members voted and trade between the treasury's own assets within limits they voted, each a kernel law. Trades are limited by fixed amounts to keep, and the members can also vote one equal payment to each of them (2027-01-01). Built before the testnet (2026-12-31, was after it); `docs/planning/agent_laws_design.md` | GL.9a to GL.9i |
| Deals and juries (2026-12-27) | The ledger holds the money of a deal between any two people. If they disagree, each files one split and three drawn jurors pick one of the two; the side they reject pays them 10% of the gap; one appeal goes to fifteen others (seven until 2026-12-28), on the appellant's bond. Who can be drawn is fixed when the deal is opened. Licio opens it with room grants. Rejected: jurors who set the split themselves, stakes in tokens, and an AI as the first judge | JL, before the deployment of OP.4 |
| Roots checked on L1 before a claim (2026-12-28) | The watcher asks the deployed refuter, by a free call, about each segment it is about to claim | DG.9 |
| Contract changes with GL.9 (2026-12-28) | One change, before the deployment of OP.4 (2026-12-31, was after it) and the audit: the seat list cannot fill with empty places, a batch pays for the L1 gas it used, a safety window ends when both its blocks and its time have passed, each deployment has a last day for deposits, the bridge's unread deposit receipts go, and one counter replaces the record of each credited deposit | SQ.9, SQ.10, DG.10, BF.9, BF.10, RX.11a, RX.11b |
| The indexer's copy of the ledger's rules (2026-12-28) | Delete it: the kernel sends the values an action changed | CK.8 |
| Lex and one Lean interface for the laws (2026-12-28) | Lex is deleted and the laws stay in Lean, one function for each family. Encodings are written once, as codecs (`LegalKernel/Encoding/Codec.lean`). Rejected after a trial: laws as tables that a generic interpreter runs. The families get one common interface, because more laws are to come; it is designed with the laws of a room's agent (2026-12-29) | v0.14.70; GL.9a |
| Conditions in plain English (2026-12-28) | Every check of the room, swap and deal laws has a name and one reviewed sentence. An app asks the ledger, without a signature, whether an action would run now, and shows the answer before it asks for one. Wallets show it too, once the signed form names the chain and the contract. AI readers test every sentence from the start, and people before mainnet | LI.7 to LI.10 |

### 3.2 Ground rules for every unit

- **Statement before proof.**  Each headline theorem's statement is
  written down, reviewed by a human and approved before a proof is
  attempted.  Agents prove; they do not choose what to prove.
  Statements are reviewed in packets (§4.3) so review latency overlaps
  other work.
- **Non-vacuity is a deliverable.**  Every theorem with hypotheses
  ships with a witness that inhabits those hypotheses at a non-trivial
  instance, checked at elaboration time by the QG.2 gate.  For
  inductive trace types the witness has length at least 3.
- **Every theorem has a consumer or a reason.**  A new theorem is used
  by another declaration, tagged `@[headline]` or `@[api]`, or deleted
  (QG.3).
- **The merged statement is the approved statement.**  QG.10 diffs the
  elaborated type of every headline against the approved text.
- **One external reader.**  A person who knows Lean and did not write
  the code reads each statement packet before its proofs land.  The
  two-reviewer rule for `Kernel.lean` and `RBMapLemmas.lean` stays in
  force; no unit in this plan edits either file.
- **Repository conventions hold.**  Patch bump per pull request in
  lockstep across `lakefile.lean`, `LegalKernel.lean`,
  `runtime/Cargo.toml` and the README; module build, `lake test` and
  the audit binaries before each commit; no session URLs in pull
  request bodies; merge commits only.
- **No narrative in `CLAUDE.md`.**  History goes in commit messages;
  status goes in one table.

### 3.3 Scope freeze

Frozen until M4 (testnet): Phase 7 capabilities,
parameterised laws (PA), gateway submit pipelining (G2.1c), new laws of
any kind other than the governance laws of workstream GL (§9.6, lifted
by the owner's LI.0 decision of 2026-12-14) and the swap-round laws of
workstream SR (§10.9, lifted 2026-12-22) and the deal and jury laws of
workstream JL (§12.4, lifted 2026-12-27), and GP.10 ratification
beyond what the two-reviewer pass needs.  A new workstream may start only after it has an entry in this
plan with a dependency, an entry condition and an exit condition.

---

## 4. How work is sliced

### 4.1 Unit identifiers and sizes

A unit is identified as `<workstream>.<n>` with an optional letter for
a split (`VS.1a`).  Each unit is one pull request unless it is marked
as a statement/proof pair.

| Size | Effort | Rule |
|---|---|---|
| S | up to 1 day | One PR |
| M | about 2 days (1.5 to 3) | One PR |
| L | about 4 days (3 to 5) | A statement PR and a proof PR when it introduces a headline; otherwise one PR with a reviewed design comment first |

Sizes are effort for one person working with agents, the same unit as
the workstream weeks in §5.1, which are the sums of these sizes.  No
unit is larger than L.  Anything that would be larger is split
before it starts, and the split is recorded here.

### 4.2 Entry and exit

- **Entry** names the units that must be merged before work starts.
  "None" means the unit can start at any time; such units are the
  fillers that keep the person productive while statements wait for
  review.
- **Exit** is one observable fact: a theorem that elaborates with the
  canonical axioms, a test that fails on `main` and passes after the
  change, a gate that turns green, or a file that exists.  A unit is
  not done until its exit holds on `main`.

### 4.3 Statement packets

Proof units do not wait for review one at a time.  Their statements
are batched into packets, each one pull request adding a file under
`docs/planning/statements/`.  The file holds the full Lean signature of
each theorem, the witness it will carry, and its intended consumer, in
the QG.8 template format.  QG.10 later checks merged theorems against
these files.

| Packet | Prepared by | Contents | Gates |
|---|---|---|---|
| SP1 | week 3 | HP.4b generic lemmas; VS.1 to VS.8; GM.3 | Phase 1a proofs |
| SP2 | week 8 | RX.2, RX.3a; KR.1, KR.3 to KR.6; PT.1; CB.1, CB.3 to CB.5; BD.3 | Phase 1b proofs |
| SP2g | week 11 | GL.2a, GL.2b, GL.4b | Governance-law proofs |
| SP3 | week 19 (AD.2b: 2026-12-23) | RF.1 to RF.3; DA.1, DA.6a; AD.2b, AD.2c, AD.3, AD.4, AD.5; BF.1 | Phase 2 refutation and admission proofs |
| SP4 | week 28 (RX.9 and RX.10: 2026-12-23) | WD.1; SQ.1, SQ.6, SQ.7a, SQ.8a; RX.9, RX.10; AD.8; BF.8a; DA.6d; SR.1 | Withdrawal-sale, sequencing and swap-round proofs |
| SP5 | approved over a model and over runs of the runtime: 2026-12-27 | JL.2 | Deal and jury proofs |

A statement that changes after approval goes back through review as a
one-statement packet.

### 4.4 Pull requests

- One pull request per unit, with a patch bump, a build of the touched
  modules, `lake test`, the audit binaries and the QG.8 statement
  section filled in.
- A statement PR adds a signature with `sorry` on a branch that is
  never merged; the proof PR replaces it.  `main` stays at zero
  `sorry`.
- Agents work one unit at a time from a brief containing the approved
  statement, the files they may touch and the exit line from this
  plan.  No agent edits `CLAUDE.md`, the headline registry or
  `docs/TRUST_MODEL.md` without a human-approved diff.
- When a workstream starts, its section here may be expanded into
  `docs/planning/<code>_plan.md` and kept current there; this document
  stays the index and links to it.

---

## 5. Workstream map and dependency graph

### 5.1 Workstreams

Codes avoid every workstream code already used in the repository.
"Weeks" is effort for one person with agents.  "Entry" lists the units
that gate the workstream's first unit; later units have their own
entries in the phase sections.

| Code | Workstream | Phase | Entry | Weeks | Closes when |
|---|---|---|---|---|---|
| TR | Truth in claims and document consolidation | 0 | none | 4.5 | A script diffs every checkable README and `CLAUDE.md` claim against the tree and passes |
| QG | Gates, CI and process | 0 | none | 3 | Axiom, vacuity, consumer and statement gates run project-wide; all workflows active; `main` protected |
| GM | Retire the two-party game theory | 0, 1a | GM.1: QG.2; GM.3: VS.6, RX.2 | 1 | No vacuous game theorem remains; the one-step pair is the fault-proof headline |
| HP | Hash abstraction | 1a | none | 2.5 | `hashBytes bs = hashBytesFallback bs` no longer elaborates; the SMT core is generic over `H` |
| VS | Verifier soundness | 1a | HP.4a | 4.2 | `verifierPostRootMulti_sound` proved with no soundness hypothesis |
| RX | Runtime and exporter coherence | 1a, 1b, 2 | none | 9.2 | One pure `runtimeStep`; loop, exporter and fault-proof truth all call it; the log's per-action root is incremental over a path-compressed tree; budgets have no epochs and are prepaid ETH |
| KR | Kernel role | 1b | KR.2: none | 2.5 | `runtime_trace_reachable` proved; `Legal` has a production consumer |
| PT | Authority policy as data | 1b | none | 1 | Every shipped deployment's policy is a `PolicyTable` with decidable predicates |
| CB | Chain accounting over all actions | 1b | PT.1, KR.4 | 2.4 | Conservation and solvency proved over runtime traces under a named policy predicate |
| BD | Canonical bounds and action size | 1b | RX.1 | 2.3 | Every `CanonicalBounds` field discharged or enforced at admission; no admissible action is too large for one dispute transaction |
| GL | Governance laws for Licio | 1b, 2, 4 | GL.0: LI.0 | 17.3 | Proposals, votes, ratification, charter updates, steward rotation and governed payouts are kernel laws, adjudicated by the step verifier on all three stacks, and Licio ratifies through them |
| DA | Data availability (blobs) and forced inclusion | 2 | DA.0: M1 | 7.0 | A party with only L1 execution and beacon access reconstructs every turn's action list and its per-slot roots |
| RF | Refutation protocol: model and theorems | 2 | RF.0: DA.0 | 3.6 | Proved in Lean: a claimant that claims only true roots never loses a claim or its bond, a false claim always can be deleted, and every settled root is true if one watcher acts in time |
| AD | Admission adjudication in the one-step proof | 2 | PT.1, VS.6 | 4.2 | A user-signed `mint` in a committed batch, and every malformed slot, is adjudicated as a no-op on all three stacks |
| DG | Claim and refutation contracts, and the watcher | 2 | DG.1a: RF.1 | 7.2 | Spoiler and Sybil tests fail to finalise a false claim; contracts and watcher match the Lean model on generated runs; every worst case fits one transaction |
| BF | Bridge and finality binding | 2 | BF.1: DG.1a interface | 5.6 | `withdrawWithProof` reads only a settled root; no address on L1 has a power the public lacks; a chain that cannot settle pays its users out |
| WD | Withdrawal sales | 2 | WD.1: BF.1 | 2 | A pending withdrawal can be bought once, on L1, before finality, and the bridge pays each withdrawal exactly once, to its current owner |
| SQ | Open sequencing | 2 | SQ.0: RF.0 | 6.8 | Three independent sequencers run a network that keeps including actions when any of them stops, censors or equivocates, and an L1 gas spike neither leaves posters unpaid nor charges a user more than it signed for |
| SR | Swap rounds | 2 | SR.0: SQ.0 | 2.4 | Every order in a round gets the same price, by theorem, and `reserveSwap` is deleted |
| OP | Operators, end-to-end run and production readiness | 2, 4 | DG.4, DA.5; OP.6: OP.4 | 4.5 | One anvil test runs deposit, posting, a false claim, its refutation, finality and withdrawal with real binaries; then the soak, the external audit and the readiness review close (M5) |
| MX | Mirror differential testing | 3 | none | 4 | A generated corpus covers every adjudicable kind in both precondition outcomes; no silent skips in CI |
| CK | Kernel process and throughput | 3 | RX.1 | 4.3 | Persistent kernel process with batch snapshots and an incremental root; published throughput measured with the Lean kernel, beside the blob-space ceiling |
| MV | Verify the L1 refutation path | 3, 4 | VS.6, MX.2 | 13 | MV.1: one component proved equal to its Lean specification (M4). MV.2: the whole refutation path, total on every input and inside the gas limit (M5). MV.3: the other contracts that hold or release funds (M5) |
| LI | Licio integration | 4 | LI.0: none | 2 | Licio CI runs a contract test against a pinned `knomosis-gateway` and passes |
| JL | Deals and juries | 2 | SR.3, BF.8b | 8.1 | Two people can hold money in a deal, a drawn jury decides a dispute and an appeal, every deal ends by theorem, and Licio runs room grants on it |
| PB | Publication | 0, 4 | PB.1: none; PB.2: M5 | 3 | Paper A submitted with a reproducible artefact after M5; papers A2 and B drafted |

Total: about 123 weeks, of which about 30 are proof work gated on human
statement review and the rest can be run by agents in parallel lanes.

### 5.2 Dependency graph

Edges are unit to unit.  Dashed boxes are the statement packets.

```mermaid
flowchart LR
  subgraph P0[Phase 0]
    QG0[QG.0 registry] --> QG1[QG.1 axiom sweep]
    QG0 --> QG2[QG.2 vacuity]
    QG0 --> QG3[QG.3 consumers]
    QG0 --> TR4[TR.4 headline table]
    QG0 --> QG10[QG.10 statement diff]
    QG2 --> GM1[GM.1 delete ResponseTrace family]
    QG3 --> TR5[TR.5 demotions]
    TR4 --> TR7[TR.7 CLAUDE.md]
    PB1[PB.1 prior art]
  end
  subgraph P1a[Phase 1a]
    HP4a[HP.4a generic walk] --> RX8a[RX.8a compressed commitment] --> VS1[VS.1 walk soundness]
    RX8a --> RX8b[RX.8b/c mirrors of the walk]
    HP1[HP.1 opaque hash] --> HP2[HP.2/HP.3 repairs]
    VS1 --> VS2[VS.2 siblings] --> VS3[VS.3 bundle values]
    VS3 --> VS4[VS.4 derived values]
    VS3 --> VS5[VS.5 frontier covers writes]
    VS4 --> VS6[VS.6 soundness]
    VS5 --> VS6
    VS6 --> VS8[VS.8 refusals]
    VS6 --> GM3[GM.3 settlement restated]
  end
  subgraph P1b[Phase 1b]
    RX1[RX.1 runtimeStep] --> RX2[RX.2 runtimeReplay]
    RX1 --> RX3[RX.3 epoch advance folded]
    RX3 --> VS4
    RX2 --> RX4[RX.4 exporter]
    RX2 --> CK5[CK.5 incremental root] --> RX5[RX.5 log commitment]
    RX8a --> CK5
    RX2 --> GM3
    KR2[KR.2 one transition fn] --> KR1[KR.1 certify]
    KR1 --> KR3[KR.3] --> KR4[KR.4 runtime reachable]
    RX2 --> KR4
    PT1[PT.1 PolicyTable] --> CB2[CB.2 backed policy]
    KR4 --> CB3[CB.3 chain_conserves]
    CB2 --> CB3
    KR4 --> BD3[BD.3 bounds from reachability]
    RX1 --> BD4[BD.4 action size limit]
    KR2 --> GL1[GL.1 governance laws]
    GL1 --> GL2[GL.2 governance theorems]
    KR4 --> GL2
  end
  subgraph P2[Phase 2]
    PB1 --> RF0[RF.0 design]
    DA0 --> RF0 --> RF1[RF.1 claim model]
    PT1 --> AD2[AD.2 admission, every slot total]
    VS6 --> AD2 --> AD4[AD.4 osp = runtimeStep]
    RX3 --> AD4
    DA0[DA.0 design] --> DA1[DA.1 slots + VC] --> DA2[DA.2 action source]
    BD4 --> DA1
    DA2 --> DA3[DA.3 cell openings sol]
    DA0 --> DA4[DA.4 blob crate] --> DA5[DA.5 ingest]
    RF0 --> RF2a[RF.2a refuteSegment]
    AD4 --> RF2a --> RF2b[RF.2b never deletes truth, always deletes lies]
    AD4 --> RF2b --> RF3[RF.3 final claims are true]
    RF1 --> RF3
    RF1 --> DG1a[DG.1a claim chain]
    DG1a --> DG1b[DG.1b refuter]
    RF2a --> DG1b
    DA3 --> DG1b
    DG1a --> DG2[DG.2 inbox]
    DG1b --> DG3[DG.3 model-based tests]
    DG1b --> DG4[DG.4 watcher]
    DG1a --> BF1[BF.1 cell-proof withdrawals]
    DG3 --> DG5[DG.5 attack suite] --> BF2[BF.2 remove attestor] --> BF6[BF.6 delete every role]
    DG4 --> DG5
    BF1 --> BF8[BF.8 exit]
    BF1 --> WD[WD.1 to WD.4 withdrawal sales]
    RF0 --> SQ0[SQ.0 design] --> SQ[SQ.1 to SQ.8 open sequencing]
    DG2 --> SQ
    SQ0 --> SR[SR.0 to SR.3 swap rounds]
    DG4 --> OP2[OP.2 e2e]
    DA5 --> OP2
    BF6 --> OP3[OP.3 scenarios] --> CC[GL.9 and the contract changes of 2026-12-28] --> OP4[OP.4 Sepolia]
    SQ --> OP3
    WD --> OP3
    BF8 --> OP3
    SR --> OP3
    GL1 --> GL4[GL.4 verifier covers governance]
    VS6 --> GL4
    GL4 --> GL5[GL.5 mirrors] --> GL7[GL.7 Licio ratifies on-ledger]
    GL7 --> OP3
    SR --> JL[JL.1 to JL.6 deals and juries]
  end
  subgraph P4[Phase 4]
    OP4 --> OP6[OP.6 soak] --> OP8[OP.8 readiness review, M5]
    OP4 --> OP7[OP.7 external audit] --> OP8
    JL --> OP4
    JL --> MV2
    MV1[MV.1] --> OP4
    DG9[DG.9 roots checked on L1] --> OP6
    CC --> MV2
    MV1 --> MV2[MV.2 refutation path proved] --> OP8
    BF8 --> MV3[MV.3 other fund contracts proved]
    MV2 --> MV3 --> OP8
    OP8 --> PB2[PB.2 paper A]
  end
```

The graph omits edges that are implied (for example, every proof unit
also depends on its statement packet) and the fully independent units
(MX, CK, most of TR, LI.0 to LI.3, LI.5), which are scheduled as
fillers in §6.

---

## 6. Critical path and parallel lanes

### 6.1 Critical path to the verifier core (M1)

QG.0 → QG.2 → (statement packet SP1, review) → HP.4a → RX.8a → VS.1a → VS.1b →
VS.2 → VS.3 → {VS.4 after RX.3, VS.5} → VS.6 → GM.3.

RX.1 → RX.3 runs alongside VS.1 to VS.3 and must land before VS.4
starts.  This is the one place where the runtime lane can delay the
proof lane, so RX.3 is scheduled first in that lane.

RX.8a (the path-compressed commitment) sits on this path on purpose:
changing the tree after VS.1 would mean re-proving VS and, later, MV.1.
It costs M1 about a week and saves both re-proofs.

### 6.2 Critical path to the testnet (M4) and production readiness (M5)

Verifier path → {AD.2a to AD.2c → AD.4 → RF.2a, DA.0 → DA.1a → DA.1b → DA.3} →
DG.1b → {DG.3, DG.4a → DG.4b} → DG.5 → BF.2 → BF.6a → OP.3 → JL → GL.9 with the contract changes of 2026-12-28 → OP.4 (M4) →
{OP.6, OP.7, MV.2 → MV.3} → OP.8 (M5).

SQ joins at OP.3 through SQ.5, WD through WD.3, the exit through BF.8b
and SR through SR.3.
None is on the critical path if SP4 is reviewed by week 30.  SR is the
one that can be dropped: OP.3 then runs without it (§10.9).

GL joins at OP.3: GL.1 → GL.4a → GL.5a/GL.5b → GL.6 → GL.7.  It is not
on the critical path: GL.5a landed before AD.6, whose mirrors take the
room kinds with the rest.  OP.7's
duration is set by the auditor and is the largest uncertainty after
M4, with MV.2 and MV.3 second.  No publication unit is on either path.

RF.2b and RF.3 (the proofs) run beside DG.1 to DG.4 (the build); a model
change found during either is applied to the contracts through DG.3's
generated runs, which fail until the contracts follow.

### 6.3 Lanes

The person is the bottleneck on statement review, proof direction and
design decisions.  Everything else is arranged in lanes that agents can
run while proof units wait.

| Lane | Runs | Human involvement |
|---|---|---|
| Proof | RX.8a, VS, GM.3, KR, CB, BD.3, GL.2, GL.4b, RF.2b, RF.3, AD.2b/AD.4, RX.10, AD.8, BF.8a, WD.1, SQ.1, SR.1, JL.2, JL.3b, MV.2, MV.3 | Statement approval, proof direction, review |
| Runtime | RX, CK, GL.1, GL.4a, OP.1, JL.1, JL.3a, JL.3c | Design comment per L unit; review |
| Mirrors | RX.8b, RX.8c, MX, AD.6, BD.2b, BD.4b, DA.3, DG.1, BF.6, BF.8b, GL.5, WD.2, WD.3, SQ.2, SQ.3, SR.2, JL.4 | Review of generated-corpus coverage reports |
| Protocol infrastructure | DA.4, DA.5, DA.8, DG.4, SQ.4, SQ.5, WD.4, OP.2 | Review |
| Documents | TR, PB.1, LI.0, GL.0, OP.8; PB.2 to PB.5 after M5 | Writing and approval |
| Licio | LI.1 to LI.3, LI.5, GL.7, JL.5, JL.6b | Review in the Licio repository |

Fillers, ordered by value, for any week where the proof lane is
blocked on review: RX.3, MX.1, MX.2, CK.1, PT.1, MX.4, TR.8a, LI.2.

---

## 7. Phase 0: truth and gates

Phase 0 changes no semantics.  It makes the documents say what is true,
deletes theorems that say nothing, and makes the gates able to fail.
It takes about 3 calendar weeks.  Everything later is judged by the
gates built here.

**Phase 0 exit.**  TR.0 to TR.7, TR.9, QG.0 to QG.10, GM.1, GM.2, GM.4
and PB.1 merged; all workflows green on `main`; the vacuity gate in failing mode and green
with no carve-out; statement packet SP1 submitted for review; the
external reader identified or the fallback in §14 triggered.

### 7.1 TR: truth in claims and document consolidation

**Problem.**  The README claims mechanical mirroring, per-transition
evidence, unconditional accounting and a BLAKE3 production hash.
`CLAUDE.md` (1,643 lines) contradicts itself on `hashBytes`, lists
deleted and duplicated theorems, and carries several hundred lines of
history against its own rule.  `GENESIS_PLAN.md` carries 39 amendments and
a stale threat model.  Audit 22 marks 2 of 67 entries closed while at
least three criticals are fixed in code.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| TR.0 | S | none | Tag `v0.14.1-audit` on `10a6c79` so paper B's baseline and every audit citation stay resolvable | Tag exists on the remote |
| TR.1 | M | none | Rewrite the README's "What Knomosis guarantees": BLAKE3 removed (the production hash is keccak-256); each guarantee cites the theorem or suite that backs it. "Mechanically mirrored" is not weakened: it is entered in the audit register (TR.3a) as open debt owned by MV.1 with closure target M4, and M4 does not tag a release until MV.1 closes it | Every sentence in the section cites a theorem, a test suite or a register entry |
| TR.2 | M | none | `docs/TRUST_MODEL.md`: one page of what an end user trusts today (single sequencer, single attestor key, no DA, no forced inclusion, immutable single-key emergency roles, hand-written mirrors, the Lean compiler and extern shims, secp256k1 and keccak); each line names the unit that removes it | Linked from the README's first screen; `GENESIS_PLAN.md` §10 replaced by a pointer |
| TR.3a | M | none | `docs/audits/register.yaml` schema (id, source audit, severity, status, evidence as commit/test/theorem, owner unit) and `scripts/check_audit_register.py`; audits 19, 20 and 21 converted | CI fails on an entry without status and evidence |
| TR.3b | M | TR.3a | Audit 22's 67 entries re-triaged against the code and added to the register | The roadmap's "AR: Complete" row is generated from the register |
| TR.4 | M | QG.0 | `lake exe headline_table` emits the type-level-properties table into `CLAUDE.md` between markers and fails on drift; the dead `stepVMHash` row and the four duplicated rows disappear as a consequence | `lake exe headline_table --check` in CI |
| TR.5 | M | QG.3 | Demotions: the `ResponseTrace` family leaves the headline set (deleted by GM.1), as do `compile_injective`, `receiptVerifiedClaim_capped_and_backed` and `faultProof_challenger_won_implies_state_root_wrong`; delete the ~70 `*_deterministic` congruence lemmas with no consumer; the "unconditional" accounting claim is not narrowed: it is entered in the TR.3a register as open debt owned by CB.3 and CB.4, closed when the runtime-trace conservation and solvency results land | QG.3 report shows none of them |
| TR.6 | S | none | Phantom references (`commitExtendedState_subcommits_extensional_eq_under_collision_free`, `recomputeCommitment_coherent_with_kernelOnlyApply`): implement if still meaningful after RX, otherwise correct the docs where they describe a worse state than the code; fix the `l1FaultProofVerifier` docstring and the "M2 scaffold" message | `git grep` for each name finds a declaration or nothing |
| TR.7 | M | TR.4 | `CLAUDE.md` reduced to under 500 lines: conventions, commands, one status table, the generated headline table; the workstream-reference section deleted (its content lives in `docs/dev_history/` and git history); `AGENTS.md` regenerated | Byte-identical twin check and a line-count check in CI |
| TR.8a | L | TR.2 | `GENESIS_PLAN.md` v2, part 1: fold §15B to §15E (about 2,700 lines) into §8 and §12 | No chapter titled "Amendment" remains outside the appendix |
| TR.8b | M | TR.8a | Part 2: §10 points to `TRUST_MODEL.md`, §12 points to this plan, the 39 amendments move to the change-log appendix, the document version is stated in §0 | No section describes a completed phase as planned |
| TR.9 | S | none | Freeze notice in `docs/planning/deferred_work_index.md` (§3.3 items, unfreeze condition "M4 reached"); the stale landing order replaced by a pointer to this plan | The index lists only open work |

TR.8a and TR.8b are not on the Phase 0 exit; they are due by M2 and are
filler work in the documents lane.

### 7.2 QG: gates, CI and process

**Problem.**  `count_sorries` scans three files.  The axiom gate pins 48
theorems.  The API-stability gate allowlists all 295 bindings it would
otherwise flag.  Four workflows (fuzz, keccak256 hash link, keccak
cross-stack, secp256k1 link) are in GitHub's `disabled_inactivity`
state.  The release gate has never run.  `cargo deny` went red with no
code change between August and December 2026 (RustSec advisories
against `rustls`, `rustls-webpki`, `serde_json`, `crypto-bigint` and
`libsqlite3-sys`, plus a yanked `pin-project-lite`); that was fixed in
v0.14.2, alongside this plan, by moving to `k256` 0.14 and `rusqlite`
0.44.  Twenty-three Rust tests that
compare against the Lean binary return early when it is absent.  No
branch is protected.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| QG.0 | M | none | Declaration registry and environment walker (detail below) | `lake exe decl_registry --list` prints every theorem with its module and tags |
| QG.1 | S | QG.0 | `lake exe axiom_sweep`: `collectAxioms` over every theorem in non-test modules, failing outside `propext`, `Classical.choice`, `Quot.sound` | In CI; `count_sorries` widened to every file as a fast pre-check; `AxiomFootprint.lean` keeps only the headline pins |
| QG.2 | M | QG.0 | Vacuity gate (detail below) | A self-test fixture with an uninhabited trace type fails the gate; the gate runs report-only on `main` (the `ResponseTrace` headlines are listed, not failing) until GM.1 switches it to failing |
| QG.3 | S | QG.0 | Consumer report: theorems with no reference outside their own file that are neither `@[headline]` nor `@[api]`; report mode first | Count published in CI; switched to failing after TR.5 |
| QG.4 | M | QG.0 | Regenerate the 295 unascribed API pins as ascribed pins from the elaborated signatures (the registry prints each type), then delete the allowlist | `tools/api_stability_allowlist.txt` removed |
| QG.5 | M | none | Keep `cargo deny` green: a scheduled weekly run so a new advisory surfaces without waiting for a PR, and keep TLS on rustls's recommended provider (moved from the deprecated `ring` provider to `aws-lc-rs` with post-quantum `X25519MLKEM768` preferred in v0.14.2; `native_tls_negotiates_post_quantum_key_exchange` pins it; move to rustls 0.24 once it leaves pre-release); re-enable the four disabled workflows and give each a `push`/`pull_request` path trigger so inactivity cannot disable it again; widen `ci-keccak-crossstack.yml` paths to `LegalKernel/FaultProof/**`, `Encoding/**`, `Laws/**`, `Authority/**`; build the Lean binary in `ci-rust.yml` and set `KNOMOSIS_REQUIRE_BINARY=1` so `real_knomosis_*` tests fail rather than return | No test path returns ok without comparing; the workflows API reports every workflow `active` |
| QG.6 | S | QG.5 | Cut a `v0.14.x-rc` tag so `ci-release-gate.yml` runs once; fix what it finds | One green run recorded |
| QG.7 | S | QG.5 | Branch protection on `main` in both repositories: required checks, no direct pushes, merge commits allowed; CODEOWNERS second owner once the reader is identified | The protection API returns an object |
| QG.8 | S | none | Pull request template section "Statements introduced or changed": full signature, witness, consumer | Template in `.github/`; used from HP onward |
| QG.9 | S | none | Hash-check the solc download in `ci-solidity.yml`; README badge and licence URLs point at `swva-technologies` | Done |
| QG.10 | M | QG.0 | `lake exe statement_check`: pretty-prints each headline's elaborated type and diffs it (whitespace- and binder-name-normalised) against the approved text in `docs/planning/statements/` | A deliberately weakened copy of an approved statement fails the check in its self-test |
| QG.11 | S | none | Audit-19 tool residuals entered by TR.3a: `tcb_audit` rejects `prelude`, `import all` and `meta import` in TCB files (m-1); `stub_audit` scans to the start of the docstring instead of a fixed 12 lines (m-3); m-12 and m-18 went with the Lex tools (2026-12-28) | Each has a negative test; the two register entries are closed |

#### QG.0 in detail: declaration registry

- **Files.**  `LegalKernel/Meta/Attributes.lean` declares three
  persistent attributes: `@[headline tier "property"]`,
  `@[witness_for thm]` and `@[api]`.  `LegalKernel/Meta/Headlines.lean`
  attaches `headline` to theorems that live in files this plan may not
  edit, using `attribute [headline TCB "Refinement"] impl_refines_spec`;
  that is the only way to tag `Kernel.lean` theorems without touching
  `Kernel.lean`.  `Tools/DeclRegistry.lean` loads the full environment
  (`LegalKernel`) with `importModules` and
  exposes iteration, module lookup and tag queries to the other tools.
- **TCB.**  Neither module is imported by `Kernel.lean` or
  `RBMapLemmas.lean`; `tcb_allowlist.txt` is unchanged.
- **Exit test.**  A tool self-test tags a fixture theorem in a test
  module and asserts the walker finds it with the right tier.

#### QG.2 in detail: vacuity gate

- **Rule.**  For each `@[headline]` theorem whose type is a telescope
  `∀ (x₁ : A₁) … (xₙ : Aₙ), C` with at least one non-trivial Prop
  hypothesis, there must be a declaration tagged `@[witness_for thm]`.
- **Check.**  The tool computes the expected witness type mechanically:
  the same telescope with every `∀` turned into `∃` and the
  conclusion replaced by `True`, that is `∃ (x₁ : A₁) … (xₙ : Aₙ),
  True`.  Prop binders become `∃ (h : Hᵢ)`, so the type is inhabited
  exactly when the hypotheses are jointly satisfiable.  The tool checks
  the witness's type is definitionally equal to it, which rejects a
  witness for a weaker set of hypotheses.
- **Trace length.**  For hypotheses over an inductive family indexed
  by `Nat` (traces, reachability-in-k), an existential over the index
  is inhabited by the empty trace at `k = 0`, so the plain transform
  above would accept exactly the witness that hid the `ResponseTrace`
  defect.  The `@[headline]` attribute therefore takes an optional
  `minIndex k n` argument, recorded in the statement packet, and the
  tool adds it to the generated proposition: `∃ k, n ≤ k ∧ ∃ trace :
  T … k …, True`.  The witness must be definitionally equal to that
  strengthened type, so a `k = 0` witness fails, and a witness at
  `k = n` or above passes.  QG.10 diffs the `minIndex` argument along
  with the statement, so weakening it is a visible statement change.
- **Self-test.**  A test-only copy of the `ResponseTrace` shape with a
  headline and no possible witness must make the tool exit non-zero.
  This is the gate's own negative control, and it survives GM.1's
  deletion of the real thing.

### 7.3 GM early units: delete the vacuous game theory

**Problem.**  `ResponseTrace.step` requires `pendingMidpoint = some mp`
and admits only `respondAgree` and `respondDisagree`, both of which
clear the pending midpoint, so no trace of length 2 exists.  The
convergence theorems over it are vacuous beyond one round, and the
game they describe is one the plan replaces (RF, §10.2).
Repairing them would be work on a model about to be deleted.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| GM.1 | M | QG.2 | Delete `ResponseTrace` and its dependents: `range_size_after_k_rounds`, `range_size_after_k_canonical_rounds`, `bisection_converges_after_enough_rounds`, `bisection_converges_in_log_rounds`, `bisection_converges_at_max_depth` (`Convergence.lean`), `disagreement_persists_along_trace` (`Honesty.lean`), `single_honest_challenger_narrows_with_disagreement` and `trust_model_upgrade_composite` (`Trust.lean`), `faultProof_challenger_won_implies_state_root_wrong` (`Witness.lean`), with their tests and API pins | Vacuity gate switched from report-only to failing in the same PR, and green on `main`; no headline row refers to them |
| GM.2 | S | GM.1 | `Game.lean`'s `applyTransition` kept only as the executable mirror of the deployed two-party contract until DG lands, tested by the 50 scripted observer traces; module docstring marks it superseded by RF | No theorem about multi-round play remains over it |
| GM.4 | S | TR.2 | `TRUST_MODEL.md` records that until DG ships the dispute game is single-challenger and open to the spoiler attack | Line present, owner unit DG.5 |

GM.3 is in Phase 1a (§8.3).

### 7.4 PB.1: prior-art search (moved forward)

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| PB.1 | M | none | Annotated bibliography: mechanised optimistic-rollup verifiers and dispute protocols; any mechanisation of BoLD (Arbitrum's "BoLD: Fast and Cheap Dispute Resolution", arXiv 2404.10491) or of refereed tournaments; mechanised Merkle and sparse-Merkle proofs; executable-specification conformance testing; EVM and Yul semantics in Lean 4 | `docs/planning/prior_art.md` committed; each novelty claim in the audit marked confirmed or withdrawn; EP.0 cites it |

---

## 8. Phase 1a: the fault-proof theorem chain

HP, VS and GM.3 turn the commitment and multiproof algebra into one
statement about the one-step proof: under collision-freeness of the
hash on the strings the step actually hashes, the verifier accepts a
step only if it returns the true post-root, and an honest responder
can always make it accept.  This is the core of the fault proof.  The game
around the one-step proof is replaced in Phase 2, so Phase 1 proves
nothing new about the two-party game.

Lean signatures below are statement sketches for packet SP1.  Names of
existing declarations are as on `main`; new names are proposals.

**Phase 1a exit (M1).**  `verifierPostRootMulti_sound` and
`verifierPostRootMulti_complete` merged, each with a witness, stated
over an arbitrary 32-byte hash with `hashBytes` as an instance, with
no opaque verifier and no soundness hypothesis, and `#print axioms` at
the canonical three; GM.3 merged.

### 8.1 HP: hash abstraction

**Problem.**  `Runtime/Hash.lean:215` defines `hashBytes` as an
`@[extern "knomosis_hash_bytes"] def` whose body is
`hashBytesFallback`, so `hashBytes bs = hashBytesFallback bs` holds by
`rfl` and every `CollisionFreeOn S hashBytes` hypothesis is a claim
about FNV-1a-64.  `hashBytes` occurs 273 times in 20 non-test files;
`hashStream` (line 205) has the same shape.

**Design.**  Make the logical constant unknown, as `Verify` already
is, and carry the output size in its type so `hashBytes_size`
survives:

```lean
/-- A 32-byte digest. -/
structure Digest where
  bytes   : ByteArray
  size_eq : bytes.size = 32

instance : Inhabited Digest := ⟨⟨ByteArray.mk (Array.replicate 32 0), by simp⟩⟩

@[extern "knomosis_hash_bytes"]
opaque hashDigest (bs : ByteArray) : Digest

def hashBytes (bs : ByteArray) : ContentHash := (hashDigest bs).bytes
theorem hashBytes_size (bs : ByteArray) : (hashBytes bs).size = 32 :=
  (hashDigest bs).size_eq
```

`Digest` has one relevant field, so Lean represents it as a bare
`ByteArray` at run time and the C ABI is unchanged.  Keeping the symbol
name `knomosis_hash_bytes` means neither `runtime/knomosis-hash-fallback.c`
nor the keccak adaptor changes, and the two recorded staticlib SHA-256
pins stay valid; HP.3 confirms that rather than assuming it.

For the modules VS and RF rest on, a stronger form (decided
2026-12-14: the opaque constant everywhere, explicit `H` here): the SMT walk,
roots, keys and leaves become functions of an explicit
`H : ByteArray → ByteArray` with `hH : ∀ b, (H b).size = 32`, and the
existing names become specialisations that unfold by `rfl`
(`multiWalk := multiWalkWith hashBytes`).  Theorems are proved once
over `H`; the `hashBytes` versions are one-line instances.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| HP.1 | M | none | `Digest`, opaque `hashDigest`, `hashBytes` and `hashStream` re-expressed over it, `Inhabited` instances | `example : hashBytes bs = hashBytesFallback bs := rfl` fails to elaborate, pinned as a negative test |
| HP.2 | S | HP.1 | Repair proofs that unfolded the FNV body (expected to be few: the theorems take `CollisionFreeOn` as a hypothesis) | Full `lake build` clean; QG.1 sweep unchanged |
| HP.3 | M | HP.1 | Repair tests and `#eval`s that evaluated hashes in the interpreter or by kernel reduction; they run compiled (the `Tests` executable links the fallback shim). Re-run `verify_keccak_link.sh --check` and `verify_secp256k1_link.sh --check` | `lake test` and `verify_release_crypto.sh` green; pins unchanged or re-recorded with a note |
| HP.4a | L | none | Generic layer: `smtRootListAuxWith`, `multiWalkWith`, `multiSiblingsWith`, `smtCellKeyWith`, `cellLeafWith`, `commitExtendedStateWith` over `H`; `hashBytes` specialisations are plain definitions, each `rfl`-equal to its `*With hashBytes` form through an `@[simp]` fold lemma (not abbreviations: an abbreviation that `simp` unfolds and a fold lemma that folds it back loop), and read the empty-subtree table as a module-initialised constant so compiled callers do not rebuild it per call; every existing theorem still elaborates unchanged | Full build and `lake test` green with no theorem statement changed |
| HP.4b | M | HP.4a, RX.8a, SP1 | Done (2026-12-22). Every hash-conditioned headline is stated over an `H` with 32-byte outputs, `eip712Wrap_injective` and `commitExtendedStateWith_determines_cells` included. The planned existence lemma is not needed: a witness must give an `H` the kernel can run, since the other hypotheses (root equalities) compute with it, so `Meta/WitnessHash.lean` supplies one concrete `checksumHash` and `checksumsSeparate` decides that it is collision-free on a list. `preimages_proveCells_subset` shows an honest proof hashes only the tree's own strings | Each generic theorem has a witness in `Meta/HashWitnesses.lean` |
| HP.5 | S | HP.1 | `TRUST_MODEL.md` paragraph stating the hash assumption exactly as the theorems consume it | TR.2 updated |

**Risk.**  HP.4a is a wide but shallow refactor.  If an existing proof
depends on `hashBytes` being syntactically present (a `simp` lemma
keyed on it), the specialisation lemma is added to that `simp` set
rather than rewriting the proof.  (As built: proofs that `unfold`ed a
specialised name now rewrite with its `_eq` / `_zero` / `_succ` lemma,
since unfolding exposes the table-threaded core; no statement changed.)

### 8.2 VS: verifier soundness

**Problem.**  Before this workstream only completeness was proved: the
honest bundle folds to the published post-root.  A fault-proof verifier
with completeness and no soundness has not been shown to reject
anything.

**Target statement (VS.6).**

```lean
theorem verifierPostRootMulti_sound (hH : Hash32 H) (es : ExtendedState) (st : SignedAction)
    (idx : Nat) (b : MultiBundle) (r : StateCommit) (h_wf : StateCellsWellFormed es)
    (h_bounds : ExtendedState.CanonicalBounds es)     -- both hold on reachable states (BD.3)
    (h_cf : CollisionFreeOn (verifierPreimages H es st b) (cutHash H))
    (h : verifierPostRootMultiWith H (commitExtendedStateWith H es) st.action st.signer idx b
      = some r) :
    r = commitExtendedStateWith H (stepFunction es st idx)
```

In words: whatever bundle a responder supplies, if the verifier accepts
it against the true pre-root, the root it returns is the true post-root.

`verifierPreimages H es st b` is every string the argument needs not to
collide: what the bundle's proof hashes (the responder's siblings
included), what the true tree hashes, the cell keys, and the claimed and
true values.  Including the responder's strings is the point: a
responder who makes the verifier accept a false root has exhibited a
collision inside that set.

**Proof plan.**

| Unit | Size | Entry | Lemma | Notes |
|---|---|---|---|---|
| VS.1a | M | HP.4a, RX.8a, SP1 | Done (2026-12-22) with RX.8a: `verifyStateCell_sound` (`MultiProof.lean`), the one-cell case of VS.1b | |
| VS.1b | L | VS.1a | Done (2026-12-22) with RX.8a: `SmtMultiProof.opens_of_root` (`SmtProof.lean`): a proof that walks strictly to a tree's root opened every cell, its own witnesses included, to what the tree holds, absent cells included | Proved on the tree, over every `H` with 32-byte outputs; the induction is `multiWalk_sound` (`SmtWalk.lean`) |
| VS.2 | M | VS.1b | Done (2026-12-22) with RX.8a: the second conclusion of `SmtMultiProof.opens_of_root` (the proof carries exactly the tree's gaps), and its use, `SmtMultiProof.root_of_agree` (the same proof yields the post-state root) | |
| VS.3 | S | VS.2 | Done (2026-12-22): `bundleReads_of_shapeOk` (`Terminate.lean`): a bundle that opens against the state's root carries the state's own value at every cell the step writes, and its counter names those cells | `BundleReads` is the one property the rest needs; the honest bundle has it by construction (`bundleReads_stepMultiBundle`) |
| VS.4 | M | VS.3, RX.3a | Done (2026-12-22): `plannedBalances_of_reads`, `derivedCellValue_of_reads`: for any bundle that reads the state, the derived post-values are `getCellValue (stepFunction …) t` | Replace the two honest-bundle versions |
| VS.5 | M | VS.3 | Done (2026-12-22): `stepCells_keyInjective` (the written cells and the pre-state's have distinct keys), `stepFunction_off_frontier`, `mem_stepCells_of_live` (the post-state's cells are among them) | Needs `Action.fieldsBounded`: a deposit id of 2^256 or more aliases another cell's key. The width gate (BD.2a) refuses such an action before the log |
| VS.6 | M | VS.2, VS.4, VS.5 | Done (2026-12-22): `verifierPostRootMulti_sound` | Headline, witnessed |
| VS.7 | S | VS.6 | Done (2026-12-22): `verifierPostRootMulti_complete`: the honest bundle for an adjudicable step is accepted at the true post-root | Headline, witnessed; assumes only that the cell keys do not collide |
| VS.8 | M | VS.6 | Done (2026-12-22): `verifierPostRootMulti_eq_none_iff`: `none` exactly when the action is not adjudicable or `bundleShapeOk` fails (the cells are the step's, and their claimed values walk to the pre-root). No later check can refuse | Headline, witnessed. An accepting bundle exists by VS.7, so `honest_bundle_accepted` is not a separate theorem |
| VS.10 | M | VS.6 | Done (2026-12-22): witnesses for VS.6 to VS.8 on one transfer under `checksumHash` (`Meta/HashWitnesses.lean`), and one test per hypothesis in which dropping it lets a bundle steer the root (`Test/FaultProof/Terminate.lean`) | `hH` has no such test: it is a fact about every 32-byte hash (`hashBytes_size`), not an assumption |
| VS.11 | S | VS.1b | Withdrawn (2026-12-22): RX.8 removed the closed form it was about. Lean's verifier checks the proof's shape against `gapCount`, and `SmtMultiVerifier.sol` counts the gaps as it walks (audit 22, A22-45) | |

(VS.9 of the draft is now part of GM.3.)

**Risks and fallback.**  VS.1b and VS.2 are the hard part: the
deduplicating walk interleaves merges with sibling consumption.  The
timebox is three weeks from VS.1a's start, about twice the nominal
estimate for VS.1a, VS.1b and VS.2.  If it expires, fall back to
proving soundness through the `m = 1` chained opening (VS.1a) and
reducing the merged walk to a sequence of single openings via
`expandMultiProof_buildMultiProof` (`MultiProof.lean:1371`).  That
fallback is weaker only in proof elegance, not in the statement.

### 8.3 GM.3: settlement restated over the verifier

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| GM.3 | M | VS.6, VS.8, RX.2 | Done (2026-12-22). `kernelStepApply_eq_truthRoot`: an accepted step lands on the true root, whatever its bundle. `honest_challenger_wins_against_invalid_state_root` and `anchored_challenger_wins` have no assumption about the verifier; `honest_sequencer_wins` is new. Truth is `truthRoot`: every entry runs at its own index and a refused one is a no-op, which is the replay on a log the runtime wrote (`truthState_eq_runtimeReplay`). `actionFieldsForL1_injective` recovers the action from the batch leaf. Found and fixed REM-04: the game ran the disputed step one index late | Headlines, witnessed on a three-transfer dispute (`Meta/HashWitnesses.lean`) |

---

## 9. Phase 1b: connecting the proofs to what runs

RX, KR, PT, CB and BD make the theorems apply to the executable path
and to real traces.  Today the IO loop, the exporter and the
fault-proof model each use a different state function; the kernel's
certified layer has no consumer; accounting covers deposit-and-withdraw
chains only; and 24 of 25 canonical bounds are assumed.  RX.1 and KR.2
have no entry condition and start in week 1.  GL (§9.6) adds Licio's
governance laws on top of the repaired step; its Lean units close with
Phase 1 and its verifier, mirror and Licio units run in Phase 2.

**Phase 1 exit (M2, v0.15.0).**  Every headline theorem is stated over
`runtimeStep` or `runtimeReplay`, has a witness and a consumer, and
carries only these hypotheses: collision-freeness of the hash on a
named finite set, signature-scheme correctness through the opaque
`Verify`, a bounded genesis, and named policy predicates.

### 9.1 RX: runtime and exporter coherence

**Problem.**  `processSignedActionWith` (`Runtime/Loop.lean:211`)
applies `withAdvancedEpoch` (`Authority/Nonce.lean:225`) and then
`apply_bridge_admissible_with_budget`.  `Main.lean:725` and `:803`
export batches and terminate bundles with `Disputes.kernelOnlyReplay`
(`Disputes/Evidence.lean:220`), which differs from the runtime on the
committed epoch-budget cell for every probe and on `bridgeNextWdId` and
`bridgePending` for `withdraw`.  `Witness.canonicalCommitAt` uses the
same replay.  The log stores `hashEncodable newState`, not
`commitExtendedState`.  An honest sequencer would publish roots its own
bundles cannot reproduce.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| RX.1 | M | none | Pure `runtimeStep (cfg : RuntimeConfig) (es : ExtendedState) (idx : Nat) (st : SignedAction) : Except ProcessError ExtendedState` holding the epoch advance, the admission decision and the budgeted apply; `RuntimeConfig` collects `policy`, `deploymentId`, `epochLength`, `refundRate` and the verifier; `processSignedActionWith` becomes IO around it | Its body is `match runtimeStep …` plus the log append; a test asserts agreement on every existing runtime fixture |
| RX.2 | S | RX.1 | `runtimeReplay cfg genesis log`, the fold of `runtimeStep` skipping rejected entries exactly as the log does; `runtimeReplay_append` | Used by `Replay.lean`, the exporter and the snapshot check |
| RX.3a | L | RX.1 | Lean: fold the epoch advance into the adjudicated step (detail below) | `runtimeStep_ok_eq` and the re-derived `writeSetComplete` merged; regression test passes |
| RX.3b | M | RX.3a | Solidity: `StepWrites` and `KnomosisStepVMRoot` derive the budget-policy cell's post-value; the corpus gains epoch-boundary probes | Forge suite green on the regenerated corpus |
| RX.3c | M | RX.3a | Rust: the observer's and exporter's bundle builders treat the policy cell as written | Cross-stack tests green |
| RX.4 | M | RX.2 | `export-batch` and `export-terminate-bundle` compute states with `runtimeReplay`; the stale comments at `Main.lean:689` and `:786` go; `Witness.canonicalCommitAt` redefined over `runtimeReplay`. Done (2026-12-22): every exporter replays through `replayWith` (`Main.lean` `withReplayedPrefix`), which `replayWith_ok_eq_runtimeReplay` identifies with `runtimeReplay`; the budget policy and the other four settings are resolved once per command by `Runtime/LogConfig.lean`; the duplicate `truthfulCommit`, `stateRootConsistent` and `detectFault` are deleted; the unused `export-cell-proofs` command is retired. | Regression test: the exported post-root for each fixture equals `commitExtendedState` of the runtime's state and the exported bundle verifies against the exported pre-root. This test fails on `main` today |
| RX.5a | L | RX.2, CK.5 | Done (2026-12-22). The log's `postStateHash`, and a snapshot's `stateHash`, are `commitExtendedState`, computed through CK.5's incremental root (detail below): `Runtime.CommittedState` keeps the tree beside the state in the runtime, the replay and the event extractor, and `replayWith_ok_postStateHash` proves that an accepted log records the published roots. Measured on the fallback hash, a transfer costs 1.0 to 1.7 ms to step, commit and log at 10^3, 10^4 and 10^5 balances, and the same to replay | `knomosis-replay` verifies the SMT root per entry through the incremental root; per-action cost measured at 10^3, 10^4 and 10^5 live cells and independent of state size |
| RX.5b | M | RX.5a | Done (2026-12-22). The fourth byte of a frame's magic is the log format version, now 2, with a migration note in `docs/abi.md`; every reader refuses another version. The indexer and the observer read no log themselves, and no log is committed as a fixture: every Rust test log is built by `tail::encode_frame`. Startup used to cut the log at any bad frame; it now drops only a torn append (register REM-05) | Rust workspace green; cross-stack log fixtures regenerated by one script |
| RX.6 | M | RX.4 | Retire the replay path, not the core (detail below). Done (2026-12-22) | No non-test reference to `kernelOnlyReplay` remains |
| RX.7 | M | RX.2 | Sidecars: state as theorems or documented trust what `BudgetSidecar`, `GasPoolSidecar` and `BudgetPricingSidecar` contribute to `RuntimeConfig`; prove that a restart from log plus sidecars reproduces `runtimeReplay`. Done (2026-12-22): `Runtime.restart_resumes`; the contribution and the trust of each sidecar are stated in `Runtime/LogConfig.lean` | Restart-equivalence test over a 1,000-action fixture |
| RX.8a | L | HP.4a | Lean: path-compressed commitment (detail below). `smtRootListAuxWith` joins a one-entry subtree upwards as that entry's leaf; the kind of a hash is part of it; the multiproof opens an absent cell's lone neighbour; the SmtInjective and StateCellsInjective chains re-proved. The same change deletes the witness-state cell proofs, which no verifier reads since the multiproof replaced them (`CellProof` and `CellProofBundle` in `Cell.lean`, `Verify.lean`, `Transcript.lean`, `Coherence.buildCellProofsForAction`, `Step.lean`'s `KernelStep` chain, their `Encoding/KernelStep.lean` codecs and `Observer.buildObserverCellProofs`), and restates register item A19-m-6 without `subSteps`; the corpus writer still reads them, so they go when the corpus is regenerated Done (2026-12-22): `FaultProof/Smt.lean`, `SmtWalk.lean`, `SmtProof.lean`. The three named statements hold for the new tree as `commitExtendedState_determines_cells`, `SmtMultiProof.root_proveCells` and `smtRoot_perm_of_eq_under_collision_free`. The core is generic over `H` with no `hashBytes` twin | `commitExtendedState_determines_cells`, `multiWalk_eq_smtRootListAux` and `smtRootListAux_perm_of_eq_under_collision_free` hold for the new tree with no statement weakened; corpus regenerated once |
| RX.8b | M | RX.8a | Solidity: `SmtMultiVerifier` walks the compressed tree for every opening; `SmtCellVerifier` and `StepVMMerkle` are deleted. Done (2026-12-22): the terminal step costs 467,416 gas instead of 1,206,501, the step VM 261,799 instead of 764,861 | Forge suites green on the regenerated corpus; gas baseline re-recorded, with the per-write saving published |
| RX.8c | M | RX.8a | Rust: the observer carries the exporter's proofs as nested `proof` objects and encodes them for the new `terminateOnSingleStep`. Done (2026-12-22): the encoder is pinned against `cast`; the `.cxsf` corpora held no state-tree proof | Cross-stack tests green; MX.2 and MV.1 start on the final walk |
| RX.9 | L | RX.3a, MX.2, SP4 | Done (2026-12-23), with RX.10 and ahead of its week, so that AD.2a's admission check is written once. Budget epochs and the free allowance are deleted on all three stacks. `ExtendedState.budgets` is one number per actor, `actionCost` is a cell no step writes, and an action's credit lands before its charge | `budget_changes_only_by_grant_or_charge` (`Authority/BudgetGate.lean`); no epoch identifier left in the budget code of any stack; corpora regenerated; the statements it changed are in `statements/sp4.md` |
| RX.10 | L | RX.9, SP4 | Done (2026-12-23). A budget unit is one gwei of prepaid ETH. A fee-split deposit is ETH only and credits one unit per whole gwei the gas pool keeps, the swap pool's share excluded; `topUpActionBudget` buys units with L2 ETH, for the signer or for an actor who consented, and works from an empty budget (`topUp_never_stranded`). Refunds, budget sold for BOLD, the conversion prices and both caps are deleted on every stack, `Action` 21 and 22 and `Event` 19 are permanent holes, and `DepositRecord` holds one amount. A token deposit may carry ETH for its budget. Until SQ.6, the sequencer buys the gas pool the budget its claims are charged. SR.0 says how the swap pool opens | `pool_covers_budget_step`: every accepted step that does not debit the pool keeps its ETH at least equal to the sum of all unspent budgets (the pool's own capped payouts are the steps that do, until SQ.6 ties them to charges); no conversion price or refund identifier left on any stack; corpora regenerated |
| RX.11a | L | GL.9a, SP4 | Done (2027-01-01, the changed statements approved by the owner): One counter for credited deposits, in Lean. The inbox numbers deposits without gaps and places them in order, and `deposit_always_applies` proves each is credited, so the cell kept for every credited deposit becomes one cell with the number of the next. The state, its encoder and cells, the write sets, the bounds and the exit's claim on uncredited deposits follow | `deposit_never_reapplied`, `deposit_always_applies`, `exit_claim_sound` and `exit_claim_complete` hold of the counter, with their changed statements approved; the state does not grow with a deposit to a known account |
| RX.11b | L | RX.11a | Done (2027-01-01): The same in the step contracts, the bridge's `exitDeposit` and the Rust encoders and views. Lands with GL.9e, so that the step contracts' bytes are proved again once | Corpora regenerated and green on all three stacks; `contract_correct` holds of the new bytes |

#### RX.3 in detail: the epoch advance is a state write

History: RX.9 has since deleted the budget epoch, so `stepFunction` is
`productionApplyBudget`.

The runtime applies `withAdvancedEpoch` to the committed state, so at
the first action of each new epoch the `budgetPolicy` cell's
`currentEpoch` changes.  `verifierPostRootMulti` puts that cell in the
frontier as a read and copies its pre-value to the post side.  With a
non-zero `epochLength`, the verifier's post-root and the runtime's
post-root therefore differ at every epoch boundary.  RX.3a first adds a
regression test that shows the disagreement on `main`, then fixes it.

- **Chosen design.**  The adjudicated step becomes
  `stepFunction es st idx := productionApplyBudget
  (es.withAdvancedEpoch idx) st idx`, and the verifier derives the
  policy cell's post-value as `policyValue.advanceEpoch idx` instead of
  copying it.
- **Where `epochLength` lives (decided 2026-12-14).**  The verifier
  must know it.  It moves into the committed `budgetPolicy` cell, so
  the root binds it and no sidecar can disagree with the chain.  This
  changes the cell's encoding and regenerates the corpus once.
  `RuntimeConfig` carries no epoch length, and the `--epoch-length`
  flag only seeds genesis.
- **Theorems.**  `runtimeStep_ok_eq : runtimeStep cfg es idx st = .ok es'
  → es' = stepFunction es st idx`;
  `writeSetComplete_stepFunction`, the existing proof extended by the
  policy cell; `derivedCellValue_of_reads` extended to the policy cell.
- **Exit.**  The regression test passes, the policy cell write is in
  the frontier on all three stacks, and the corpus includes probes on
  both sides of an epoch boundary.

#### RX.5 in detail: one commitment

- **Change.**  `LogEntry.postStateHash` holds `commitExtendedState`
  of the post-state.  The log's own chain (`LogEntry.hash`, `prevHash`)
  is unchanged.
- **Cost (decided 2026-12-17: incremental from the start).**
  Recomputing the sparse-Merkle root over the whole state per action
  is O(state): `smtRootListAux` partitions the full cell list at each
  of 256 levels and hashes every node on every path, an estimated 0.1
  to 0.25 s per action at 10^3 cells and over 10 s at 10^5.  RX.5a
  therefore computes the root through CK.5's node cache, which updates
  only the paths of the cells an action writes, and measures the
  per-action cost at 10^3, 10^4 and 10^5 live cells to confirm it does
  not grow with the state.
- **Why not carry both (decided 2026-12-14: the SMT root only).**  Two commitments need a theorem relating
  them and double the places a mismatch can hide; no deployment exists,
  so the one-off churn is the cheaper risk (§14).

#### RX.8 in detail: a path-compressed commitment

Refined 2026-12-22, before the implementation, against three forgeries a
compressed tree invites: a leaf passed off as a node, an absence claimed
over a subtree that floated up, and a deletion whose sibling is not
known to be a leaf.

- **Change.**  Keys stay 256-bit hashed cell identities and the
  recursion stays the one `smtRootListAux` has.  What changes is how two
  children combine.  `join l r` is `l` or `r` unchanged when the other
  side is empty and the child is not an internal node; otherwise it is
  the hash of the pair.  So a subtree that holds one entry has that
  entry's leaf as its hash, whatever its depth, and a walk hashes only
  from the depth where its key diverges from every other: about log2 N
  levels (17 at 10^5 cells) instead of 256.
- **The kind is in the hash.**  A leaf is `H (key ++ H value)` and a node
  is `H (l ++ r)`, each cut to 31 bytes and followed by a kind byte
  (`01` leaf, `02` node); the empty subtree is 32 zero bytes at every
  depth.  Every pre-image is 64 bytes.  No leaf equals a node or the
  empty subtree by construction, so no hypothesis about tag bytes or
  about the empty hash is needed, and a verifier can see whether a
  sibling would float up.  `CollisionFreeOn` is stated for the 31-byte
  hash.  The 256-entry empty-hash table disappears from all three stacks.
- **Absence.**  An opened cell with no entry contributes the empty hash.
  If its nearest neighbour is a lone leaf, joining the two yields that
  leaf without binding where it sits, so a prover could claim any present
  cell absent by presenting its own leaf as a sibling.  The verifier
  therefore refuses an opaque leaf sibling next to an empty subtree in
  the pre-state walk, and the prover opens that neighbour instead, as a
  witness `(key, H value)` that takes part in the walk and is never
  written.  The soundness induction needs exactly this refusal: a leaf
  hash that reaches a node came from an opened key.
- **Deletion.**  A cell written to its canonical absent value (a balance
  spent to zero, a revoked policy) leaves the empty hash, and a lone leaf
  sibling floats up through `join`.  The sibling is already bound by the
  pre-state root, so the post-state walk needs no refusal and no extra
  data.
- **One opening format.**  A single-cell opening is the multiproof with
  one cell.  `SmtCellProof`, `SmtCellVerifier` and the single-cell
  headlines stated over them are retired with it; the actions root and
  the registry opening of `terminate` use the multiproof.
- **Why now.**  HP.4a has just made the SMT core generic over `H`, and
  VS.1 is about to prove the walk sound.  Changing the tree after VS or
  MV.1 would mean proving each of them twice.

#### RX.6 in detail: retire the replay, keep the core

`productionApply` (`FaultProof/ProductionApply.lean:121`) is defined as
`kernelOnlyApply` followed by the bridge-state advance, so
`kernelOnlyApply` is the semantic core of the production step and
cannot be deleted.  RX.6 instead:

1. replaces `kernelOnlyApply` (`Disputes/Evidence.lean`) by
   `kernelCoreApply` in `FaultProof/ProductionApply.lean`, built from
   the canonical registry and local-policy effects instead of a second
   copy of them, with no alias (retired code is removed, decided
   2026-12-21);
2. deletes `kernelOnlyReplay`;
3. deletes `PerVariantCoherence.lean`'s dependents that existed only to
   relate the replay to the step VM.

### 9.2 KR: kernel role

**Decision taken: make the certified layer load-bearing.**  The honest
content of "proof-carrying" in this code base is that the stepping
function takes an admissibility proof term as an argument:
`apply_bridge_admissible_with_budget … (h : BridgeAdmissibleWith …)`.
The proof is erased at run time and produced by a `Decidable`
instance.  KR makes that the stated thesis and routes it through the
kernel's own vocabulary without editing `Kernel.lean`.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| KR.2 | M | none | One transition function (detail below) | `compileTransition` deleted; no non-test reference to it remains; the placeholder for signer-aware actions gone |
| KR.1 | M | KR.2, SP2 | `SignedAction.certify : BridgeAdmissibleWith verify P d es st → CertifiedTransition es.base` for `Action.toTransition st.action st.signer`. The real obligation is that admissibility implies the law's `pre` Done (2026-12-21): `Authority.SignedAction.certify` in `Bridge/Admissible.lean`, consumed by KR.3. | `Legal` and `CertifiedTransition` have a production consumer |
| KR.3 | S | KR.1, RX.1 | `runtimeStep_base_eq_apply_certified`: the `.base` projection of a successful `runtimeStep` equals `apply_certified` of KR.1's certificate (`apply_bridge_admissible_with_base` already gives the `step_impl` half) Done (2026-12-21): `Runtime/Reachable.lean`; `reachable_base_of_runtimeReachable` carries it along a trace, so every runtime kernel state is in the TCB's `Reachable`. | `impl_refines_spec` and `apply_certified_eq_step_impl` gain their first consumer |
| KR.4 | M | KR.3, RX.2 | `RuntimeReachable cfg` (reachability over `runtimeStep`, relating `ReplayPoint`s, decided 2026-12-21) and `runtime_trace_reachable`: the replay of any log is reachable from its genesis point; plus the bridge lemma below Done (2026-12-21): `Runtime/Reachable.lean`, with `AgreeOffBudget` as one equation between the states with both budget fields reset, `bridgeAdmissibleWith_congr_agreeOffBudget` and `apply_bridge_admissible_with_budget_eq_with_epochBudgets` (the budget leg writes `epochBudgets` alone). | The runtime is connected to the relation the invariants are stated over |
| KR.5 | S | KR.4 | Lift one invariant through `invariant_preservation` on the runtime trace: balances bounded, from `balancesBounded_apply_impl` (`BoundsReachable.lean:208`) Done (2026-12-21): `balancesBounded_of_runtimeReachable` through KR.4's shadow trace; the TCB's `invariant_preservation` quantifies over every transition, which the amount bound does not survive, so the TCB theorems used are `apply_certified_eq_step_impl` and `Reachable` (KR.3); both C-3 headlines owed to KR.5 are witnessed. | A TCB theorem is used in a proof about the binary's state function |
| KR.6 | L | KR.4, SP2 | `ExtTransition` with the same `pre`/`decPre`/`apply_impl` shape over `ExtendedState`, and the kernel theorems proved for it generically in a non-TCB module | The README states plainly that the TCB theorems are small by design and the guarantee is that no state change occurs without an admissibility proof term. Done (2026-12-22): `Runtime/ExtTransition.lean`; `runtimeTransition` is the runtime's own transition and `runtimeStep_ext` puts every accepted step under it; `ext_invariant_preservation` ranges over a set of transitions (statement change approved 2026-12-22, since over every transition only a trivial invariant survives), witnessed with `BalancesBounded` over the runtime's transitions; the README states the guarantee |
| KR.7 | S | KR.4 | Done (2026-12-23): `README.md`, `GENESIS_PLAN.md` §1 and `CLAUDE.md`. Reframe the documents: the kernel is the discipline, not the contribution; the contribution is the commitment and verifier chain | TR.1 text updated |

#### KR.2 in detail: one transition function

`Action.compileTransition` (`Authority/Action.lean:576`) is
signer-free and sends `topUpActionBudget` and the other signer-aware
actions to `Laws.freezeResource 0`; `Action.toTransition action signer`
is signer-aware and is what `kernelOnlyApply` runs.  Admission
consults one, execution runs the other.  Decided 2026-12-14: delete
`compileTransition` and make every caller use `toTransition`, so the
mismatch is unrepresentable.  No agreement theorem is kept.  The one
theorem stated over the deleted function, `Action.compile_injective`,
is deleted with it rather than restated: `toTransition` is not
injective at a fixed signer (every metadata action denotes
`Laws.freezeResource 0`, and vacuous actions such as `transfer r s s 0`
coincide), so a restatement would be false.  The property it stood
for, that distinct actions are distinct under a signature, is
`Encoding.action_encode_injective`, which already holds.  TR.5 had
already taken the old form out of the headline set.

#### KR.4 in detail: the bridge to existing reachability

`AdmissibleReachable` (`BoundsReachable.lean:294`) steps with the
unbudgeted `apply_bridge_admissible_with`.  The budget leg touches only
`epochBudgets` and `budgetPolicy`, so KR.4 proves
`runtimeStep_proj_eq`: on success, the `base`, `nonces`, `registry`,
`bridge` and `localPolicies` projections of `runtimeStep` equal those
of `apply_bridge_admissible_with` on the epoch-advanced state.  Every
existing result over `AdmissibleReachable` that reads only those
projections then transfers to `RuntimeReachable` by one lemma, which is
how CB and BD reuse the CA and C-3 work instead of re-proving it.

### 9.3 PT: authority policy as data

New in this revision.  The draft placed this in AD.1 (Phase 2), but
CB.2 (Phase 1) needs it.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| PT.1 | M | none | `PolicyTable`: per signer role, the permitted action kinds and resource scopes, plus a `faultProofOnly` flag; `PolicyTable.toPolicy : PolicyTable → AuthorityPolicy`; decidable `BridgeBackedPolicy` (no unbacked supply mover, `burn` included, on a bridged resource) with a `decide`-friendly instance; the `faultProofOnly` flag is enforced by admission (AD.5, `faultProofOnly_forbids_bulk`) rather than left as a predicate a deployment must check | `toPolicy` proved to agree with each shipped hand-written policy it replaces |
| PT.2 | M | PT.1 | `Deployments/Examples` (UsdClearing, GasPool) and the genesis-ratification CLI expressed as tables; the table's hash recorded in the genesis manifest and, from DG.1, as an L1 immutable (decided 2026-12-14; the hash is not a state cell, so changing a policy is a redeployment) | Every shipped deployment's policy is a table |
| PT.3 | S | PT.1 | CBE encoding of `PolicyTable` with Rust and Solidity decoders and a hash vector | Cross-stack vector green (consumed by AD.6) |

### 9.4 CB: chain accounting over all actions

**Problem.**  `BridgeReachable` (`Bridge/Reachable.lean:93`) admits only
deposit, depositWithFee and withdraw steps through the unbudgeted
stepper.  A chain with one transfer is outside `bridge_chain_conserves`
(`ChainAccounting.lean:603`), and the documents call it unconditional.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| CB.1 | M | KR.2 | `Action.supplyClass` (decidable): supply-neutral (transfer, swaps, freeze, policy and identity actions, top-ups, refunds), bridge-backed (deposit family, withdraw), unbacked supply movers (mint, burn, reward, the bulk pair), with a per-action theorem | All 25 actions classified by theorem. Done (2026-12-21): `Bridge/SupplyClass.lean`; `supplyClass_unbacked_iff` ties the class to `unbackedMoverTags`, and every action has its per-class step theorem (`totalSupply_step_of_neutral`, `exists_bridgeAction_of_bridgeBacked`, `totalSupply_step_of_unbacked`); `topUpActionBudget` is now `IsConservative` |
| CB.2 | S | PT.1, CB.1 | `BridgeBackedPolicy` on `PolicyTable`: no unbacked supply mover is authorised for a bridged resource | Stated in `TRUST_MODEL.md` as a deployment obligation and checked at genesis ratification. Done (2026-12-22): the binary's table (`Bridge.binaryTable`) refuses every unbacked supply mover on every resource (decision 2026-12-22) and is proved bridge-backed for ETH and BOLD (`binaryTable_bridgeBacked`), so the genesis check is a theorem; the `--allow-bulk-actions` opt-out and its sidecar are deleted, since the bulk pair is unbacked. `TRUST_MODEL.md` states the obligation |
| CB.3 | L | KR.4, CB.2, SP2 | `chain_conserves`: over `RuntimeReachable` from genesis under `BridgeBackedPolicy`, `totalWithdrawn + TotalSupply = totalDeposited` per bridged resource | Replaces `bridge_chain_conserves` as the headline; "unconditional" gone from the docs. Done (2026-12-21): `Bridge/RuntimeAccounting.lean`, over `BridgeGenesisOk` (ledger well formed and balanced at each bridged resource); `bridge_chain_conserves`, `BridgeReachable` and the rest of the bridge-only chain are deleted |
| CB.4 | M | CB.3 | `chain_solvent` and the escrow identity over the same relation, holding of `runtimeReplay` via KR.4 | Witness: a trace mixing deposits, transfers, a swap and a withdrawal. Done (2026-12-21): `chain_solvent`, `chain_accounting_equation`, witnessed; suite `bridge-runtime-accounting` runs such a trace through `runtimeStep` and checks both identities after every step |
| CB.5 | M | KR.4 | `nonce_never_reused` and `deposit_never_reapplied` over `RuntimeReachable`, replacing the immediate-successor facts as headlines; `pool_drain_bounded_on_runtime_trace` under `PoolPricedPolicy` becomes the GP.7.3 headline and `pool_drain_bounded_by_action_count_per_resource` is deleted (decided 2026-12-21) | No signed action is admissible twice along any trace. Done (2026-12-22): `Runtime/ReplayProtection.lean` (`nonce_never_reused`, `deposit_never_reapplied`, over `runtimeFoldLogged`) and `Bridge/RuntimePoolDrain.lean` (`pool_drain_bounded_on_runtime_trace`, with `binaryTable_poolPriced` and `binaryTable_pool_authorized` for the binary's table); the step-level replay theorems, `PoolBoundedTrace`, `PricedPoolTrace` and their trace bounds are deleted; each witness runs a trace with three accepted steps. The proof found that no law binds a principal to its signer and the binary's default rule let any registered key move another actor's balance (register REM-01): `binaryRule` now self-binds transfer, replaceKey, withdraw and reserveSwap |
| CB.6 | M | KR.2 | Budget minting is priced (audit 22, register A22-08 to A22-10 and A22-12): a deployment-configured `minWeiPerBudgetUnit` per blessed leg, at least 1, and the conjunct `budgetIncrement * minWeiPerBudgetUnit gasResource <= gasAmount` in the top-up gates, so the mint is bound to payment when refunds are off; at most one leg carries a refund rate and, while refunds are on, top-ups pay on that leg only (decision 2026-12-21; comparing raw refund rates across the two assets, as first planned, still lets cheap-asset budget refund in the dear asset), so budget bought on one leg cannot be redeemed on the other; a per-action refund cap in `claimBudgetRefund_gate` with `refund_drain_bounded_by_action_count` and `pool_drain_bounded_with_refunds`, so the pool-drain bound covers both outflows (making it the headline is a statement change for SP2) | The four register entries close; each conjunct has a negative test that admits the attack without it |

### 9.5 BD: canonical bounds and action size

**Problem.**  The fixed-width cell encoders are injective only below
their moduli.  `ExtendedState.CanonicalBounds` (`FaultProof/CanonicalBounds.lean`)
had 25 fields when this was planned; `canonicalBounds_base_amt_of_reachable`
discharged one, and the rest were hypotheses of the cell-determination
theorems.  Twelve were deleted on 2026-12-22 with the concatenated state
commitment, the only thing that read them.

**Second problem: action size.**  The width gate keeps each field under
its length head, which for byte strings and lists is 2^64, so on its own
it did not keep an action small enough to dispute.  Two limits do:

* `MAX_POLICY_ENCODE_BYTES = 1024` on a declared policy, as a total.
  It is part of `Action.fieldsBounded`, so the gate refuses a longer one.
  It needs its own limit because AD.2a reads the stored policy on every
  later action by that account.  One full 64-address allowlist is 612
  bytes; the shipped gas-pool and reserve policies are well under the
  limit.  It replaced the per-list limits: 1,024 bytes hold at most
  about 110 list entries, and a limit L1 does not check would let the two
  stacks disagree.
* `MAX_SIGNED_ACTION_BYTES = 2048` on the encoded `SignedAction`.  With
  the dispute actions deleted (§3.1), every other field is fixed-width,
  so this is a theorem about the gate and not a check of its own.  The
  longest action today, a full-size policy, is 1,125 bytes.  At 2,048 an
  action touches at most 68 blob elements plus two for its offsets,
  about 3.5M gas of the 16.8M available.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| BD.1 | S | none | Table of the 25 fields: which a law precondition bounds, which trace length bounds (`expectsNonce_le_of_reachableIn`), which nothing bounds | `docs/planning/canonical_bounds.md` reviewed |
| BD.2a | M | BD.1, RX.1 | For fields bounded by nothing, add the bound to the relevant admission gate (payload-size caps, epoch-budget ceiling, withdrawal-id ceiling) as a conjunct of `pre`, including audit 22's epoch-budget 2^64 truncation | A crossing write is a no-op in Lean, by theorem. Done (2026-12-22): `Authority.widthGate` runs first in the budget gate chain, so the runtime and the fault-proof core (`stepGatesAdmit`) refuse the same actions; it requires `Action.fieldsBounded`, a 33-byte key, and room for the credited budget and the withdrawal counter. `Runtime/WidthGate.lean` proves the no-op (`runtimeFold_skips_crossing`) and that accepted steps keep budgets and the counter in range. `capAmount` moved to the amount head. L1 ingest now compresses the 64-byte key the registry logs (REM-02) |
| BD.2b | M | BD.2a, MX.2 | Done (2026-12-22): `stepFunction` is a no-op where `widthGate` refuses, `KnomosisStepVMRoot._writesFit` mirrors the gate, and the generator reaches a crossing for all six kinds that can make one. Rust evaluates no step since MX.5. The same conjuncts in Solidity and Rust, with generated corpus rows for each crossing | A crossing write is a no-op on all three stacks |
| BD.3 | M | BD.2a, KR.4, SP2 | `canonicalBounds_of_runtimeReachable`: every field from `RuntimeReachable` and a bounded genesis; and `stateCellsWellFormed_of_runtimeReachable` (decided 2026-12-21).  Done (2026-12-22): `Runtime/CanonicalReachable.lean`; the first assumes room for the trace (`HeadRoom`, corrected in SP2), the second nothing but a well-formed start, and `commitExtendedState_determines_reached_cells` applies it.  VS.6 and GM.3 take both when they land | `commitExtendedState_determines_cells`, VS.6 and GM.3 lose their `CanonicalBounds` and `StateCellsWellFormed` hypotheses for reachable states |
| BD.4a | M | BD.2a | Done (2026-12-22): the 1,024-byte policy limit in `Action.fieldsBounded`, in place of the per-list limits; the 65-byte signature in the `SignedAction` decoder; and `MAX_SIGNED_ACTION_BYTES` as a consequence of the width gate. The hashed evidence and rationale fields went away with the dispute actions | `signedAction_encode_length_le` (an admitted action encodes to at most 2,048 bytes) and `runtimeFold_skips_oversized` merged with tests at the limit; the shipped policies are proved to fit |
| BD.4b | M | BD.4a, MX.2 | Done (2026-12-22): `KnomosisStepVMRoot` treats an over-length policy as a no-op instead of applying it, and the generator reaches policies on both sides of the limit; the host refuses a request over 2,048 bytes on its declared length, a protocol constant in place of `--max-frame-size`, and the gateway answers it 413 | An oversized action is a no-op on all three stacks; REM-06 closed |

### 9.6 GL: governance laws for Licio

**Decision taken (2026-12-14): Licio's governance actions go on-ledger.**
The default was to keep them off-ledger and let only their treasury
effects reach Knomosis.  Instead proposals, votes, ratification,
charter updates and steward rotation become kernel laws, so a room's
governance outcome is a committed state transition that the fault
proof adjudicates, not a row in Licio's database.  This lifts the §3.3
freeze on new laws for this workstream and for nothing else.

**Constraints the design must meet.**

- **Append-only.**  New `Action` indices follow the last frozen one
  (25) and new `Event` tags follow 24; `Action` index 23 and `Event` tag 21 stay
  holes.
- **Adjudicable by construction.**  Every new law has a write set whose
  size is fixed by the action, never by the state.  A tally is a
  running counter that each vote updates; ratification reads the
  counter and never walks a voter set.  This is the lesson of the bulk
  pair, which the fault proof cannot adjudicate (§10.3, AD.5).
- **Bounded.**  Proposal bodies and charters are committed by hash, not
  stored, and every stored field is bounded at admission in the BD.2a
  style so the cell encoders stay injective.
- **Outside the TCB.**  No unit edits `Kernel.lean` or
  `RBMapLemmas.lean`.  Laws are written in Lean, one function for the family.
- **Identity stays in Licio.**  The ledger sees an eligibility role
  cell.  Who may hold the role (Licio's KYC gate) is not a kernel
  concern and no personal data reaches the chain.

The law list below is the proposal GL.0 starts from; GL.0 fixes it.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| GL.0 | M | LI.0 | Design note: the governance state per room, the law list with its frozen indices, the tally and quorum rules, the cells each law reads and writes, the payload bounds, and the `GENESIS_PLAN.md` amendment text. Done (2026-12-23, approved by the owner with its four statements): `governance_laws_design.md`, six laws (`openRoom`, `setRole`, `propose`, `castVote`, `cancelProposal`, `enact`; `Action` 26 to 31), with one `enact` in place of ratify, charter, rotation and payout laws | `docs/planning/governance_laws_design.md` reviewed before any Lean; the amendment drafted; statement packet SP2g prepared from it (`statements/sp2g.md`) |
| GL.1a | L | GL.0, RX.1 | Governance state in `ExtendedState`: the component, its cell tags, CBE encoders with round-trip and injectivity theorems, its `CanonicalBounds` fields with admission-side bounds, and `commitExtendedState` extended over the new cells. Done (2026-12-23) | An empty governance state contributes no cell, so every existing root is unchanged (pinned by a test); `commitExtendedState_determines_cells` holds with the new cells; BD.3 covers the new fields |
| GL.1b | L | GL.1a, KR.2 | Laws `openRoom`, `setRole`, `propose` and `castVote` (`RoomAction.apply`, `LegalKernel/Governance/Action.lean`): `Action` indices and `Event` tags appended, the gate `nextGovernance` beside the budget charge, `toTransition`, sign-input and CBE arms. Done (2026-12-23) | A second vote by the same voter, a vote after close and a vote by a member admitted after opening are each a no-op in the per-law tests |
| GL.1c | M | GL.1b | Laws `cancelProposal` and `enact`: the second applies a passed proposal's stored effect once, a payout being a transfer out of the room treasury. Done (2026-12-23) | An enactment below quorum, before its delay, after its last turn, with another effect or for the second time is a no-op in the per-law tests |
| GL.2a | M | GL.1c, KR.4, SP2g | `vote_counted_once`, `tally_eq_votes_cast` and `enacted_requires_quorum`, stated over runs of the runtime. Done (2026-12-23), in `Runtime/GovernanceReachable.lean` | Merged with witnesses on a trace with at least three voters |
| GL.2b | M | GL.1c, CB.1, SP2g | `treasury_outflow_requires_enactment`: along any run of the runtime the room treasury's balance falls only by an `enact` whose proposal passed its vote, and each proposal pays at most once. `Action.supplyClass` extended: every governance action is supply-neutral. Done (2026-12-23) | CB.3 and CB.4 hold over the extended action set with no new hypothesis |
| GL.3 | S | GL.1c, PT.1 | The binary's `PolicyTable` refused the room kinds until GL.5a, which dropped that rule; the laws bind the signer themselves, so no row replaces it.  A room treasury needs none either: it is an account no law can write a key for (`treasury_keyless`). Done (2026-12-23) | `treasury_keyless` merged; the registrar's power over the member list stated in `TRUST_MODEL.md` |
| GL.4a | L | GL.1c, VS.6 | Step verifier in Lean for the new actions: `writeCells`, `WriteSetComplete`, the `VerifierWrites` derivations with their `*_correct` theorems, and the frontier arms. Done (2026-12-23) | `writeSetComplete` and `derivedCellValue_correct` cover every action; `FaultProofAdjudicable` is true of every governance action, by theorem |
| GL.4b | M | GL.4a, AD.2b, SP2g | `verifierPostRootMulti_sound`, `verifierPostRootMulti_complete` and `verifierAdmissible_iff` re-established over the extended action set. Done (2026-12-23) | The approved statements are unchanged (QG.10); witnesses added for a vote step and a payout step |
| GL.5a | L | GL.4a, MX.2 | Done (2026-12-23), ahead of AD.6, which takes the room kinds' admission with every other's. `RoomFields.sol` holds the encodings of the room actions and cells and refuses any other bytes; `RoomSteps.sol` the six laws; `StepWrites`, `StepPlan` and `SignInput` take kinds 26 to 31. A room cell that is not an encoding is refused in Lean too (`openedState`). `Test.l1ActionTags` and `Bridge.roomTags` are deleted, so the step corpus and the binary take the new kinds. `KnomosisStepVMRoot` is 1.6 KB under the 24 KB limit, so AD.6 cannot add its admission rules to it: they need a contract of their own | The MX.3 coverage gate reaches every line and branch of the six laws, and `gen-distribution` draws each kind accepted and refused |
| GL.5b | L | GL.4a, MX.4 | Done (2026-12-23): the encoders, the event-type registry and decoder, and indexer views for rooms, proposals and accounts (signer, next nonce, L1 address). `room_records.json` has Lean's own cells for a run of all six room actions, and the indexer's cells equal them byte for byte. Terminate bundles are built in Lean and the watcher passes any cell kind through, so it needed no change | Cross-stack corpus green; no decoder on any stack treats a new tag as unknown |
| GL.6 | M | GL.5b, LI.5 | Done (2026-12-23): `/v1/rooms/{room}`, `/v1/rooms/{room}/proposals/{proposal}` with its tally, and, for LI.2, `/v1/addresses/{address}` and `/v1/actors/{actorId}`; the new event types in the §6.2 envelope; the `--dev` profile indexes one demo log that has an account, a room and a proposal | `ci-gateway.yml` lint green; `cross_stack_lean_event.rs` covers the new tags |
| GL.7 | M | GL.6, LI.3 | In the Licio repository: the six governance action types are signed as Knomosis `SignedAction`s per LI.0's mapping; ratification in Licio's governance runtime reads the on-ledger outcome; the contract test runs propose, vote, ratify and payout against `knomosis-gateway`; OP.3 gains the same scenario | Licio has no ratification path that does not read Knomosis |
| GL.8 | L | GL.7, DG.1b | Done (2026-12-23): `VoteRule.minApprovals`, a voting rule's least number of approvals, on all three stacks: its encodings and signed form, the tally check of `enact`, the step verifier and the room views. `enacted_requires_quorum` says it too, as the owner approved. It is a number of people and does not fall when members leave: the registrar admits some, or nothing passes. Licio's law packs offer N of M with their next pin | In a 2 of 3 room one approval and two abstentions enact nothing, on every stack; the corpora hold votes one approval short |
| GL.9a | M | none | Done (2026-12-31, approved by the owner on 2027-01-01): design note for the laws a room's agent acts under, with Licio's TM.0: who signs for the agent, the budget (per payment, per period, by category, its end and its pause), the trade limits (allocation bands, size, interval), the cells they write, and the theorem statements. It also designs the one Lean interface that all law families share, and says what a new law adds with and without it. It also proposes a payment to all members: a passed vote sets an amount aside from the treasury, and each member counted at the vote's opening claims one equal share, once, as it votes once. Moving money and minting none, it writes a fixed number of cells for each claim. Today a payout names one recipient, so paying N members takes N votes. Counsel reads it with TM.0, since Licio pays nobody for posting and promises no profit | Approved by the owner before any Lean; the payment to members gets a unit of its own if the owner approves it |
| GL.9g | L | GL.9a | Done (2027-01-01, the fourteen changed statements approved by the owner): delete `mint`, `burn`, `freezeResource`, `reward`, `distributeOthers` and `proportionalDilute` on all three stacks: the laws, their kinds (permanent holes the decoder refuses), signed forms, encoders, the `rewardIssued` event, verifier arms and tests. `BridgeBackedPolicy`, `unbackedMoverTags`, `bulkTags`, `faultProofOnly` and `FaultProofAdjudicable` have nothing left to exclude and go too. The kernel no-op that key and policy actions compile to stays, under a name that says so | No theorem assumes a table without minting or bulk actions: `chain_conserves`, `chain_solvent`, `chain_accounting_equation`, `osp_adjudicates_runtimeStep`, `slot_step_total`, `refute_sound` and `refute_complete` lose that hypothesis, their new statements approved by the owner first; the obligation leaves `TRUST_MODEL.md`; a slot with a deleted kind does nothing on every stack; A22-21 closes |
| GL.9h | L | GL.9g | Done (2027-01-01): one Lean interface for all law families (`docs/planning/agent_laws_design.md` §9). The entries of rooms, swap rounds and deals are one kind of cell with one key, one table of encodings and one set of proofs (`FaultProof/Records.lean`, `FaultProof/RecordSteps.lean`); the ledger, the step verifier and the bounds ask the rules together (`Authority/RecordGate.lean`); and one table gives each action's binary form, signed form and type. Deals moved first: the lines that name them in files about the whole ledger fell from 455 to 185. The map and the declared cells of §9 come with the first new family (GL.9b), which is the first to use them | No approved statement, encoding or root changes; the frame and congruence theorems are proved once; fewer lines than before, the count in the pull request |
| GL.9b | L | GL.9h | Done (2027-01-01, the changed statements approved by the owner): The budget laws in Lean: set or end a budget by a vote, pause it, and pay within it. With them the one map for the records of new families, whose laws see only the cells they declare | Along any run a room's agent moves no more in a period than its members voted |
| GL.9i | L | GL.9h | Done (2027-01-01, the changed statements approved by the owner): A payment to all members: a passed vote sets one equal share for each aside, each is paid once, and what is left returns (`docs/planning/agent_laws_design.md` §6) | `share_paid_once` and `share_always_paid`; the exit covers what is set aside |
| GL.9c | L | GL.9h, SR.2 | Done (2027-01-01, the changed statements approved by the owner): The trade law in Lean: an order of the swap round for the treasury, inside the voted limits, whose proceeds return to the treasury | A trade outside the bands, over the size or too soon does nothing, by theorem |
| GL.9d | L | GL.9b, GL.9c, GL.9i | Done (2027-01-01, the changed statements approved by the owner): Both in the step verifier and the admission rules in Lean, and `treasury_outflow_requires_enactment` restated over them | The approved soundness and completeness statements hold over the longer action list |
| GL.9e | L | GL.9d | Done (2027-01-01): Solidity mirrors | The step corpus agrees and reaches every line and branch |
| GL.9f | M | GL.9d | Done (2027-01-01): Rust encoders, indexer and gateway views | The cross-stack corpora agree |

**Risk.**  GL is the one place this plan adds semantics before the
testnet, and scope growth is the project's recorded failure mode
(§14).  The lift covers the six action types Licio already defines.
GL.8 adds a field to the voting rule and GL.9 the agent's laws,
both by the owner's decision (2026-12-23, before the testnet since 2026-12-31); any other type,
delegation, or parameterised voting rules go back under the §3.3
freeze.  If GL.4b or GL.5 threatens M4, the testnet
ships with governance laws admitted only in deployments whose policy
table authorises them, and the Sepolia table leaves them off until
GL.7 closes; that defers a capability and weakens no claim.

---

## 10. Phase 2: protocol repair

Phase 2 replaces the single-challenger game with a protocol in which
anyone may claim state roots and anyone may delete a false claim in one
L1 transaction, puts it on the path that protects funds, opens
sequencing to anyone with a bond, and makes the stack run end to end.
Each protocol change is modelled and proved in Lean before the contract
that implements it is called done.  Data availability comes first in
the design, because a watcher has to compute the correct history from
L1 alone and a refutation has to open the action bytes on L1.

**Phase 2 exit (M4, v0.17.0).**  A stranger with an L1 endpoint, a
beacon endpoint and the published binaries can run a watcher, detect a
false claim and delete it; can post a bond and take a sequencing turn;
the bridge pays only against settled roots, no address has a power the
public lacks, and a chain that cannot settle pays its users out; the
Sepolia manifest is committed.  A testnet is not a production system:
the soak, the independent external audit and the readiness review (OP.6
to OP.8, §12.2), and the proof of the refutation path and of every other
contract that holds funds (MV.2 and MV.3, §11.3), stand between M4 and
any deployment that holds value.

**Intermediate milestone (M3, v0.16.0).**  RF.3 merged, AD.4 merged,
and a blob-sourced refutation passes the generated corpus.

### 10.1 DA: data availability (blobs) and forced inclusion

**Problem.**  L1 received a state root and an action root per batch and
nothing else.  A challenger could not dispute without the sequencer's
log.  DG.2's inbox and the blobs settle that half.  DA.6b's queue
forces inclusion on L1, and nodes run it with DA.6c.

**Decision taken: EIP-4844 blobs from the start.**  The batch
transaction is a blob transaction.  The contract records the blobs'
versioned hashes; action bytes never enter execution-layer state.  A
refutation obtains "the slots from i to i + 7" through an
`IActionSource` interface whose blob implementation verifies KZG
openings of whole 64-element cells.

**Openings (2026-12-22).**  The point-evaluation precompile (`0x0A`)
proves one 31-byte element for 50,000 gas, too dear for a segment.  A
cell proof covers 64 elements, and any number of cells of one blob are
checked with one multi-scalar multiplication and one pairing (EIP-2537
precompiles).  Measured with real proofs, as total transaction gas: 1
cell 0.78M, 2 cells 0.95M, 4 cells 1.29M, 8 cells 1.98M; the same 2 KB
costs 3.66M element by element.  `0x0A` stays for single elements.

**One record per batch.**  A posting, a relayed batch, a queue entry and
a deposit are all batches: a turn, a first slot, a slot count, a sender,
the hash of the content, and the L1 base fee and blob base fee of the
block that recorded it.  Each is stored on its own and gets its slots
when it is recorded, so a refutation opens only the batches that hold
the slots it re-runs, and its size does not depend on what else the
turn contains.  A batch that declares more slots than its content can
hold is refused.

**Layout.**  A blob is 4,096 field elements.  Each element carries 31
usable bytes (the top byte stays zero so the value is below the
BLS12-381 scalar modulus), about 127 KB per blob.  The blob is a row of
fixed-size slots with no header.  A slot is 124 bytes, four elements
(`blob_da_design.md` §3.2); a 2 KB slot would allow only 64 actions per
blob.  Each slot says whether it starts an action or continues one, so a
slot's result depends only on itself and the nine slots after it, never
on anything earlier in the blob.  A continuation no action claims, and an
action whose continuations are missing, do nothing.

**Parameters that move.**  Since Fusaka (live 2025-12-03) blob limits
change through blob-parameter-only forks, and EIP-7825 caps every
transaction at 2^24 = 16,777,216 gas.  DA.0 pins the values for the
fork in force when it is written and reads the blob maximum from
configuration rather than a constant; DG.7 checks every dispute
transaction against the gas cap.

**Consequences stated plainly.**  Consensus nodes prune blobs after
about 18 days (4,096 epochs), so the challenge period T sits inside
that window with margin, and syncing from genesis needs a blob archive.
Settlement can run late, so three rules protect the window.  A turn
takes no blob data, posted or relayed, when it opens more than 9 days
after the start of the oldest unsettled period.  The test uses the
turn's opening block and not the block of the posting, so a turn that
opened with posting allowed can never lose it, and no honest sequencer
breaks a promise because of the rule.  Plain queue entries go on, since
their data is in L1 events and does not expire.  A period can be claimed
only while its data is less than 10 days old, so every claim has its
whole 7 days with the data still served.  Anyone may post a period's
blobs again, checked against the recorded hashes, and that opens a new
10 days.
KZG position binding, the Ethereum trusted setup, the correctness of the
point-evaluation and BLS12-381 precompiles, and the soundness of
batching cell proofs under a hash-derived challenge join secp256k1 and
keccak as trust assumptions.  A beacon
endpoint becomes a runtime dependency of every watcher.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| DA.0 | M | M1 | Done (2026-12-23, approved by the owner), ahead of its week: `docs/planning/blob_da_design.md`. A slot is 124 bytes (4 elements, 1,024 to a blob) and its first byte says how many slots its action takes, at most 10; a transfer takes under 100 bytes and one slot; a turn has 3,272 slots; every batch starts on a segment boundary, so a refutation opens one blob in at most two cells (about 0.95M gas); D is 64 blocks; a batch record takes one storage slot; `c-kzg` makes the proofs, checked against `rust_eth_kzg` in tests | `docs/planning/blob_da_design.md` reviewed; runbook amortised-cost table regenerated |
| DA.1a | L | DA.0, BD.4a | Done (2026-12-23), ahead of its week: `Encoding/BlobSlots.lean` (elements, slots, the start and continue marking, a total reader with one result for each slot) and `Encoding/PostedAction.lean` (the short form of an action, and `expandProjection`, which puts back the signer's nonce). The reader accepts an action only when the slots it claims are the ones the writer makes, which is the one comparison behind canonical form, padding, count and missing continuations. SQ.8a added the signer's limits; the runtime starts reading slots with DA.2 and AD.2c | `slot_result_local`, `blobDecode_blobEncode`, `blobEncode_injective`, `posted_fits_slots` and `expandProjection_sound` merged; DA.0's byte targets met |
| DA.1b | M | DA.1a, SP3 | Done (2026-12-23), ahead of its week: `Encoding/BlobOpening.lean`. Abstract vector commitment `VC` (`commit`, `verifyOpen` for a contiguous run of elements) with a scoped binding hypothesis `PositionBindingOn S VC`, in the style of `CollisionFreeOn`; KZG is not formalised | `slotsAt_sound`: verified openings of a run of elements determine the results of the slots they cover; witness with a toy commitment |
| DA.2 | S | DA.1b | Done (2026-12-23), ahead of its week, with DA.3: `IActionSource` in Solidity, with a `CalldataActionSource` for tests, in the same PR as DA.3, its first consumer. The per-batch action tree and the two-party theorems over it are not restated over `slotsAt`: DG.1c and DG.2 delete them (`refutation_protocol_design.md` §11) | Both sources pass one conformance suite |
| DA.3 | L | DA.2 | Done (2026-12-23), ahead of its week: `solidity/src/contracts/BlobActionSource.sol` and `src/lib/CellOpening.sol`, two cells for 0.79M gas. The contracts are now compiled for the Osaka rules, which mainnet and Sepolia run and which have the precompiles. Solidity `BlobActionSource`: opens runs of slots as 64-element cells, batching every cell of a refutation into one multi-scalar multiplication and one pairing through the EIP-2537 precompiles, with the batching challenge derived by hashing every input; action bytes reassembled, non-canonical elements decoded as nothing (never a revert), element order matching EIP-4844's bit-reversed evaluation domain; the commitment at infinity (a blob of zeros) compressed correctly, and a cell index past the end of the blob refused | Fuzz tests: every tampered cell, proof, commitment or index is refused, checked against an independent KZG library; all-zero, constant and low-degree blobs open like any other (the trial's prototype computes a wrong versioned hash for the first); openings made by `knomosis-blob` verify; gas benchmark at 1, 2, 4 and 8 cells |
| DA.4 | L | DA.0 | Done (2026-12-23), ahead of its week: Rust `knomosis-blob` crate: commitment, element proofs and cell proofs from `c-kzg`, checked against `rust_eth_kzg`; no `unsafe` of its own; the trusted setup is pinned through `Cargo.lock` and was compared with the consensus specification's; linked only by poster and watcher. DA.3's tests verify its openings on the EVM | Openings accepted by a second library; DA.3 adds the Solidity half |
| DA.5 | L | DA.4, RX.5a | Done (2026-12-24), ahead of its week. `knomosis-l1` reads every posted turn's blobs from a beacon node (`--l1-beacon`), checks each against the hash L1 recorded, and gives the ledger the field elements; Lean alone reads slots. The ledger corrects its log to L1's version, after a reorganisation of L1 too, until L1 has finalised the turn; from then on it never cuts it again (`<log>.settled`) | A node with execution and beacon endpoints and no sequencer connection reaches the sequencer's root, on the deployed contracts (`scripts/e2e.sh`) |
| DA.6a | L | DA.1b, SP3 | Lean inbox model: the action list is a function of L1 data alone.  A turn's list has four ranges, in this order: queue entries, bridge deposits, relayed batches (DA.6d) and the holder's slots; no sequencer has to consume an entry. A batch gets its turn and its slots when it is recorded: the first turn that opens at least D blocks later and still has room for it whole in its range, never a turn before the last one assigned in that range. Its slot count is rounded up to whole segments of 8, padding included, so that no segment holds two blobs. The caller may name the last turn it accepts, and is refused past it. So a user knows at once when its action runs, no flood can make a period too large to claim, and a turn's queue content is fixed before the turn opens. The four ranges together stay within DA.0's limit; deposits have their own, a minimum amount and the queue's floor fee, so bulk traffic cannot crowd them out. An entry or action whose data would run past its blob, turn or period is a no-op. An action has an origin, signed or queued, and a queued one is authorised by its L1 caller's address: the inbox contract gives an address its account number at its first accepted call and records the entry under it, so the L2 state needs no copy of the binding, and signer binding, policy and the width gate apply unchanged. A queued action neither checks nor uses the L2 nonce, because its place in the list is used once; if it did, a thief with the key could keep moving the nonce and block the owner's `replaceKey` for ever. A queued action consumes no L2 action budget: its L1 queue fee pays for it, so an actor with an empty budget can still exit. `replaceKey` with an empty key disables an actor's signing key and `widthGate` admits it; a disabled actor acts only through the queue | `forced_included`: a queued action D blocks old with k slots of entries ahead of it is in the list within k / (Q − e) + 1 turns, Q being the slots of the queue range and e those of the largest entry, whoever holds them and whatever they post. `queued_acts_only_as_caller`: a queued action's signer is the actor bound to its L1 caller. `queued_ignores_nonce`: whether a queued action is admitted does not depend on its signer's nonce. `batch_slots_disjoint`: no two batches of a turn share a slot, and every slot below a range's count belongs to exactly one. `disabled_key_never_signs`: no signed action of an actor whose key is disabled is admitted. `queued_needs_no_budget`: a queued action's admission does not depend on its signer's budget, and leaves it unchanged except for a credit the action itself makes |
| DA.6b | M | DA.6a, DG.2 | Done (2026-12-23), with the contract side of AD.3: `enqueue` and `deposit` in `solidity/src/contracts/KnomosisInbox.sol`, held to Lean's `Lane.accept` by 1,600 random calls (`inbox_queue.json`). A queued transfer costs 64,369 gas measured, and the fee on top. The whole fee stays locked in the contract, the floor too, until DG.8 says who gets it. The bridge's deposit functions take the amount as an argument, because the fee comes out of the same call. `revoke()` is gone from all three stacks. Solidity queue: `enqueue` takes the action's bytes, refuses more than BD.4a allows, publishes them in an event so that anyone can replay them, and stores their hash with the caller (`msg.sender`) and fee; the floor covers processing; above it the fee rises with the queue's length and that part is burned, never paid to a holder or a claimant, who could be the flooder. D is 64 blocks, and `blob_da_design.md` §7.3 has the price curve and what a day's flood costs; the terminal step accepts a queued action on its queue entry in place of a signature; the contract holds the address book of `LegalKernel/Bridge/Inbox.lean`, and a call it refuses gives no number out; `KnomosisIdentityRegistry.revoke()` is retired in favour of a queued `replaceKey`; `IActionSource` serves queue entries by calldata reveal against the stored hash, at the positions DA.6a gives them; the ring of records is reused only once its old period has settled, so a record that is gone can never pass for an empty turn | Forge tests: a turn that posts nothing, and one that posts only its own actions, both still take the oldest due entries up to the cap; a flood delays an entry by no more than the bound of `forced_included`; a 2-of-3 contract wallet moves its L2 balance only when its own rule passes; an action queued by one account cannot name another as signer |
| DA.6c | M | DA.6b, OP.0 | Done (2026-12-24), ahead of its week. The ledger runs a turn's queue and deposits when the turn opens, at the slots L1 gave them, and takes signed actions only behind them. `knomosis-l1` replaces `knomosis-l1-ingest`: it reads the inbox's logs and signs nothing. The bridge has no L2 key any more: the binary refuses one at genesis, and `Bridge.ingest` and its address book's Rust twin are deleted. `inbox_log.json` holds Lean, the contract and `knomosis-l1` to the same logs | A user reaches the production ledger through L1 alone: a queued key, a deposit's budget, and after the key is disabled through the queue it signs nothing more while a queued transfer still runs (`knomosis-l1/tests/production_kernel.rs`). OP.3 repeats it on a real chain |
| DA.6d | L | DA.6b, DA.6c, OP.1, SQ.8a, SP4 | Done (2026-12-24); design in `open_sequencing_design.md` §9. Anyone, with no bond, puts a blob of users' signed actions in line with `KnomosisInbox.relay`. It runs at the head of the turn it is given, behind the queue and the deposits, under the usual checks; an action already run is a no-op. Its range has 1,024 slots, one blob, enough to carry the chain alone. The relayer prepays 2,000 gas a slot at the base fee, an eighth more for every turn of backlog, and a batch is refused if its turn would be more than 60 turns ahead or takes no blobs. That fee stays locked in the inbox and counts toward the batch's cost, so the actions that run share it, and the relayer is paid as a poster is (SQ.6), at the L1 prices its own record holds. An action marked "relay only" does nothing in a holder's posting. `knomosis-l1 --relay` sends what no holder has run within a turn, and the ledger picks the actions that run at the price they have together (`relayChoice_runs`). `inbox_log.json` holds Lean, the contract and `knomosis-l1` to the same places, fees and records | `relayed_included`: a signed action in an accepted batch runs in its assigned turn, whoever holds it. On the deployed contracts, two sequencers that cannot post take a user's action, and another node brings it to L1 and is paid (`knomosis-l1/tests/live_l1.rs`); OP.3 repeats it with every seat hostile. 64,237 gas for a batch with its blob, the same at 1, 10 and 100 actions, and the fee for its place |
| DA.8 | M | DA.5 | Done (2026-12-24). `knomosis-l1 --blobs <DIR>` keeps every blob that a node or a watcher reads, one file for each, named after its versioned hash, and never deletes one. `--blobs-listen <ADDR>` answers the beacon node's own request, so a node that comes late names an archive with another `--l1-beacon`. The launcher keeps the blobs always and serves them at `BLOBS_ADDR`. Two operators have to run one each (OP.6), because a period whose data nobody kept can never settle | A node that starts after the turns were posted reaches the same roots with nothing but L1 and another node's archive (`runtime/knomosis-l1/tests/live_l1.rs`) |
| DA.9 | S | DA.6b, SQ.2 | Done (2026-12-24). `TRUST_MODEL.md`: blob retention, KZG and precompile assumptions, D and L1 liveness replace "no DA" and "no forced inclusion" | Done |

### 10.2 RF: refutation protocol, model and theorems

**Decision taken (2026-12-22): one-transaction refutation**, replacing
the BoLD-style protocol chosen on 2026-12-11.  One honest watcher must
defeat any number of colluding claimants, and there is no game: a false
claim is deleted by a single transaction, so there are no edges, timers
or bisection to model.

**Prior work (PB.1, `docs/planning/prior_art.md` §1).**  BoLD
(arXiv 2404.10491) and Cartesi's Dave answer the same spoiler attack
with interactive tournaments.  Two-party games are mechanised in Lean
(Ceresa and Sánchez, FMBC 2025; `Tongji708A/verified-arbitrum`).  Single-round
refutation is old (Al-Bassam, Sonnino and Buterin, 2018); no
machine-checked proof of one was found (`refutation_protocol_design.md`
§9, `prior_art.md` §1).

**The protocol.**

- **Turn.**  A fixed window of 30 L1 blocks.  Its action list is a
  function of L1 data: due queue entries and deposits, then blob slots
  (DA.6a).  Every slot has exactly one result (AD.2c).
- **Period.**  A fixed run of 1,800 L1 blocks, 6 hours or 60 turns.
- **Settlement.**  Periods settle strictly in order.  The contract keeps
  one marker: every period before it is settled.  The marker steps over a
  period with no batch as soon as that period has closed; genesis is the
  settled root before the first.  A settled period takes no further
  claim, and no storage is reused before its old period is behind the
  marker.
- **Claim.**  Anyone with a bond claims one whole period, once the last
  turn in it has closed (§10.8).  A claim names the root it starts from
  and the hash of a recent L1 block after that closing, so an L1
  reorganisation that changes the data voids the claim instead of making
  it false.  It lists the state root after every 4 slots in up to 12
  blobs, and segments start afresh at each turn.  Every turn has at least
  one segment, and one without slots changes nothing.  Root number j of
  turn t is element t + 60·j, so there is no table that could be wrong, a
  quiet period needs one blob and a full one twelve.  A claim may add its
  blobs in several transactions, a full one in two, and its 7 days start
  with the last, so a fork that lowers the blob limit cannot stop claims.  There is no field
  for the end root: at settlement it is read from the claim's own last
  segment.  An element that is missing or not a 31-byte root counts as a
  false root.
- **Bond.**  One bond per claimant covers all its open claims.  A
  refutation of any of them burns the bond and removes them all, so each
  bond pays for the one refutation it can cause.  Honest claimants
  therefore claim every period themselves; one whose roots are already
  posted joins with the same blob hashes and its own clock.  The bond is
  free again a day after its last claimed period has settled, and until
  then a claim that differs from the settled one at any root burns it.
- **Refutation.**  Anyone picks two neighbouring roots of a claim and
  re-runs the 4 slots between them on L1.  If the result differs from
  the second root, the claim is false.  The first false root always
  follows a true one, so a watcher that replayed the blobs has the proof
  it needs.  Normally this is one transaction.  If L1 prices or limits
  change, it may stop between two slots: the contract stores the root it
  has verified under the turn, segment, starting root and slots done, and
  a later transaction goes on from there, against any claim that starts
  the segment at that root.  There is no opponent to wait for.
- **Rivals.**  Two claims with the same starting root are rivals once
  someone has opened both at one index on L1 and shown different roots.
  Comparing blob hashes would not do: the same roots can be packed in two
  ways.  At most one rival is true.  A rival blocks only the claim it is
  shown against, and only if it is shown more than a day before that
  claim's 7 days are over; the rival's own clock does not matter, so an
  old true claim still blocks a new false one.
- **Finality.**  The period at the marker settles by a claim that has
  stood T, about 7 days, starts at the settled root and has no living
  rival.  A claim that starts elsewhere is then false and its bond is
  burned.
- **If a refutation cannot run.**  An L1 change could make the refuter
  fail for good.  Watchers then show their own claim as a rival of the
  false one, nothing settles, and the exit (BF.8a) pays everyone from the
  last settled root.

**What must hold.**  The verifier must reach a verdict on every input
inside the gas and size limits of a transaction.  One slot on which it
reverts, or one that costs too much, hides a false root for ever.  AD.2c
makes the input side total, BD.4a bounds the size, DG.7 measures the
worst case and MV.2 proves it.

**The theorems.**  `refute_sound`, `refute_complete`, `settled_root_true`,
`honest_bond_safe`, `true_claim_settles` and `refuter_decides`, in full in
`docs/planning/statements/sp3.md`.  A segment is a stretch of the ledger's
action list and `runList` folds `runtimeStep` over it, so the protocol
theorems and the Phase 1 theorems speak about the same function.  A run is
any sequence of transactions, each with its block, under any number of
identities.  `Watched` says that a false claim with a true starting root is
refuted before T runs out; that is the whole liveness assumption.  The
proofs use the step only through AD.4, so a later unit that changes a law
or a cell (SQ.7a, SQ.8a, SR.1) re-proves AD.4 and leaves RF.2b alone.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| RF.0 | M | PB.1, DA.0 | Done (2026-12-23, approved by the owner). Design note: the period, the turns inside it and the claim format, the claim blobs (31-byte roots at position t + 60·j) and how two are opened, the settlement marker, the reused rings (128 periods, longer than the exit's 30 days), the one bond per claimant, the starting-root, rival and finality rules with their cut-off, how a refutation pauses and resumes and how the refund is split over the transactions that produced the deletion, late settlement (the 9-day pause, the 10-day limit for claims, re-posting) and the exit, segment size 8 with the trial's figures (§2.3) and the gas and size left for what it did not cover, the split of the refuter into contracts under 24 KB, and why BoLD and Dave were not chosen. T near 7 days (50,400 blocks at 12 seconds) sits inside the 18-day blob window with margin. Searches for prior single-round refutation protocols and their mechanisations | `docs/planning/refutation_protocol_design.md` reviewed before any Lean; `prior_art.md` §1 extended |
| RF.1 | L | RF.0, SP3 | Done (2026-12-23): `LegalKernel/FaultProof/ClaimChain.lean`, with its choices in `refutation_protocol_design.md` §8. Executable model of the claim chain, with block height moving explicitly: the marker, claims and their bonds, refutation in one or more transactions, shown rivals, wrong starting roots, reuse of the rings, the age of data and its re-posting, the pause and the exit; a refutation is an abstract predicate here; `Tests claim-runs` emits runs with the expected observable state | The model is DG.3's oracle. Model v1, frozen for DG.1a, is the model at commit `ff6b6a2a` on `main` |
| RF.2a | L | RF.0, AD.2a, AD.4 | Done (2026-12-23): `LegalKernel/FaultProof/Refutation.lean`. `refuteSegment`: from opened slots and state-proof bundles for 8 slots to `refuted`, `upheld` or `badWitness`, with an action that runs past the segment read from the slots after it; the refutation of a missing or malformed root; and `advance`, which checks the first slots of a segment and yields the verified root the next transaction starts from | Total by type; runs the generated corpus; DG.1b mirrors it |
| RF.2b | L | RF.2a, AD.4, VS.7, SP3 | Done (2026-12-23), statements approved: `refute_sound` and `refute_complete`, over posted slots, queue entries and deposits, from a state whose tree has a node at its top, which a ledger with an action price and one key keeps for ever (`SegmentReady.run`) | Merged with witnesses; `refute_complete` needs one slot to fit a transaction at the deepest path the tree allows (about 80 KB of siblings by the review's estimate, measured by DG.7), and if it does not, the depth bound becomes a hypothesis named in `TRUST_MODEL.md`; the only place the step verifier enters the protocol proofs |
| RF.3 | M | RF.1, RF.2b | Done (2026-12-23), statements approved: `LegalKernel/FaultProof/ClaimChainProofs.lean`; `refuter_decides` (`ClaimChainRefuter.lean`) shows that `refuteSegment` is a refuter they hold for. `settled_root_true`, `honest_bond_safe`, and `true_claim_settles`: once the period before it has settled, a period with a true claim settles T after that claim was posted or as soon as the last rival shown against it is refuted, whichever is later | Quantified over all adversary transaction sequences and identities; witness run with two adversaries and one watcher |
| RF.4 | M | RF.3 | Done (2026-12-23): `LegalKernel/Test/FaultProof/ClaimChainControls.lean`, and condition IC-7 of `scripts/economic_simulation.py`; results in `refutation_protocol_design.md` §6 and §8. Negative controls: drop the watcher and exhibit a run that finalises a false root; allow overlapping ranges, or rivals judged by blob hash, and exhibit two true claims that block each other; let a refutation remove only one claim of a bond, and exhibit refutations nobody pays for; let equal claims share a clock, or drop the 10-day limit, and exhibit a false root that settles unseen; judge the pause when posting, and exhibit an honest sequencer that is slashed. Parameters: a bond of at least 2^24 gas at the highest price the design allows for (about 17 ETH at 1,000 gwei), since one bond pays for one refutation; bond sizes such that N false bonds cost the attacker more than their N refutations cost the watcher, and the blocks N refutations need at the gas limit, as an analysis extended from `scripts/economic_simulation.py`, not a Lean theorem | Each hypothesis shown necessary; parameters handed to DG.6 |

**Risk.**  The protocol is simple because the verifier carries all the
weight.  The finished path did not fit one transaction at 8 slots, so a
segment has 4, and at that size every case fits with room to spare (DG.7).
A change of L1's prices could still break this; a refutation can then be
spread over transactions (`advance`).

### 10.3 AD: admission adjudication in the one-step proof

**Problem.**  The step verifier evaluates law preconditions and the
signature and nothing else.  `StepPlan.planBalances` credits `mint`
and `deposit` with no authority check, so an entry the kernel would
refuse is upheld on L1.  The bulk pair reverts at terminate, so an
honest sequencer that executed one loses.  The step verifier also
reverts on inputs instead of refusing them (REM-07): 233 of the 256 kind
bytes, fields shorter or longer than their kind needs, and signatures
that are not 65 bytes.  Under one-transaction refutation each revert
would shield a false root.  `FaultProofAdjudicable`
(`VerifierWrites.lean:2091`) is consulted by no admission code.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| AD.2a | M | PT.1, VS.6 | Done (2026-12-23), ahead of its week. `verifierAdmissible` (`FaultProof/VerifierAdmission.lean`): the runtime's own `BridgeAdmissibleWith` and budget gates, evaluated on a state that holds nothing but the opened cells, so no second admission rule exists to drift. The frontier gains the cells admission reads (`Action.readCells`: the signer's key and policy, a topped-up recipient's policy, the AMM kill switch) on all three stacks. The table is supplied in calldata and checked against the committed hash (Solidity side in AD.6); a canonical table encodes to at most 2,048 bytes, one limit that replaces the four per-list ones, which allowed a table far above what a dispute transaction can carry under the EIP-7825 cap | Frontier extended; `writeSetComplete` unaffected; a generated corpus of 2,000 steps agrees with the runtime's verdict; the terminal step costs about 55,000 gas more |
| AD.2b | M | AD.2a, SP3 | Done (2026-12-23), ahead of its week. `verifierAdmissible_iff` (`FaultProof/VerifierAdmission.lean`): on any bundle that opens the step's cells against the pre-root, `verifierAdmissible` holds exactly when `BridgeAdmissibleWith … ∧ stepGatesAdmit …` does | Headline with its witness, and the witness `apply_bridge_admissible_with_budget_eq` owed; the statement is in `statements/sp3.md` |
| AD.2c | M | AD.2a, DA.1a, SP3 | Done (2026-12-23), ahead of its week. `slotStep` and `slotPostRoot` (`FaultProof/SlotVerifier.lean`): the ledger's side and the verifier's side of one slot, over one reader (`headResult postedCodec`), which now also refuses a field, a key or a policy past its limit. An unknown kind, fields of the wrong length, malformed contents of the opaque kinds and a crossing of any width all do nothing, nonce and budget included; a signature is always 65 bytes. `SlotReader.sol` is the L1 reader and never reverts. Rust neither writes nor reads slots: the Lean ledger does both, so there is no third rule to keep equal | `slot_step_total`: the honest bundle gets the root of what the ledger does, whatever bytes the slot holds; Lean and Solidity agree on a generated corpus of whole and spoiled slots (`slot_reads.json`). REM-07 closes with AD.6 |
| AD.3 | L | AD.2a, DA.6a | Deposits come from L1, not from a signature: a deposit enters the action list as the bridge's own record at the position DA.6a gives it, so no bridge key signs it, and the L1 verifier reads the record by id. The bridge refuses at deposit time whatever L2 would refuse, so there is no reclaim while the chain runs: a depositor who could reclaim and also be credited would be paid twice. Only the exit returns deposits, once nothing can credit them (BF.8b). The Lean model is done (2026-12-23, `Runtime/L1Deposits.lean`; statements in SP3). It needs no rule against deposits in postings: the bridge has no key, so an action posted in its name is refused like any other bad signature. What the bridge checks is `BridgeAccepts`. Its contract side is done with DA.6b (`KnomosisInbox.deposit`; the bridge refuses a zero deposit, and its cap is at most 2^192, so that all the deposits it can number fit an amount) and the bridge key goes with AD.8 | `deposit_always_applies`: a deposit the bridge accepted is applied at its slot; an action that claims to be a deposit and is not in the bridge's record is a no-op |
| AD.4 | M | AD.2b, AD.2c, RX.3a, VS.6 | Done (2026-12-23), ahead of its week. `osp_adjudicates_runtimeStep` (`FaultProof/SlotVerifier.lean`): a root the verifier returns, on any bundle and any bytes, is the commitment of `runtimeStep`'s output when it succeeds and the pre-root when it fails or the slot holds no action | The verifier and the runtime adjudicate the same relation. GM.3's theorems about the two-party game kept `h_admitted` until DG.1c deleted them with the game; RF.2b's rest on AD.4 and never have it |
| AD.5 | S | PT.1 | Enforce `FaultProofAdjudicable` in `BridgeAdmissibleWith` for deployments whose table sets `faultProofOnly`, so `distributeOthers` and `proportionalDilute` cannot enter a batch; theorem that every logged action in such a deployment is adjudicable. May be pulled into Phase 1b.  GL.9g deletes both laws and this exclusion with them.  Done (pulled into Phase 1b): `AuthorityPolicy.faultProofOnly`, `BridgeAdmissibleWith` conjunct 11, `runtimeFoldLogged_adjudicable`; the `knomosis` binary's table is always fault-proof-only (CB.2 deleted the opt-out).  The statements join SP3 | The precondition of RF.2b that every action is adjudicable is discharged, not assumed |
| AD.6 | L | AD.2b, AD.2c, AD.3, PT.3, MX.2 | Solidity mirrors of AD.2 and AD.3. AD.2's is done (2026-12-23), ahead of its week: `KnomosisAdmission` answers `verifierAdmissible`'s question for one deployment from the opened cells and the policy table, whose hash it holds, and `KnomosisRefuter` asks it (DG.1b). The generated corpus carries each case's own table and Lean's verdict, with tables, policies and signers drawn close to the limit of each rule. It comes before AD.3, so a deposit is still judged by the bridge's signature; its L1 record follows with AD.3. There is no Rust mirror: a node replays with the Lean ledger, and nothing in Rust would call one | MX.3 coverage includes inadmissible cases |
| AD.8 | M | AD.3, AD.6, DA.6b, SP4 | Done (2026-12-24): the bridge signs nothing on L2. `registerIdentity` (12, a permanent hole), the bridge's policy, `isBridgeOnly` and `KnomosisIdentityRegistry` are deleted on every stack. A deposit has an origin of its own, `deposited`, and only L1's record makes one, so the deposit theorems no longer assume anything about the bridge's key, the policy table or who queued what. An account's own L1 address sets its first key with a queued `replaceKey`; that is the only way, so a deposit carries no key. Closes REM-10 | `key_changes_only_by_owner`: a key cell changes only by an action signed with the current key or queued by the account's bound L1 address; no L2 action is authorised by a bridge key |

### 10.4 DG: claim and refutation contracts, and the watcher

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| DG.1a | L | RF.1 (model v1) | Done (2026-12-23): `solidity/src/contracts/KnomosisClaimChain.sol`, 9.0 KB, with `src/lib/ClaimClock.sol` and `src/lib/ElementOpening.sol`; the inbox and the refuter are the interfaces DG.2 and DG.1b fill. It opens the claimed roots itself, with EIP-4844's precompile. `KnomosisClaimChain`: the settlement marker, one bond per claimant, claims kept per bond and period in a ring reused only behind the marker (so no flood can overwrite an honest claim), `join` for roots already posted, starting roots, shown rivals and their cut-off, claims in several transactions, the late-settlement rules of RF.0 with re-posting, refusal of a claim whose 7 days would end after the exit opens, and a `confirmedStateRoot(period)` view that a period sets once; a genesis root is taken whole and refused unless it is a node's (`refutation_protocol_design.md` §2); no proxy, no owner surface | Under 24 KB without size-limit flags; unit tests; 500 runs of the Lean model agree on every PR, brought forward from DG.3 |
| DG.1b | L | DG.1a, RF.2a, DA.3 | Done (2026-12-23): `solidity/src/contracts/KnomosisRefuter.sol`, 9.0 KB, beside `KnomosisAdmission` and `KnomosisStepVMRoot`, all under 24 KB (the trial's prototype was 32.8 KB in one). It takes the two roots `KnomosisClaimChain` opened, has `BlobActionSource` open 8 slots, or takes a queued action by its hash, and re-runs them through admission and the step verifier, in one transaction or several (`advance`, stored by content so that it stays valid for any claim). What it needs from DG.2 is one view, `IKnomosisInbox.batch`: which batch holds a slot. Both checks take queued actions too, which carry no signature, use no nonce and pay nothing. `Tests segments` writes random segments with Lean's root after them (`LegalKernel/Test/Gen/Segments.lean`), and `solidity/test/RefutedSegments.t.sol` replays them in the keccak lane, in one call and in two | A true segment is never refuted and a false one always is, on the generated corpus: 1,000 segments per PR, 20,000 nightly; unit tests |
| DG.1c | S | DG.1b | Done (2026-12-23), with DG.2. The first dispute verifier stays until BF.6b, because the bridge still pays against attested roots. `knomosis genesis-root` replaces the batch export as the source of the genesis root, and the three exporters are deleted; five headlines about the game go with it. Deleted `KnomosisFaultProofGame` and the per-root game registry, with the two-party model in `Game.lean`, its traces and the observer's move code, and the per-batch action tree (`ActionsRoot.lean`, `ActionsRoot.sol`) with the SB theorems over it; `KnomosisStepVMRoot`'s step stays as the refuter's core | No reference to the two-party game or to `actionsRoot` in `solidity/src`, `LegalKernel` or `runtime` |
| DG.2 | L | DG.1a | Done (2026-12-23): `solidity/src/contracts/KnomosisInbox.sol`, 5.1 KB, deployed with the claim chain and the refuter by `script/DeploySepolia.s.sol`. A posting costs 48,499 gas measured, for the first of its period, which also marks the period used and draws the next one. It holds the postings; queue entries, the address book and the L1 record of deposits came with DA.6b, relayed batches DA.6d, and the seats and their bond SQ.2. `KnomosisInbox`: posting actions is separate from claiming roots. Every batch has its own record (§10.1): turn, first slot, slot count, sender, content hash, base fee and blob base fee, and for a posting the hash of the turn's opening block. A record is stored as its hash, one storage slot, and shown in full by whoever refutes. Records and the counts of each range sit in rings reused only once their old period has settled, however long that takes. A turn takes one posting, from its holder, after its opening block, and none that declares more slots than its blobs hold. The first inbox transaction of a period records L1's randomness for a later draw (SQ.0). It accepts no state root; `KnomosisStateRootSubmission` is deleted, and the bridge's second rollback authority with it | A poster cannot assert a root; a claim by the poster goes through the same path as anyone's; an empty turn is provable from the ring, and a reused entry never passes for one; after the first lap no posting writes a new storage slot; a refutation opens at most one record per slot it re-runs, whatever anyone recorded |
| DG.3 | M | DG.1b, RF.1 | Done (2026-12-24): `solidity/test/L1Runs.t.sol` replays runs of the inbox, the claims and the refuter together, `ClaimRuns.t.sol` the claim chain alone and `RefutedSegments.t.sol` the refuter alone, all in the keccak lane. They found three corners where the model differed from the contracts, all harmless, and the model follows the contracts now (`refutation_protocol_design.md` §8). Model-based testing: `Tests claim-runs` produces random adversarial runs with the expected observable state after every transaction; a forge harness replays each and compares every field | 500 runs per PR and 10,000 nightly; any divergence fails. DG.4a onward are not called done before this is green; a divergence it finds in DG.1a, DG.1b or DG.2 reopens that unit |
| DG.4a | M | DG.1b, DA.4, RX.5a | What a watcher needs to judge a claim: the roots of a closed turn from the log, and the witness that has `KnomosisRefuter` run any of its segments. The kernel process gives the roots and each action's cells with their proof, from the tree it keeps (`stepBundle_stateTree`), and `knomosis-l1`'s `refutation.rs` adds what L1 has: the batches' records and the openings of their blobs | The kernel process's bundles are byte-equal to the corpus that the refuter's forge suite replays, and the deployed refuter reaches the ledger's root in every segment of SQ.5's network test |
| DG.4b | M | DG.4a, DA.5 | Done (2026-12-24): `knomosis-l1 --watch`, whose rule `ClaimWatch.lean` proves right. The transaction sender starts from the deleted observer's `runtime/knomosis-faultproof-observer/src/jsonrpc_submitter.rs` at commit ff6b6a2a. Watch, replay, refute and claim: compares every claim with its own replay, refutes the first false root it finds, submits privately first and publicly after a few blocks, because a refutation that loses a race still pays for its data, re-prices a stuck transaction, claims every period under its own bond, joining roots already posted when they are true, because a claim by somebody else disappears with that claimant's bond, and shows its claim as a rival when a refutation cannot run. It opens the claimed roots in the claims' own blobs. The kernel process drops the states it keeps from before the last settled period: they are what grows its memory (`docs/throughput.md`) | The watcher's decisions match the Lean watcher on DG.3's runs; A22-24 closes |
| DG.4c | M | DG.4b | Done (2026-12-24): `runtime/knomosis-l1/tests/live_chaos.rs`, on the deployed contracts. Port the chaos suite: L1's answers get lost, cut short or late, L1 takes blocks back, the watcher is killed at any point and started again, and the claimants cheat | Chaos suite green |
| DG.5 | M | DG.3, DG.4b, SQ.2, DA.6b, DA.6d | Permanent attack suite: N Sybil false claims, false claims stacked on true ones and the reverse, one true claim packed two ways, rivals raised at the last moment, a queue flood, a cheat refuting itself with a huge tip, an L1 reorganisation under a claim, an all-zero blob, a turn filled with as many relayed batches and queue entries as it takes, a period with every slot used, a claim that lacks a blob or holds malformed roots, a claim on a settled period, a run of empty periods, a chain restarted after months, 28 false claims under one bond, true claims dropped by burning one's own bond, a false claim made just after a true one's cut-off, a stored partial refutation used against another claim, a posting after a turn has closed, a claim that withholds its data, a false refutation, a tampered cell proof, a slot of every malformed shape AD.2c names, and claims placed to outlast the blob window | Each fails to finalise a false root and none deletes a claim of a claimant that claimed only true roots. Done (2026-12-24): `AttackSuite.t.sol`, whose header names the tests of the attacks it leaves to other files, and `live_chaos.rs` |
| DG.6 | M | RF.4, DG.7 | Done (2026-12-25): `solidity/src/lib/Refund.sol`; a claim stands seven days, 17 ETH a claimant and 4 ETH a seat, a refund at the base fee plus 2 gwei. Parameters: T (target near 7 days) and bond sizes from RF.4 and measured gas; a deleted claim's bond is burned with all its claims, and the gas of the transactions that produced the refutation is refunded (decided 2026-12-14) at the block's base fee plus a small fixed tip, transaction data included by formula, and never more than the bond. `KnomosisSequencerBond.slash` refunds by the same rule. A refund at the price paid would return the bond to a cheat that refutes itself with a huge tip, so no party profits from a refutation | Runbook section; the cap-audit gate covers the new constants; a forge test shows a refuter made whole and the claimant's bond destroyed |
| DG.7 | M | DG.1b, AD.6, DA.6d, RX.10, SQ.7b, SQ.8b, SR.2 | Done (2026-12-25): a segment has 4 slots, not 8, and a claim up to 12 blobs in two transactions, because 8 slots of swap orders take up to 205 KB. `LegalKernel/Test/Gen/DearSegments.lean` builds 34 segments and `solidity/test/DearRefutations.t.sol` refutes them; the dearest takes 8.2M gas and 110 KB. Posting a turn takes 54,485 gas, relaying a batch 64,259 (70,937 when L1 returns what was overpaid), claiming a period 52,945 and settling it 110,261. The slot price counts 80,000 and 110,000 gas in place of 57,000 and 72,000, the prices of the Glamsterdam fork, so that a poster never gets back less than it pays. Worst-case gas and size of the finished refutation, for a segment of every action kind, mixed segments and every malformed shape, at BD.4a's maximum action and policy sizes, AD.2a's maximum table, and state proofs ground at 2^64 hashes per cell; added to the GP.11.9 baseline. Also one slot at the deepest path the tree allows, and the fixed gas of posting a turn, of relaying a batch and of claiming a period, against §2.3's 40,000 and 100,000; the slot price's 57,000 and 72,000 gas are compared with what the first two then take (54,485 and 70,937 on 2026-12-24, before a posting's share of the claims), so that a poster never gets back less than it pays. Measured under the L1 rules in force and those scheduled next | Every case is at most 15M gas for the whole transaction, its data included, and 120 KB, which leaves a margin under both limits (§2.3); the cost of defending a claim published, and the §2.3 cost table regenerated from measured figures. A case that misses reduces the segment size before DG.5 closes |
| DG.8 | M | DG.6, SQ.2 | Done (2026-12-25), by `docs/planning/watcher_pay_design.md`, which the owner approved: a watcher is a bonded claimant, half the floor of the queue's and the deposits' fees pays it, and an action costs 1.1 times its share. Watcher funding: the slot fees of SQ.2, which are paid on L1, and what users are charged above the poster's pay fund it. The claimant whose claim settles a period gets its cost and no more, because whoever holds the most seats learns the roots first and would win any prize; the rest pays standing watchers that run DG.4b, per period of demonstrated readiness and never from bonds, so a cheater cannot capture it; a design note sets the share, the readiness proof and the cost bound against RF.4's bond sizes, and states the self-challenge argument for leaving bonds fully burned | Design note reviewed; the payout path has forge tests showing it pays with no false claim open and pays nothing out of a burned bond |
| DG.9 | M | DG.4b | The watcher checks its own roots on L1 before it claims them. All nodes run one compiled Lean program, so a fault they share, or an input on which Lean and the contracts differ, is seen by none of them. For each segment that holds an action, `knomosis-l1 --watch` builds the witness it would refute with and asks `KnomosisRefuter.refuted` by `eth_call` on its own L1 node, which costs no gas. If the refuter calls the root false, or reverts, the watcher does not claim, raises an alert (OP.5) and names the segment | In the live stack a kernel made to report one wrong root is not claimed for, and a refuter that reverts raises the alert; the time a full period takes is measured and in the runbook |
| DG.10 | L | RF.1, GL.9a, SP3 | Done (2027-01-01, the changed statements approved by the owner): Safety windows in time as well as in blocks. The windows in which a claim can be refuted or a promise shown broken, and the wait before the exit, count L1 blocks of 12 seconds, so shorter slots would shorten them: at 6 seconds, 7 days would be 3.5. Each ends only when its blocks and its time have both passed, so that neither shorter slots nor an L1 that stands still can cut it. Turns, periods and draws stay in blocks. The Lean claim model first, then `ClaimClock`, `KnomosisClaimChain`, `KnomosisSequencerBond` and the watcher | `settled_root_true`, `honest_bond_safe`, `true_claim_settles` and `exit_only_when_stuck` hold of the model with both clocks, statements approved; the generated runs vary the time between blocks |

### 10.5 BF: bridge and finality binding

**Problem.**  `KnomosisBridge` accepted a root signed by one immutable
`attestor`, and `withdrawWithProof` paid against it, so the bridge never
read what the fault proof protects.  BF.1 had it pay against settled roots
alone, and BF.2 removed the attestor.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| BF.1 | M | DG.1a interface, SP3 | Withdrawals verify a `bridgePending` cell proof against `confirmedStateRoot` of any settled period still held, one payment per withdrawal id, through `SmtMultiVerifier`; the separate 64-height withdrawal tree goes. The caller shows the full record, so WD can record a buyer against its hash | Done: Lean `withdrawal_claim_sound`, an accepted claim is a withdrawal of the settled state, and `withdrawal_claim_complete`, every withdrawal of it is accepted; `withdrawal_claim.json` holds the contract to both |
| BF.1b | M | BF.1 | A node keeps the state of the last period its L1 has settled, and serves for a withdrawal the whole call of `withdrawWithProof`, with the period, the record and the proof: a kernel request, the host, and the gateway's `GET /v1/withdrawals/{id}` | Done: `live_claims.rs`, a withdrawal of a live stack is paid on a local L1 with what the gateway answers |
| BF.2 | M | BF.1, DG.5 | Remove `attestor`, `submitStateRoot`, `revertToPriorRoot` and the rollback authority from the bridge | Done (2026-12-24), with BF.6a: the bridge constructor names no key |
| BF.3 | M | none | Inventory the privileged roles in `TRUST_MODEL.md` and replace single keys with multisigs.  Done; BF.6a deletes the roles and the multisigs with them (decided 2026-12-22) | Audit 21 B.2 closed in the register |
| BF.4 | M | BF.2, WD.3 | Done (2026-12-24): `solidity/test/BridgeInvariants.t.sol`, over the real bridge and claim chain. Forge invariant suite: total paid out never exceeds total deposited across deposit, refutation, sale and withdrawal sequences | Mirrors CB.3 on L1 |
| BF.5 | S | none | `KnomosisDisputeVerifier._countVerifiedSignatures` recovers through `tryRecover` and skips a malformed or high-s signature, as `KnomosisDisputeVerifierV2` does, so one adjudicator cannot block finalisation (audit 22, A22-37) | A forge test with one high-s signature beside a met quorum finalises |
| BF.6a | L | BF.2, DG.2 | Delete every remaining role on L1: `boldAdmin` and `setBoldTvlCap` (the BOLD cap is fixed at deployment), `boldCircuitBreaker` (the public Liquity-shutdown trigger becomes mandatory and permanent), `ammDisasterRecovery` and `emergencyDisableAmm`, the adjudicator committee with the dispute verifier and the stake it slashes (`KnomosisSequencerStake`, which closes A21-2.1), the attestor-signed migrations, `KnomosisRoleMultisig` and `KnomosisAmmDisasterRecoveryMultisig`; deploy scripts, manifests and runbooks follow | `closeBridge` (BF.8b) asks nothing about its caller. Done (2026-12-24): `solidity/scripts/check_no_roles.py` reads the compiled sources and fails on any question about the caller outside a list of six; the role inventory in `TRUST_MODEL.md` is empty |
| BF.6b | M | none (was BF.6a: what the L2 half deletes was already out of reach) | Done (2026-12-24). No action of the ledger could set the four L1 mirrors in its state (the BOLD circuit breaker, cap and total, and the swap pool's switch), and the sweep of the swap reserves needed a bridge signature that nobody can give. The mirrors with cell kinds 9 to 12, `reclaimAmmReserves` (action 24, event 22), the swap's gate and their Rust, gateway and L1 verifier arms are deleted; the numbers are permanent holes. L1's own switch, breaker and caps go with BF.6a | No reclaim path in any stack; corpora regenerated |
| BF.7 | M | BF.6a | Done (2026-12-24): `limitOf` and `lockedOf` for each asset; there is no last limit. The deposit limit of each asset starts low and rises on a schedule fixed at deployment; it is public, needs no caller and cannot be moved. ETH and BOLD are counted apart (`totalLockedValue` added their raw amounts) | Forge tests at every step of the schedule; withdrawals never depend on it; the start and slope justified in `docs/deployment_parameters.md` |
| BF.8a | L | RF.1, BF.1, DA.6a, SP4 | Done (2026-12-24): `Runtime/Exit.lean`, `Runtime/ExitCover.lean`, `FaultProof/ClaimChainExit.lean`, with `exit_claim_sound` and `exit_claim_complete` beside the three theorems asked for. Lean model of the exit. A chain is closed when a period with a batch is still unsettled 31 days after its end, and closing is permanent; the time of its last claim is over a day before that, so whatever can settle it has that day. The bridge then pays, against the last settled root: each account's balances and unspent budget, once each, to the L1 address the inbox gave the account's number to; each withdrawal still pending there, to its current owner; and each deposit that root does not credit, back to its depositor; and each open swap order what its round pays, since every round in a settled root is over (`swap_rounds_design.md` §6). Accounts with no L1 address (room treasuries, the swap pool) are listed with the rule for each (§3.1) | `exit_paid_once`; `exit_covered`: everything the exit can pay is at most what the bridge holds; `exit_only_when_stuck`: with one honest claimant, one watcher and a working refuter no run reaches the exit; witnessed by a run whose refuter always fails |
| BF.8b | L | BF.8a, BF.2, DG.2 | Done (2026-12-25): `KnomosisClaimChain.close()`; `exitBalance`, `exitBudget`, `exitOrder` and `exitDeposit` of `KnomosisBridge`, held to `Runtime.ExitClaim` by `exit_claim.json` and tried on a whole chain in `KnomosisExit.t.sol`; `knomosis-l1 --exit`, whose calls `live_claims` sends after a month without a claim. The exit in Solidity: `closeBridge`, callable by anyone and only under BF.8a's condition; payouts by cell proof through `SmtMultiVerifier`; deposits, sales, postings and claims refused from then on; a command-line tool that builds a user's proofs from the archived data | Forge tests: a chain with no claims, one with a standing rival and one with lost data each close and pay everyone; a chain that settles in time cannot be closed; an account is paid once whatever order the claims come in |
| BF.9 | M | BF.7, GL.9a | Done (2027-01-01; two years, `docs/planning/contract_changes_design.md`): A last day for deposits. A design note, approved by the owner, sets how long; the date is fixed at deployment and public, and no caller can move it. After it the bridge takes no deposit or top-up, and everything else goes on: withdrawals, sales, the exit and the ledger itself. It leads users from an old deployment to the next one, which is how this system is upgraded. The gateway shows the date | Forge tests on both sides of the date; no withdrawal, sale or exit path reads it; `docs/deployment_parameters.md` gives the reason for the length |
| BF.10 | S | none | Done (2027-01-01): Delete the bridge's deposit receipts: `receiptHash`, `depositNonce`, `DepositInitiated` and `DepositWithFeeInitiated`, with their Lean cross-check suites. The inbox's record replaced them and nothing reads them. Lands with BF.9 | No reference left on any stack; the gas of a first deposit falls by at least one new storage slot |

### 10.6 OP: operators, end-to-end run and production readiness

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| OP.0 | L | DA.6b, SQ.1 | A node's log as its copy of L1's list (`node_design.md`): log version 3, whose entries have positions and origins; `History.follow`, which compares a closed turn with the log and corrects it; the kernel process takes a closed turn | `followTurn_runs_list`: the log ends a turn in the state L1's list leads to, whatever it held; `runList_is_run`: that list is a run of the runtime, so every theorem about runs holds of it |
| OP.1 | L | DA.4, DG.2, DA.6c | Done (2026-12-24), ahead of its week. `knomosis-l1 --key-file` posts the turns that its seat holds, doubling the fees until the transaction lands, and draws for the next period if nobody has. The ledger writes the blobs (`Runtime/Posting.lean`), so Rust's slot writer and `blob_slots.json` are gone. A node takes signed actions only in turns of its seat. The seat is bought and given up with `cast` (`sepolia_deployment_runbook.md` §6) | `postedSlots_run`: reading the blobs runs what the log ran. `scripts/e2e.sh`: on the deployed contracts, a bought seat draws, takes actions in two turns and posts both |
| OP.1b | M | DA.5 | Done (2026-12-24). The kernel process gives the events itself (`Runtime/EventStream.lean`), so the program that tailed the log and replayed it a second time is gone. `knomosis-host --events-listen` streams them with `FINAL` and `BACK` marks; the indexer stores what is final; the gateway keeps the rest in memory over it and answers with `seq` and `finalSeq`, and its SSE stream has the same marks. The fixed "admission stage" of a deployment is gone with it. Licio shows what is still confirming | `index.rs::a_changed_list_leaves_what_is_stored`: after a turn's list changes, the live part equals the one a fresh start builds, and the stored part has not changed |
| OP.2 | L | OP.1, DG.4b, DA.5, CK.2 | Done (2026-12-24): `scripts/e2e.sh`, whose `live_stack` test runs the operator's own launcher, a watcher that claims included. End-to-end harness on anvil with the real `knomosis` binary linked against keccak and secp256k1, plus host, `knomosis-l1`, watcher and gateway | `make e2e` runs locally in under 15 minutes |
| OP.3 | L | OP.2, BF.6a, BF.8b, AD.8, DA.6d, SQ.5, WD.3, SR.3 | Done (2026-12-25) but for the closed chain, which waits for BF.8b: `scripts/e2e.sh`, in the tests `live_stack`, `live_claims`, `live_sequencers` and `live_postings`. `ci-verify-secp256k1.yml` runs it. Scenarios: honest run to withdrawal; false claim deleted by one watcher; five colluding rival claims; censored user exits through forced inclusion; every seat hostile and a user with only an L2 key relayed in by a stranger; every sequencer halted and the chain carried by relayed batches; a chain that cannot settle closed by a stranger, with every user paid; inadmissible and malformed slots; a withdrawal sold and then collected by its buyer; a swap round across two sequencers | A nightly lane and a path-triggered lane on protocol files |
| OP.4 | M | OP.3, JL.6b, GL.9e, GL.9f, LI.9, RX.11b, SQ.9, SQ.10, DG.10, BF.9, BF.10 | Sepolia: dry run, then broadcast with verified sources after an explicit go-ahead from the owner; `solidity/deployments/sepolia.json` committed; `docs/testnet_readiness.md` boxes ticked from evidence | First tagged release, so the release gate runs for real |
| OP.5 | M | OP.2 | Done (2026-12-24): `knomosis-l1 --check` and `docs/operations_runbook.md`. Minimum operations: monitoring of posting and claim events, alert on any false or rival claim, key-custody procedure for poster and watcher keys | `testnet_readiness.md` §4 item 3 closed |
| OP.6 | M | OP.4, DG.9 | Testnet soak: the Sepolia stack runs for 30 consecutive days with the OP.3 scenarios and the DG.5 attack suite replayed against it nightly, a second watcher, a second blob archive and at least two sequencers operated independently of each other, and every OP.5 alert triaged in the audit register | 30 days with no unexplained root divergence, no missed batch or forced-inclusion deadline and no open high-severity alert; soak report committed |
| OP.7 | L+ | OP.4; auditor engaged by the owner | Independent external security audit of the claim chain, refuter, step verifier, inbox, sequencer bond, bridge, withdrawal-sale, exit and blob action source contracts, the watcher and the batch poster.  Every finding enters `docs/audits/register.yaml` (TR.3a) with an owner unit; the fixes are split into units when the report arrives | No critical or high finding open; each medium finding closed or accepted in writing by the owner; the auditor's re-review recorded |
| OP.8 | S | LI.10, OP.6, OP.7, LI.4, MV.2, MV.3 | Production-readiness review, `docs/production_readiness.md`, ticked from evidence: every `TRUST_MODEL.md` line removed by its unit or accepted by the owner; no open critical or high entry in the register; the release gate green on the candidate tag; runbooks for key custody, incident response and upgrade by redeployment | The owner signs the review; M5 is tagged |

OP.6 to OP.8 run after M4 and are Phase 4 work (§12.2).  They are what
"production-ready and secure" means in this plan.

### 10.7 WD: withdrawal sales

**Problem.**  The bridge pays after T, about 7 days, and must not pay
earlier.  Users want their money in the time a ZK rollup takes, which
is hours.

**Design (2026-12-22).**  A withdrawal names the highest fee its owner
accepts.  From the moment its turn closes, the fee on offer rises from
zero to that limit over about an hour; then it shrinks in proportion to
the time left before the period can settle, because the buyer's money is
locked for that long and no longer.  Nothing is sold once the period has
settled.  Turns close in order, so when a turn has closed nothing before
it can change either.  Anyone may pay the recipient the amount minus the
current fee on L1; the buyer then owns the claim and collects from the
bridge when it is final.  The buyer checks the withdrawal by replaying
the blobs and carries the risk of being wrong; the sale names the hash
of a recent L1 block after the closing and fails if an L1 reorganisation
removed it; the recipient needs no L1 transaction.  The buyer's cost is
mainly 7 to 7.25 days of locked money, 0.1% to 0.2% at interest rates of
5% to 10% a year.  A buyer also bears the risk that the chain closes
before the withdrawal settles (BF.8a).  Very large withdrawals may find
no buyer.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| WD.1 | L | BF.1, BD.4a, SP4 | Lean: the fee limit in the withdraw action, and the fee limit and the turn in the pending-withdrawal cell (today it holds a log index, so a buyer could name an old turn and take the highest fee at once); a model of sale and collection | `withdrawal_paid_once`: the bridge pays each pending withdrawal at most once, to the last recorded owner; `sale_leaves_escrow`: a sale moves no bridge funds, so `chain_solvent` is unaffected. Done (`FaultProof/WithdrawalSale.lean`), with `sale_price_fair` |
| WD.2 | M | WD.1, AD.6, MX.2 | The changed withdraw action on every stack: step verifier, Rust encoders, indexer, gateway and EIP-712 type | Cross-stack corpus green; the OpenAPI version bumped. Done: `maxFee` in the action, its typed data and the record, with every corpus regenerated |
| WD.3 | M | WD.1, DG.2 | Solidity sale: ownership recorded by the hash of the full withdrawal record (id, recipient, token, amount, fee limit, turn), fee by L1 block, rising for an hour and then falling to zero at settlement, payment and record in one transaction, refused once the period has settled | Forge tests: a second sale, a sale after collection and a sale naming another turn fail; a sale of a withdrawal that never happened costs only its buyer; recipient contracts that revert or re-enter gain nothing. Done: `KnomosisBridge.buyWithdrawal`, `WithdrawalSale.t.sol`, and a random run compared with the model in `withdrawal_sale.json` |
| WD.4 | M | WD.3, DG.4b | Reference buyer: a tool that replays the posted blobs, waits for L1 finality and buys inside limits its operator sets | OP.3's sale scenario runs with it. Done (2026-12-24): `knomosis-l1 --buy`, which buys and collects in `live_claims.rs` on the deployed contracts |

### 10.8 SQ: open sequencing

**Problem.**  One immutable key orders every action.  Forced inclusion
bounds its censorship but not its halting, and there is nobody to take
over.

**Design (2026-12-22).**  Turns last about 6 minutes at every gas price.
Bonds come in equal seats, fixed at least one period before the
randomness that draws from them is known, so nobody can adjust bonds
until they win.  The turn's number fixes its place in the order, not the
moment its data arrives, so sequencers need no consensus among
themselves.  A turn has a slot limit and the poster pays for every slot
it uses, useless ones included.  One party with many seats can hold
several turns in a row; forced inclusion bounds the harm.  The randomness
of one fixed block of a period draws for the next one, whoever shows the
inbox that block; whoever leaves out a block just before it gets one new
draw, but one draw covers 60 turns, so choosing the best of three gives
a holder of a third of the seats about 3 turns more than its 20.  A
period without a draw, or a network without seats, has no holders.

**Deadline and closing.**  Only the holder posts in its turn, once, by
about 25 blocks after the turn ends; that is also when the turn closes.
Nothing enters a closed turn, so no late posting can slip in ahead of
turns already built on it.  If the holder is silent, its range stays
empty and the turn holds queue entries, deposits and relayed batches,
which is also how the chain runs when every sequencer has stopped.  An
earlier version let anyone post after the deadline; junk could then
close the turn, and the next holder could copy the work of the one
before.  25 blocks are too many for one block builder to keep a posting
out (builders of 90% of blocks acting together manage it about 7% of
the time).

**Confirmations.**  A sequencer confirms only once its turn is open, when
the queue content of the turn is fixed, and promises a position in its
own range.  If it does not honour the promise it loses its bond, whether
it posted something else or nothing by the deadline.  No queue entry can
excuse it, since it could queue one itself; only an L1 reorganisation
that removes the block the promise names can.  That block is always the
turn's opening block, whose hash the posting records; evidence that a
holder stayed silent is due within about a day, while L1 still serves
the hash.  The pause of posting is decided at the same block (§10.1),
so it never breaks a promise.

The bond deters; it does not insure.  It is shared by everyone who was
promised something, and only the sequencer knows how many that is, so
wallets show a confirmed action as pending until L1 has it.
While the turn before is still unposted, a confirmation promises an
action's place and not its result.

**What a holder can still do.**  Delay an action until the next honest
turn, choose the order inside its own turn, or break a promise and lose
its bond.

**One operator with many seats.**  L1 cannot tell who is behind an
address, so any share is possible.  No share lets its owner take
balances: posting asserts no root, and claiming and refuting need no
seat.  What grows is the wait for a turn somebody else holds:

| Seats in one hand | Mean wait | 1 user in 20 waits longer than |
|---|---|---|
| 33% | 6 min | 17 min |
| 51% | 9 min | 27 min |
| 90% | 57 min | 2.9 h |
| 99% | 10 h | 30 h |

The queue does not depend on seats, so an action sent there runs after D
blocks even if one operator holds them all, alone (DA.6b) or in a batch
that anyone may relay and whose cost its users share (DA.6d).  Entry is
never rationed beyond the activation delay, because new seats are how a
dominant position ends.  Such an operator still orders most turns, sees
queued actions before they run, and can raise the queue's price for some
hours at its own cost.

**Fees follow L1 gas.**  The slots of a batch share its cost: a fixed
80,000 gas at the L1 base fee and its blobs at the blob base fee, times
1.2, over the slots it recorded, and at least one budget unit
(`open_sequencing_design.md` §5).  A tenth of the cost is the poster's
margin and a tenth pays watchers.  All inputs are read in the block that
records the batch and kept in its record.  No header has to be proved, no
cell holds a price, and a relayed batch carries its own, at 110,000 gas and
with the fee for its place on top.  A poster could wait for a dearer block, but it earns
no more than its cost and margin, and every user has signed a highest
price.  Budget is prepaid ETH and buys fewer slots when gas is dear, so
nothing is gained by stockpiling before a rise.

A signed action names the most it may cost and the last turn it
may run in.  Dearer or later than that, it does nothing and costs
nothing.  Without the last turn, an action refused for its price could
run days afterwards.

The poster of a slot is paid what the slot was charged, up to what the
posting cost by formula plus a small margin, by a rule of the step and
not by a claim some key signs.  The rest stays in the pool and pays
watchers (DG.8).  Posting costs much the same however full the turn is,
so without the ceiling a busy chain would pay whoever holds the seats
many times its cost, for ever.  A poster that fills its turn with its own
actions gains nothing, which a fixed allowance per turn cannot say.  At low volume and high gas, posting slows
until fees cover it; funds stay safe and the queue still works.  The
pool pays no subsidy, so it always holds what unspent budgets were
bought for.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| SQ.0 | M | RF.0 | Done (2026-12-23, approved by the owner). Design note: seat size, activation delay, an exit delay longer than every turn already drawn plus closing and an evidence window (about 7 days), how far ahead the draw is known and what an L1 proposer can bias (one skipped block is one new draw), how the draw is recorded, the posting deadline, which closes the turn, slot limit and fee, the margin a poster may earn, the gas share per slot and the blob share, what a poster gains by choosing its block, the size of each range of a turn, with the relayed one able to carry the chain alone, what a confirmation promises and what voids it, how a sequencer builds on a turn that is not yet final on L1 | `docs/planning/open_sequencing_design.md` reviewed; SP4 prepared from it |
| SQ.1 | M | SQ.0, DA.6a, SP4 | Done (2026-12-24): `Bridge/Seats.lean` and `Runtime/ActionList.lean`; statements in SP4. The model also discharges what AD.3's `deposit_always_applies` asks of the list. Lean model of turns: the holder as a function of L1 randomness and the seats fixed before it, the deadline that closes a turn, turns without a holder, slot ranges | `order_from_l1`: the action list is determined by L1 data for every behaviour of every sequencer; `forced_included` holds with no assumption on who holds the turn |
| SQ.2 | L | SQ.1, DG.2 | Done (2026-12-24), with SQ.3: `solidity/src/contracts/KnomosisSequencerBond.sol`, held to `Bridge/Seats.lean` by 800 random calls (`sequencer_seats.json`). Its bond replaces `KnomosisSequencerStake` for posting; BF.6a deleted that contract, and A21-2.1 with it. There is no fee on L1: SQ.0 lets the actions of a posting share its cost (SQ.7a). Solidity `KnomosisSequencerBond` and the inbox's posting rule: equal seats, entry and exit delay, draw, deadline and slot limit | Forge tests against the Lean model's runs; a seat bought after the randomness is known is not in that draw; nobody but the holder can post in a turn; a posting after closing is refused; a turn drawn for a slashed seat has no holder; with no seats the queue and relayed batches still run; no registration needs anyone's approval |
| SQ.3 | M | SQ.2, RF.2a | Done (2026-12-24): `KnomosisSequencerBond.slash`. The promise covers the slots of one action, at most ten, by the hash of their field elements, so one opening of their blob shows what is there. L1's own record of block hashes (EIP-2935) says whether the block it names opened the turn, for 27 hours. DG.6 adds the refund of the gas. Confirmations: a signed promise of a slot's content and position, and slashing by showing the promise beside the posted slot, or beside a turn that closed without it; it always names the turn's opening block | A broken promise always slashes, silence and a flood of queue entries by the promiser included; one whose L1 block was reorganised away never does |
| SQ.4 | L | SQ.2, OP.1 | Done (2026-12-24), ahead of its week. The holder's `knomosis-l1` signs a promise for every action, keeps it on disk (`--promises`), and posts what it kept. The other nodes ask the holder's host for the promises (`--peer-listen`, `docs/abi.md` §11B) and run them at once, and a host sends its clients' actions to the holder's. `KnomosisSequencerBond.announce` says where a node is. Poster and host for many sequencers: follow the turn schedule, build on the previous turn's posted slots, recover from an L1 reorganisation, forward requests to the holder | Two hosts that follow the same L1 agree on every root across a reorganisation, on the deployed contracts (`scripts/e2e.sh`) |
| SQ.5 | M | SQ.4, DA.6d | Done (2026-12-24), ahead of its week: `runtime/knomosis-l1/tests/live_sequencers.rs`, on the real contracts and the real ledger. Network test with three sequencers: one silent, one censoring, one that breaks a promise and loses its bond for it, then all three stopped and a stranger relaying batches | Runs in the nightly lane of `ci-verify-secp256k1.yml`, and there on every change to what it tests; in each turn a queued action and two signed ones, each inside the bound of `open_sequencing_design.md` §7 |
| SQ.6 | M | SQ.1, CB.5, RX.10, SP4 | Done (2026-12-24), with SQ.7a and SQ.7b; design in `docs/planning/slot_price_design.md`. An action pays the poster of its slots in the same step, eleven twelfths of what it is charged, into the poster's budget. `sellBudget` turns budget into L2 ETH. The gas pool's key, policy, caps and claims are deleted, and with them the one `sequencerActor` and the fixed action cost | `pool_covers_unspent_budget`: in every reached state the pool holds one gwei for every unspent unit. It replaces the drain bound, because nobody draws on the pool any more; `poster_pay_le_charges` and `poster_pay_le_cost_plus_margin`; a turn that posted nothing earns nothing |
| SQ.7a | M | RX.10, SQ.6, DG.2, SP4 | Done (2026-12-24): `Runtime/SlotPrice.lean`. The price of a slot is the posting's formula cost times 1.2 over the slots it recorded, a function of the base fee, the blob base fee and the counts in L1's record; it is not a state cell | `posted_by_holder` says that a posting's price and its poster's account come from the call that posted it, and `order_from_l1` that no later call changes them; the price is at least 1 (`PostingCost.price_pos`); AD.4 re-proved over the changed step |
| SQ.7b | M | SQ.7a, AD.6, MX.2 | Done (2026-12-24). The same in the step verifier and the ledger's follower: `KnomosisInbox` records the exact number of slots and the poster's account, `SlotPrice.sol` prices them, and `knomosis-l1` gives the kernel process the record. The gateway serves a price since an action can name its limits (SQ.8b) | Corpus rows for prices and pays, and whole segments priced on L1; `scripts/economic_simulation.py` replays a 20-fold gas spike lasting a day, with volume steady and halved, and every poster gets its cost whenever the charges cover it; two nodes on the deployed contracts are paid for the turns they post |
| SQ.8a | M | SQ.7a, DA.1a, SP4 | Done (2026-12-24). Lean: the signed action has its signer's limits, the most it may cost, its last turn and the "relay only" mark (DA.6d), and `limitsGate` holds the step to them. The limit is on the whole cost and not on the price of a slot, because that is what a wallet can show | `charge_le_signed_max` and `past_limits_is_noop`, witnessed; `topUp_never_stranded` (RX.10) holds for any charge |
| SQ.8b | M | SQ.8a, AD.6, MX.2 | Done (2026-12-24). The same on every stack: `KnomosisAdmission`, Rust encoders, EIP-712 types and gateway. `GET /v1/limits` proposes a highest cost and a last turn, from what `knomosis-l1` says of the open turn. An action past its limits is refused as `PastLimits` | Cross-stack corpus green, with steps at the limit, one unit past it and one turn late |
| SQ.9 | L | SQ.2, GL.9a, SP4 | Done (2027-01-01, the changed statements approved by the owner): The seat list cannot fill with empty places. `enter` appends a place even while others are free, and the list never shortens, so 40 ETH recycled every 7.5 days beside 10 honest seats leaves a sequencer in 61% of turns after 247 days and in 29% after 742 (measured on the contract). The contract gives out the place itself, a new one only if none is free, and anyone may move the last seat into a free place, from the second period after, so that the list can shorten. A broken promise still finds the bond of a seat that has moved. Lean's `Seats.lean` first. Closes REM-14 | `holder_fixed` holds with moves, statement approved; the recycling attack joins the DG.5 suite, and afterwards the list is no longer than the most seats held at once, and shortens to those held when anyone asks |
| SQ.10 | L | SQ.7b, DG.8, GL.9a, SP4 | Done (2027-01-01, the changed statements approved by the owner): A batch pays for the L1 gas it used. `SlotPrice` counts 80,000 gas for a posting and 110,000 for a relayed batch, and a claim's pay 175,000, in contracts that nobody can change when L1 changes its prices. The inbox and the claim chain measure the gas, as `Refund` does, and the batch's record holds the figure, up to a cap that keeps a signer's limit meaningful. A design note first: what the measurement cannot see, and why a poster gains nothing by raising it | `poster_pay_le_charges`, `poster_pay_le_cost_plus_margin` and `charge_le_signed_max` hold of the recorded figure, statements approved; a forge run under two gas schedules leaves the poster paid in both |

### 10.9 SR: swap rounds

**Problem.**  `reserveSwap` executed against the pool one swap at a time,
so whoever ordered the swaps could place their own around a user's.  With
open sequencing that is anyone with a bond.

**Design (2026-12-22).**  A round covers two turns and records the
pool's reserves X and Y when it opens.  Orders add to its input totals
Tx and Ty.  All of them get one price, p = (Y + 2·Ty) / (X + 2·Tx),
which is the pool's own price after the round.  An order is refused if,
added to the orders already in, it would move the price p more than 2%
from the opening price; both sides count, so orders that cancel out do
not use up the band.  An order names its round and the least it will
accept, and is refused if the worst price inside the band would give
less; an accepted order always fills, and a round over an empty reserve
takes no orders, so nobody can move the price and
cancel, or hold an order back for a later round.  Each
action touches a fixed number of cells.  Three limits remain: a swap
takes 6 to 13 minutes, one-sided flow pays about twice today's price
impact, and whoever orders last can still trade against outside markets.  A
wallet whose order is held back sends it to the queue for a later round.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| SR.0 | M | SQ.0 | Done (2026-12-23, approved by the owner). Design note: the round's cells, order and settle laws, rounding, the 2% rule, fees, the frozen indices, and the `GENESIS_PLAN.md` amendment | `docs/planning/swap_rounds_design.md` reviewed; SP4 prepared from it |
| SR.1 | L | SR.0, KR.4, SP4 | Done (2026-12-24): `LegalKernel/Swaps/`, `Runtime/SwapReachable.lean`. Lean laws with their cells and bounds | `round_price_uniform`, `accepted_order_settles`, `round_conserves` (rounding goes to the pool), `order_gets_its_minimum`; `round_price_uniform` includes the band, each witnessed on a round with orders in both directions |
| SR.2 | L | SR.1, AD.6, MX.2 | Done (2026-12-24; DG.7 measured it on 2026-12-25): `SwapSteps.sol`, called through `KnomosisStepLaws` for the limit on a contract's size. Step verifier, Solidity and Rust arms through the MX generator | MX.3 coverage includes every round action in each outcome class; the dearest is inside DG.7's bound |
| SR.3 | M | SR.2 | Done (2026-12-24): action 25 and event 23 are holes, and the gateway serves the running round and an account's unpaid orders. `reserveSwap` deleted on every stack (its index becomes a permanent hole); indexer, gateway and OpenAPI follow | No path swaps outside a round |

---

## 11. Phase 3: mirrors and runtime

Phase 3 replaces hand-picked probes with generated differential
testing, removes every place where green CI compares nothing, and makes
the host drive the real kernel at a measured rate.  None of it needs
statement review, so it is the main source of filler work while Phase 1
proofs wait.  Despite the phase number it runs from week 3 onward.

**Phase 3 exit.**  No CI job passes without comparing; every
cross-stack surface has a Lean oracle or is named as untested in
`TRUST_MODEL.md`; the published throughput figure is the real kernel's.
Due by M2.

### 11.1 MX: mirror differential testing

**Problem.**  `executeStepToRootMulti` is compared with Lean on twenty
hand-picked probes (`LegalKernel/Test/Bridge/CrossCheck/StepVM.lean:1743`)
that miss eight adjudicable action kinds.  `SignInput.sol` has about one vector per kind.
Four of the five Rust corpora were Rust testing Rust (MX.4 replaced them).

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| MX.1 | L | none | Seeded generator in `LegalKernel/Test/Gen/`: random well-formed `ExtendedState`s over small actor and resource sets, random actions of every kind, signers drawn to hit authorised and unauthorised cases; deterministic from a seed | The generator's own distribution test covers every action kind, both precondition outcomes, present and absent cells, duplicate-cell shapes and epoch boundaries |
| MX.2 | L | MX.1, RX.3a, RX.8b | Done (2026-12-22): `Test/Gen/StepCorpus.lean`, eighteen mutations per case, verdicts computed by `verifierPostRootMulti`. Step-verifier corpus: per generated case the pre-root, action, honest bundle, post-root and mutated bundles (forged value, short wire, extra mask bit, wrong cell set, permuted) with expected verdicts | 2,000 cases per PR and 50,000 nightly consumed by `StepVMRootMulti.t.sol`; the twenty probes become a smoke subset |
| MX.3 | M | MX.2 | Done (2026-12-22) for the step: `solidity/scripts/check_step_coverage.py` fails on any line or branch of `KnomosisStepVMRoot`, `SmtMultiVerifier`, `StepPlan`, `StepWrites`, `Admission`, `RoomFields`, `RoomSteps`, `SwapSteps` or `KnomosisStepLaws` that the corpus does not reach, stricter than the 95% asked for, and `gen-distribution` on any kind without both outcomes. `SignInput` is no part of a step; its coverage comes with MX.4. Coverage gate: every adjudicable kind in {precondition true, false} and {admissible, inadmissible} (AD.6); forge line and branch coverage of `StepWrites`, `StepPlan`, `SignInput`, `SmtMultiVerifier` and `KnomosisStepVMRoot` from the corpus alone at least 95% | CI fails on a hole |
| MX.4 | L | MX.1 | Done (2026-12-22): `signing_input.json` (one hand-written row per live kind and corner, eight generated ones per kind over the full width of every field) is rebuilt by `SignInput.sol` and by the Rust encoders, and `l1_ingest.json` replays Lean's `Bridge.ingest` in the Rust translator. The corpora carry bytes, not digests, so they never depend on the linked hash. Wycheproof and the Keccak team's known answers replace the self-written crypto corpora. The Rust-written `.cxsf` files, their generators, `deposit_with_fee_action.json` and the `knomosis-cross-stack` crate are deleted. Every live kind has a row, so every transcoding branch of `SignInput` is reached; its refusals have tests of their own. Signing input and CBE: generated `SignedAction`s with the Lean digest, consumed by `SignInput.sol` and the Rust encoders; the Rust-emitted `l1-ingest` `.cxsf` corpora replaced by Lean-emitted ones; ECDSA and keccak vectors sourced from published test vectors and labelled so | Every encoder on every stack has a Lean oracle; `runtime/tests/cross-stack/README.md` is true. These vectors also pin Licio's encoder (LI.1) |
| MX.5 | S | none | `knomosis-host/src/budget.rs` (decided 2026-12-14: delete, not pin): remove `BudgetGate`, `EpochBudgetState`, `ActorBudget`, `decode_budget_view` and their tests, and `MockKernel`'s budget hook.  The `BudgetPolicy` flag type stays, reduced to what `config.rs` parses and `CommandKernel` forwards to the Lean binary.  The budget-rejection integration tests move to `CommandKernel` against the real kernel | No Rust re-implementation of budget admission and no unchecked "byte-equivalent" claim remains; an `InsufficientBudget` rejection is still exercised over the wire, by Lean |
| MX.6 | S | MX.2 | Done (2026-12-22) with RX.8b: the 278-entry `StepVM.t.sol` loop is deleted; `StepVMRootMulti.t.sol` asserts every probe's post-root | No test asserts only a length |
| MX.7 | M | none | Done (2026-12-23): `gateway_read_request` with a proptest twin that shares its checks, and `event_decode_lean_differential`, also with a twin. The Lean side is `event_decode_oracle`, a program of its own that speaks the kernel process's frames, so that `knomosis serve` answers nothing only a test asks. The gateway accepted a `Content-Length` padded with Unicode spaces, and control characters in values and targets, which a proxy may frame another way; it now refuses them. There were four targets, not five, so there are six. Fuzzing: a libFuzzer target for the gateway's HTTP/1.1 reader with a stable-lane proptest twin; a differential target feeding random bytes to the Rust CBE decoder and the Lean decoder through the kernel process (after CK.1) | Five targets become seven; `ci-fuzz.yml` active |
| MX.8 | M | MX.2 | Done (2026-12-22): the keccak lane runs on every change to a `.lean` file, and `make corpus-check` is its regeneration step alone. `make corpus-check` regenerates every corpus under keccak and fails on drift, on every PR that touches Lean, with no path filter | The nightly lane is a backstop, not the only check |

### 11.2 CK: kernel process and throughput

**Problem.**  `CommandKernel` (`knomosis-host/src/kernel.rs`) spawns a
`knomosis` process per action under a global mutex and replays the
whole log each time, so cost grows with log length.  The exporters
(`replay-up-to`, `export-batch`, the terminate-bundle export)
also replay from genesis on every query.  It passes
`--allow-fallback-hash` unconditionally (`kernel.rs:1294`) and drains
stderr only after exit.  The published 7.5k operations per second is
`MockKernel`.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| CK.3 | S | none | Remove the unconditional `--allow-fallback-hash`; the host refuses to start a kernel whose `hash-check` and `verify-check` fail unless a test-only flag is set | A production start with the fallback binary exits non-zero |
| CK.1 | L | RX.1 | Done (2026-12-22): `Runtime/{History,LogQuery,Serve}.lean`, `docs/abi.md` §8.2; the state is kept every 256 entries, not per batch, so a query replays at most 255 entries whatever the batch size. `knomosis serve`: a long-lived kernel process speaking a length-framed protocol on stdin/stdout, holding `RuntimeState` and the CK.5 node cache in memory, calling `runtimeStep` per request; a state snapshot kept at every batch boundary; proof and bundle queries (the exporter subcommands' requests) answered from the nearest snapshot; crash recovery by replay from the last snapshot | Per-action cost independent of log length; a proof query replays at most one batch |
| CK.2 | M | CK.1 | Done (2026-12-22): crate `knomosis-kernel-process`, used by the host and by the observer's oracle; the per-action `knomosis process` command is deleted. `PersistentKernel` in `knomosis-host` replacing per-action spawn; stderr drained on its own thread; a watchdog restarts the child | The audit's stderr stall cannot occur (test) |
| CK.4 | M | CK.2 | Done (2026-12-22): `docs/throughput.md`, tool `knomosis-kernel-bench`; bytes per kind are the encoder's until DA.0 sets its targets. Benchmark the real kernel at log lengths 10^3, 10^5 and 10^6 with keccak linked; publish it and relabel the mock figure as transport-only.  Beside it, the blob-space model: bytes per action per kind (from DA.0), actions per blob, actions per second per blob per slot, and blob fee per action at the fork's parameters | README and runbook updated; the README's throughput figure is the lower of execution and DA |
| CK.5 | L | RX.2, RX.8a | Done (2026-12-22). `SmtTree` (`FaultProof/SmtTree.lean`) keeps every subtree's hash; `SmtTree.set` rehashes one key's path, and `set_ofEntries` proves the result is the tree of the changed list. `stepTree` (`FaultProof/StateTree.lean`) sets the cells an action writes; `incrementalRoot_eq_commitExtendedState` is the headline, for every action kind. Measured over 1,000 transfers with the fallback hash: 1.2 ms per action at 10^3, 10^4 and 10^5 balances, 87% of it that hash; rebuilding the tree at 10^5 takes 1.6 s | RX.5a's entry; the per-action cost does not grow with the state |
| CK.6 | M | none | Gateway residuals from audit 22 (A22-47 to A22-51, A22-58, A22-59): `Cache-Control: private, no-cache` beside every `ETag` and `Vary: Origin` on every response when CORS is configured; the mux's resume fallback never lands on the live-tail sentinel; the ring reports a rejected push and dedups across subscriptions by cursor set, with an N > 1 test; a byte budget on the ring beside the record cap; `records_after` by `partition_point`; the fail-closed help text names `/rpc`; no `Content-Length` on 204 | The seven register entries close, each with a test that fails on the old behaviour |
| CK.7 | M | none | Event and indexer residuals from audit 22 (A22-30, A22-53, A22-54, A22-62): `extractEvents` emits `gasPoolClaim` (tag 18) for the gas-pool-to-sequencer transfer, pinned in the event corpus, and the indexer's pool view drains on it; `read_current_epoch` fails closed on a corrupt cell; `--epoch-length` is persisted and a restart under a different value refuses to start; the amount-head comments in the indexer decoder and the bridge's leaf layout say 33 bytes | The four register entries close; the pool view served as `net` is a net balance |
| CK.8 | L | OP.1b | Done (2027-01-01): The indexer stores what the kernel sends and applies no rule of its own. With an entry's events the kernel gives each cell the action changed and its new value, which it has from the states before and after; `room_view`, `swap_view`, `deal_view`, `budget_view` and the laws behind them leave `knomosis-indexer`, and with them the unwired `--verify-against-knomosis`. Before GL.9f, which then adds no rules to Rust. Closes REM-15 | The gateway answers byte for byte as before on the recorded runs; no law of the ledger is left in `knomosis-indexer` |

### 11.3 MV: verify the L1 contracts that hold funds (MV.1 for M4, MV.2 and MV.3 for M5)

MV is the only workstream that closes the gap between the Lean model
and code on another stack, and it is what makes the README's
"mechanically mirrored" claim true rather than softened (the
implement-the-improvement rule in `CLAUDE.md`).  It has three stages.
MV.1 is required for M4 and runs in the documents-and-research lane from
week 5 so M4's date does not move.  MV.2 is required for M5: once the
privileged roles are gone (BF.6a) nobody can repair a bug in this path,
so no real money goes in before it is proved (decided 2026-12-22).
MV.3 is required for M5 for the same reason: a correct refuter does not
help if the claim chain settles the wrong claim or the bridge pays twice.
MV.1's default target is the code that decides a step: `SmtMultiVerifier.sol`'s walk and `StepWrites.sol`'s cell
derivations, proved equal to `verifierPostRootMulti`.  It is also the
basis of a possible third paper.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| MV.0 | M | PB.1 | Done (2026-12-23): `docs/planning/evm_verification_design.md`, whose trial on our own bytecode passed; the owner decided to go, after the dispute work. Feasibility spike: the current state of EVM and Yul semantics in Lean 4 and of Rust-to-Lean extraction, tried on `SmtMultiVerifier.sol`'s walk and on the Rust CBE integer codec.  A second candidate target is compared with the per-kind derivations in `StepWrites.sol`: an L1 interpreter for the Lex IR, proved once, with each law compiled to IR, so a law GL adds needs no new mirror proof.  Start from the Lean EVM and Rust-extraction section of `docs/planning/prior_art.md` (PB.1) | Go or no-go note, citing `docs/planning/prior_art.md`, naming the target and the chosen route |
| MV.1a | L | MV.0, VS.6, MX.2, RX.8b | Done (2026-12-24): `verification/`, a package of its own on Lean v4.37.1 with Jaune and Blanc at pinned commits (`docs/planning/evm_verification_design.md` §7). The release build has no metadata hash. CI compiles `KnomosisStepVMRoot`, has Lean check a certificate for its bytes, and compares the bytes the proofs name with the compiled ones. The first function, `_join`, equals the specification's `joinHash` | A changed byte of the contract fails CI until its proofs hold again; only the three allowed axioms |
| MV.1b | L | MV.1a | Done (2026-12-24): `roots_enter` (`verification/Knomosis/StepVMRoot/Roots.lean`). The walk: `SmtMultiVerifier.roots` of the deployed bytes equals `SmtMultiProof.root`, and reverts exactly where that refuses | The theorem is about every input within the lengths that a transaction can hold |
| MV.1c | L | MV.1a | Done (2026-12-25): `value_of` (`verification/Knomosis/StepVMRoot/Post.lean`) and `whole_enter` (`Whole.lean`). The derived cells: `StepWrites` and `StepPlan` equal `derivedCellValue`, the width gate and the balance plan, kind by kind | A theorem for every action kind |
| MV.1d | L | MV.1b, MV.1c | Done (2026-12-25): `contract_correct` (`verification/Knomosis/Contract.lean`), about the deployed bytes and every call that poses a step of the ledger; `honest_short` (`Honest.lean`): the contract refuses more than 32 cells in one walk, which the specification does not, and no honest bundle has more than 24 | The step contract's bytes are proved equal to their Lean specification, where the laws' contract keeps to its own |
| MV.1e | L | MV.1d | Done (2026-12-25; proved again with deals and juries 2026-12-27, with the jury fixes 2026-12-29, and with the laws of a room's agent 2027-01-01): `room_answers`, `swap_answers`, `deal_answers` and `trade_answers` (`verification/Knomosis/StepLaws/`) and `gate_answers` (`verification/Knomosis/LawGate/`). `KnomosisStepLaws`, which the step contract asks about rooms, swaps and deals, and `KnomosisLawGate`, which it asks about a room's agent, its budgets and payments to all members, each from its own bytes; `contract_correct` (`verification/Knomosis/Contract.lean`) assumes only that the calls run those bytes and do not halt exceptionally | The README names exactly which code is proved, and the TR.3a register entry closes. If this cannot be done, the M4 release tag waits; the claim is not weakened |
| MV.2 | L+ | MV.1e, DG.7, RF.2b, GL.9e, RX.11b, SQ.10 | The rest of the refutation path proved equal to `refuteSegment`: slot decoding, the batched cell opening (the BLS12-381 and hash precompiles stay assumptions), admission, the segment fold and the refuter's verdict. Two properties beyond equality: a verdict on every input, and an upper bound on gas for an honest witness (split into L units when MV.1 closes) | `refute_sound` and `refute_complete` hold of the deployed bytecode's model with no unproved step between; the gas bound is under 2^24 at the maximum sizes. Until it closes, no deployment holds real money |
| MV.3 | L+ | MV.2, DG.5, WD.3, BF.8b, SQ.2, DG.10, BF.9, BF.10 | The other L1 code that decides where funds go, proved equal to its Lean model: the claim chain (RF.1), the inbox's records, counts and rings (DA.6a), the bridge's payout with `SmtMultiVerifier`, the sale (WD.1) and the exit (BF.8a). The sequencer bond is left out, because it holds only sequencers' money and no root depends on it (split into L units when MV.2 closes) | `settled_root_true`, `withdrawal_paid_once` and `exit_paid_once` hold of the deployed bytecode's model. Until it closes, no deployment holds real money |

---

## 12. Phase 4: Licio, production readiness and publication

### 12.1 LI: Licio integration

**Decision taken (2026-12-14): pull most of LI forward.**  LI.0 to
LI.3 and LI.5 run during Phases 1 and 2 against the gateway that exists
today; only LI.4, which needs the Sepolia manifest, waits for M4.

**Problem.**  Licio's gateway client was written against a draft
contract.  Its submit body, verdict enum, balance, budget and event
shapes do not match `docs/api/gateway.openapi.yaml`; it has no CBE
encoder; its six EIP-712 action types have no counterpart among
Knomosis's 25 actions; its tests run against a fake.

Work in the Licio repository follows Licio's own conventions
(`CLAUDE.md` there: merge commits, patch bump per PR, its static gates).

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| LI.0 | S | none | Mapping (decided 2026-12-14: on-ledger).  For each of Licio's six action types (proposal signature, treasury deposit, grant payout, charter update, bounty contribution, steward rotation), the Knomosis action that expresses it: an existing law where one fits (default: a treasury deposit and a bounty contribution are `transfer`s to the room treasury actor) or a GL law (§9.6) | Done: `licio_action_mapping.md`; GL.0 started from it |
| LI.5 | S | none | Fix the OpenAPI event-tag description (0..24) and publish the document's version with each Knomosis release | Licio's pin equals the gateway's version |
| LI.2 | M | LI.0, LI.5 | Written against release 0.14.22; lands in Licio 0.10.9.  Rewrite `apps/api/src/knomosis/gateway.ts` schemas from the shipped OpenAPI document (generated where possible); handle `ParseError`, `Busy` and a null reason; consume `nextCursor` and `hasMore`; map kernel event types; refuse a contract-wallet (EIP-1271) signature before submission, since L2 admits only ECDSA and those wallets act through the L1 queue (DA.6c) | The zod schemas are derived from the OpenAPI file at a pinned Knomosis commit |
| LI.6 | L | LI.0, MX.4 | Done (2026-12-23). What a user signs is EIP-712 typed data with one type per action kind, on all three stacks (`Authority/TypedAction.lean`, `SignInput.sol`, `typed_action.rs`), and one message names one action, signer, nonce and deployment. The unconnected EIP-712 envelope, the L2 chain ids, the gateway's `/rpc` endpoint and v1's `signatureInvalid` claim are deleted | `signingInputWith_injective`, witnessed; `signing_input.json` agrees with Lean, Solidity, Rust and Foundry's own EIP-712 on every row |
| LI.1 | M | LI.0, MX.4 | Lands in Licio 0.10.9.  TypeScript CBE encoder and `SignedAction` builder in `@licio/shared`, pinned by the MX.4 Lean vectors | Byte-equal on the corpus in Licio CI |
| LI.3 | M | LI.1, LI.2, QG.6 | Lands in Licio 0.10.9, as the `Knomosis Contract` CI job.  Contract test: Licio CI starts `knomosis-gateway --dev` from a pinned Knomosis release and runs submit, balance, budget and events against it | Replaces `FakeKnomosisGateway` as the evidence of compatibility |
| LI.4 | S | OP.4 | Replace the sentinel pin with the Sepolia manifest; `check:knomosis-pins` verifies real hashes; a second, gated suite runs against the OP.2 stack | Licio residuals 1, 4 and 5 closed |
| LI.7 | L | JL.4b | Done (2026-12-28). Every check of the room, swap and deal laws, and of what the ledger asks of any action, has a name and one sentence (`LegalKernel/Checks/`). The laws stay as they are: each list of checks is proved equal to its law. The ledger answers "would this action run now?" for an unsigned action, through the kernel, the host and `POST /v1/actions/check`, with the name, the sentence, the values that were compared and what would change the answer | No root changes; every condition of an action is on the list that is shown for it, and the answer is what then happens (`runs_iff_answers`, `question_right`); each sentence was formalised again from its words alone, and Lean proves that equal to the check; beside it stand proved values that pass and ones that fail (`LegalKernel/Test/Checks/Sentences.lean`), so a check cannot change without its sentence and examples; three AI readers who saw only the sentence and a case agreed with the ledger on 946 of 948 answers, and the two sentences that one of them was unsure of were changed |
| LI.8 | M | LI.7, JL.5 | Licio asks that question before a wallet opens, shows the sentence and its values where the answer is no, and lists an action's conditions beside its button; "The Knomosis ledger declined this action" goes | An action that would be refused never reaches the wallet; a contract test covers one refusal of each family |
| LI.9 | L | GL.9a, LI.7 | Done (2027-01-01, the changed statements approved by the owner): The signed form names the chain and the contract (`chainId`, `verifyingContract`), because a wallet should refuse an ERC-7730 descriptor that names neither, and a descriptor gives a wallet the conditions of each action. It lands with GL.9e's contract change on all three stacks | `signingInputWith_injective` restated over the new domain and approved by the owner before its proof; the corpus agrees on every stack; one wallet shows the sentences for one action of each family |
| LI.10 | S | LI.8 | A few people who did not work on the sentences answer the same cases as the AI readers of LI.7, which are the rows of `LegalKernel/Test/Checks/Sentences.lean`. The owner finds them | Every sentence that a person misread is rewritten and read again; the results are in the readiness review (OP.8) |

Gateway-facing changes during Phase 2 (the withdraw action's fee limit in
WD.2, swap rounds in SR.3, the log-format change in RX.5) bump the OpenAPI version, and LI.3's pin is
moved deliberately rather than tracking `main`.

### 12.2 Production readiness (OP.6 to OP.8)

M4 is a testnet.  M5 is the point at which the system is ready to hold
value: the 30-day soak (OP.6), the independent external audit with its
findings closed (OP.7), the proofs of the refutation path and of the
other contracts that hold funds (MV.2, MV.3) and the owner-signed
readiness review (OP.8),
with Licio pinned to the Sepolia manifest (LI.4) and governing through
the ledger (GL.7).  The unit table is in §10.6.  A mainnet deployment
is not a unit of this plan; it is the owner's decision once M5 holds.

### 12.3 PB: publication

**Decision taken (2026-12-14): publication follows the production-ready
L2.**  This replaces "paper first".  No paper is outlined, drafted or
submitted before M5.  PB.1 stays in Phase 0 because RF.0 and MV.0
consume the prior-art search as engineering input.  What the papers
will need is collected by the units that produce it and costs
publication nothing: the `v0.14.1-audit` tag (TR.0), the QG.2 and QG.3
counts, the defects MX finds, and the vacuity witnesses.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| PB.1 | M | none | Prior-art search (§7.4) | `docs/planning/prior_art.md` |
| PB.2 | L | M5, PB.1 | Paper A: a mechanised state commitment and one-step fault-proof verifier in Lean 4. Contributions: the cell layout and root injectivity under scoped collision-freeness; the deduplicating multiproof; verifier soundness and completeness for every adjudicable action (VS, GL.4); the link to the executable step (RX, KR); generated differential testing of two hand-written mirrors (MX), the defects it found, and the verified mirror (MV).  The game is not a contribution: two-party fraud-proof games are already mechanised in Lean (Ceresa and Sánchez, FMBC 2025), which the related-work section cites (`docs/planning/prior_art.md`) | Submitted to the first suitable proof-engineering venue (CPP, ITP or FMBC, checked against current calls) whose deadline follows M5 |
| PB.3 | M | PB.2 | Artefact: tagged release, a container that builds in under ten minutes, a script printing each paper claim beside its theorem and `#print axioms`, the vacuity witnesses | Passes an artefact-evaluation dry run by the external reader |
| PB.4 | L | M5, RF.3, MV.2 | Paper A2: a mechanised safety proof for a one-transaction refutation protocol with a concrete verifier, down to the deployed contract; the related-work section positions it against the two-party mechanisations (Ceresa and Sánchez, FMBC 2025; `verified-arbitrum`) and whatever RF.0's search finds on single-round protocols, and claims only what this work adds | Drafted after paper A is submitted |
| PB.5 | M | M5, TR.0 | Paper B, independent: an experience report on failure modes of agent-written proofs, with the audit's findings as the taxonomy, QG.2 and QG.3 as the tools, and counts before and after each phase against `v0.14.1-audit` | Draft circulated |

---

### 12.4 JL: deals and juries (before OP.4)

**Problem.**  Rooms can vote and pay, but two people cannot hold money in an
agreement, and a dispute about whether work was good enough has nobody neutral to
decide it.

**Design (approved 2026-12-27, `jury_design.md`).**  A deal holds the payer's
money in an account without a key.  Both sides sign its terms: the jury pool,
the last turn, and the split if nobody decides.  In a dispute each side files
one split.  Three jurors, drawn from the randomness of a fixed L1 block after
both are in, pick one.  A deal ends at most 24 days after its last turn, whatever
anybody does.

The owner lifted the §3.3 freeze for these laws on 2026-12-27.  They land before
the deployment of OP.4, which pins the contracts and the policy table, and so
before OP.7 looks at the laws and MV.2 closes over their bytes.

| Unit | Size | Entry | Deliverable | Exit |
|---|---|---|---|---|
| JL.0 | S | none | Done (2026-12-27, approved by the owner with its nine statements): `jury_design.md` and `statements/sp5.md` | Both reviewed before any Lean in the tree |
| JL.1a | L | JL.0 | Done (2026-12-27): state of pools, places, deals and ballots in `ExtendedState`: five cell kinds, encoders with round-trip and injectivity, `CanonicalBounds` fields, the `GENESIS_PLAN.md` amendment | An empty component has no cell, so existing roots are unchanged; `commitExtendedStateWith_determines_cells` holds with the new cells |
| JL.1b | L | JL.1a | Done (2026-12-27): the eight laws, their `Action` indices and `Event` tags, the runtime gate, and L1's draws as an input of the step | Every refusal in the note's sections 4 and 5 has a test |
| JL.1c | M | JL.1b | Done (2026-12-27): the effect of `enact` that opens a room's deal | `treasury_outflow_requires_enactment` holds with the new effect, as approved |
| JL.2 | L | JL.1c, SP5 | Done (2026-12-27): the nine statements over runs of the runtime | Merged with witnesses on a run with a ruling and an appeal |
| JL.3a | L | JL.1c | Done (2026-12-27): step verifier in Lean: read and write cells, the draw as an input | `writeSetComplete` and `derivedCellValue_correct` cover every action |
| JL.3b | M | JL.3a, SP5 | Done (2026-12-27): Verifier soundness, completeness and admission over the extended action set | The approved statements are unchanged |
| JL.3c | M | JL.1c | Done (2026-12-27): the exit pays open deals | `exit_claim_sound`, `exit_claim_complete` and `exit_covered` hold with deals |
| JL.4a | L | JL.3a, JL.3c | Done (2026-12-27): solidity: the laws in a contract of their own, draws kept for 40 days instead of 32, the exit's claims; gas measured: the dearest segment, four closing deals, costs 8.3 million | Every law accepted and refused in the generated corpus; the dearest segment inside DG.7's bound |
| JL.4b | L | JL.3a | Done (2026-12-27): Rust encoders, event decoders, indexer views and gateway pages | Cross-stack corpora green |
| JL.5 | M | JL.4a, JL.4b | Done (2026-12-27, Licio 0.10.48): in the Licio repository: terms, offers, files and the juror's page, for room grants first | A dispute and an appeal run end to end against `knomosis-gateway` |
| JL.6a | L | JL.4b | Done (2026-12-28, approved by the owner with five statements; the step contracts' bytes proved again 2026-12-29): the jury is fixed when the deal is opened, the draw is that of a fixed block, fifteen jurors on appeal, seven days for those drawn first, one resource for each pool and no limit on its open deals (`jury_design.md` section 12) | `jury_fixed_at_opening` and `draw_from_fixed_block` merged with witnesses; cross-stack corpora green; the bytes of the step contracts proved again |
| JL.6b | L | JL.6a | Done (2026-12-29, Licio PR 276). In the Licio repository: a weekly duty day with practice on closed cases, and a public points rule that ends a juror's place | A juror who is often wrong loses the place without a person deciding it, and may ask for one |

## 13. Milestones and schedule

### 13.1 Milestones

Weeks are calendar weeks from the start of Phase 0 for one person with
agents, assuming statement review returns within three working days.
Each milestone is a version and a fact that can be checked.

| Milestone | Week | Contents | Version | Evidence |
|---|---|---|---|---|
| M0 Truthful baseline | 3 | Phase 0 exit; reader recruited; SP1 submitted; RX.1, RX.2, KR.2 merged | 0.14.x | Every workflow active and green; vacuity gate green with no carve-out |
| M1 Verifier core | 12 | HP, RX.8, VS, GM.3; RX.3, RX.4 | 0.14.x | `verifierPostRootMulti_sound` merged; exporter divergence test green |
| M2 Phase 1 exit | 24 | KR, PT, CB, BD, RX.5 to RX.7; MX and CK (Phase 3 exit); LI.0 to LI.3, LI.5; GL.0 to GL.3 | 0.15.0 | Every headline has a witness, a consumer and an approved statement; real-kernel throughput published; Licio contract test green against a pinned release; the governance laws and their theorems merged in Lean |
| M3 Protocol proved | 40 | RF.0 to RF.3, AD.2 to AD.5, DA.0 to DA.3, DA.6a; DG.1a, DG.1b and DG.3 green; SQ.0, SQ.1, WD.1, SR.0, SR.1; GL.4a, GL.4b | 0.16.0 | `settled_root_true` merged; a blob-sourced refutation passes the generated corpus; verifier soundness covers the governance actions |
| M4 Testnet | about 71 | RF.4, the rest of DG, BF, DA and AD; WD, SQ, SR; OP.1 to OP.5; MV.1; GL.5a to GL.9i; JL.1a to JL.6b; DG.10, SQ.9, SQ.10, BF.9, BF.10, RX.11a, RX.11b, CK.8, LI.9 | 0.17.0 | Attack suite and end-to-end scenarios green, the governance, multi-sequencer and withdrawal-sale scenarios included; no privileged role on L1; a stuck chain pays out; Sepolia manifest committed; first tagged release |
| M5 Production-ready L2 | about 90 | LI.4; OP.6 to OP.8; DG.9; LI.7, LI.8, LI.10; MV.2, MV.3 | 0.18.0 | 30-day soak report; external audit with no critical or high finding open; the refutation path and the other fund contracts proved; readiness review signed by the owner; Licio pinned to the Sepolia manifest |
| M6 Publication | after M5 | PB.2 to PB.5 | none | Paper A submitted with its artefact; papers A2 and B drafted |

Compared with the draft (M1 week 10, M2 week 21, M3 week 37, M4 week
50, M5 week 57), M0 to M2 move by about a week because the estimates
for TR, QG, HP and RX were raised, and M3 to M5 move earlier because DG
starts at the frozen model, DA's blob work runs beside DG, and LI no
longer waits for the testnet.

The 2026-12-14 owner decisions (§2.1) then moved M2, M3 and M4 from
weeks 22, 36 and 47 to about weeks 23, 37 and 49, because GL adds
seven effort-weeks, about one of them in the proof lane.  M5 was
"Integration" at week 49; it is now production readiness.  Its week is
an estimate that assumes the auditor starts at M4 and reports within
six weeks, with four weeks for fixes and re-review.  Publication has
no week: it starts when M5 holds.

The 2026-12-17 revision (§2.2) moves M1 to M5 by about one week:
RX.8a joins the path to M1, and the later milestones inherit the
shift.

The 2026-12-22 revision (§2.3) moves M3 by about two weeks, M4 by about
four and M5 by about five.  Its proofs are fewer (RF replaces EP), but WD, SQ
and SR add statements to review and their contracts and daemons have to
land before the testnet, and MV.2 runs past M4 beside the soak and the
audit.  These are estimates from unit sizes; MV.2's is the least
certain, because MV.0's trial measured only the walk.

The fixes of the fifth review, the same day, add about one week to M4
(BF.8a and BF.8b, RX.10, AD.8) and about two more to M5 (MV.3), on the
same kind of estimate.  GL.8 adds a week to M4, and GL.9 about five and a
half more to M5.

JL (2026-12-27) comes before M4 by the owner's decision.  On the same kind of
estimate it adds about seven weeks, to M4 now and no longer to M5 alone; its
Lean, Rust and Solidity units were built the same day.

The architecture review of 2026-12-28 adds about six effort-weeks after M4 and
moves M5 by about three: its contract changes run beside GL.9, but their
statements need review before the audit and MV.2 can start.

On 2026-12-31 the owner put GL.9 before the testnet.  GL.9 and the contract
changes that land with it move from after M4 to before it: about 15 weeks on
M4, and about three on M5 for the two new units.

### 13.2 Lane schedule

| Weeks | Proof lane (human-gated) | Runtime and mirror lanes (agents) | Documents and Licio lanes |
|---|---|---|---|
| 1 to 3 | QG.0, QG.2, QG.10, GM.1; prepare SP1 | RX.1, RX.2, KR.2, QG.4, QG.5, CK.3, MX.5 | TR.0 to TR.7, TR.9, GM.2, GM.4, PB.1, LI.5 |
| 3 to 6 | HP.1, HP.4a, RX.8a | RX.3a to RX.3c, RX.4, MX.1, RX.8b, RX.8c | TR.8a, LI.0 |
| 6 to 11 | VS.1a to VS.8, VS.10, VS.11; HP.4b | CK.5, RX.5a, RX.5b, RX.6, RX.7, MX.2 to MX.4, CK.1, CK.2, PT.1 | TR.8b, LI.2, MV.0, GL.0 |
| 11 to 12 | GM.3; prepare SP2 and SP2g | MX.6 to MX.8, CK.4, PT.2, PT.3 | GL.0 review |
| 12 to 20 | KR.1, KR.3 to KR.6, CB, BD.3, GL.2a, GL.2b | BD.2a, BD.2b, BD.4a, BD.4b, AD.5, GL.1a to GL.1c, GL.3, CK.6, CK.7, BF.5 | DA.0, RF.0 design notes; LI.1 |
| 20 to 24 | prepare SP3 | BF.3 | LI.3; SQ.0, SR.0 design notes |
| 24 to 40 | DA.1b, DA.6a, RF.1, AD.2b, AD.2c, AD.4, RF.2b, RF.3, SQ.1, WD.1, SR.1, GL.4b; prepare the rest of SP4 (week 28) | DA.1a, DA.2 to DA.4, AD.2a, AD.3, AD.6, RF.2a, DG.1a, DG.1b, DG.2, DG.3, GL.4a | MV.1 |
| 40 to 56 | RF.4, SQ.6, AD.8, BF.8a, SQ.7a, SQ.8a, JL.2, JL.3b | DA.5, DA.6b, DA.6c, DA.6d, DA.8, DG.1c, DG.4a to DG.8, BF.1, BF.1b, BF.2, BF.4, BF.6a, BF.6b, BF.7, BF.8b, WD.2 to WD.4, SQ.2 to SQ.5, SQ.7b, SQ.8b, SR.2, SR.3, JL.1a to JL.1c, JL.3a, JL.3c, JL.4a, JL.4b, JL.6a, OP.1, OP.1b, OP.2 to OP.5, GL.5a, GL.5b, GL.6 | DA.9, MV.1, GL.7, GL.8, JL.5, JL.6b, trust-model updates |
| 56 to 71 | GL.9b to GL.9d, GL.9h, GL.9i, RX.11a, SQ.9, SQ.10, DG.10; MV.2 but for the contracts GL.9 changes | BF.9, BF.10, CK.8; GL.9e with RX.11b, GL.9f, GL.9g; OP.4 | LI.7 to LI.9 |
| 71 to 90 | MV.2, MV.3 | DG.9, then OP.6; OP.7 fixes as the report arrives | LI.4, LI.10, OP.8 |
| after M5 | | | PB.2 to PB.5 |

---

## 14. Risks

| Risk | Likelihood | Effect | Response |
|---|---|---|---|
| VS.1b and VS.2 (merged-walk soundness) take much longer than planned | Medium | M1 slips; RF.2a and RF.2b blocked | Three-week timebox from VS.1a, then the chained fallback through `expandMultiProof_buildMultiProof` (§8.2) |
| RX.3 lands late and blocks VS.4 | Medium | Proof lane idles | RX.3a is the first unit in the runtime lane; VS.1 to VS.3 do not depend on it |
| A worst-case segment does not fit one transaction once the unmeasured parts are added | Low to medium | The protocol has no way to delete some false claim | A refutation may pause between slots (`advance`, §10.2), so only a single slot has to fit; DG.7 measures the finished path and the deepest single slot before DG.5 closes; past that the owner decides between splitting the check of one slot and an interactive protocol |
| The model changes during RF.2b or RF.3 after DG.1a started from it | Medium | Contract rework | DG.3's generated runs fail until the contracts follow; model changes are versioned ("model v1", "v2") |
| The refuter reverts on some input nobody listed | Medium until MV.2 | A false root behind that input could become final and drain the bridge | AD.2c decides every slot by one total function; the generated corpus sends random bytes; DG.5 replays every known shape; MV.2 proves a verdict on every input before real money |
| A bug in the L1 contracts is found after deployment | Low after MV.2, MV.3 and OP.7 | With no privileged role nobody can pause or rescue; every depositor is exposed | Accepted by the owner on 2026-12-22 as the price of removing the multisigs; MV.2, MV.3 and the external audit make it unlikely, and the deposit limits (BF.7) bound the loss while they are low; their schedule cannot be stopped. If the fault only stops refutations, watchers block the false claim and the exit pays out (BF.8a) |
| MV.2 or MV.3 takes much longer than its estimate | High | M5 slips; the testnet does not | MV.0 names the route first; MV.2 starts while the soak and audit run; the claim is never weakened to ship |
| The chain closes through the exit | Low | Everything after the last settled root is undone, and buyers of withdrawals from that time lose them | It takes 31 days without one honest claimant, or a refuter that cannot run; at least two independent claimants from M4; anyone may post old data again; the condition is public and OP.5 alerts long before it is met |
| L1 gas stays high while volume is low | Medium | Fees rise, users sign lower limits and posting slows until fees cover it | Cheap postings and 6-hour claims keep the fixed cost low (§2.3); the queue works without any sequencer; DG.7 replaces the estimates with measurements |
| Few buyers for withdrawals | Medium | Users wait 7 days, or pay more than 0.2% | WD.4 ships a reference buyer; the fee limit belongs to the user; the docs quote the 7-day path first |
| WD, SQ and SR together stretch the build past what one person can test | High | M4 slips | SR may be dropped alone (§10.9); WD and SQ each have one contract and one daemon, tested against their Lean models |
| Blob tooling or fork parameters change during the work (BPO forks, PeerDAS wrapper) | Medium | DA rework | DA.0 pins a named fork; the blob maximum is configuration; `IActionSource` isolates blob code |
| One maximum-size action exceeds the EIP-7825 per-transaction gas cap | Low | A false root over that action cannot be refuted | BD.4a limits every signed action to 2,048 bytes and every policy to 1,024, in the kernel; DA.0 checks the opening cost at those limits; the trial measured 7.9M gas for 8 such actions; DG.7 measures the finished path |
| The KZG library brings FFI and a large dependency | Medium | `unsafe` and supply-chain surface | Isolated in `knomosis-blob`; only poster and watcher link it |
| RX.8a's re-proof of the SMT injectivity chain runs long | Medium | M1 slips beyond its one-week allowance | Timebox of two weeks; past it, VS starts on the uncompressed walk and RX.8 moves behind VS.6 with a recorded re-proof cost for VS and MV.1 |
| No external reader is found | Medium | Statement errors recur | After four weeks, independent-agent statement review plus a 48-hour human re-read, stated in the papers |
| Scope growth resumes | High, on past behaviour | Nothing reaches M2 | §3.3 freeze; a new workstream needs an entry here with entry and exit conditions |
| GL grows past the six action types Licio defines, or lands after the mirrors are closed | Medium | The step verifier and both mirrors are reopened; M4 slips | The lift in §3.3 names GL only; GL.1 is scheduled before AD.6 and MX.3 close; the §9.6 fallback keeps governance laws out of the Sepolia policy table rather than delaying M4 |
| The external audit starts late, runs long or finds a design-level defect | Medium | M5 slips; papers slip with it | The owner engages the auditor at M3 so work starts at M4; OP.7's fixes are split into units when the report arrives; nothing after M5 is scheduled by week |
| The soak exposes a divergence between the sequencer's roots and a watcher's | Medium | OP.6's 30 days restart | Each divergence becomes a register entry and an MX corpus row before the clock restarts |
| RX.5's log-format change breaks existing logs and fixtures | Certain | One-off churn | No deployment exists; regenerate fixtures and bump the ABI version once |
| HP breaks tests that evaluate hashes in the interpreter | Medium | A week of test repair | HP.3 budgets for it; tests move to compiled evaluation |
| Agent-written proofs pass with statements weaker than approved | Medium | The audit's failure mode recurs | QG.2 witnesses, QG.3 consumers, QG.10 statement diff |
| Licio work done early has to be redone after Phase 2 changes the gateway surface | Low | Some rework in LI.2/LI.3 | OpenAPI versioned per release; LI.3 moves its pin deliberately |

---

## 15. Out of scope and open decisions

### 15.1 Out of scope

- Phase 7 capabilities, parameterised laws and gateway
  submit pipelining, until M4.
- New laws other than the governance laws of GL (§9.6), the swap-round
  laws of SR (§10.9) and the deal and jury laws of JL (§12.4), until M4.
  Delegation,
  parameterised voting rules and any seventh Licio action type stay
  frozen.
- Validity proofs, in the bridge or in the plan's own tools.  Pools that
  use them can be built on WD by anyone after M5.
- Rescue powers.  No unit adds an address that can pause, upgrade or
  move funds.  The exit (BF.8a) is a fixed rule that anyone can trigger
  and nobody can steer.
- A mainnet deployment.  M5 makes the system ready to hold value;
  deploying it is the owner's decision after M5.  (The independent
  external audit, out of scope until 2026-12-14, is now OP.7.)
- Formalising KZG, secp256k1 or keccak.  They stay named assumptions.
- Verifying the Rust host, gateway, indexer, poster or watcher.  They are
  tested, and the trust model says so.

### 15.2 Open decisions

The twelve decisions listed here when the plan was committed were all
answered by the owner on 2026-12-14 and are recorded in §3.1.  The
later revisions raised nine more, one of them answered on 2026-12-22.  None blocks Phase 0.  Each
is owned by the unit named and has a default that is taken if no
decision is recorded before that unit starts.

| Decision | Owner unit | Default |
|---|---|---|
| Which of Licio's six action types map to existing laws | LI.0 | Treasury deposit and bounty contribution are `transfer`s to the room treasury actor; the other four are GL laws |
| Governance state as a new `ExtendedState` component, or encoded in existing cells | GL.0 | A new component with its own cell tags |
| Tally and eligibility rules on-ledger | GL.0 | One vote per eligible actor per proposal; eligibility is a role cell written by a steward-signed action; quorum and threshold are fixed per room in the charter record |
| What M5 requires beyond M4 | OP.6 to OP.8 | A 30-day soak, an external audit with no critical or high finding open, and an owner-signed readiness review; MV.2 and MV.3 are already decided |
| External auditor, scope and start date | OP.7 | Engaged by the owner at M3 to start at M4; scope is the L1 contracts, the watcher and the batch poster |
| Venue for paper A | PB.2 | The first suitable proof-engineering deadline after M5 |

---

## 16. Where the earlier plans went

Every earlier workstream plan moved from `docs/planning/` to
`docs/dev_history/` when this plan was committed.  They are the
historical record of how the code got to v0.14.1 and are kept
unchanged apart from link fixes; this plan, not they, says what happens
next.  Open items they tracked are either units here or frozen by §3.3:

| Earlier plan | Its open items now |
|---|---|
| `unified_gas_pool_plan.md` (GP) | GP.10 ratification waits on the reader (QG.7) |
| `GP.8_SEQUENCER_INTEGRATION_PLAN.md` | Track B v2 (receipt gating) was deleted; posters are paid by rule (SQ.6) |
| `gateway_integration_plan.md` (GW) | G2.1c frozen (§3.3) |
| `state_root_merkleisation_plan.md` | M8/M9 residue absorbed by VS |
| `fault_proof_migration_plan.md` (H) | Superseded by GM, RF and DG |
| `phase_7_plan.md`, `parameterized_laws_plan.md`, `parameterized_laws_landing_plan.md` | Frozen until M4 |
| All others (EI, RH, SC, SVC, FQ, LP, LX, CA, AR, CL, E-A to E-G) | Complete; no open items |

Two registers stay in `docs/planning/` because they are live:
`deferred_work_index.md` (the debt register, refreshed by TR.9) and
`open_questions.md` (the design-decision registry).

---

## 17. Appendix A: claims re-verified against `main`

The draft was written against `main` at `10a6c79`.  On 2026-12-14
`main` was still at `10a6c79` and no pull request was open, so the
audit's findings stand.  The plan's own claims were re-checked by
reading the code; where the draft was wrong or incomplete, the plan
above uses the corrected fact.

| # | Claim | Finding on `main` | Effect on the plan |
|---|---|---|---|
| 1 | `hashBytes` is an extern `def` with the FNV body | Confirmed: `LegalKernel/Runtime/Hash.lean:215`; 273 occurrences in 20 non-test files | HP as drafted; symbol name kept |
| 2 | `ResponseTrace` uninhabited past length 1 | Confirmed by the constructor shape at `FaultProof/Convergence.lean:40` | GM.1 moved to Phase 0 |
| 3 | The exporter uses `kernelOnlyReplay` | Confirmed: `Main.lean:725`, `:803` | RX.4 as drafted |
| 4 | API-stability allowlist holds 256 pins | Stale: 295 entries in `tools/api_stability_allowlist.txt` | QG.4 sized for 295 |
| 5 | Axiom gate pins 48 theorems; `count_sorries` scans 3 files | Confirmed: 48 `#assert_canonical_axioms` in `LegalKernel/Test/AxiomFootprint.lean`; `Tools/Common.lean:37` lists 3 files | QG.1 as drafted |
| 6 | Epoch advance needs reconciling with the fault proof | Stronger than stated: `withAdvancedEpoch` rewrites the committed `budgetPolicy` cell, which `verifierPostRootMulti` (`FaultProof/Terminate.lean:431`) copies as read-only, so the roots disagree at every epoch boundary when `epochLength > 0` | RX.3 is a correctness fix with a regression test first; it gates VS.4 |
| 7 | `kernelOnlyReplay` and `kernelOnlyApply` can be retired | Only the replay can: `productionApply` (`FaultProof/ProductionApply.lean:121`) is defined through `kernelOnlyApply` | RX.6 rewritten |
| 8 | The fold's completeness theorem had side conditions VS must discharge | Six hypotheses, three of them key-injectivity facts beyond `WriteSetComplete` | VS.5 discharged them; `verifierPostRootMulti_complete` has none of them |
| 9 | Accounting covers deposit-and-withdraw chains only | Confirmed: `BridgeReachable` (`Bridge/Reachable.lean:93`); and `AdmissibleReachable` (`FaultProof/BoundsReachable.lean:294`) steps with the unbudgeted stepper | KR.4 adds the projection lemma that lets CB and BD reuse existing results |
| 10 | `CanonicalBounds` has 25 fields | Confirmed: `FaultProof/Commit.lean:708` | BD as drafted |
| 11 | Four scheduled workflows are disabled | Confirmed; their state is GitHub's `disabled_inactivity`, which recurs on schedule-only workflows | QG.5 adds push and PR triggers |
| 12 | `reserveSwap` has no step-verifier coverage | Closed: the kind is deleted (SR.3), and the generated corpus covers its successors | none |
| 13 | `compileTransition` sends signer-aware actions to a placeholder | Confirmed: `Authority/Action.lean:576` onward | KR.2 as drafted |
| 14 | The bridge trusts one attestor | Confirmed: `KnomosisBridge.sol:263` (`address public immutable attestor`) | BF as drafted |
| 15 | The host passes `--allow-fallback-hash` unconditionally | Confirmed: `runtime/knomosis-host/src/kernel.rs:1294` | CK.3, pulled into Phase 0 lanes |
| 16 | `GENESIS_PLAN.md` is about 4,200 lines | Stale (in `CLAUDE.md`): 7,778 lines, amendments through 1.39 | TR.8 split and re-sized; the `CLAUDE.md` figure corrected in the commit that added this plan |
| 17 | About 73 unconsumed `*_deterministic` lemmas | 70 non-test declarations named `*_deterministic` by a textual count; QG.3 gives the exact unconsumed number | TR.5 says "about 70" |
| 18 | Mainnet transaction limits | EIP-7825 (Fusaka, live 2025-12-03) caps every transaction at 2^24 gas; blob limits now move by BPO forks ([ethereum.org: Fusaka](https://ethereum.org/roadmap/fusaka/)) | DA.0 and DG.7 size against them |

---

## 18. Appendix B: unit index

| Workstream | Units (size) | Count |
|---|---|---|
| TR | TR.0 (S), TR.1 (M), TR.2 (M), TR.3a (M), TR.3b (M), TR.4 (M), TR.5 (M), TR.6 (S), TR.7 (M), TR.8a (L), TR.8b (M), TR.9 (S) | 12 |
| QG | QG.0 (M), QG.1 (S), QG.2 (M), QG.3 (S), QG.4 (M), QG.5 (M), QG.6 (S), QG.7 (S), QG.8 (S), QG.9 (S), QG.10 (M), QG.11 (S) | 12 |
| GM | GM.1 (M), GM.2 (S), GM.3 (M), GM.4 (S) | 4 |
| PB | PB.1 (M), PB.2 (L), PB.3 (M), PB.4 (L), PB.5 (M) | 5 |
| HP | HP.1 (M), HP.2 (S), HP.3 (M), HP.4a (L), HP.4b (M), HP.5 (S) | 6 |
| VS | VS.1a (M), VS.1b (L), VS.2 (M), VS.3 (S), VS.4 (M), VS.5 (M), VS.6 (M), VS.7 (S), VS.8 (M), VS.10 (M), VS.11 (S) | 11 |
| RX | RX.1 (M), RX.2 (S), RX.3a (L), RX.3b (M), RX.3c (M), RX.4 (M), RX.5a (L), RX.5b (M), RX.6 (M), RX.7 (M), RX.8a (L), RX.8b (M), RX.8c (M), RX.9 (L), RX.10 (L), RX.11a (L), RX.11b (L) | 17 |
| KR | KR.1 (M), KR.2 (M), KR.3 (S), KR.4 (M), KR.5 (S), KR.6 (L), KR.7 (S) | 7 |
| PT | PT.1 (M), PT.2 (M), PT.3 (S) | 3 |
| CB | CB.1 (M), CB.2 (S), CB.3 (L), CB.4 (M), CB.5 (M), CB.6 (M) | 6 |
| BD | BD.1 (S), BD.2a (M), BD.2b (M), BD.3 (M), BD.4a (M), BD.4b (M) | 6 |
| GL | GL.0 (M), GL.1a (L), GL.1b (L), GL.1c (M), GL.2a (M), GL.2b (M), GL.3 (S), GL.4a (L), GL.4b (M), GL.5a (L), GL.5b (L), GL.6 (M), GL.7 (M), GL.8 (L), GL.9a (M), GL.9b (L), GL.9c (L), GL.9d (L), GL.9e (L), GL.9f (M), GL.9g (L), GL.9h (L), GL.9i (L) | 23 |
| DA | DA.0 (M), DA.1a (L), DA.1b (M), DA.2 (S), DA.3 (L), DA.4 (L), DA.5 (L), DA.6a (L), DA.6b (M), DA.6c (M), DA.6d (L), DA.8 (M), DA.9 (S) | 13 |
| RF | RF.0 (M), RF.1 (L), RF.2a (L), RF.2b (L), RF.3 (M), RF.4 (M) | 6 |
| AD | AD.2a (M), AD.2b (M), AD.2c (M), AD.3 (L), AD.4 (M), AD.5 (S), AD.6 (L), AD.8 (M) | 8 |
| DG | DG.1a (L), DG.1b (L), DG.1c (S), DG.2 (L), DG.3 (M), DG.4a (M), DG.4b (M), DG.4c (M), DG.5 (M), DG.6 (M), DG.7 (M), DG.8 (M), DG.9 (M), DG.10 (L) | 14 |
| BF | BF.1 (M), BF.1b (M), BF.2 (M), BF.3 (M), BF.4 (M), BF.5 (S), BF.6a (L), BF.6b (M), BF.7 (M), BF.8a (L), BF.8b (L), BF.9 (M), BF.10 (S) | 13 |
| OP | OP.0 (L), OP.1 (L), OP.1b (M), OP.2 (L), OP.3 (L), OP.4 (M), OP.5 (M), OP.6 (M), OP.7 (L+), OP.8 (S) | 10 |
| WD | WD.1 (L), WD.2 (M), WD.3 (M), WD.4 (M) | 4 |
| SQ | SQ.0 (M), SQ.1 (M), SQ.2 (L), SQ.3 (M), SQ.4 (L), SQ.5 (M), SQ.6 (M), SQ.7a (M), SQ.7b (M), SQ.8a (M), SQ.8b (M), SQ.9 (L), SQ.10 (L) | 13 |
| SR | SR.0 (M), SR.1 (L), SR.2 (L), SR.3 (M) | 4 |
| MX | MX.1 (L), MX.2 (L), MX.3 (M), MX.4 (L), MX.5 (S), MX.6 (S), MX.7 (M), MX.8 (M) | 8 |
| CK | CK.1 (L), CK.2 (M), CK.3 (S), CK.4 (M), CK.5 (L), CK.6 (M), CK.7 (M), CK.8 (L) | 8 |
| MV | MV.0 (M), MV.1a (L), MV.1b (L), MV.1c (L), MV.1d (L), MV.1e (L), MV.2 (L+), MV.3 (L+) | 8 |
| LI | LI.0 (S), LI.1 (M), LI.2 (M), LI.3 (M), LI.4 (S), LI.5 (S), LI.6 (L), LI.7 (L), LI.8 (M), LI.9 (L), LI.10 (S) | 11 |
| JL | JL.0 (S), JL.1a (L), JL.1b (L), JL.1c (M), JL.2 (L), JL.3a (L), JL.3b (M), JL.3c (M), JL.4a (L), JL.4b (L), JL.5 (M), JL.6a (L), JL.6b (L) | 13 |
| Total | | 245 |
