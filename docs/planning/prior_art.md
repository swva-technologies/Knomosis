<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Prior art (remediation plan PB.1)

An annotated bibliography for the work the remediation plan builds:
the step verifier and its commitment (VS, RX.8), the dispute
protocol (RF, DG), the mirrors (MX, MV) and, after M5, the
papers (PB).  RF.0 and MV.0 consume it as engineering input.

**2026-12-22.**  The owner replaced the BoLD-style protocol with
one-transaction refutation (`remediation_plan.md` §2.3).  This search
did not cover single-round refutation protocols; RF.0 adds that search
to §1 before any novelty is claimed for the protocol.

**Method and limits.**  Web searches on 2026-12-19 over arXiv, the
FMBC/AFT proceedings (Dagstuhl), vendor documentation and project
pages, for each topic in PB.1's unit text.  Every entry below was read
at least to its abstract unless it says otherwise.  This is a search,
not a systematic review: an absence below means "not found", not "does
not exist", and the search is repeated before anything is submitted
(PB.2).  The December 2026 audit wrote its related-work table from
memory; §6 marks each of its novelty claims confirmed, narrowed or
withdrawn against what was found.

## 1. Dispute protocols and their mechanisation

* **Kalodner et al., "Arbitrum: Scalable, private smart contracts",
  USENIX Security 2018.**  The interactive bisection game and the
  one-step proof Knomosis's two-party game follows.  Paper argument, no
  mechanisation.
* **Canetti, Riva and Rothblum, refereed delegation of computation
  (2011 onwards).**  The theory under every bisection game: with one
  honest server among several, the referee learns the right answer.
  Paper proofs.
* **Al-Bassam, Sonnino and Buterin, "Fraud and Data Availability
  Proofs" (arXiv 1809.09044, 2018).**  A state root after each short
  period of transactions; a fraud proof is one period with witnesses
  for the state it touches, and a light client re-executes it.  The
  oldest single-round design found, and the pattern RF follows.  Paper
  proofs (the last fifth of the paper was not read).
* **Optimism's first version.**  Re-executed one whole transaction on
  L1; replaced by a bisection game because of contract-size and gas
  limits.  RF keeps the step small instead.  Known from secondary
  sources only.
* **Seres, Glaeser and Bonneau, "Naysayer Proofs" (ePrint 2023/1472).**
  Accept a succinct proof optimistically and let anyone show its error
  in one message.  Defines correctness and soundness of such a proof;
  `refute_sound` and `refute_complete` are the same pair for a state
  transition.  Nothing mechanised.
* **Kailua (RISC Zero) and OP Succinct Lite.**  Single-transaction
  disputes by validity proof, in production use.  They need a prover and
  trust its verifier.  A 2025 review (ethresear.ch 23132) names the
  costs of the shape: racing watchers, and a cheat that refutes itself.
* **"BoLD: Fast and Cheap Dispute Resolution", Offchain Labs, AFT 2024
  (arXiv 2404.10491).**  The all-vs-all protocol the owner chose
  on 2026-12-11 and replaced on 2026-12-22.  Safety, honest-cost and completion-time results under
  a collision-resistant hash, with stake sizing for a resource ratio;
  the multi-level optimal-adversary argument is stated as belief, not
  proved.  All proofs are prose; no machine-checked proof is mentioned.
  RF.0 says why it was replaced and takes its stake-sizing argument.
* **"Dave: a decentralized, secure, and lively fraud-proof algorithm",
  Cartesi (arXiv 2411.05463), and Cartesi's permissionless refereed
  tournaments.**  The other Sybil-resistant design; paper proofs.
  `refutation_protocol_design.md` §9 compares it with one-transaction
  refutation, since both answer the spoiler attack GM.4 records.
* **"Specular: Towards Secure, Trust-minimized Optimistic Blockchain
  Execution" (arXiv 2212.05219).**  Argues for a minimal, client-diverse
  one-step proof over an existing EVM client.  Design, not
  mechanisation.
* **Ceresa and Sánchez, "Towards a Mechanization of Fraud Proof Games
  in Lean", FMBC 2025 (OASIcs vol. 129, paper 5; artefact "Fraud Proof
  Games", leanfpgames).**  The closest prior work found.  Lean 4
  mechanisation of two-party arbitration games from refereed
  delegation: winning strategies for an honest challenger and an
  honest defender, games over finite binary trees for data
  availability and membership, and game transformations.  The step
  being disputed is abstract; there is no state commitment and no
  concrete one-step verifier.  It is two-party, not all-vs-all.
  **RF must cite it**, though its game abstractions no longer apply:
  a one-transaction refutation has no game.
* **Capretto, Ceresa and Sánchez, "Future Monitors in Optimistic
  Rollups", FMBC 2026.**  New fraud-proof games with paper proofs;
  names extending the Lean library above as future work.  Confirms the
  group is active in exactly this area.
* **`Tongji708A/verified-arbitrum` (GitHub).**  Described by its
  repository as a Lean 4 verification of the 2018 Arbitrum bisection
  game and of 1-of-m AnyTrust optimistic safety.  **Not read:** the
  page fetch was rate-limited twice and the repository is outside this
  session's GitHub scope; re-check before RF.0 lands.  On its
  description it is two-party and pre-BoLD.  Searched for again on
  2026-12-23: no search result, still not read.
* **Optimism fault proofs (Cannon, `MIPS.sol`).**  The one-step proof
  is a MIPS interpreter on L1 against a Go program.  Runtime
  Verification's Kontrol reports cover the OP pausability mechanism and
  `OptimismPortal`, not the MIPS step; no mechanised one-step soundness
  was found.

**Not found:** any machine-checked proof of BoLD, of Dave, or of any
all-vs-all dispute protocol, or (2026-12-23) of any single-round
refutation protocol; any mechanised soundness proof of a
rollup's one-step verifier against a state commitment.

## 2. Authenticated data structures and hash assumptions

* **Lochbihler and Marić, "Authenticated Data Structures as Functors
  in Isabelle/HOL", FMBC 2020.**  Merkle functors closed under
  composition, applied to Canton's transaction trees.  Symbolic model:
  hashing is taken to be injective; the authors note the
  "result or a collision" disjunction (after Brun and Traytel) as the
  stronger form.  Sparse Merkle trees appear only in related work
  (White's Coq formalisation).
* **Cassez, "Verification of the Incremental Merkle Tree Algorithm
  with Dafny", FM 2021 (arXiv 2105.06009).**  The deposit-contract
  incremental tree; functional correctness, hash abstract.
* **Sato et al., "Verification of a Merkle Patricia Tree Library Using
  F*" (arXiv 2106.04826).**  Tezos's Plebeia: invariants, storage
  (de)serialisation, and collision resistance relative to blake2b.
* **`ubt` (Rust crate, EIP-7864 unified binary tree), Rocq proofs via
  rocq-of-rust.**  Inclusion soundness and completeness and exclusion
  completeness over a sparse binary tree linked to the Rust code; hash
  collision resistance, preimage resistance and the zero-hash
  conventions are **axioms**, globally stated.
* **Kim, "Soundness of the GKR Protocol for Sparse-Merkle Updates, with
  a Machine-Checked Core" (arXiv 2610.05335, Isabelle/HOL, 2026).**
  Hashes are parameters with no assumptions; because the deployed node
  hash is shown NOT collision resistant, security rests on a scoped
  position-binding assumption about the tree instead.  The closest
  relative of `CollisionFreeOn` found: an assumption stated about what
  the proof actually uses rather than a global property of the hash.

**Not found:** a mechanised sparse-Merkle *multiproof* (several cells
opened against one shared sibling list with a derived wire length), or
a mechanised path-compressed SMT of the kind RX.8a builds.

## 3. Executable specifications and conformance testing

* **Knispel, Melkonian, Chapman et al., "Formal Specification of the
  Cardano Blockchain Ledger, Mechanized in Agda", FMBC 2024.**  Each
  transition relation is proved computable, compiled to Haskell, and
  run against the production ledger on randomly generated
  environments, states and signals, with translation functions where
  the representations differ.  The closest methodological relative of
  MX: Knomosis has hand-picked vectors where Cardano has generators,
  which is the gap MX.1 to MX.4 close.
* **Ethereum consensus specifications** (executable Python, with
  generated test vectors consumed by every client) are the other
  widely deployed instance of the pattern.

## 4. EVM and Yul semantics, and Rust extraction, in Lean 4

* **Nethermind, EVMYulLean (blog of 2026-02-06).**  EVM model aligned
  with Cancun, passing 22,330 of 22,332 Cancun execution tests;
  precompiles through FFI.  The Yul model omits gas, `CREATE*`, the
  `EXTCODE*` and `CODE*` opcodes and `SELFDESTRUCT`.  Integration into
  Nethermind's **Clear** (Yul verification framework) is described as
  a proposal.  MV.0 must check whether `SmtMultiVerifier.sol`'s walk
  stays inside the covered fragment (it uses no omitted opcode).
* **Aeneas / Charon and Hax** extract Rust to Lean 4.  Klaus, Conejero
  and Tolmach, "A Rust-to-Lean Verification Pipeline with AI Provers:
  An Experience Report" (arXiv 2605.30106, 2026), used them on Plonky3
  and RISC Zero code (including a Merkle inclusion verifier) with AI
  provers, and reports toolchain drift and extraction limits — the
  risks MV.0's spike should measure on the CBE codec.

## 5. AI-written proofs and their failure modes (for PB.5)

* The 2026 experience report above (§4) and dataset studies such as
  "Faults in Our Formal Benchmarking" (arXiv 2606.29493) report defects
  in AI-produced or AI-evaluated Lean, and long-horizon agent work such
  as LeanMarathon (arXiv 2606.05400) reports scale.  None found studies
  vacuous headline theorems, allowlisting gates or documentation drift
  in an agent-written verification codebase of this size, which is
  PB.5's subject; PB.5 must position against these.

## 6. The audit's novelty claims, re-checked

| Claim (December 2026 audit) | Verdict | Basis |
|---|---|---|
| No comparable mechanisation of an optimistic-rollup single-step verifier | **Confirmed, narrowed.**  Game-level mechanisations exist (§1: Ceresa and Sánchez; verified-arbitrum by its description); none found mechanises the one-step verifier over a concrete state commitment.  Paper A's claim is the verifier and commitment, never the game | §1, §2 |
| A mechanised all-vs-all protocol (paper A2) would be stronger than paper A if no prior mechanisation of BoLD exists | **Superseded 2026-12-22** (the protocol is now one-transaction refutation; RF.0 repeats the search). **Confirmed as of 2026-12-19**: none found.  A2 must cite the Lean arbitration-game library and say what all-vs-all adds | §1 |
| Scoping collision resistance to the hashed set is a point "many formalisations get wrong" | **Narrowed.**  Global injectivity or global axioms are common (Lochbihler and Marić; `ubt`), but scoped assumptions exist (the GKR paper's position binding; the collision disjunction of Brun and Traytel).  A design merit to state, not a contribution to claim | §2 |
| Cardano's Agda ledger is the closest methodological relative, with generators where Knomosis has hand-picked vectors | **Confirmed** | §3 |
| EVM/Yul semantics and Rust-to-Lean extraction now exist in Lean 4 | **Confirmed**, with the gaps in §4 (Yul fragment; Clear integration proposed, not done) | §4 |
| BoLD and Dave carry paper proofs of their bounds | **Confirmed** for BoLD (prose proofs; one multi-level step stated as belief) | §1 |
| The repository's failure record is unusual data for an experience report (paper B) | **Confirmed, narrowed**: AI-proof experience reports exist (2026); none found on this failure class at this scale | §5 |
| Knomosis's game is the pre-BoLD single-challenger design | Not a novelty claim; recorded in `docs/TRUST_MODEL.md` (GM.4) | — |

## 7. What this changes in the plan

* RF.0 cites this file and Ceresa and Sánchez (FMBC 2025), and searches
  for prior single-round refutation protocols (added 2026-12-22).
* MV.0 cites this file and checks the EVMYulLean Yul fragment against
  the target before choosing it.
* PB.2's contribution list stays as written: every item in it is on
  the "not found" side of §1 and §2.
