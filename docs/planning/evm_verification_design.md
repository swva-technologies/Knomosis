<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->
# Proving the L1 contracts equal to their Lean model (MV.0)

Remediation-plan unit MV.0 (`docs/planning/remediation_plan.md` §11.3).
It names what MV.1 proves and with which tools.  It starts from
`docs/planning/prior_art.md` §4, which this note overtakes: much of what
follows appeared after it was written.

**Status: draft.  The verdict is "go, if the trial of section 6 passes".
That trial has not run, so nothing below was tried on our own contracts
except where it says so.**

## 1. The verdict

- **Target:** the deployed bytecode of `KnomosisStepVMRoot`, the contract
  that computes the root after a step.  The theorem says that on every
  calldata it returns `verifierPostRootMultiWith keccak256`'s root, or
  reverts where that function has none.
- **Route:** prove the bytes, not the Solidity.  The semantics is Jaune,
  an executable EVM in Lean 4; the proof method is Blanc's, which turns
  bytes into a structured program by a certificate that Lean's kernel
  checks.
- **Where:** a Lake package of its own, `verification/`, that imports
  `LegalKernel`.  The kernel keeps its rule of no external dependencies.

## 2. Why the bytes

What L1 runs is bytecode.  A proof about Solidity or Yul leaves the rest
of the compiler trusted.

| Route | Still trusted | Why not, or why |
|---|---|---|
| **Bytecode on Jaune** | That Jaune is Ethereum's EVM | **Chosen** |
| Bytecode on EVMYulLean | The same for its model | It models the Cancun rules.  Our contracts are compiled for Osaka and call the BLS12-381 precompiles, which came with Prague |
| Yul semantics (powdr) | `solc` from Yul down, 22,912 bytes of it | Easier proofs, a weaker claim |
| Yul, then a verified compiler (Solidus, powdr) | `solc` down to Yul | Solidus calls itself pre-alpha and not for contracts that hold value.  powdr's core does not optimise, and our two largest contracts are 1,664 and 1,533 bytes under the 24,576 limit |
| Contracts written in Verity | `solc` from Yul down | A rewrite of every contract, and still not the bytes |

## 3. Is it within reach?

Two papers of 2026 did this for contracts as large as ours.  The figures
are theirs.

| Contract | Bytes | Proof | Source |
|---|---|---|---|
| Safe | 11,874 | 18 hours of agent time | arXiv 2607.26306 |
| Morpho Blue | 15,623 | 14 hours | the same |
| Uniswap v3 pool | 22,142 | 30 hours | the same |
| Uniswap v4 PoolManager | 24,009 | 27 hours | the same |
| Uniswap v2 pair, Curve pool and six more | 504 to 18,320 | 15 days for all eight | arXiv 2610.19764 |
| `KnomosisStepVMRoot` | 22,912 | | our build |
| `KnomosisAdmission` | 23,043 | | our build |

A proof has to be repaired when the bytes change.  The first paper
reports under two hours for a new version of Safe against 18 for the
first proof.  So MV.1 may start before the contracts are frozen, but it
closes on the bytes of the release.

Ours differ from these in one way that helps and one that does not.  The
step contract has no storage, no calls into other contracts and no
re-entrancy.  Its walk keeps arrays of structs in memory, and we
have not checked how much of that the published proofs had to handle.

## 4. The tools

| | Jaune | Blanc |
|---|---|---|
| What | EVM and block semantics, executable | Certificate checker, its soundness theorems, proof library |
| Evidence | 73,716 of 73,716 execution-spec cases, Byzantium to BPO2 | The contracts above |
| Lean | v4.37.1, seven Mathlib modules | v4.37.1, Mathlib |
| Axioms, as they state | The three we allow, no `native_decide` | The same |
| Licence | MIT | MIT |

Both have one author and change daily.  We pin a commit of each, and the
axiom sweep covers our theorems and all they rest on, so a claim of
theirs is checked here and not believed.

**Tried on our side:** `LegalKernel` builds on Lean v4.37.1 without a
change, an error or a warning (164 jobs, under two minutes).  One package
can therefore import our specification and their semantics.  The
kernel's own toolchain need not move.

**The hash.**  Every fault-proof theorem holds for any `H` with 32-byte
outputs (`Hash32 H`), so MV takes `H` to be Jaune's `keccak256`, a plain
Lean function.  The collision hypothesis stays what it is in
`docs/TRUST_MODEL.md`.

**Amsterdam.**  No theorem of theirs covers the fork expected on
2027-01-26.  MV.1 has to state which fork's rules it is proved under, and
a deployment after the fork needs a Jaune that has it.

## 5. The two other candidates

**An L1 interpreter for the Lex IR: no.**  It would spare a new proof for
each new law.  But it replaces a contract that exists and is tested on
2,000 generated steps by one that does not, an interpreted step costs
more gas than a compiled one, and the size limit is already near.  The
repair figure above removes most of the reason for it.

**The Rust encoder through Aeneas: possible, and not worth it now.**
Aeneas takes safe Rust to Lean 4 and handles loops, slices and fixed-width
integers, which is all the CBE integer codec uses.  But no Rust code
decides where funds go.  A fault in it can stop a node or make its owner
post a wrong root, and the L1 refuses that root.  The generated corpora
keep it in step with Lean.

## 6. The trial

It decides between go and no-go, and runs in a scratch directory.

1. Wrap `SmtMultiVerifier.roots` in a contract of its own and lift its
   bytes.  Pass: Blanc's checker accepts the certificate.
2. Lift `KnomosisStepVMRoot` and `KnomosisAdmission` whole.  Pass: the
   producer finishes, and one entry's check stays under 8 GB.
3. Prove `reverseBytes` and `leafHash` equal to their Lean definitions
   from the bytes.  Pass: done in a day.
4. Prove the loop of `_climb` equal to the walk along one path.  This is
   the hard step.  Pass: done in a week, with a size from which the rest
   can be estimated.

If 1 or 2 fails, the fallback is the same target on Yul semantics, with
the compiler from Yul down named as trusted.  If 4 fails, it is a no-go,
and §11.3 of the plan says what follows: the M4 tag waits.

## 7. What follows for the plan

On a go, MV.1 splits into these units, each of size L.

| Unit | What |
|---|---|
| MV.1a | `verification/`: the pinned dependencies, the gates, and a certificate for the release bytes regenerated and compared in CI |
| MV.1b | The walk: `SmtMultiVerifier.roots` equals `SmtMultiProof.root` |
| MV.1c | The derived cells: `StepWrites` equals `derivedCellValue`, kind by kind |
| MV.1d | The entry point: calldata decoding, the verdict on every input |

MV.2 adds `KnomosisAdmission`, the slot reader and the refuter by the same
method.  There the BLS12-381 precompiles stay assumptions, as planned.

## Sources

- [Verifying deployed bytecode against executable EVM semantics](https://arxiv.org/abs/2610.19764)
- [Foundational refinement proofs for EVM bytecode](https://arxiv.org/html/2607.26306v2)
- [Jaune](https://github.com/skbaek/jaune) and [Blanc](https://github.com/skbaek/blanc)
- [EVMYulLean](https://github.com/NethermindEth/EVMYulLean)
- [powdr's Yul semantics](https://github.com/powdr-labs/yul-semantics) and [compiler](https://github.com/powdr-labs/yul-compiler)
- [Solidus](https://github.com/paradigmxyz/solidus)
- [Verity](https://github.com/lfglabs-dev/verity)
- [Aeneas](https://github.com/AeneasVerif/aeneas)
