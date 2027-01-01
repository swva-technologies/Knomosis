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

**Status: approved by the owner on 2026-12-23, with the work to start
after the dispute protocol.  The trial of section 6 ran on our own bytes
on 2026-12-23 and passed all four steps.**

## 1. The verdict

- **Target:** the deployed bytecode of `KnomosisStepVMRoot`, the contract
  that computes the root after a step, and of the two that it calls:
  `KnomosisStepLaws` for the laws of rooms, swaps and deals (since
  2026-12-24) and `KnomosisLawGate` for those of a room's agent, its budgets
  and payments to all members (since 2027-01-01).  The theorem says that on every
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

**Tried on our side:** what MV.1b compares the walk with, the state tree
and its proofs (`LegalKernel.FaultProof.SmtProof` and all it imports),
builds on Lean v4.37.1 as well as on ours.  One package can therefore
import our specification and their semantics, and the kernel's own
toolchain need not move.  The cells and the step functions need a few
proofs written in a way that both versions accept, which MV.1c does.

**The hash.**  Every fault-proof theorem holds for any `H` with 32-byte
outputs (`Hash32 H`), so MV takes `H` to be Jaune's `keccak256`, a plain
Lean function.  The collision hypothesis stays what it is in
`docs/TRUST_MODEL.md`.

**Amsterdam.**  No theorem of theirs covers the fork expected on
2027-01-26.  MV.1 has to state which fork's rules it is proved under, and
a deployment after the fork needs a Jaune that has it.

## 5. The two other candidates

**An L1 interpreter of laws compiled to an intermediate form: no.**  It would spare a new proof for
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

It ran on 2026-12-23 in a scratch directory, on Blanc at commit 7ae11a1
and Lean v4.37.1, with four cores and 15 GB of memory.

| Step | Pass mark | Result |
|---|---|---|
| 1. Lift a wrapper of `SmtMultiVerifier.roots` | The checker accepts the certificate | Accepted: 2,896 bytes, 50 s, 3.0 GB |
| 2. Lift both large contracts whole | One entry's check under 8 GB | All entries of `KnomosisStepVMRoot` (318) in 600 s and 5.2 GB, of `KnomosisAdmission` (324) in 393 s and 4.4 GB |
| 3. `reverseBytes` and `leafHash` from the bytes | A day | Proved, in under an hour |
| 4. The loop of `_climb` equals the walk along one path | A week | Proved the same day, about 40 minutes after step 3 |

Every theorem rests on `propext`, `Classical.choice` and `Quot.sound`
only.

**What step 4 says.**  From any state of the loop, the deployed code
reverts exactly where the climb refuses a lone leaf.  Otherwise it returns
the climb's two hashes, leaves the cursor where the climb leaves it, and
touches no other memory above the scratch space.  The climb it is compared
with goes one level at a time, so the proof covers the code's jump over
runs of empty siblings, its reload of the mask word and the five functions
it calls.
The climb is stated over 256-bit words; tying it to `multiWalk` over byte
strings is part of MV.1b.

**The method that worked.**  Blanc's own proofs track gas and the whole
machine.  Ours do not need to: 700 lines give a gas-free interpreter for
the lifted program, its agreement with every run of the bytes that does
not halt exceptionally, and one rewriting rule for each instruction.  A
goal about a function then rewrites to the values it returns, and what is
left is arithmetic.  Loops are ordinary inductions.

**What that leaves out.**  A run that halts exceptionally, by running out
of gas or stack, is a revert to its caller, so equality does not need it.
That an honest input never does so is the gas bound, and belongs to MV.2.

**Found on the way.**  `solc` appends a metadata hash to the bytes.  A
byte of it can look like a jump target, and in `KnomosisStepVMRoot` one
did, so the lifter refused the contract.  Built without metadata
(`cbor_metadata = false`, `bytecode_hash = "none"`) it lifts, and is 54
bytes shorter.  MV.1a makes that the release setting.

The bytes also depend on what is compiled along with a contract: `solc`
names the functions of its intermediate code after numbers that count over
all files, and with `via_ir` the optimizer can choose otherwise when they
change.  So the proofs are about each contract compiled alone, and the
deployment script deploys those bytes and refuses others
(`make step-verifier`).

**The size of the rest.**  The certificate of `KnomosisStepVMRoot` has
25,199 nodes.  The climb and its helpers are about 570 of them, 2%, and
took about 420 lines.  At that rate the contract is some 20,000 lines,
less what repeats: its cell derivations share their decoding.  Two things
the climb did not exercise will cost more than the rate says: arrays of
structs in memory, which need a separation argument, and the long
decoding of calldata.  The published proofs of contracts this size took 18
to 30 hours of agent time, and nothing in the trial points to a different
order.

## 7. What follows for the plan

MV.1 splits into these units, each of size L.

| Unit | What |
|---|---|
| MV.1a | `verification/`: the pinned dependencies, the interpreter layer of section 6, the gates, builds without metadata, and a certificate for the release bytes regenerated and compared in CI |
| MV.1b | The walk: `SmtMultiVerifier.roots` equals `SmtMultiProof.root` |
| MV.1c | The derived cells: `StepWrites` equals `derivedCellValue`, kind by kind |
| MV.1d | The entry point: calldata decoding, the verdict on every input |
| MV.1e | `KnomosisStepLaws`, the contract that the step contract asks about rooms, swaps and deals (added when SR.1 split it off), and `KnomosisLawGate`, which it asks about a room's agent, its budgets and payments to all members (added with GL.9e) |

MV.2 adds `KnomosisAdmission`, the slot reader and the refuter by the same
method.  There the BLS12-381 precompiles stay assumptions, as planned.

## 8. The step contract is its specification

The owner approved both statements on 2026-12-25; the first has since
changed, with deals and juries and with the second contract of laws.  Their text is in
`verification/Knomosis/Contract.lean` and `StepVMRoot/Honest.lean`.

- `contract_correct`.  Take any call of the deployed `KnomosisStepVMRoot`
  whose call data pose a step of the ledger.  If it returns, it returns the
  root that `verifierPostRootMultiWith` over keccak-256 computes from the
  bundle in the call data, and whether the action applies.  If it reverts,
  the call data hold no bundle that can be read and that the verifier
  accepts.
- `honest_short`.  An honest bundle has at most 24 cells and witnesses.  The
  contract refuses more than 32, which the specification does not.

The first assumes four things: keccak-256 has no collision among one call's
own inputs (`CollisionFree`); the call data are shorter than 2^25 bytes; slots
0 and 1 of the step contract hold addresses where a call runs the bytes of
`KnomosisStepLaws` and of `KnomosisLawGate` and does not halt exceptionally
(`InPlace`); and, for a juror's ballot, the number that the ledger draws for
the seat is the keccak-256 of the same bytes (`DrawAgrees`).  What the bytes
of those two contracts answer is proved: `room_answers` and `deal_answers`
(`StepLaws/Law.lean`), `swap_answers` and `trade_answers`
(`StepLaws/SwapLaw.lean`), and `gate_answers` (`LawGate/Law.lean`).  A
function that two of the contracts share is proved in one of them and
carried to the other by `Shared.enter` (`Evm/Shared.lean`).  It holds
under any gas rules, those of EIP-8037 included.  A run that is out of gas is
outside the theorem and belongs to MV.2.

The proofs found two places where `SwapSteps` left the specification, both
only on cells that no ledger reaches: an order whose total passes the size
limit, and a round that says it has no order left.  Both are fixed, and the
generated corpus now draws such cells.  They found one in `DealSteps`, on
cells that no ledger reaches either: a jury round that holds votes before it
begins kept them.  It is fixed.

## Sources

- [Verifying deployed bytecode against executable EVM semantics](https://arxiv.org/abs/2610.19764)
- [Foundational refinement proofs for EVM bytecode](https://arxiv.org/html/2607.26306v2)
- [Jaune](https://github.com/skbaek/jaune) and [Blanc](https://github.com/skbaek/blanc)
- [EVMYulLean](https://github.com/NethermindEth/EVMYulLean)
- [powdr's Yul semantics](https://github.com/powdr-labs/yul-semantics) and [compiler](https://github.com/powdr-labs/yul-compiler)
- [Solidus](https://github.com/paradigmxyz/solidus)
- [Verity](https://github.com/lfglabs-dev/verity)
- [Aeneas](https://github.com/AeneasVerif/aeneas)
