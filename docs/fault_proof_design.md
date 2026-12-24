<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# How L1 checks a step: design rationale

Why the contract that re-runs actions looks the way it does, in plain
language.  How claims, refutations and settlement work, and why, is in
[`planning/refutation_protocol_design.md`](planning/refutation_protocol_design.md);
operating it is in [`fault_proof_runbook.md`](fault_proof_runbook.md).  The
formal content is in `LegalKernel/FaultProof/`.

## 1. What is trusted

A state root becomes final when a claim of it has stood for seven days.
That is right if one honest party replays the L2, sees every false claim
and gets one transaction into L1 within that time
(`ClaimChain.settled_root_true`).  Nobody has to be appointed for it, and
a claimant who makes only true claims cannot lose its bond
(`honest_bond_safe`).  `TRUST_MODEL.md` lists everything else a user
relies on today.

## 2. Why L1 re-runs whole actions

Rollups that run EVM programs prove one machine instruction on L1, because
their transactions do not split into larger steps that a contract could run.
A Knomosis action is already one small step: a transfer opens seven cells.
So `KnomosisStepVMRoot` runs an action as a whole.

- There is no emulator, and nothing to bisect: a disputed segment of
  eight slots fits one transaction.
- What L1 runs is `stepFunction` (`FaultProof/ProductionApply.lean`), the
  same semantics the L2 applies: the epoch advance for the log index, then
  the action with its budget, the bridge's cells included.
- A new law needs its write set and its writes in `StepWrites.sol`, and
  rows in the cross-stack corpora.
- `distributeOthers` and `proportionalDilute` write a cell for each
  recipient, and nobody can show L1 that a recipient was left out.  The
  step contract refuses them, and a deployment whose policy table admits
  them is refused (`faultProofOnly`).

## 3. Why a compressed tree and one proof format?

The L1 holds a 32-byte root and nothing else, so it must recompute the
post-state root from the cells a step writes and a proof.  A hash of the
encoded state cannot be updated that way; a Merkle tree can.

**The keys are hashed cell identities**, 256 bits long, so nobody can
steer two cells into one long shared path cheaply.  A plain sparse tree
over such keys charges 256 hashes per path at any size.  Here a subtree
that holds one entry has that entry's leaf as its hash, so a path costs
about log2 N hashes.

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

**One proof opens everything.**  All the cells of an action, those it only
reads included, share one `SmtMultiProof`.  A single-cell opening is the case
of one cell.

The proofs are `SmtMultiProof.root_proveCells` (an honest proof walks to
the root), `opens_of_root` (a proof that does so opens the tree's own
cells), `opened_unique` and `root_of_agree` (the same proof yields the
post-state root), in `LegalKernel/FaultProof/SmtProof.lean`.
