# Proofs about the contracts' bytes

This package proves that the bytes of an L1 contract do what the Lean
specification says (remediation plan §11.3,
[design](../docs/planning/evm_verification_design.md)).  The Solidity
source and its compiler are not trusted: the proofs start from the bytes
that `solidity/` compiles to.

It is a package of its own because it needs Mathlib, an EVM in Lean
([Jaune](https://github.com/skbaek/jaune)), a certificate checker
([Blanc](https://github.com/skbaek/blanc)) and a newer Lean than the
kernel, which has no dependencies.  Nothing in the kernel imports it.

## What is proved

| Contract | Function | Theorem |
|---|---|---|
| `KnomosisStepVMRoot` | `SmtMultiVerifier._join` | `join_enter`: it returns `join`, for all inputs; `joinHash_wordBytes`: `join` is the specification's `joinHash` over keccak-256 |
| `KnomosisStepVMRoot` | `SmtMultiVerifier.roots`, once the opened cells are hashed | `roots_enter`: where the proof's arrays are in the call data, at least one cell is opened, there are at most 32 cells with the witnesses, and `SmtMultiProof.root` over keccak-256 gives the claimed root before, it returns the root after; everywhere else it reverts |
| `KnomosisStepLaws` | the whole contract, from the first byte of a call | `room_answers`, `swap_answers`, `deal_answers` and `trade_answers`: on the opened cells of a room, swap or deal action or of a trade by a room's agent, it says whether the action fits its cells and whether the ledger's law applies, with the new value of each cell of a room, a swap or a deal, or it reverts and the cells make no state |
| `KnomosisLawGate` | the whole contract, from the first byte of a call | `gate_answers`: on the opened cells of an action by or about a room's agent, its budgets or a payment to all members, it says whether the action fits and whether the ledger's law applies, with the new value of each cell of those records, or it reverts and the cells make no state |
| `KnomosisStepVMRoot` | the whole contract, from the first byte of a call, with its calls to `KnomosisStepLaws` and `KnomosisLawGate` | `contract_correct`: on a call that poses a step of the ledger, it returns the root that `verifierPostRootMultiWith` over keccak-256 computes and whether the action applies, or it reverts and the call holds no readable bundle that the verifier accepts; `honest_short`: no honest bundle is too long for it |

The theorems are about runs that do not halt exceptionally, under any gas
rules, those of EIP-8037 included.  A run that is out of gas or stack is a
revert to its caller.  `contract_correct` assumes that keccak-256 has no
collision among one call's own inputs (`CollisionFree`), that slots 0 and 1
hold addresses where a call runs the bytes of `KnomosisStepLaws` and of
`KnomosisLawGate` and does not halt exceptionally (`InPlace`), and, for a
juror's ballot, that the ledger's hash of the seat is its keccak-256
(`DrawAgrees`).

## How it works

1. `lift.sh` builds the contracts as a deployment does (`make step-verifier`)
   and runs Blanc's `lift.py`, which turns the bytes into a program with
   functions and a certificate that the two agree.  Neither is trusted.
2. Lean's kernel checks the certificate (`cert_check`).
3. `Knomosis/Evm/Interp.lean` runs such a program without counting gas, and
   `Sound.lean` proves that every run of the bytes that does not halt
   exceptionally ends as the interpreter says (`bytes_sound`).
4. `Ends.lean` has one rewriting rule for each instruction.  The tactic
   `steps` uses them to turn a goal about a function into one about the
   values it returns.
5. `Knomosis.lean` fails to build if a theorem rests on an axiom other than
   `propext`, `Classical.choice` and `Quot.sound`.

## Running it

```bash
./check.sh
```

It needs forge, solc 0.8.39 at `/usr/local/bin/solc` and elan, about 5 GB
of memory and, the first time, 45 minutes on four cores.  Mathlib comes
compiled from its cache.  Afterwards `lake build` checks what changed.

When a contract's bytes change, `lift.sh` numbers its functions anew.  The
names in `Knomosis/<contract>/` say which number is which function.  The new
bytes' hash goes in `solidity/script/DeploySepolia.s.sol`, which deploys no
others; `check.sh` compares the two and prints the hash to write there.
