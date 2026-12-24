<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Trust model: what an end user trusts today

This page states what a user of Knomosis has to trust **as the code
stands on `main`**, not as the design intends.  Each line names the
remediation-plan unit (`docs/planning/remediation_plan.md`) that removes
it, or says it is a named assumption that stays.  When a unit lands, it
deletes or rewrites its line in the same pull request.

Nothing is deployed: no contract is live on any network, so today these
are properties of the code, not of a running system.

## Operators and keys

| You trust | Why, today | Removed by |
|---|---|---|
| **The holder of a turn** | For the six minutes of a turn one node orders the signed actions, and it can leave some out or take none.  Anybody can have a seat with a bond (`KnomosisSequencerBond`), and the turns are drawn, so the next one goes to somebody else.  An action it has promised costs it the bond if it is not posted.  The L1 queue reaches the ledger past every holder, and so do batches of signed actions that anybody relays (`relayed_included`). | Tested on the real contracts with one silent, one censoring and one that breaks its promises, then none at all (`live_sequencers.rs`) |
| **One attestor key on the withdrawal path** | `KnomosisBridge` pays `withdrawWithProof` against roots signed by the immutable `attestor` (`KnomosisBridge.sol`), not against the roots `KnomosisClaimChain` has settled.  The claims are not on the funds path. | BF.1 (withdrawals read the settled root), BF.2 (attestor, `submitStateRoot` and `revertToPriorRoot` removed) |

### Privileged roles (inventory)

Every address with a power the public does not have, as `main`
constructs it.  No role is upgradable or rotatable: replacing a holder
means a migration (`KnomosisMigration`, with its 30-day grace window).

| Role | Contract | Can do | Cannot do | Held by |
|---|---|---|---|---|
| `boldCircuitBreaker` | `KnomosisBridge` | `closeBoldCircuit` / `openBoldCircuit`: pause and resume BOLD deposits | move funds, change roots or immutables, touch the ETH leg or withdrawals | an M-of-N `KnomosisRoleMultisig` (floor 2) confined to those two functions |
| `boldAdmin` | `KnomosisBridge` | `setBoldTvlCap` within `[0, tvlCap]` | everything else | its own M-of-N `KnomosisRoleMultisig` confined to `setBoldTvlCap` |
| `ammDisasterRecovery` | `KnomosisBridge` | `emergencyDisableAmm`, one way: deposits stop funding the swap pool | stop or touch the pool on L2, or anything else | `KnomosisAmmDisasterRecoveryMultisig`, 3-of-N floor |
| `approvedAdjudicators` | `KnomosisDisputeVerifier` | sign dispute verdicts | act below the quorum | a committee with an explicit quorum |
| `sequencer` | `KnomosisSequencerStake` | take its stake back when no dispute is open | post in a turn, which needs a seat like anybody's | the stake backs the first dispute verifier, and both go with BF.6a |
| `attestor` | `KnomosisBridge`, and through `predecessor.attestor()` the `KnomosisMigration` record | sign the roots `withdrawWithProof` pays against; sign a migration | activate a migration before its 30-day grace window | one key (above) |

`DeploySepolia` deploys the role multisigs and checks that each
target pins its multisig; a real broadcast refuses
derived placeholder signers and the retired single-address variables.
The contracts themselves accept any address for these roles (as for the
AMM multisig), so a deployment made with another script must keep the
same discipline.

| You trust | Why, today | Removed by |
|---|---|---|
| **A quorum of each emergency role** | The two reversible emergency roles are M-of-N multisigs, so one stolen key can no longer pause BOLD deposits or move the BOLD cap; a colluding quorum can, and no role can be rotated without a migration. | BF.6a (every role in the inventory is deleted, the multisigs and signed migrations included; fixed limits and public triggers replace them), BF.6b (the L2 paths they fed).  What replaces this trust is stated by those units: with no role left, nobody can pause or rescue the contracts, so a bug that pays out wrongly is unrecoverable, and no deployment holds real money before MV.2 proves the refutation path and MV.3 the other contracts that hold or release funds.  A chain that only stops settling is covered by a fixed rule: after 30 days anyone may close the bridge, and users are paid from the last settled state (BF.8a, BF.8b) |

## Data availability and censorship

| You trust | Why, today | Removed by |
|---|---|---|
| **Somebody to keep the blobs** | A node reaches every state root from L1 and a beacon node alone, with no word from a sequencer, but beacon nodes drop a blob after about 18 days.  A node that comes later needs the blobs from somebody who kept them, and nothing keeps them yet. | DA.8 (two archives), DA.9 (this line rewritten to blob retention, at least one archive that keeps the data of an unsettled period (DA.8), and the KZG assumptions) |
| **Someone to bring your transaction to L1** | Not the sequencer.  L1 has a queue that asks none: `KnomosisInbox.enqueue` gives an action its turn, its L1 caller authorises it, and every node runs it there (`queued_runs`).  A user with only an L2 key needs one node that relays, `knomosis-l1 --relay`: it brings an action to L1 that no sequencer has run within a turn, and needs no seat for it (`relayed_included`).  A costly flood can delay both, and nobody can refuse them. | Tested on the real contracts with every sequencer stopped (`live_sequencers.rs`) |

## Disputes

| You trust | Why, today | Removed by |
|---|---|---|
| **That one honest party watches** | A claim that nobody refutes for seven days settles.  If one honest party refutes every false claim in time, every settled root is the true one (`settled_root_true`). | Stays: it is the assumption of an optimistic rollup.  `knomosis-l1 --watch` is the watcher, DG.8 pays for it from fees |
| **The hand-written refuter** | `KnomosisRefuter` reads the slots and decides admission as Lean does on every random segment tried, but nothing proves the contracts equal to the model. | MV.1 and MV.2 (a verdict on every input, proved) |

## Governed rooms

| You trust | Why, today | Removed by |
|---|---|---|
| **A room's registrar to admit the right members** | The registrar alone writes the member list, so a dishonest one can admit accounts of its own and win a later vote.  It cannot vote for a member, change a vote that is already open or touch the treasury: along every run a vote counts once, the tally is the votes cast, and a treasury falls only by payouts that passed their vote (`vote_counted_once`, `tally_eq_votes_cast`, `treasury_outflow_requires_enactment`).  Nobody holds a treasury's key (`treasury_keyless`). | Stays, by design: the list says who a person is, which the ledger cannot check.  Every role is public, the steward can cancel a payout, and the members can vote the registrar out. |

## Code and mirrors

| You trust | Why, today | Removed by |
|---|---|---|
| **Hand-written Solidity and Rust mirrors** | The L1 verifier and the Rust runtime re-implement the Lean model by hand.  `executeStepToRootMulti` is checked against Lean on twenty corpus probes; no mirror is proved equal to its Lean specification. | MX (generated differential corpus over every adjudicable kind), MV.1 (the step derivations proved equal to their Lean specification; required for M4), MV.2 (the whole refutation path) and MV.3 (the claim chain, inbox, payout, sale and exit), both required for M5 |
| **The Lean compiler and the extern shims** | Proofs are about the Lean terms; the binary is what the Lean compiler emits plus the C/Rust adaptors behind `@[extern]` (`knomosis_verify_ecdsa`, the keccak hash).  `hash-check` / `verify-check` and `scripts/verify_release_crypto.sh` check that the production adaptors are linked; nothing proves the compiler or the adaptors correct. | Named assumption; stays (plan §15.1) |
| **The Rust host, gateway and indexer** | They are tested, not verified. | Named assumption; stays (plan §15.1) |

## Named cryptographic assumptions

These stay; they are not formalised (plan §15.1).

- **secp256k1 ECDSA** is EUF-CMA secure (`Authority.Crypto.Verify`,
  an `opaque`).
- **keccak-256** is collision-resistant on the pre-images a theorem
  hashes.  In Lean the hash is an unknown function: `hashBytes` and
  `hashStream` are built on the `opaque` digests
  `Runtime.hashDigest` / `Runtime.hashStreamDigest`, whose only
  stated property is their type, a 32-byte `Digest` (so
  `hashBytes_size` holds for every implementation).  No proof can
  unfold them to the FNV-1a-64 fallback (a build-time pin in
  `LegalKernel/Test/Runtime/Hash.lean` fails if one could).  A theorem
  that needs collision resistance takes it as the hypothesis
  `Bridge.CollisionFreeOn S hashBytes`: `hashBytes` is injective on
  the finite list `S` of pre-images that theorem hashes, nothing
  more.  A global injectivity hypothesis would be refutable (unboundedly
  many inputs, 2^256 outputs) and so vacuous; `CollisionFreeOn` is
  satisfiable, with exhibited witnesses.  At run time
  `@[extern "knomosis_hash_bytes"]` and `"knomosis_hash_stream"`
  route to the linked adaptor: keccak-256 in a release build
  (`scripts/verify_release_crypto.sh`), the FNV fallback otherwise,
  which `knomosis hash-check` and the host's start-up check refuse.
- From DA onward: **KZG position binding**, the Ethereum trusted
  setup, the point-evaluation and BLS12-381 precompiles, and the
  soundness of batching cell proofs under a hash-derived challenge.

## What the kernel itself defends

The kernel's own guarantees hold under the assumptions above and do
not depend on any operator: a transition whose precondition fails
leaves the state unchanged (`impl_noop_if_not_pre`), invariants are
preserved inductively (`invariant_preservation`), execution is
deterministic, and no signed action or L1 deposit is applied twice along
a runtime trace (`nonce_never_reused`, `deposit_never_reapplied`).  Bridge accounting holds over every runtime trace
(`chain_conserves`, `chain_solvent`, `chain_accounting_equation`) under
one deployment obligation, `BridgeBackedPolicy`: the policy table
authorises no unbacked supply mover (mint, burn, reward, the bulk pair)
on a bridged resource.  The `knomosis` binary's table meets it for ETH
and BOLD by proof (`Bridge.binaryTable_bridgeBacked`); a deployment
that ratifies any other table must show the same, and
`decide (BridgeBackedPolicy bridged t)` checks it.

No law binds an action's principal (a transfer's sender, a
withdrawal's sender, a key replacement's actor, a reserve swap's user)
to the key that signed it: that binding is the policy table's job.  The
binary's table makes it for every signer without a row
(`Bridge.binaryRule_allows`, `signerBinding`), and its rows bind their
own signers, so a registered key moves only its own balance
(`Bridge.binaryTable_agrees`).  A deployment that ratifies another
table owes the same binding.  For keys the result is a theorem: an
account's key changes only by an action signed with the key it had or
queued by its own L1 address (`Runtime.key_changes_only_by_owner`), and
no key of the bridge's exists that could give it another.  That the gas pool
always covers the unspent budgets (`Bridge.pool_covers_unspent_budget`)
holds under a second obligation, `PoolGuardedPolicy`: nobody is authorised
an action that takes the pool's ETH but by selling budget.  The binary's table
meets it by proof (`Bridge.binaryTable_poolGuarded`).  Out of scope: compromise of the host operating
system or hardware, a soundness bug in Lean's type checker, and
liveness of the network that carries transactions to the sequencer.
