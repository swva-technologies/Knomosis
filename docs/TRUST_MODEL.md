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

### Privileged roles (inventory)

None.  No L1 contract compares its caller with an address, beyond whose
money or claim it is and the contracts' calls of one another, and
`solidity/scripts/check_no_roles.py` fails if one starts to.  Limits are
fixed at deployment, and what else may happen is open to everybody.

| You trust | Why, today | Removed by |
|---|---|---|
| **The contracts, for good** | With no role left, nobody can pause, repair or rescue a contract: a bug that pays out wrongly cannot be undone. | MV.2 (the refutation path) and MV.3 (the other contracts that hold or release funds) prove them, and no deployment holds real money before that.  A chain that only stops settling gets a fixed rule: after 31 days anyone may close the chain, and the bridge pays users from the last settled state (`docs/operations_runbook.md` §5) |

## Data availability and censorship

| You trust | Why, today | Removed by |
|---|---|---|
| **Somebody to keep the blobs** | A node reaches every state root from L1 and a beacon node alone, with no word from a sequencer, but beacon nodes drop a blob after about 18 days.  A node that comes later needs them from an archive: `knomosis-l1 --blobs` keeps every blob it reads and gives them to others, and one honest archive is enough, because L1 has each blob's hash. The deployment has to run them (`docs/sepolia_deployment_runbook.md` §6). | Stays: Ethereum does not keep blobs.  One honest archive with the data since the beginning lets anybody rebuild the ledger; for a claim or a refutation, that of the unsettled periods is enough, and `repost` puts those on L1 again |
| **Ethereum** | Everything an account can enforce goes through L1: the queue, claims, refutations and withdrawals.  L1 has to finalise blocks, and to include a transaction that pays enough within the time a rule gives: 7 days for a refutation, some 11 minutes for a posting.  A posting that comes too late can cost the poster its bond, and its users' actions reach the ledger by the next turns or by a relayer. | Stays: it is the assumption of a rollup.  The times are in `docs/fault_proof_runbook.md` §3 |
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

## Deals and juries

| You trust | Why, today | Removed by |
|---|---|---|
| **The keeper of a deal's jury pool** | The keeper alone fills the places.  One that fills them with its own people, and waits four weeks, can win every case of a deal opened after that.  It cannot change who may judge a deal once that is opened (`jury_fixed_at_opening`), vote itself unless it was drawn, or touch a deal's money: a jury's result is one of the two offers (`ruling_is_an_offer`), and only a drawn person who is no side of the deal votes (`juror_is_drawn`), once (`juror_votes_once`). | Stays, by design: the ledger sees accounts and cannot tell people apart.  Both sides name the pool in the terms they sign, and its limits cap the loss |
| **That jurors are honest, and right** | They are known once drawn, and their ballots are public, so somebody can bribe them.  Since the side that loses may appeal, a bribe has to buy eight of fifteen, whose names are public for a week or more.  Honest jurors can also be wrong, and one misleading file misleads them together. | Stays.  A pool's limit on a deal should keep a bribe from paying off, and the side that loses may appeal once |
| **The last L1 proposers before a draw** | A jury is drawn from the randomness of one fixed L1 block, which nobody who calls the inbox can change (`draw_from_fixed_block`).  Whoever proposes the last blocks before it can leave one out and so choose between two draws, or a few more, at the price of the blocks' rewards.  If nobody shows the inbox that block for five hours, a case that was due its draw gets no jury, and the split that both sides signed for that applies. | Stays: it is how Ethereum's randomness works |

Whatever they do, a deal ends by 24 days after its last turn
(`deal_always_closes`), and pays exactly what the ledger holds for it
(`close_pays_what_is_held`).  The first offer in a dispute is public on the
ledger, so the side that answers may see it first.

## Code and mirrors

| You trust | Why, today | Removed by |
|---|---|---|
| **Hand-written Solidity and Rust mirrors** | The L1 verifier and the Rust runtime re-implement the Lean model by hand.  `KnomosisStepVMRoot`, which decides one step, and `KnomosisStepLaws`, which it asks about rooms, swaps and deals, are proved equal to their Lean specification from their deployed bytes (`contract_correct`).  The others are checked on corpora only. | MX (generated differential corpus over every adjudicable kind), MV.2 (the whole refutation path) and MV.3 (the claim chain, inbox, payout, sale and exit), both required for M5 |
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
- **KZG commitments are binding**: nobody can open a blob at a position to
  something it does not hold.  That rests on Ethereum's trusted setup.  The
  contracts read slots and claimed roots through the BLS12-381 precompiles
  and the point-evaluation precompile, and check several openings at once
  under a challenge that is a hash of them all.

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
withdrawal's sender, a key replacement's actor)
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
