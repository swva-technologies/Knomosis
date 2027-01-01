-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel — umbrella module.

Re-exports the library.  From the bottom up:

  * `Kernel`, `RBMapLemmas`: the trusted core (Genesis Plan §4, §8.3).
  * `Conservation`, `Laws.*`: supply, and the laws that move balances
    (§5.3).
  * `Authority.*`: who may sign what, and the one guarded step (§8).
  * `Encoding.*`: the bytes of actions, state and blobs, with their
    round-trip and injectivity proofs.
  * `Events.*`, `Runtime.*`: what a step announces, the log, and the
    theorems over whole runs.
  * `Bridge.*`, `FaultProof.*`: the models of the L1 contracts, and the
    proof that a false state root can always be shown to be false.

Each module's own docstring says what it holds.

Importing `LegalKernel` is the recommended entry point for downstream
modules and tests; do *not* import `LegalKernel.Kernel` or
`LegalKernel.RBMapLemmas` directly except when you specifically need
the trusted-core surface in isolation (e.g. the `tcb_audit` tool of
WU 1.11).

This file may carry **non-TCB** convenience definitions (build tags,
deployment-wide constants).  Anything *trusted* belongs in
`LegalKernel.Kernel` or `LegalKernel.RBMapLemmas`.
-/

import LegalKernel.Kernel
import LegalKernel.RBMapLemmas
import LegalKernel.Conservation
import LegalKernel.Laws.Transfer
import LegalKernel.Laws.NoOp
import LegalKernel.Laws.Deposit
import LegalKernel.Laws.Withdraw
import LegalKernel.Laws.DepositWithFee
import LegalKernel.Authority.Crypto
import LegalKernel.Authority.Action
import LegalKernel.Authority.Identity
import LegalKernel.Authority.LocalPolicy
import LegalKernel.Authority.LocalPolicySemantics
import LegalKernel.Authority.Nonce
import LegalKernel.Authority.SignedAction
import LegalKernel.Authority.TypedAction
import LegalKernel.Authority.Budget
import LegalKernel.Authority.BudgetGate
import LegalKernel.Authority.GovernanceGate
import LegalKernel.Authority.SwapGate
import LegalKernel.Authority.DealGate
import LegalKernel.Authority.RecordGate
import LegalKernel.Authority.PolicyTable
import LegalKernel.Encoding.LocalPolicy
import LegalKernel.Encoding.CBOR
import LegalKernel.Encoding.Encodable
import LegalKernel.Encoding.Action
import LegalKernel.Encoding.Event
import LegalKernel.Encoding.SignedAction
import LegalKernel.Encoding.BlobSlots
import LegalKernel.Encoding.BlobOpening
import LegalKernel.Encoding.PostedAction
import LegalKernel.Encoding.Governance
import LegalKernel.Encoding.Swaps
import LegalKernel.Encoding.DealTerms
import LegalKernel.Encoding.Deals
import LegalKernel.Encoding.State
import LegalKernel.Encoding.StateInjective
import LegalKernel.Encoding.LocalPolicyInjective
import LegalKernel.Encoding.PolicyTable
import LegalKernel.Encoding.BridgeInjective
import LegalKernel.Events.Types
import LegalKernel.Events.Extract
import LegalKernel.Runtime.Hash
import LegalKernel.Runtime.LogFile
import LegalKernel.Runtime.GenesisKeySidecar
import LegalKernel.Runtime.LogConfig
import LegalKernel.Runtime.Decide
import LegalKernel.Runtime.Step
import LegalKernel.Runtime.Reachable
import LegalKernel.Runtime.ExtTransition
import LegalKernel.Runtime.QueuedAction
import LegalKernel.Runtime.KeyOwner
import LegalKernel.Runtime.L1Deposits
import LegalKernel.Runtime.ActionList
import LegalKernel.Runtime.Relay
import LegalKernel.Runtime.PosterPay
import LegalKernel.Runtime.SignedLimits
import LegalKernel.Runtime.WidthGate
import LegalKernel.Runtime.CanonicalReachable
import LegalKernel.Runtime.ReplayProtection
import LegalKernel.Runtime.GovernanceReachable
import LegalKernel.Runtime.SwapReachable
import LegalKernel.Runtime.DealReachable
import LegalKernel.Runtime.AgentReachable
import LegalKernel.Runtime.SharesReachable
import LegalKernel.Runtime.Replay
import LegalKernel.Runtime.EventStream
import LegalKernel.Runtime.History
import LegalKernel.Runtime.Follow
import LegalKernel.Runtime.Disputed
import LegalKernel.Runtime.LogQuery
import LegalKernel.Runtime.Question
import LegalKernel.Runtime.Serve
import LegalKernel.Runtime.CommittedState
import LegalKernel.Runtime.Withdrawal
import LegalKernel.Runtime.Snapshot
import LegalKernel.Runtime.AttestedSnapshot
import LegalKernel.Runtime.Loop
import LegalKernel.Bridge.VerifyAdaptor
import LegalKernel.Bridge.HashAdaptor
import LegalKernel.Bridge.Eip712
import LegalKernel.Bridge.AddressBook
import LegalKernel.Bridge.BridgeActor
import LegalKernel.Bridge.InboxSchedule
import LegalKernel.Bridge.Seats
import LegalKernel.Bridge.Inbox
import LegalKernel.Bridge.State
import LegalKernel.Bridge.Admissible
import LegalKernel.Bridge.Accounting
-- Chain-level bridge accounting (§7.6.4 / §7.6.5): `BridgeAction` and
-- the per-step ledger deltas (`ChainAccounting`), every action's supply
-- class (`SupplyClass`), and conservation, solvency and the escrow
-- identity over the runtime trace (`RuntimeAccounting`).
import LegalKernel.Bridge.Reachable
import LegalKernel.Bridge.ChainAccounting
import LegalKernel.Bridge.SupplyClass
import LegalKernel.Bridge.RuntimeAccounting
-- The policy every deployment of the binary runs, as data.
import LegalKernel.Bridge.PolicyTables
-- The gas pool's ETH covers every unspent budget unit, along every
-- runtime trace.
import LegalKernel.Bridge.GasPoolCover
-- The fault proof: the state's cells and their tree, the per-action
-- write sets, the step's verifier, refutation and the claim chain.
import LegalKernel.FaultProof.Cell
import LegalKernel.FaultProof.CellValue
import LegalKernel.FaultProof.CellStore
import LegalKernel.FaultProof.CellWrites
import LegalKernel.FaultProof.Records
import LegalKernel.FaultProof.RecordSteps
import LegalKernel.FaultProof.CanonicalBounds
import LegalKernel.FaultProof.BoundsReachable
import LegalKernel.FaultProof.Smt
import LegalKernel.FaultProof.SmtWalk
import LegalKernel.FaultProof.SmtProof
import LegalKernel.FaultProof.MultiProof
import LegalKernel.FaultProof.WithdrawalClaim
import LegalKernel.FaultProof.WithdrawalSale
import LegalKernel.FaultProof.ClaimChainExit
import LegalKernel.Runtime.Exit
import LegalKernel.Runtime.ExitCalls
import LegalKernel.Runtime.ExitCover
import LegalKernel.FaultProof.StepVariants
import LegalKernel.FaultProof.StepWriteSets
import LegalKernel.FaultProof.Terminate
import LegalKernel.FaultProof.VerifierWrites
import LegalKernel.FaultProof.VerifierAdmission
import LegalKernel.FaultProof.SlotVerifier
import LegalKernel.FaultProof.ClaimChainRefuter
import LegalKernel.FaultProof.ClaimWatch
import LegalKernel.FaultProof.Refutation
import LegalKernel.FaultProof.Coherence
import LegalKernel.FaultProof.StepVMCoherence
import LegalKernel.FaultProof.KeyDerivation
import LegalKernel.FaultProof.StateCells
import LegalKernel.FaultProof.SmtTree
import LegalKernel.FaultProof.StateTree
import LegalKernel.FaultProof.TreeProof
import LegalKernel.FaultProof.WitnessAbi
import LegalKernel.FaultProof.HonestPreimages
import LegalKernel.FaultProof.SmtInjective
import LegalKernel.FaultProof.StateCellsInjective
import LegalKernel.FaultProof.ProductionApply
import LegalKernel.Meta.Headlines
import LegalKernel.Meta.HashWitnesses
import LegalKernel.Meta.ClaimWitnesses
import LegalKernel.Meta.ExitWitnesses
import LegalKernel.Meta.GovernanceWitnesses
import LegalKernel.Meta.AgentWitnesses
import LegalKernel.Meta.SwapWitnesses
import LegalKernel.Meta.DealWitnesses
import LegalKernel.Meta.Witnesses

namespace LegalKernel

/-- The project-wide version string, mirroring the `version` field in
    `lakefile.lean`.  Lets non-kernel callers (the `knomosis` runtime,
    the test driver) confirm at link time that the kernel module
    compiled and report which build is running, without exercising any
    actual transition.  Bumped in lockstep with `lakefile.lean`,
    `runtime/Cargo.toml`, and the `README.md` banner on every release
    per the "Patch-version bumps" table in `CLAUDE.md`, so the version
    is the single build identifier.  (The former hand-curated
    `kernelBuildTag` milestone string — and its value-pinning regression
    tests — were removed as redundant once every PR bumps the version.)

    Lives outside `LegalKernel.Kernel` so that the trusted-core file
    contains only the §4.12 listing — the TCB audit tool can therefore
    enumerate `Kernel.lean` without seeing convenience constants. -/
def kernelVersion : String := "0.14.74"

end LegalKernel
