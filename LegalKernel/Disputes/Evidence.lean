-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

/-
LegalKernel.Disputes.Evidence — Stage 2 (evidence check) of the §8.4
dispute pipeline.

Phase 6 WU 6.4 / WU 6.5 / WU 6.6 / WU 6.7 / WU 6.8.  Implements the
five `checkEvidence` variants:

  * **`preconditionFalse`** (WU 6.4): replay the log up to `idx-1`,
    recompute `(Action.toTransition log[idx].action log[idx].signer).pre s_{idx-1}`, and
    return `upheld` iff the precondition is false.
  * **`signatureInvalid`** (WU 6.5): re-run `Verify` against the
    registered key for `log[idx].signer` at the time of filing.
    Returns `upheld` iff `Verify` returns `false`.
  * **`nonceMismatch`** (WU 6.6): recompute
    `expectsNonce es_{idx-1} log[idx].signer`, compare to
    `log[idx].nonce`.  Returns `upheld` iff they differ.
  * **`oracleMisreported`** (WU 6.7): consult the deployment-supplied
    `OraclePolicy.verifier`.  Returns whatever the verifier returns.
  * **`doubleApply`** (WU 6.8): verify `log[idx₁].nonce =
    log[idx₂].nonce`, both signed by the same actor, with `idx₁ ≠
    idx₂`.  Returns `upheld` iff all three conditions hold.

The headline `checkEvidence` function dispatches to the
appropriate per-variant verifier based on `claim`.  All verifiers
are *pure*: equal `(P, oracle, log, claim)` inputs always produce
equal `EvidenceVerdict` outputs.  This is what allows multi-
adjudicator quorums to be safe (Genesis Plan §8.4.3).

Module discipline.  Verifiers operate on `(genesis, log, claim,
evidence)`.  They do NOT consult the runtime's current state — the
relevant state is the *replay* of `log[0..idx-1]`, which the
verifier recomputes from scratch.  This is the mathematical
content of "different adjudicators reach the same verdict": same
log → same replay → same verdict.

This module is **not** part of the trusted computing base.  Bugs
here can produce wrong evidence verdicts (a deployment-level
adjudication problem) but cannot violate any kernel invariant.
-/

import LegalKernel.Authority.SignedAction
import LegalKernel.Disputes.Types
import LegalKernel.FaultProof.ProductionApply
import LegalKernel.Runtime.Replay

namespace LegalKernel
namespace Disputes

open LegalKernel.Authority
open LegalKernel.Runtime

/-! ## checkPreconditionFalse (WU 6.4)

Replay the log up to (and including) idx-1, recovering the pre-
state for `log[idx]`.  Then evaluate `(Action.toTransition log[idx].action log[idx].signer).pre`
against that pre-state.  Return `upheld` iff
the precondition is `false`.

Edge cases:

  * If `idx = 0`, the pre-state is `genesis`; we evaluate
    `(toTransition log[0].action log[0].signer).pre genesis.base`.
  * If `idx ≥ log.length`, the claim is structurally invalid (the
    Stage 1 in-range check should have caught it).  We return
    `inconclusive` for safety: the caller is expected to ensure
    Stage 1 ran first.

The replay checks neither admissibility nor the hash chain: whether the
runtime should have accepted an entry is what a dispute decides. -/

/-- The state before `log[idx]`: `FaultProof.stepReplay` over the
    entries before it, which on a log the runtime wrote is the
    runtime's own state (`Runtime.stepReplay_runtimeFoldLogged`).

    Returns `none` if `idx` exceeds `log.length`. -/
def replayPrefix
    (_P : AuthorityPolicy) (genesis : ExtendedState)
    (log : List LogEntry) (idx : LogIndex) :
    Option ExtendedState :=
  if idx > log.length then
    none
  else
    some (FaultProof.stepReplay genesis 0 ((log.take idx).map (·.signedAction)))

/-- WU 6.4 verifier: `preconditionFalse` claim against `log[idx]`.
    Returns `upheld` iff the precondition fails at the recovered
    pre-state. -/
def checkPreconditionFalse
    (P : AuthorityPolicy) (genesis : ExtendedState)
    (log : List LogEntry) (idx : LogIndex) :
    EvidenceVerdict :=
  match log[idx]? with
  | none => .inconclusive
  | some entry =>
    match replayPrefix P genesis log idx with
    | none => .inconclusive
    | some preState =>
      if (Action.toTransition entry.signedAction.action entry.signedAction.signer).pre
          preState.base then
        .rejected
      else
        .upheld

/-! ## checkSignatureInvalid (WU 6.5)

Re-run `Verify pk msg sig` against the registered key for
`log[idx].signer` at the time of filing.  Returns `upheld` iff
`Verify` returns `false`.

Note: "the time of filing" means the runtime's *current* registry,
not the registry at `log[idx]`'s application time.  Genesis Plan
§8.4.2 specifies this: re-run Verify against the *registered* key
when the dispute is filed.  This means a key rotation between
application and dispute filing may surface a `signatureInvalid`
verdict that wouldn't have applied at the original time — which is
intentional: the dispute pipeline's job is to catch *current*
inconsistencies, not historical ones. -/

/-- AR.2.5 / M-5: parameterised verifier for `signatureInvalid`
    claims.  Returns `upheld` iff `verify pk msg sig` returns
    `false` for the impugned entry under the supplied deploymentId
    `d`.

    `currentEs` is the `ExtendedState` at filing time (used to look
    up the current key).  Returns `inconclusive` if the signer is
    no longer registered (the registry was wiped between
    application and filing — the dispute can't be evaluated against
    a missing key).

    Production callers (the runtime dispute pipeline) thread the
    deployment's `deploymentId` here so cross-deployment-replay
    signatures are correctly flagged as invalid.  The
    back-compat `checkSignatureInvalid` alias below specialises at
    `ByteArray.empty` for the empty-deployment test path. -/
def checkSignatureInvalidWith
    (verify : PublicKey → ByteArray → Signature → Bool)
    (d : ByteArray)
    (currentEs : ExtendedState) (log : List LogEntry) (idx : LogIndex) :
    EvidenceVerdict :=
  match log[idx]? with
  | none => .inconclusive
  | some entry =>
    let st := entry.signedAction
    match currentEs.registry[st.signer]? with
    | none => .inconclusive
    | some pk =>
      let msg := signingInput st.action st.signer st.nonce d
      if verify pk msg st.sig = true then
        .rejected
      else
        .upheld

/-- WU 6.5 verifier: `signatureInvalid` claim.  Back-compat alias
    for `checkSignatureInvalidWith Verify ByteArray.empty`.

    Production callers must NOT use this alias — they should call
    `checkSignatureInvalidWith Verify <deploymentId>` directly so
    cross-deployment-replay signatures are correctly distinguished
    from same-deployment invalid signatures.  The alias is kept for
    test scaffolding that operates at the empty deploymentId. -/
def checkSignatureInvalid
    (currentEs : ExtendedState) (log : List LogEntry) (idx : LogIndex) :
    EvidenceVerdict :=
  checkSignatureInvalidWith Verify ByteArray.empty currentEs log idx

/-! ## checkNonceMismatch (WU 6.6)

Recompute `expectsNonce es_{idx-1} log[idx].signer`; compare to
`log[idx].nonce`.  Returns `upheld` iff they differ.

This is the dispute counterpart of admissibility condition 4
(§8.2): if the runtime accepted an action with the wrong nonce,
the dispute pipeline should detect it. -/

/-- WU 6.6 verifier: `nonceMismatch` claim.  Returns `upheld` iff
    the impugned entry's nonce disagrees with the recomputed
    `expectsNonce` at the prefix-replay state. -/
def checkNonceMismatch
    (P : AuthorityPolicy) (genesis : ExtendedState)
    (log : List LogEntry) (idx : LogIndex) :
    EvidenceVerdict :=
  match log[idx]? with
  | none => .inconclusive
  | some entry =>
    match replayPrefix P genesis log idx with
    | none => .inconclusive
    | some preState =>
      let expected := expectsNonce preState entry.signedAction.signer
      if entry.signedAction.nonce = expected then
        .rejected
      else
        .upheld

/-! ## checkOracleMisreported (WU 6.7)

Consult the deployment-supplied `OraclePolicy.verifier`.  No
in-tree logic — the verifier is the entire policy.

The Genesis Plan §8.4.2 specifies: "Run a per-oracle, per-feed
evidence verifier (deployment-supplied).  Holds iff the verifier
accepts the counter-evidence."  We pass through the verifier's
return value verbatim. -/

/-- WU 6.7 verifier: `oracleMisreported` claim.  Delegates to the
    deployment's `OraclePolicy.verifier`.

    **Defensive index check.**  If the impugned index is out of
    range (`log[idx]? = none`), returns `.inconclusive` *without*
    invoking the oracle's verifier.  This protects deployments
    from oracle policies that have undefined behaviour on
    out-of-range indices, and aligns the variant with the other
    four `check*` verifiers (each returns `.inconclusive` when
    the impugned entry is missing).  It is also a load-bearing
    precondition for the strong-correctness theorem
    `applyVerdict_under_witness_succeeds`: combined with the
    Stage-3 witness, it ensures that an `.upheld` evidence
    verdict implies the impugned index is in range — which is
    what makes `replayPrefix` succeed at the prefix-replay step. -/
def checkOracleMisreported
    (oracle : OraclePolicy) (log : List LogEntry)
    (idx : LogIndex) (evidence : ByteArray) :
    EvidenceVerdict :=
  match log[idx]? with
  | none   => .inconclusive
  | some _ => oracle.verifier idx evidence

/-! ## checkDoubleApply (WU 6.8)

Verify `log[idx₁].nonce = log[idx₂].nonce`, both signed by the same
actor, with `idx₁ ≠ idx₂`.  Returns `upheld` iff all three
conditions hold.

`Runtime.nonce_never_reused` rules this out for every log the
runtime writes; an `upheld` `doubleApply` is
therefore a kernel-runtime bug. -/

/-- WU 6.8 verifier: `doubleApply` claim.  Returns `upheld` iff
    `log[idx₁].nonce = log[idx₂].nonce`, both have the same
    signer, and `idx₁ ≠ idx₂`. -/
def checkDoubleApply (log : List LogEntry) (idx₁ idx₂ : LogIndex) :
    EvidenceVerdict :=
  if idx₁ = idx₂ then
    .rejected
  else
    match log[idx₁]?, log[idx₂]? with
    | some e₁, some e₂ =>
      let st₁ := e₁.signedAction
      let st₂ := e₂.signedAction
      if st₁.signer = st₂.signer ∧ st₁.nonce = st₂.nonce then
        .upheld
      else
        .rejected
    | _, _ => .inconclusive

/-! ## The headline `checkEvidence` dispatcher (Stage 2)

Dispatches to the appropriate per-variant verifier.  Pure: equal
inputs always produce equal outputs (§8.4.3 determinism property).

The `currentEs` argument is the runtime's `ExtendedState` at filing
time (consulted by `signatureInvalid` for the current registered
key).  The `genesis` argument is the deployment's genesis
`ExtendedState` (consulted by `preconditionFalse` and
`nonceMismatch` for the prefix-replay starting point). -/

/-- AR.2.5 / M-5: parameterised Stage 2 dispatcher.  Routes the
    `signatureInvalid` claim through `checkSignatureInvalidWith
    verify d` so cross-deployment-replay rejection is observable
    end-to-end in the dispute pipeline.  Pure (deterministic) —
    equal inputs always produce equal outputs.

    Production callers should use this parameterised form,
    threading the deployment's `deploymentId` from `RuntimeState`.
    The back-compat alias `checkEvidence` below specialises at
    `(Verify, ByteArray.empty)` for test scaffolding.

    AR.2.5 architectural note.  The plan's AR.2.5 wording asked
    for threading `deploymentId` "through `fileDispute`", but
    `fileDispute` is Stage 1 (acceptance only — registration,
    in-range, duplicate) and invokes no signature verifier.  The
    actual cross-deployment-replay hazard lives in Stage 2's
    `checkEvidence` (which dispatches to `checkSignatureInvalid`
    for the `signatureInvalid` claim).  Parameterising
    `checkEvidence` here addresses the hazard the plan
    identified, even though the plan's text named the wrong
    Stage. -/
def checkEvidenceWith
    (verify : Authority.PublicKey → ByteArray → Authority.Signature → Bool)
    (d : ByteArray)
    (P : AuthorityPolicy) (oracle : OraclePolicy)
    (currentEs : ExtendedState) (genesis : ExtendedState)
    (log : List LogEntry) (rec : DisputeRecord) :
    EvidenceVerdict :=
  match rec.dispute.claim with
  | .preconditionFalse idx       =>
      checkPreconditionFalse P genesis log idx
  | .signatureInvalid idx        =>
      checkSignatureInvalidWith verify d currentEs log idx
  | .nonceMismatch idx           =>
      checkNonceMismatch P genesis log idx
  | .oracleMisreported idx ev    =>
      checkOracleMisreported oracle log idx ev
  | .doubleApply idx₁ idx₂       =>
      checkDoubleApply log idx₁ idx₂

/-- Stage 2 of the dispute pipeline: evaluate the dispute's
    evidence and return the verdict.  Pure (deterministic) —
    equal `(P, oracle, currentEs, genesis, log, rec)` inputs
    always produce equal outputs.

    AR.2.5 back-compat alias.  Defined as `checkEvidenceWith
    Verify ByteArray.empty` so existing callers (test
    harnesses, single-deployment dev mode) keep their pre-AR
    behaviour.  Production callers should migrate to
    `checkEvidenceWith Verify <deploymentId>`. -/
def checkEvidence
    (P : AuthorityPolicy) (oracle : OraclePolicy)
    (currentEs : ExtendedState) (genesis : ExtendedState)
    (log : List LogEntry) (rec : DisputeRecord) :
    EvidenceVerdict :=
  checkEvidenceWith Verify ByteArray.empty P oracle
                    currentEs genesis log rec

/-! ## Determinism (§8.4.3) and oracle pass-through

`checkEvidence` is a total Lean function, so equal inputs give equal
verdicts by construction; the property is its type, and a congruence
lemma restating it was removed (remediation plan TR.5).  What follows
pins the one input the verdict does not compute itself: the oracle. -/

/-- `checkOracleMisreported` returns whatever the oracle policy
    returns *when the impugned index is in range*.  Pass-through
    on the in-range branch; the out-of-range branch is governed
    by `checkOracleMisreported_inconclusive_on_out_of_range`. -/
theorem checkOracleMisreported_returns_oracle_verdict
    (oracle : OraclePolicy) (log : List LogEntry) (idx : LogIndex)
    (evidence : ByteArray) (entry : LogEntry)
    (h : log[idx]? = some entry) :
    checkOracleMisreported oracle log idx evidence =
    oracle.verifier idx evidence := by
  unfold checkOracleMisreported
  rw [h]

/-- `checkOracleMisreported` returns `.inconclusive` when the
    impugned index is out of range, *without* invoking the
    oracle's verifier.  Defensive index check — the fifth
    `check*` verifier now matches the other four in this
    respect. -/
theorem checkOracleMisreported_inconclusive_on_out_of_range
    (oracle : OraclePolicy) (log : List LogEntry) (idx : LogIndex)
    (evidence : ByteArray) (h : log[idx]? = none) :
    checkOracleMisreported oracle log idx evidence = .inconclusive := by
  unfold checkOracleMisreported
  rw [h]

/-- `checkDoubleApply` rejects the `idx₁ = idx₂` case (claim
    structurally invalid). -/
theorem checkDoubleApply_rejects_self
    (log : List LogEntry) (idx : LogIndex) :
    checkDoubleApply log idx idx = .rejected := by
  unfold checkDoubleApply
  simp

end Disputes
end LegalKernel
