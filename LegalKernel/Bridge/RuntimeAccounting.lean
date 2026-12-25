-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Bridge.SupplyClass
import LegalKernel.Runtime.Reachable
import LegalKernel.Meta.Attributes

/-!
# LegalKernel.Bridge.RuntimeAccounting — chain accounting over the runtime

Genesis Plan §7.6.4 and §7.6.5 (chain-level bridge accounting);
remediation plan CB.3 and CB.4, statements approved in
`docs/planning/statements/sp2.md`.

The conservation equation `totalWithdrawn + TotalSupply = totalDeposited`
holds at every bridged resource along every runtime trace whose policy
is a bridge-backed table, from any genesis that satisfies it
(`BridgeGenesisOk`).  Every action is covered, not only the three
bridge actions: each step is one of the three supply classes
(`Bridge.SupplyClass`), and

* a **neutral** step leaves total supply and the bridge ledger alone;
* a **bridge-backed** step moves supply and ledger in lockstep
  (`bridgeConserves_step_of_bridgeBacked`);
* an **unbacked** step is refused on a bridged resource by the table
  (`bridgeBacked_forbids_unbacked_mover`), and touches no other.

The runtime trace is carried onto the admissible trace by KR.4
(`admissibleReachable_of_runtimeReachable`), which agrees with it on
the kernel state and the bridge ledger.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Bridge

open LegalKernel.Authority
open LegalKernel.Runtime
open LegalKernel.FaultProof

/-! ## The invariant -/

/-- The bridge ledger is well formed and, at every bridged resource,
    withdrawals plus circulating supply equal deposits. -/
def BridgeGenesisOk (bridged : List ResourceId) (es : ExtendedState) : Prop :=
  WithdrawalsMonotonic es ∧
    ∀ r ∈ bridged, totalWithdrawn es r + TotalSupply es.base r = totalDeposited es r

/-- `BridgeGenesisOk` reads only the kernel state and the bridge ledger.
    Strategy: every conjunct unfolds to a function of `es.base` and
    `es.bridge`. -/
@[api] theorem bridgeGenesisOk_congr {bridged : List ResourceId} {es es' : ExtendedState}
    (hbase : es.base = es'.base) (hbridge : es.bridge = es'.bridge)
    (h : BridgeGenesisOk bridged es) : BridgeGenesisOk bridged es' := by
  obtain ⟨hmono, heq⟩ := h
  refine ⟨?_, fun r hr => ?_⟩
  · unfold WithdrawalsMonotonic at hmono ⊢
    rw [← hbridge]; exact hmono
  · have := heq r hr
    unfold totalWithdrawn totalDeposited at this ⊢
    rw [← hbase, ← hbridge]; exact this

/-! ## Per-step facts -/

/-- `es` with its kernel state replaced. -/
def withBase (es : ExtendedState) (s : State) : ExtendedState := { es with base := s }

/-- An action that is not bridge-backed leaves the bridge ledger alone.
    Strategy: `applyActionToBridgeState` writes only for the three
    bridge actions. -/
@[api] theorem applyActionToBridgeState_of_not_bridgeBacked (bs : BridgeState) (a : Action)
    (idx : Nat) (hc : a.supplyClass ≠ .bridgeBacked) :
    applyActionToBridgeState bs a idx = bs := by
  cases a <;> simp_all [Action.supplyClass, applyActionToBridgeState]

/-- An unbacked action names its resource, and leaves total supply at
    every other resource unchanged.  Strategy: case on the five
    unbacked actions; each law writes only its own resource. -/
@[api] theorem totalSupply_step_of_unbacked (a : Action) (signer : ActorId) (s : State)
    (hc : a.supplyClass = .unbacked) :
    ∃ ρ, a.resource? = some ρ ∧ ∀ r, ρ ≠ r →
      TotalSupply (step_impl s (Action.toTransition a signer)) r = TotalSupply s r := by
  cases a <;> simp only [Action.supplyClass, reduceCtorEq] at hc
  case mint ρ to amount =>
    exact ⟨ρ, rfl, fun r h => Laws.mint_conserves_other_resource ρ r to amount s h⟩
  case burn ρ fr amount =>
    exact ⟨ρ, rfl, fun r h => Laws.burn_conserves_other_resource ρ r fr amount s h⟩
  case reward ρ to amount =>
    exact ⟨ρ, rfl, fun r h => Laws.reward_conserves_other_resource ρ r to amount s h⟩
  case distributeOthers ρ ex amount =>
    exact ⟨ρ, rfl, fun r h => Laws.distributeOthers_conserves_other_resource ρ r ex amount s h⟩
  case proportionalDilute ρ ex total =>
    exact ⟨ρ, rfl, fun r h => Laws.proportionalDilute_conserves_other_resource ρ r ex total s h⟩

/-- One admissible step under a bridge-backed table preserves
    `BridgeGenesisOk`.  Strategy: split on the action's supply class
    (module docstring). -/
@[api] theorem bridgeGenesisOk_step (bridged : List ResourceId) (t : PolicyTable)
    (hbb : BridgeBackedPolicy bridged t)
    (verify : PublicKey → ByteArray → Signature → Bool) (d : ByteArray)
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (h : BridgeAdmissibleWith verify t.toPolicy d es st)
    (hok : BridgeGenesisOk bridged es) :
    BridgeGenesisOk bridged (apply_bridge_admissible_with verify t.toPolicy d es st idx h) := by
  obtain ⟨hmono, heq⟩ := hok
  have hbase : (apply_bridge_admissible_with verify t.toPolicy d es st idx h).base =
      step_impl es.base (Action.toTransition st.action st.signer) :=
    apply_bridge_admissible_with_base _ _ _ _ _ _ h
  cases hcls : st.action.supplyClass with
  | bridgeBacked =>
    obtain ⟨ba, hba⟩ := exists_bridgeAction_of_bridgeBacked st.action hcls
    exact ⟨withdrawalsMonotonic_step hba h hmono, fun r hr =>
      bridgeConserves_step_of_bridgeBacked _ _ _ _ _ idx h hcls r hmono (heq r hr)⟩
  | neutral =>
    have hb : (apply_bridge_admissible_with verify t.toPolicy d es st idx h).bridge = es.bridge :=
      applyActionToBridgeState_of_not_bridgeBacked _ _ _ (by rw [hcls]; exact nofun)
    refine bridgeGenesisOk_congr (es := withBase es (step_impl es.base
      (Action.toTransition st.action st.signer))) hbase.symm hb.symm ⟨hmono, fun r hr => ?_⟩
    show totalWithdrawn es r + TotalSupply (step_impl es.base
      (Action.toTransition st.action st.signer)) r = totalDeposited es r
    rw [totalSupply_step_of_neutral _ _ _ hcls r]
    exact heq r hr
  | unbacked =>
    have hb : (apply_bridge_admissible_with verify t.toPolicy d es st idx h).bridge = es.bridge :=
      applyActionToBridgeState_of_not_bridgeBacked _ _ _ (by rw [hcls]; exact nofun)
    obtain ⟨ρ, hres, hoff⟩ := totalSupply_step_of_unbacked st.action st.signer es.base hcls
    have hauth : t.toPolicy.authorized st.signer st.action :=
      h.authorized_or_deposit.resolve_right fun hd => by
        unfold LedgerAction.depositId? at hd
        cases hact : st.action <;> simp_all [Action.supplyClass]
    have hρ : ρ ∉ bridged := fun hmem =>
      bridgeBacked_forbids_unbacked_mover bridged t hbb st.signer st.action ρ hmem hres
        ((supplyClass_unbacked_iff _).1 hcls) hauth
    refine bridgeGenesisOk_congr (es := withBase es (step_impl es.base
      (Action.toTransition st.action st.signer))) hbase.symm hb.symm ⟨hmono, fun r hr => ?_⟩
    show totalWithdrawn es r + TotalSupply (step_impl es.base
      (Action.toTransition st.action st.signer)) r = totalDeposited es r
    rw [hoff r (fun hρr => hρ (hρr ▸ hr))]
    exact heq r hr

/-- `BridgeGenesisOk` holds along every admissible trace under a
    bridge-backed table.  Strategy: induction on the trace. -/
@[api] theorem bridgeGenesisOk_of_admissibleReachable (bridged : List ResourceId)
    (t : PolicyTable) (hbb : BridgeBackedPolicy bridged t)
    (verify : PublicKey → ByteArray → Signature → Bool) (d : ByteArray)
    {es es' : ExtendedState} (h : AdmissibleReachable verify t.toPolicy d es es')
    (hok : BridgeGenesisOk bridged es) : BridgeGenesisOk bridged es' := by
  induction h with
  | refl _ => exact hok
  | step st idx hadm _ ih => exact ih (bridgeGenesisOk_step bridged t hbb verify d _ st idx hadm hok)

/-! ## CB.3 and CB.4 over the runtime -/

/-- **CB.3: chain conservation over the runtime.**  Along every runtime
    trace whose policy is a bridge-backed table, the ledger stays well
    formed and every bridged resource conserves.  Strategy: KR.4 gives
    an admissible trace agreeing with the runtime one off the budget
    fields, hence on `.base` and `.bridge`; the invariant holds along
    it. -/
@[headline "CA" "Chain bridge conservation"]
theorem chain_conserves (cfg : RuntimeConfig) (bridged : List ResourceId)
    (t : PolicyTable) (hpol : cfg.policy = t.toPolicy)
    (hbb : BridgeBackedPolicy bridged t)
    (p q : ReplayPoint) (h : RuntimeReachable cfg p q)
    (hgen : BridgeGenesisOk bridged p.state) :
    BridgeGenesisOk bridged q.state := by
  obtain ⟨es, hreach, hagree⟩ := admissibleReachable_of_runtimeReachable cfg p q h
  rw [hpol] at hreach
  have hes := bridgeGenesisOk_of_admissibleReachable bridged t hbb _ _ hreach hgen
  have hbase : (offBudget es).base = (offBudget q.state).base :=
    congrArg ExtendedState.base hagree
  have hbridge : (offBudget es).bridge = (offBudget q.state).bridge :=
    congrArg ExtendedState.bridge hagree
  exact bridgeGenesisOk_congr hbase hbridge hes

/-- The runtime replay of any log from a genesis satisfies the
    invariant.  Strategy: the replay is the end of a runtime trace
    from the genesis point (`runtime_trace_reachable`). -/
@[api] theorem bridgeGenesisOk_runtimeReplay (cfg : RuntimeConfig) (bridged : List ResourceId)
    (t : PolicyTable) (hpol : cfg.policy = t.toPolicy)
    (hbb : BridgeBackedPolicy bridged t) (genesis : ExtendedState)
    (hgen : BridgeGenesisOk bridged genesis) (log : List (Nat × LedgerAction)) :
    BridgeGenesisOk bridged (runtimeReplay cfg genesis log) :=
  chain_conserves cfg bridged t hpol hbb ⟨0, genesis⟩ _
    (runtime_trace_reachable cfg ⟨0, genesis⟩ log) hgen

/-- **CB.4: chain solvency over the runtime.**  No bridged resource has
    more withdrawn than deposited after any log.  Strategy: the
    conservation equation, with supply non-negative. -/
@[headline "CA" "Chain bridge solvency"]
theorem chain_solvent (cfg : RuntimeConfig) (bridged : List ResourceId)
    (t : PolicyTable) (hpol : cfg.policy = t.toPolicy)
    (hbb : BridgeBackedPolicy bridged t) (genesis : ExtendedState)
    (hgen : BridgeGenesisOk bridged genesis) (log : List (Nat × LedgerAction))
    (r : ResourceId) (hr : r ∈ bridged) :
    totalWithdrawn (runtimeReplay cfg genesis log) r ≤
      totalDeposited (runtimeReplay cfg genesis log) r := by
  have := (bridgeGenesisOk_runtimeReplay cfg bridged t hpol hbb genesis hgen log).2 r hr
  omega

/-- **CB.4: the §7.6.4 escrow identity over the runtime.**  Deposits
    equal withdrawals plus the escrow balance at every bridged resource
    after any log.  Strategy: `bridge_accounting_equation` under the
    solvency just proved. -/
@[headline "CA" "§7.6.4 escrow identity"]
theorem chain_accounting_equation (cfg : RuntimeConfig) (bridged : List ResourceId)
    (t : PolicyTable) (hpol : cfg.policy = t.toPolicy)
    (hbb : BridgeBackedPolicy bridged t) (genesis : ExtendedState)
    (hgen : BridgeGenesisOk bridged genesis) (log : List (Nat × LedgerAction))
    (r : ResourceId) (hr : r ∈ bridged) :
    let es := runtimeReplay cfg genesis log
    totalDeposited es r = totalWithdrawn es r + bridgeEscrowBalance es r :=
  bridge_accounting_equation _ r (chain_solvent cfg bridged t hpol hbb genesis hgen log r hr)

end Bridge
end LegalKernel
