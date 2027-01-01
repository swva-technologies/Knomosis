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

What L1 took in of a bridged resource is, along every runtime trace, in
circulation on L2 or withdrawn from it (`BridgeBooks`), whatever the
policy, from any genesis with books that agree.  Every action is covered,
not only the three bridge actions: each step is one of the two supply classes
(`Bridge.SupplyClass`), and

* a **neutral** step leaves total supply and the bridge ledger alone;
* a **bridge-backed** step moves supply and ledger in lockstep
  (`bridgeConserves_step_of_bridgeBacked`).

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Bridge

open LegalKernel.Authority
open LegalKernel.Runtime
open LegalKernel.FaultProof

/-! ## The invariant -/

/-- **The books agree**: the bridge ledger is well formed, and of every
    bridged resource `r` what was withdrawn and what circulates is
    `deposited r` together. -/
def BridgeBooks (bridged : List ResourceId) (deposited : ResourceId → Nat)
    (es : ExtendedState) : Prop :=
  WithdrawalsMonotonic es ∧
    ∀ r ∈ bridged, totalWithdrawn es r + TotalSupply es.base r = deposited r

/-- `BridgeBooks` reads only the kernel state and the bridge ledger. -/
@[api] theorem bridgeBooks_congr {bridged : List ResourceId} {deposited : ResourceId → Nat}
    {es es' : ExtendedState} (hbase : es.base = es'.base) (hbridge : es.bridge = es'.bridge)
    (h : BridgeBooks bridged deposited es) : BridgeBooks bridged deposited es' := by
  unfold BridgeBooks WithdrawalsMonotonic totalWithdrawn at h ⊢
  rw [← hbase, ← hbridge]; exact h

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

/-- An action that is not bridge-backed brings nothing from L1. -/
theorem credited_of_not_bridgeBacked {a : Action} (hc : a.supplyClass ≠ .bridgeBacked)
    (r : ResourceId) : a.credited r = 0 := by
  cases a <;> first | rfl | exact absurd rfl hc

/-- One admissible step keeps the books, with what it credits.  Strategy:
    split on the action's supply class (module docstring). -/
@[api] theorem bridgeBooks_step (bridged : List ResourceId) {deposited : ResourceId → Nat}
    (verify : PublicKey → ByteArray → Signature → Bool) (P : AuthorityPolicy) (d : ByteArray)
    (es : ExtendedState) (st : LedgerAction) (idx : Nat)
    (h : BridgeAdmissibleWith verify P d es st)
    (hok : BridgeBooks bridged deposited es) :
    BridgeBooks bridged (fun r => deposited r + st.action.credited r)
      (apply_bridge_admissible_with verify P d es st idx h) := by
  obtain ⟨hmono, heq⟩ := hok
  have hbase : (apply_bridge_admissible_with verify P d es st idx h).base =
      step_impl es.base (Action.toTransition st.action st.signer) :=
    apply_bridge_admissible_with_base _ _ _ _ _ _ h
  cases hcls : st.action.supplyClass with
  | bridgeBacked =>
    obtain ⟨ba, hba⟩ := exists_bridgeAction_of_bridgeBacked st.action hcls
    exact ⟨withdrawalsMonotonic_step hba h hmono, fun r hr =>
      bridgeConserves_step_of_bridgeBacked _ _ _ _ _ idx h hcls r hmono (heq r hr)⟩
  | neutral =>
    have hc : st.action.supplyClass ≠ .bridgeBacked := by rw [hcls]; exact nofun
    have hb : (apply_bridge_admissible_with verify P d es st idx h).bridge = es.bridge :=
      applyActionToBridgeState_of_not_bridgeBacked _ _ _ hc
    refine bridgeBooks_congr (es := withBase es (step_impl es.base
      (Action.toTransition st.action st.signer))) hbase.symm hb.symm ⟨hmono, fun r hr => ?_⟩
    show totalWithdrawn es r + TotalSupply (step_impl es.base
      (Action.toTransition st.action st.signer)) r = deposited r + st.action.credited r
    rw [totalSupply_step_of_neutral _ _ _ hcls r, credited_of_not_bridgeBacked hc]
    exact heq r hr

/-- One accepted step of the runtime keeps them too: beside the kernel state
    and the bridge ledger it writes only what the books do not read. -/
theorem bridgeBooks_runtimeStep {cfg : RuntimeConfig} {bridged : List ResourceId}
    {deposited : ResourceId → Nat} {es es' : ExtendedState} {idx : Nat} {st : LedgerAction}
    (hok : runtimeStep cfg es idx st = .ok es') (h : BridgeBooks bridged deposited es) :
    BridgeBooks bridged (fun r => deposited r + st.action.credited r) es' := by
  obtain ⟨h_adm, happ⟩ := (runtimeStep_ok_iff ..).mp hok
  rw [apply_bridge_admissible_with_budget_eq_with_budgets happ]
  exact bridgeBooks_congr rfl rfl (bridgeBooks_step bridged _ _ _ es st idx h_adm h)

/-! ## CB.3 and CB.4 over the runtime -/

/-- **CB.3: chain conservation over the runtime.**  Along every run of the
    ledger the books agree: what was deposited before and what the accepted
    actions credited is withdrawn or in circulation.  Strategy: induction over
    the run. -/
@[headline "CA" "Chain bridge conservation"]
theorem chain_conserves (cfg : RuntimeConfig) (bridged : List ResourceId)
    (deposited : ResourceId → Nat) (p : ReplayPoint) (log : List (Nat × LedgerAction))
    (hgen : BridgeBooks bridged deposited p.state) :
    BridgeBooks bridged (fun r => deposited r + credited (runtimeFoldLogged cfg p log) r)
      (runtimeFold cfg p log).state := by
  refine runtimeFold_induction (motive := fun p q logged => ∀ deposited,
    BridgeBooks bridged deposited p.state →
      BridgeBooks bridged (fun r => deposited r + credited logged r) q.state)
    (fun _ _ h => h) ?_ p log deposited hgen
  intro p pos st es' q logged _ hok ih deposited h
  have h := ih _ (bridgeBooks_runtimeStep hok h)
  simpa only [credited, List.map_cons, List.sum_cons, Nat.add_assoc] using h

/-- **CB.4: chain solvency over the runtime.**  No bridged resource has
    more withdrawn than the log credited.  Strategy: the
    conservation equation, with supply non-negative. -/
@[headline "CA" "Chain bridge solvency"]
theorem chain_solvent (cfg : RuntimeConfig) (bridged : List ResourceId)
    (genesis : ExtendedState) (hgen : BridgeBooks bridged (fun _ => 0) genesis)
    (log : List (Nat × LedgerAction)) (r : ResourceId) (hr : r ∈ bridged) :
    totalWithdrawn (runtimeReplay cfg genesis log) r ≤
      credited (runtimeFoldLogged cfg ⟨0, genesis⟩ log) r := by
  have h : totalWithdrawn (runtimeReplay cfg genesis log) r + _ = _ + _ :=
    (chain_conserves cfg bridged _ ⟨0, genesis⟩ log hgen).2 r hr
  omega

/-- **CB.4: the §7.6.4 escrow identity over the runtime.**  Deposits
    equal withdrawals plus the escrow balance at every bridged resource
    after any log.  Strategy: `bridge_accounting_equation` under the
    solvency just proved. -/
@[headline "CA" "§7.6.4 escrow identity"]
theorem chain_accounting_equation (cfg : RuntimeConfig) (bridged : List ResourceId)
    (genesis : ExtendedState) (hgen : BridgeBooks bridged (fun _ => 0) genesis)
    (log : List (Nat × LedgerAction)) (r : ResourceId) (hr : r ∈ bridged) :
    let es := runtimeReplay cfg genesis log
    let deposited := credited (runtimeFoldLogged cfg ⟨0, genesis⟩ log) r
    deposited = totalWithdrawn es r + bridgeEscrowBalance deposited es r :=
  bridge_accounting_equation _ r (chain_solvent cfg bridged genesis hgen log r hr)

end Bridge
end LegalKernel
