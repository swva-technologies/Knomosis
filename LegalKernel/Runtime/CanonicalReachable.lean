-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.FaultProof.CanonicalBounds
import LegalKernel.FaultProof.StateCellsInjective
import LegalKernel.FaultProof.StepWriteSets
import LegalKernel.Runtime.Reachable
import LegalKernel.Runtime.WidthGate

/-!
# LegalKernel.Runtime.CanonicalReachable — every width fits, along a trace

Genesis Plan §8.7 (replay) and §15B (fault proof); remediation plan
BD.3, statements in `docs/planning/statements/sp2.md`.

The commitment theorems assume that every encoded width of a state fits
its head: `ExtendedState.CanonicalBounds` for the sub-state encodings,
`StateCellsWellFormed` for the cell root.  This module discharges both
for the states a runtime trace reaches.

* `stateCellsWellFormed_of_runtimeReachable` needs nothing but a
  well-formed start: only a deposit id and a withdrawal id can be too
  wide for a cell key (`stateCellsWellFormed_iff`), and
  `Authority.widthGate` refuses each.
* `canonicalBounds_of_runtimeReachable` also needs room to grow.  A
  nonce, the budget epoch and the log index rise by at most one per
  step, so they stay under their 8-byte heads only for a trace that is
  short enough.  `HeadRoom p k` says `p` has room for `k` more steps.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.FaultProof
open Std

/-! ## Map writes -/

section Maps

variable {κ V : Type} {cmp : κ → κ → Ordering} [TransCmp cmp] [LawfulEqCmp cmp]

/-- An entry of a written map is the written one or an old one. -/
private theorem get_insert_cases (m : TreeMap κ V cmp) (k k' : κ) (v v' : V)
    (h : (m.insert k v)[k']? = some v') : (k' = k ∧ v' = v) ∨ m[k']? = some v' := by
  rw [TreeMap.getElem?_insert] at h
  split at h
  · next hc => exact .inl ⟨(LawfulEqCmp.eq_of_compare hc).symm, (Option.some.inj h).symm⟩
  · exact .inr h

omit [LawfulEqCmp cmp] in
/-- An entry of a map after an erase is an old one. -/
private theorem get_erase (m : TreeMap κ V cmp) (k k' : κ) (v' : V)
    (h : (m.erase k)[k']? = some v') : m[k']? = some v' := by
  rw [TreeMap.getElem?_erase] at h
  split at h
  · cases h
  · exact h

end Maps

/-! ## What a step writes -/

/-- Every field a successful step leaves, except the budget table: the
    budget leg writes `epochBudgets` only, so the rest are the
    unbudgeted bridge step's, which are read off by definition. -/
private theorem runtimeStep_fields (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : SignedAction) (hok : runtimeStep cfg es idx st = .ok es') :
    es'.base = step_impl es.base (Action.toTransition st.action st.signer) ∧
    (∀ a, expectsNonce es' a ≤ expectsNonce es a + 1) ∧
    es'.nonces.next = es.nonces.next.insert st.signer (expectsNonce es st.signer + 1) ∧
    es'.registry = applyActionToRegistry es.registry st.action ∧
    es'.localPolicies = applyActionToLocalPolicies es.localPolicies st.signer st.action ∧
    es'.bridge = applyActionToBridgeState es.bridge st.action idx ∧
    es'.budgetPolicy = (es.withAdvancedEpoch idx).budgetPolicy := by
  obtain ⟨h, happ⟩ := (runtimeStep_ok_iff cfg es es' idx st).1 hok
  have heq := apply_bridge_admissible_with_budget_eq_with_epochBudgets _ _ _ _ _ _ h happ
  have hn := fun a => expectsNonce_admissible_step_le (idx := idx) h a
  rw [heq]
  exact ⟨rfl, hn, rfl, rfl, rfl, rfl, rfl⟩

/-- The width gate's four checks, read off a successful step. -/
private theorem runtimeStep_gate (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : SignedAction) (hok : runtimeStep cfg es idx st = .ok es') :
    Action.fieldsBounded st.action ∧ registeredKeyFits st.action = true ∧
      withdrawalIdFits st.action es.bridge.nextWdId = true := by
  have hgate := widthGate_of_runtimeStep_ok cfg es es' idx st hok
  unfold widthGate widthGateAt at hgate
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
  exact ⟨hgate.1.1.1, hgate.1.1.2, hgate.1.2⟩

/-! ## The cell root's key widths -/

/-- The cells whose key a state can get wrong: the two `Nat`-keyed bridge
    maps.  Every other key is a `UInt64`. -/
private structure CellsFit (es : ExtendedState) : Prop where
  consumed : ∀ (d : DepositId) r, es.bridge.consumed[d]? = some r → d < 256 ^ 32
  pending : ∀ (w : WithdrawalId) r, es.bridge.pending[w]? = some r → w < 256 ^ 32

private theorem toNat_key (u : UInt64) : u.toNat < 256 ^ 32 :=
  Nat.lt_of_lt_of_le u.toNat_lt (by decide)

/-- `StateCellsWellFormed` is exactly `CellsFit`. -/
private theorem stateCellsWellFormed_iff (es : ExtendedState) :
    StateCellsWellFormed es ↔ CellsFit es := by
  constructor
  · exact fun h => ⟨fun d r hg => (h _ (bridgeConsumed_tag_enumerated es d r hg)).1,
      fun w r hg => (h _ (bridgePending_tag_enumerated es w r hg)).1⟩
  · intro h t ht
    have key0 : (0 : Nat) < 256 ^ 32 := by decide
    cases t with
    | balance r a => exact ⟨toNat_key r, toNat_key a⟩
    | nonce a | registry a | localPolicy a | epochBudget a => exact ⟨toNat_key a, key0⟩
    | bridgeConsumed d =>
      cases hg : es.bridge.consumed[d]? with
      | some r => exact ⟨h.consumed d r hg, key0⟩
      | none => simp_all [stateCellTags, singletonCellTags]
    | bridgePending w =>
      cases hg : es.bridge.pending[w]? with
      | some r => exact ⟨h.pending w r hg, key0⟩
      | none => simp_all [stateCellTags, singletonCellTags]
    | budgetPolicy | bridgeNextWdId | bridgeBoldCircuitClosed | bridgeBoldTvlCap
    | bridgeBoldTotalLockedValue | bridgeAmmDisabled => exact ⟨key0, key0⟩

/-- A written registry holds old keys and 33-byte keys. -/
private theorem registry_cases (kr : KeyRegistry) (action : Action)
    (hkey : registeredKeyFits action = true) (a : ActorId) (pk : PublicKey)
    (hg : (applyActionToRegistry kr action)[a]? = some pk) :
    kr[a]? = some pk ∨ pk.size = compressedKeySize := by
  cases action <;> first
    | exact .inl hg
    | (rcases get_insert_cases _ _ _ _ _ hg with ⟨_, rfl⟩ | h
       · exact .inr (of_decide_eq_true hkey)
       · exact .inl h)

/-- A written policy table holds old policies and bounded policies. -/
private theorem policy_cases (lp : LocalPolicies) (signer : ActorId) (action : Action)
    (hb : Action.fieldsBounded action) (a : ActorId) (p : LocalPolicy)
    (hg : (applyActionToLocalPolicies lp signer action)[a]? = some p) :
    lp[a]? = some p ∨ LocalPolicy.fieldsBounded p := by
  cases action <;> first
    | exact .inl hg
    | exact .inl (get_erase _ _ _ _ hg)
    | (rcases get_insert_cases _ _ _ _ _ hg with ⟨_, rfl⟩ | h
       · exact .inr hb
       · exact .inl h)

/-- A written consumed map holds old records and records of an in-range
    deposit. -/
private theorem consumed_cases (bs : BridgeState) (action : Action) (idx : Nat)
    (hb : Action.fieldsBounded action) (d : DepositId) (r : DepositRecord)
    (hg : (applyActionToBridgeState bs action idx).consumed[d]? = some r) :
    bs.consumed[d]? = some r ∨
      (d < 256 ^ 8 ∧ r.userAmount < 256 ^ 32 ∧ r.poolAmount < 256 ^ 32 ∧
        r.budgetGrant < 256 ^ 8) := by
  cases action <;> first
    | exact .inl hg
    | (rcases get_insert_cases _ _ _ _ _ hg with ⟨rfl, rfl⟩ | h
       · refine .inr ?_
         simp only [Action.fieldsBounded] at hb
         simp_all
       · exact .inl h)

/-- A written pending map holds old withdrawals and one at the counter,
    logged at this step's index. -/
private theorem pending_cases (es : ExtendedState) (action : Action) (idx : Nat)
    (hb : Action.fieldsBounded action) (hw : withdrawalIdFits action es.bridge.nextWdId = true)
    (w : WithdrawalId) (r : PendingWithdrawal)
    (hg : (applyActionToBridgeState es.bridge action idx).pending[w]? = some r) :
    es.bridge.pending[w]? = some r ∨
      (w < 256 ^ 8 ∧ r.amount < 256 ^ 32 ∧ r.l2LogIndex = idx ∧ r.wdId < 256 ^ 8) := by
  cases action <;> first
    | exact .inl hg
    | (rcases get_insert_cases _ _ _ _ _ hg with ⟨rfl, rfl⟩ | h
       · have hw' := of_decide_eq_true hw
         simp only [Action.fieldsBounded] at hb
         exact .inr ⟨Nat.lt_of_succ_lt hw', hb.2.2, rfl, Nat.lt_of_succ_lt hw'⟩
       · exact .inl h)

/-- **Every cell key of a reached state fits the cell root's widths.**
    Strategy: induction on the trace over `CellsFit`; each entry of the
    post-state is an old one or one the width gate checked. -/
@[headline "BD.3" "Reached states have well-formed cells"]
theorem stateCellsWellFormed_of_runtimeReachable (cfg : RuntimeConfig)
    (p q : ReplayPoint) (hgen : StateCellsWellFormed p.state)
    (h : RuntimeReachable cfg p q) :
    StateCellsWellFormed q.state := by
  induction h with
  | refl => exact hgen
  | @step p q st es' hok _ ih =>
    refine ih ((stateCellsWellFormed_iff es').2 ?_)
    have hfit := (stateCellsWellFormed_iff p.state).1 hgen
    obtain ⟨hb, _, hw⟩ := runtimeStep_gate cfg p.state es' p.idx st hok
    obtain ⟨_, _, _, _, _, hbr, _⟩ := runtimeStep_fields cfg p.state es' p.idx st hok
    have widen : (256 : Nat) ^ 8 ≤ 256 ^ 32 := by decide
    refine ⟨fun d r hg => ?_, fun w r hg => ?_⟩
    · rw [hbr] at hg
      rcases consumed_cases _ _ _ hb d r hg with h | h
      · exact hfit.consumed d r h
      · exact Nat.lt_of_lt_of_le h.1 widen
    · rw [hbr] at hg
      rcases pending_cases _ _ _ hb hw w r hg with h | h
      · exact hfit.pending w r h
      · exact Nat.lt_of_lt_of_le h.1 widen

/-- **Between reached states, the published root determines every cell**,
    with no well-formedness left to assume: the only hypotheses beside
    the two traces are a well-formed start and a hash without a
    collision on the pre-images the two roots use. -/
@[api] theorem commitExtendedState_determines_reached_cells (cfg : RuntimeConfig)
    (p q₁ q₂ : ReplayPoint) (hgen : StateCellsWellFormed p.state)
    (h₁ : RuntimeReachable cfg p q₁) (h₂ : RuntimeReachable cfg p q₂)
    (hcf : CollisionFreeOn (stateCommitSmtPreimages hashBytes q₁.state q₂.state)
      (cutHash Runtime.hashBytes))
    (heq : commitExtendedState q₁.state = commitExtendedState q₂.state) (t : CellTag) :
    getCellValue q₁.state t = getCellValue q₂.state t :=
  commitExtendedStateWith_determines_cells hashBytes_size _ _
    (stateCellsWellFormed_of_runtimeReachable cfg p q₁ hgen h₁)
    (stateCellsWellFormed_of_runtimeReachable cfg p q₂ hgen h₂) hcf heq t

/-! ## Room to grow -/

/-- `HeadRoom p k`: `k` more steps from `p` cannot overflow the 8-byte
    head of a counter.  Per step the log index rises by one, and a nonce
    and the budget epoch by at most one. -/
structure HeadRoom (p : ReplayPoint) (k : Nat) : Prop where
  /-- The log index, which a withdrawal records. -/
  index : p.idx + k ≤ 256 ^ 8
  /-- Each actor's next nonce. -/
  nonce : ∀ a, expectsNonce p.state a + k < 256 ^ 8
  /-- The budget epoch. -/
  epoch : ∀ ft ac ce el, p.state.budgetPolicy = .bounded ft ac ce el → ce + k < 256 ^ 8

/-- Room for a longer trace is room for a shorter one. -/
@[api] theorem HeadRoom.mono {p : ReplayPoint} {k k' : Nat} (h : HeadRoom p k)
    (hle : k' ≤ k) : HeadRoom p k' where
  index := Nat.le_trans (Nat.add_le_add_left hle _) h.index
  nonce := fun a => Nat.lt_of_le_of_lt (Nat.add_le_add_left hle _) (h.nonce a)
  epoch := fun ft ac ce el hp => by have := h.epoch ft ac ce el hp; omega

/-! ### Budgets -/

/-- No cell of a budget table is ahead of the 8-byte head. -/
private def SeenFit (ebs : EpochBudgetState) : Prop :=
  ∀ (a : ActorId) (b : ActorBudget), ebs[a]? = some b → b.lastSeenEpoch < 256 ^ 8

private theorem seenFit_normalise {ebs : EpochBudgetState} (h : SeenFit ebs)
    (a : ActorId) (now ft : Nat) (hnow : now < 256 ^ 8) :
    ((ebs[a]?.getD ActorBudget.empty).normalise now ft).lastSeenEpoch < 256 ^ 8 := by
  rw [ActorBudget.normalise_lastSeenEpoch_eq_max]
  refine Nat.max_lt.mpr ⟨?_, hnow⟩
  cases hc : ebs[a]? with
  | none => decide
  | some b => exact h a b hc

private theorem seenFit_insert {ebs : EpochBudgetState} (h : SeenFit ebs)
    (a : ActorId) (b : ActorBudget) (hb : b.lastSeenEpoch < 256 ^ 8) :
    SeenFit (ebs.insert a b) := by
  intro a' b' hg
  rcases get_insert_cases _ _ _ _ _ hg with ⟨_, rfl⟩ | h'
  · exact hb
  · exact h a' b' h'

private theorem seenFit_consume {ebs ebs' : EpochBudgetState} (h : SeenFit ebs)
    (a : ActorId) (now ft cost : Nat) (hnow : now < 256 ^ 8)
    (hc : ebs.consume a now ft cost = some ebs') : SeenFit ebs' := by
  unfold EpochBudgetState.consume ActorBudget.consume at hc
  dsimp only at hc
  split at hc
  · next b' hb =>
    cases hc
    split at hb
    · cases hb
      exact seenFit_insert h a _ (seenFit_normalise h a now ft hnow)
    · cases hb
  · cases hc

private theorem seenFit_grant {ebs : EpochBudgetState} (h : SeenFit ebs)
    (signer : ActorId) (action : Action) (now ft : Nat) (hnow : now < 256 ^ 8) :
    SeenFit (budgetGrant signer action ft now ebs) := by
  cases action <;> first
    | exact h
    | exact seenFit_insert h _ _ (seenFit_normalise h _ now ft hnow)

/-- A step keeps every budget cell's epoch in range.  Strategy: the
    budgeted apply is a consume, unless the signer is the bridge,
    followed by at most one grant. -/
private theorem runtimeStep_seenFit (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : SignedAction) (ft ac ce el : Nat)
    (hpol : (es.withAdvancedEpoch idx).budgetPolicy = .bounded ft ac ce el)
    (hce : ce < 256 ^ 8) (h : SeenFit es.epochBudgets)
    (hok : runtimeStep cfg es idx st = .ok es') : SeenFit es'.epochBudgets := by
  rw [runtimeStep_ok_eq cfg es es' idx st hok,
    stepFunction_of_width (widthGate_of_runtimeStep_ok cfg es es' idx st hok)]
  unfold productionApplyBudget
  rw [hpol]
  dsimp only
  split
  · exact seenFit_grant h _ _ _ _ hce
  · split
    · have : (productionApply (es.withAdvancedEpoch idx) st idx).epochBudgets
          = es.epochBudgets := by
        unfold productionApply
        exact kernelCoreApply_epochBudgets _ st
      rw [this]
      exact h
    · next hc => exact seenFit_grant (seenFit_consume h _ _ _ _ hce hc) _ _ _ _ hce

/-! ## The canonical bounds, along a trace -/

/-- The epoch advance keeps the free tier and the cost, and raises the
    epoch by at most one. -/
private theorem withAdvancedEpoch_policy (es : ExtendedState) (idx : Nat) :
    ∃ ft ac ce ce' el, es.budgetPolicy = .bounded ft ac ce el ∧
      (es.withAdvancedEpoch idx).budgetPolicy = .bounded ft ac ce' el ∧ ce' ≤ ce + 1 := by
  cases hp : es.budgetPolicy with
  | bounded ft ac ce el =>
    have heff : (es.withAdvancedEpoch idx).budgetPolicy
        = (BudgetPolicy.bounded ft ac ce el).advanceEpoch idx := by
      rw [← hp]; rfl
    rw [heff]
    unfold BudgetPolicy.advanceEpoch
    dsimp only
    split
    · exact ⟨ft, ac, ce, ce + 1, el, rfl, rfl, Nat.le_refl _⟩
    · exact ⟨ft, ac, ce, ce, el, rfl, rfl, Nat.le_succ _⟩

/-- A bridge write leaves the two value caps alone. -/
private theorem bridge_caps (bs : BridgeState) (action : Action) (idx : Nat) :
    (applyActionToBridgeState bs action idx).boldTvlCap = bs.boldTvlCap ∧
    (applyActionToBridgeState bs action idx).boldTotalLockedValue
      = bs.boldTotalLockedValue := by
  cases action <;> exact ⟨rfl, rfl⟩

/-- One step uses up one unit of head room. -/
private theorem headRoom_step (cfg : RuntimeConfig) (p : ReplayPoint) (es' : ExtendedState)
    (st : SignedAction) (k : Nat) (hroom : HeadRoom p (k + 1))
    (hok : runtimeStep cfg p.state p.idx st = .ok es') : HeadRoom ⟨p.idx + 1, es'⟩ k := by
  obtain ⟨_, hnon, _, _, _, _, hbp⟩ := runtimeStep_fields cfg _ es' _ st hok
  obtain ⟨ft, ac, ce, ce', el, hpol, hpol', hce⟩ := withAdvancedEpoch_policy p.state p.idx
  have hep := hroom.epoch ft ac ce el hpol
  refine ⟨?_, fun a => ?_, fun ft₂ ac₂ ce₂ el₂ h => ?_⟩
  · have := hroom.index
    show p.idx + 1 + k ≤ _; omega
  · refine Nat.lt_of_le_of_lt (Nat.add_le_add_right (hnon a) k) ?_
    rw [Nat.add_assoc, Nat.add_comm 1 k]
    exact hroom.nonce a
  · change es'.budgetPolicy = _ at h
    rw [hbp, hpol'] at h
    cases h
    omega

/-- One step from a canonical state with room for it reaches a canonical
    state.  Strategy: the nonces and the epoch come from the room the
    post-state still has (`headRoom_step`); each remaining entry is an
    old one or one the width gate checked; balances by
    `balancesBounded_of_runtimeReachable`. -/
private theorem canonicalBounds_step (cfg : RuntimeConfig) (p : ReplayPoint)
    (es' : ExtendedState) (st : SignedAction) (k : Nat) (hc : ExtendedState.CanonicalBounds p.state)
    (hroom : HeadRoom p (k + 1)) (hok : runtimeStep cfg p.state p.idx st = .ok es') :
    ExtendedState.CanonicalBounds es' := by
  have hroom' := headRoom_step cfg p es' st k hroom hok
  obtain ⟨hb, hk, hw⟩ := runtimeStep_gate cfg _ es' _ st hok
  obtain ⟨_, _, _, hr, hl, hbr, hbp⟩ := runtimeStep_fields cfg _ es' _ st hok
  obtain ⟨htvl, hlock⟩ := bridge_caps p.state.bridge st.action p.idx
  obtain ⟨ft, ac, ce, ce', el, hpol, hpol', hce⟩ := withAdvancedEpoch_policy p.state p.idx
  have hbp₀ := hc.bp_val ft ac ce el hpol
  have hep := hroom.epoch ft ac ce el hpol
  have hce' : ce' < 256 ^ 8 := by omega
  have hseen := runtimeStep_seenFit cfg _ es' _ st ft ac ce' el hpol' hce'
    (fun a b hg => (hc.eb_val (a, b) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr hg)).1) hok
  have hfit := runtimeStep_budgetsFit cfg _ es' _ st ft ac ce' el hpol' hbp₀.1
    (fun a b hg => (hc.eb_val (a, b) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr hg)).2) hok
  have hbal : BalancesBounded es' :=
    balancesBounded_of_runtimeReachable cfg p ⟨p.idx + 1, es'⟩
      (fun r a => getBalance_lt_of_canonicalBounds p.state r a hc)
      (.step st es' hok (.refl _))
  have hidx := hroom.index
  -- Entries by membership, for the maps that keep old entries.
  have hpols : ∀ q ∈ es'.localPolicies.toList, LocalPolicy.fieldsBounded q.2 := by
    intro q hq
    have hg := TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
    rw [hl] at hg
    rcases policy_cases _ _ _ hb q.1 q.2 hg with h | h
    · exact hc.lp_pol q (TreeMap.mem_toList_iff_getElem?_eq_some.mpr h)
    · exact h
  have hcons : ∀ q ∈ es'.bridge.consumed.toList, q.1 < 256 ^ 8 ∧
      q.2.userAmount < 256 ^ 32 ∧ q.2.poolAmount < 256 ^ 32 ∧ q.2.budgetGrant < 256 ^ 8 := by
    intro q hq
    have hg := TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
    rw [hbr] at hg
    rcases consumed_cases _ _ _ hb q.1 q.2 hg with h | h
    · have hm := TreeMap.mem_toList_iff_getElem?_eq_some.mpr h
      exact ⟨hc.bs_cons_id q hm, (hc.bs_cons_rec q hm).2⟩
    · exact h
  have hpend : ∀ q ∈ es'.bridge.pending.toList, q.1 < 256 ^ 8 ∧
      q.2.amount < 256 ^ 32 ∧ q.2.l2LogIndex < 256 ^ 8 ∧ q.2.wdId < 256 ^ 8 := by
    intro q hq
    have hg := TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
    rw [hbr] at hg
    rcases pending_cases _ _ _ hb hw q.1 q.2 hg with h | ⟨h₁, h₂, h₃, h₄⟩
    · have hm := TreeMap.mem_toList_iff_getElem?_eq_some.mpr h
      exact ⟨hc.bs_pend_id q hm, (hc.bs_pend_wd q hm).2⟩
    · exact ⟨h₁, h₂, by rw [h₃]; omega, h₄⟩
  exact {
    base_amt := canonicalBounds_base_amt_of_balancesBounded es' hbal
    nonces_val := fun q hq => by
      have := hroom'.nonce q.1
      have hg := TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
      unfold expectsNonce at this
      dsimp only at this
      rw [hg, Option.getD_some] at this
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ k) this
    registry_size := fun q hq => by
      have hg := TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
      rw [hr] at hg
      rcases registry_cases _ _ hk q.1 q.2 hg with h | h
      · exact hc.registry_size q (TreeMap.mem_toList_iff_getElem?_eq_some.mpr h)
      · rw [h]; decide
    lp_pol := hpols
    bs_cons_id := fun q hq => (hcons q hq).1
    bs_cons_rec := fun q hq => ⟨q.2.resource.toNat_lt, (hcons q hq).2⟩
    bs_pend_id := fun q hq => (hpend q hq).1
    bs_pend_wd := fun q hq => ⟨q.2.resource.toNat_lt, (hpend q hq).2⟩
    bs_nxt := runtimeStep_nextWdId_fits cfg _ es' _ st hc.bs_nxt hok
    bs_tvlCap := by rw [hbr, htvl]; exact hc.bs_tvlCap
    bs_totalLocked := by rw [hbr, hlock]; exact hc.bs_totalLocked
    eb_val := fun q hq => by
      have hg := TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
      exact ⟨hseen q.1 q.2 hg, hfit q.1 q.2 hg⟩
    bp_val := fun ft₂ ac₂ ce₂ el₂ h => by
      rw [hbp, hpol'] at h
      cases h
      exact ⟨hbp₀.1, hbp₀.2.1, hce', hbp₀.2.2.2⟩ }

/-- A trace never lowers the log index. -/
private theorem idx_le_of_runtimeReachable {cfg : RuntimeConfig} {p q : ReplayPoint}
    (h : RuntimeReachable cfg p q) : p.idx ≤ q.idx := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ _ _ _ ih => exact Nat.le_of_succ_le ih

/-- **Every field of a reached state fits its head.**
    Strategy: induction on the trace; each step spends one unit of the
    room (`headRoom_step`) and keeps the bounds
    (`canonicalBounds_step`). -/
@[headline "BD.3" "Reached states keep the canonical bounds"]
theorem canonicalBounds_of_runtimeReachable (cfg : RuntimeConfig)
    (p q : ReplayPoint) (hgen : ExtendedState.CanonicalBounds p.state)
    (hroom : HeadRoom p (q.idx - p.idx))
    (h : RuntimeReachable cfg p q) :
    ExtendedState.CanonicalBounds q.state := by
  induction h with
  | refl => exact hgen
  | @step p q st es' hok hnext ih =>
    have hle : p.idx + 1 ≤ q.idx := idx_le_of_runtimeReachable hnext
    have hroom₁ : HeadRoom p (q.idx - (p.idx + 1) + 1) := by
      have he : q.idx - (p.idx + 1) + 1 = q.idx - p.idx := by omega
      rw [he]; exact hroom
    exact ih (canonicalBounds_step cfg p es' st _ hgen hroom₁ hok)
      (headRoom_step cfg p es' st _ hroom₁ hok)

end Runtime
end LegalKernel
