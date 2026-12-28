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
  nonce and the log index rise by at most one per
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
theorem get_insert_cases (m : TreeMap κ V cmp) (k k' : κ) (v v' : V)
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
    budget leg writes `budgets` only, so the rest are the
    unbudgeted bridge step's, which are read off by definition. -/
theorem runtimeStep_fields (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : LedgerAction) (hok : runtimeStep cfg es idx st = .ok es') :
    es'.base = step_impl es.base (Action.toTransition st.action st.signer) ∧
    (∀ a, expectsNonce es' a ≤ expectsNonce es a + 1) ∧
    es'.nonces = (st.useNonce es).nonces ∧
    es'.registry = applyActionToRegistry es.registry st.action ∧
    es'.localPolicies = applyActionToLocalPolicies es.localPolicies st.signer st.action ∧
    es'.bridge = applyActionToBridgeState es.bridge st.action idx ∧
    nextGovernance (Governance.turnOf idx) st.action st.signer es.governance
      = some es'.governance ∧
    nextSwaps (Governance.turnOf idx) st.action st.signer es.base es.swaps
      = some es'.swaps ∧
    nextDeals (Governance.turnOf idx) st.action st.signer es.deals = some es'.deals := by
  obtain ⟨h, happ⟩ := (runtimeStep_ok_iff cfg es es' idx st).1 hok
  have hn := fun a => expectsNonce_admissible_step_le (idx := idx) h a
  obtain ⟨_, _, _, _, _, g, hg, w, hs, ds, hd, heq⟩ := apply_bridge_admissible_with_budget_eq_some_iff.mp happ
  rw [show es'.governance = g from heq ▸ rfl, show es'.swaps = w from heq ▸ rfl,
    show es'.deals = ds from heq ▸ rfl]
  rw [apply_bridge_admissible_with_budget_eq_with_budgets happ]
  exact ⟨rfl, hn, rfl, rfl, rfl, rfl, hg, hs, hd⟩

/-- The width gate's checks, read off a successful step. -/
private theorem runtimeStep_gate (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : LedgerAction) (hok : runtimeStep cfg es idx st = .ok es') :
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

/-- `StateCellsWellFormed` is exactly `CellsFit`. -/
private theorem stateCellsWellFormed_iff (es : ExtendedState) :
    StateCellsWellFormed es ↔ CellsFit es := by
  constructor
  · exact fun h => ⟨fun d r hg => (h _ (bridgeConsumed_tag_enumerated es d r hg)).1,
      fun w r hg => (h _ (bridgePending_tag_enumerated es w r hg)).1⟩
  · refine fun h t ht => CellTag.keyBounded_of_bridge (fun d he => ?_) (fun w he => ?_) <;>
      subst he
    · cases hg : es.bridge.consumed[d]? with
      | some r => exact h.consumed d r hg
      | none => simp_all [stateCellTags, singletonCellTags, governanceCellTags, swapCellTags,
        dealCellTags]
    · cases hg : es.bridge.pending[w]? with
      | some r => exact h.pending w r hg
      | none => simp_all [stateCellTags, singletonCellTags, governanceCellTags, swapCellTags,
        dealCellTags]

/-- A written registry holds old keys and keys no longer than 33 bytes. -/
private theorem registry_cases (kr : KeyRegistry) (action : Action)
    (hkey : registeredKeyFits action = true) (a : ActorId) (pk : PublicKey)
    (hg : (applyActionToRegistry kr action)[a]? = some pk) :
    kr[a]? = some pk ∨ pk.size ≤ compressedKeySize := by
  cases action <;> first
    | exact .inl hg
    | (rcases get_insert_cases _ _ _ _ _ hg with ⟨_, rfl⟩ | h
       · have := of_decide_eq_true hkey
         exact .inr (by omega)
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
      (d < 256 ^ 8 ∧ r.amount < 256 ^ 32) := by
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
      (w < 256 ^ 8 ∧ r.amount < 256 ^ 32 ∧ r.maxFee < 256 ^ 32 ∧ r.position = idx ∧
        r.wdId < 256 ^ 8) := by
  cases action <;> first
    | exact .inl hg
    | (rcases get_insert_cases _ _ _ _ _ hg with ⟨rfl, rfl⟩ | h
       · have hw' := of_decide_eq_true hw
         simp only [Action.fieldsBounded] at hb
         exact .inr ⟨Nat.lt_of_succ_lt hw', hb.2.2.1, hb.2.2.2, rfl, Nat.lt_of_succ_lt hw'⟩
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
  | @step p q pos st es' _ hok _ ih =>
    refine ih ((stateCellsWellFormed_iff es').2 ?_)
    have hfit := (stateCellsWellFormed_iff p.state).1 hgen
    obtain ⟨hb, _, hw⟩ := runtimeStep_gate cfg p.state es' pos st hok
    obtain ⟨_, _, _, _, _, hbr, _⟩ := runtimeStep_fields cfg p.state es' pos st hok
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

/-! ## What a room action writes -/

/-- A step's rooms hold old rooms, whose charter hash it may keep, and
    rooms and effects the width gate checked. -/
private theorem governance_cases {now : Governance.Turn} {action : Action} {signer : ActorId}
    {g g' : Governance.GovernanceState} (hb : Action.fieldsBounded action)
    (h : nextGovernance now action signer g = some g')
    (hr : ∀ (k : Governance.RoomId) (r : Governance.Room), g.rooms[k]? = some r → Room.fieldsBounded r)
    (hp : ∀ (k : Governance.RoomId × Governance.ProposalId) (p : Governance.Proposal),
      g.proposals[k]? = some p → Effect.fieldsBounded p.effect) :
    (∀ (k : Governance.RoomId) (r : Governance.Room), g'.rooms[k]? = some r → Room.fieldsBounded r) ∧
      (∀ (k : Governance.RoomId × Governance.ProposalId) (p : Governance.Proposal),
        g'.proposals[k]? = some p → Effect.fieldsBounded p.effect) := by
  cases action with
  | room a =>
    replace h : a.apply now signer g = some g' := h
    have hroom {k₀ : Governance.RoomId} {r₀ : Governance.Room} (h₀ : Room.fieldsBounded r₀)
        (k : Governance.RoomId) (r : Governance.Room) (h : (g.rooms.insert k₀ r₀)[k]? = some r) :
        Room.fieldsBounded r := by
      rcases get_insert_cases _ _ _ _ _ h with ⟨_, rfl⟩ | h
      · exact h₀
      · exact hr k r h
    have hprop {k₀ : Governance.RoomId × Governance.ProposalId} {p₀ : Governance.Proposal}
        (h₀ : Effect.fieldsBounded p₀.effect) (k : Governance.RoomId × Governance.ProposalId)
        (p : Governance.Proposal) (h : (g.proposals.insert k₀ p₀)[k]? = some p) :
        Effect.fieldsBounded p.effect := by
      rcases get_insert_cases _ _ _ _ _ h with ⟨_, rfl⟩ | h
      · exact h₀
      · exact hp k p h
    rcases a with _ | ⟨_, _, _ | _⟩ | _ | ⟨_, _, _ | _ | _ | _⟩ | _ | ⟨_, _, _ | _ | _ | _⟩
    all_goals
      simp only [Governance.RoomAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
    case openRoom => obtain ⟨_, _, rfl⟩ := h; exact ⟨hroom hb, hp⟩
    case setRole.false | setRole.true =>
      obtain ⟨r, h, _, _, rfl⟩ := h
      exact ⟨hroom (r₀ := { r with members := _ }) (hr _ r h), hp⟩
    case propose => obtain ⟨_, _, _, _, rfl⟩ := h; exact ⟨hr, hprop hb⟩
    case castVote.approve | castVote.reject | castVote.abstain =>
      obtain ⟨_, _, p, h, _, _, rfl⟩ := h
      exact ⟨hr, hprop (hp _ p h)⟩
    case cancelProposal =>
      obtain ⟨_, _, p, h, _, _, rfl⟩ := h
      exact ⟨hr, hprop (hp _ p h)⟩
    case enact.payout | enact.deal =>
      obtain ⟨p, h, _, _, rfl⟩ := h
      exact ⟨hr, hprop (hp _ p h)⟩
    case enact.charter =>
      obtain ⟨p, h, _, _, r, _, rfl⟩ := h
      exact ⟨hroom hb, hprop (hp _ p h)⟩
    case enact.officers =>
      obtain ⟨p, h, _, _, r, h', rfl⟩ := h
      exact ⟨hroom (hr _ r h'), hprop (hp _ p h)⟩
  | _ =>
    unfold nextGovernance at h
    split at h
    · cases h; exact ⟨hr, hp⟩
    · cases h

/-! ## What a swap action writes -/

/-- A step's swap state holds old rounds and orders, and ones whose amounts
    the action's own checks bound. -/
private theorem swaps_cases {now : Governance.Turn} {action : Action} {signer : ActorId}
    {base : State} {s s' : Swaps.SwapState}
    (h : nextSwaps now action signer base s = some s')
    (hp : ∀ p, s.pool = some p → Pool.fieldsBounded p)
    (hr : ∀ (k : Swaps.RoundId) (r : Swaps.RoundRecord), s.rounds[k]? = some r → Round.fieldsBounded r.round)
    (ho : ∀ (k : (Swaps.RoundId × ResourceId) × ActorId) (o : Swaps.Order), s.orders[k]? = some o → o.amount < Swaps.sizeLimit) :
    (∀ p, s'.pool = some p → Pool.fieldsBounded p) ∧
      (∀ (k : Swaps.RoundId) (r : Swaps.RoundRecord), s'.rounds[k]? = some r → Round.fieldsBounded r.round) ∧
      (∀ (k : (Swaps.RoundId × ResourceId) × ActorId) (o : Swaps.Order), s'.orders[k]? = some o → o.amount < Swaps.sizeLimit) := by
  cases action with
  | swap a =>
    cases a with
    | order n r q m =>
      simp only [nextSwaps, Swaps.SwapAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
        guard_eq_some, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, _, p, _, _, ⟨hfits, hsound, _⟩, _, ⟨_, htotal⟩, rfl⟩ := h
      have hround : Round.fieldsBounded (p.round.payIn r q) := by
        obtain ⟨_, _, hn, hd, _⟩ := hsound
        have key (x y tx ty : Nat) (hn : y + 2 * ty < Swaps.sizeLimit)
            (hd : x + 2 * tx < Swaps.sizeLimit) :
            x < Swaps.sizeLimit ∧ y < Swaps.sizeLimit ∧ tx < Swaps.sizeLimit ∧
              ty < Swaps.sizeLimit := by omega
        exact key _ _ _ _ hn hd
      refine ⟨fun p' h => ?_, fun k r' h => ?_, fun k o h => ?_⟩ <;> dsimp only at h
      · cases h; exact ⟨hround, hfits⟩
      · rcases get_insert_cases _ _ _ _ _ h with ⟨_, rfl⟩ | h
        · exact hround
        · exact hr k r' h
      · rcases get_insert_cases _ _ _ _ _ h with ⟨_, rfl⟩ | h
        · exact htotal
        · exact ho k o h
    | settle n r x out =>
      simp only [nextSwaps, Swaps.SwapAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
        guard_eq_some, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, _, rec, hrec, o, _, p, hpool, _, ⟨hfits, _⟩, p', hpay, rfl⟩ := h
      refine ⟨fun p'' h => ?_, fun k r' h => ?_, fun k o h => ?_⟩ <;>
        dsimp only at h
      · cases h
        have hround : Round.fieldsBounded (if p.number = n then p.close else p).round := by
          split
          · exact Encoding.Round.zero_fieldsBounded
          · exact (hp p hpool).1
        unfold Swaps.Pool.pay at hpay
        split at hpay <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hpay <;>
          obtain ⟨_, rfl⟩ := hpay
        · exact ⟨hround, hfits.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hfits.2⟩
        · exact ⟨hround, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hfits.1, hfits.2⟩
      · split at h
        · exact hr k r' (get_erase _ _ _ _ h)
        · rcases get_insert_cases _ _ _ _ _ h with ⟨_, rfl⟩ | h
          · exact hr n rec hrec
          · exact hr k r' h
      · exact ho k o (get_erase _ _ _ _ h)
  | _ => cases h; exact ⟨hp, hr, ho⟩

/-! ## What a deal action writes -/

/-- A deal opened with terms that fit fits. -/
private theorem openDeal_cases {now : Governance.Turn} {n : UInt64} {t : Deals.DealTerms}
    {s s' : Deals.DealState} (ht : DealTerms.fieldsBounded t) (h : s.openDeal now n t = some s')
    (hd : ∀ (k : Deals.DealId) (d : Deals.Deal), s.deals[k]? = some d → Deal.fieldsBounded d) :
    s'.pools = s.pools ∧ ∀ (k : Deals.DealId) (d : Deals.Deal), s'.deals[k]? = some d → Deal.fieldsBounded d := by
  simp only [Deals.DealState.openDeal, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, rfl⟩ := h
  refine ⟨rfl, fun k d h => ?_⟩
  rcases get_insert_cases _ _ _ _ _ h with ⟨_, rfl⟩ | h
  · exact ⟨ht, nofun, nofun⟩
  · exact hd k d h

/-- A step's deals hold old pools and deals, and ones whose amounts the
    action's own checks bound. -/
private theorem deals_cases {now : Governance.Turn} {action : Action} {signer : ActorId}
    {s s' : Deals.DealState} (hb : Action.fieldsBounded action)
    (h : nextDeals now action signer s = some s')
    (hp : ∀ (k : Deals.PoolId) (p : Deals.JuryPool), s.pools[k]? = some p → JuryPool.fieldsBounded p)
    (hd : ∀ (k : Deals.DealId) (d : Deals.Deal), s.deals[k]? = some d → Deal.fieldsBounded d) :
    (∀ (k : Deals.PoolId) (p : Deals.JuryPool), s'.pools[k]? = some p → JuryPool.fieldsBounded p) ∧
      ∀ (k : Deals.DealId) (d : Deals.Deal), s'.deals[k]? = some d → Deal.fieldsBounded d := by
  have hpool {k₀ : Deals.PoolId} {p₀ : Deals.JuryPool} (h₀ : JuryPool.fieldsBounded p₀)
      (k : Deals.PoolId) (p : Deals.JuryPool) (h : (s.pools.insert k₀ p₀)[k]? = some p) :
      JuryPool.fieldsBounded p := by
    rcases get_insert_cases _ _ _ _ _ h with ⟨_, rfl⟩ | h
    · exact h₀
    · exact hp k p h
  have hdeal {k₀ : Deals.DealId} {d₀ : Deals.Deal} (h₀ : Deal.fieldsBounded d₀)
      (k : Deals.DealId) (d : Deals.Deal) (h : (s.deals.insert k₀ d₀)[k]? = some d) :
      Deal.fieldsBounded d := by
    rcases get_insert_cases _ _ _ _ _ h with ⟨_, rfl⟩ | h
    · exact h₀
    · exact hd k d h
  cases action with
  | deal a =>
    replace h : a.apply now signer s = some s' := h
    cases a <;>
      simp only [Deals.DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
        guard_eq_some, Option.pure_def, Option.some.injEq] at h
    case openPool =>
      obtain ⟨_, _, rfl⟩ := h
      exact ⟨hpool ⟨hb.1, hb.2, (by decide : (0 : Nat) < Swaps.sizeLimit)⟩, hd⟩
    case setPlace =>
      obtain ⟨p, h₀, h⟩ := h
      split at h <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      · obtain ⟨_, _, _, _, rfl⟩ := h; exact ⟨hp, hd⟩
      · obtain ⟨_, _, rfl⟩ := h
        exact ⟨hpool (p₀ := { p with places := _ }) (hp _ p h₀), hd⟩
    case openDeal =>
      obtain ⟨_, _, s₁, h₁, rfl⟩ := h
      obtain ⟨hpools, hdeals⟩ := openDeal_cases hb h₁ hd
      exact ⟨fun k p h => hp k p (hpools ▸ h), hdeals⟩
    case accept =>
      obtain ⟨d, h₀, p, h₁, _, ⟨_, _, _, _, _, hopen⟩, rfl⟩ := h
      have hfit := hp _ p h₁
      exact ⟨hpool ⟨hfit.1, hfit.2.1, Nat.lt_of_le_of_lt hopen hfit.2.1⟩,
        hdeal (d₀ := { d with accepted := true }) (hd _ d h₀)⟩
    case offer =>
      obtain ⟨d, h₀, side, _, p, _, _, ⟨_, _, _, _, hshare, _⟩, rfl⟩ := h
      have hfit := hd _ d h₀
      have hs := Nat.lt_of_le_of_lt hshare hfit.1.2.1
      refine ⟨hp, hdeal ?_⟩
      have key (d' : Deals.Deal) (h : Deal.fieldsBounded d') (now places) :
          Deal.fieldsBounded { d' with offered := now } ∧
            Deal.fieldsBounded { d' with first := some (.begin now places) } := ⟨h, h⟩
      unfold Deals.Deal.afterOffer
      cases side <;> dsimp only <;> (repeat' split) <;>
        first
          | exact ⟨hfit.1, by rintro _ ⟨⟩; exact hs, hfit.2.2⟩
          | exact ⟨hfit.1, hfit.2.1, by rintro _ ⟨⟩; exact hs⟩
    case ballot =>
      obtain ⟨d, h₀, _, _, _, _, _, _, rfl⟩ := h
      refine ⟨hp, hdeal ?_⟩
      unfold Deals.Deal.afterBallot
      split <;> exact hd _ d h₀
    case appeal =>
      obtain ⟨d, h₀, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
      exact ⟨hp, hdeal (d₀ := { d with appeal := _ }) (hd _ d h₀)⟩
    case close id _ _ _ _ _ _ _ =>
      obtain ⟨d, _, _, _, _, _, h⟩ := h
      have hrest := fun k d (h : (s.deals.erase id)[k]? = some d) => hd k d (get_erase _ _ _ _ h)
      split at h <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      · obtain ⟨p, h₁, rfl⟩ := h
        have hfit := hp _ p h₁
        exact ⟨hpool ⟨hfit.1, hfit.2.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hfit.2.2⟩, hrest⟩
      · subst h; exact ⟨hp, hrest⟩
  | room a =>
    unfold nextDeals at h
    split at h
    · contradiction
    · next heq =>
      cases heq
      split at h
      · obtain ⟨hpools, hdeals⟩ := openDeal_cases hb h hd
        exact ⟨fun k p h => hp k p (hpools ▸ h), hdeals⟩
      · cases h
    · cases h; exact ⟨hp, hd⟩
  | _ => cases h; exact ⟨hp, hd⟩

/-! ## Room to grow -/

/-- `HeadRoom p k`: the next `k` positions from `p` cannot overflow the
    8-byte head of a counter.  Per position a nonce rises by at most
    one. -/
structure HeadRoom (p : ReplayPoint) (k : Nat) : Prop where
  /-- The position, which a withdrawal records. -/
  index : p.idx + k ≤ 256 ^ 8
  /-- Each actor's next nonce. -/
  nonce : ∀ a, expectsNonce p.state a + k < 256 ^ 8

/-- Room for a longer trace is room for a shorter one. -/
@[api] theorem HeadRoom.mono {p : ReplayPoint} {k k' : Nat} (h : HeadRoom p k)
    (hle : k' ≤ k) : HeadRoom p k' where
  index := Nat.le_trans (Nat.add_le_add_left hle _) h.index
  nonce := fun a => Nat.lt_of_le_of_lt (Nat.add_le_add_left hle _) (h.nonce a)

/-! ## The canonical bounds, along a trace -/

/-- A step uses up one unit of head room, and one for each position it
    leaves out. -/
private theorem headRoom_step (cfg : RuntimeConfig) (p : ReplayPoint) (pos : Nat)
    (es' : ExtendedState) (st : LedgerAction) (k : Nat) (hpos : p.idx ≤ pos)
    (hroom : HeadRoom p (pos - p.idx + k + 1))
    (hok : runtimeStep cfg p.state pos st = .ok es') : HeadRoom ⟨pos + 1, es'⟩ k := by
  obtain ⟨_, hnon, _⟩ := runtimeStep_fields cfg _ es' _ st hok
  refine ⟨?_, fun a => ?_⟩
  · have := hroom.index
    show pos + 1 + k ≤ _; omega
  · refine Nat.lt_of_le_of_lt (Nat.add_le_add_right (hnon a) k) ?_
    rw [Nat.add_assoc, Nat.add_comm 1 k]
    exact (hroom.mono (Nat.succ_le_succ (Nat.le_add_left k _))).nonce a

/-- One step from a canonical state with room for it reaches a canonical
    state.  Strategy: the nonces come from the room the
    post-state still has (`headRoom_step`); each remaining entry is an
    old one or one the width gate checked; balances by
    `balancesBounded_of_runtimeReachable`. -/
private theorem canonicalBounds_step (cfg : RuntimeConfig) (p : ReplayPoint) (pos : Nat)
    (es' : ExtendedState) (st : LedgerAction) (k : Nat) (hc : ExtendedState.CanonicalBounds p.state)
    (hpos : p.idx ≤ pos) (hroom : HeadRoom p (pos - p.idx + k + 1))
    (hok : runtimeStep cfg p.state pos st = .ok es') :
    ExtendedState.CanonicalBounds es' := by
  have hroom' := headRoom_step cfg p pos es' st k hpos hroom hok
  obtain ⟨hb, hk, hw⟩ := runtimeStep_gate cfg _ es' _ st hok
  obtain ⟨_, _, _, hr, hl, hbr, hgov, hsw, hdl⟩ := runtimeStep_fields cfg _ es' _ st hok
  have hbal : BalancesBounded es' :=
    balancesBounded_of_runtimeReachable cfg p ⟨pos + 1, es'⟩
      (fun r a => getBalance_lt_of_canonicalBounds p.state r a hc)
      (.step pos st es' hpos hok (.refl _))
  have hidx := hroom.index
  obtain ⟨hrooms, heffects⟩ := governance_cases hb hgov
    (fun k r h => hc.gov_room (k, r) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr h))
    (fun k q h => hc.gov_effect (k, q) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr h))
  obtain ⟨hpool, hrounds, horders⟩ := swaps_cases hsw hc.swap_pool
    (fun k r h => hc.swap_round (k, r) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr h))
    (fun k o h => hc.swap_order (k, o) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr h))
  obtain ⟨hjury, hdeals⟩ := deals_cases hb hdl
    (fun k p h => hc.jury_pool (k, p) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr h))
    (fun k d h => hc.deal_fits (k, d) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr h))
  -- Entries by membership, for the maps that keep old entries.
  have hpols : ∀ q ∈ es'.localPolicies.toList, LocalPolicy.fieldsBounded q.2 := by
    intro q hq
    have hg := TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
    rw [hl] at hg
    rcases policy_cases _ _ _ hb q.1 q.2 hg with h | h
    · exact hc.lp_pol q (TreeMap.mem_toList_iff_getElem?_eq_some.mpr h)
    · exact h
  have hcons : ∀ q ∈ es'.bridge.consumed.toList, q.1 < 256 ^ 8 ∧
      q.2.amount < 256 ^ 32 := by
    intro q hq
    have hg := TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
    rw [hbr] at hg
    rcases consumed_cases _ _ _ hb q.1 q.2 hg with h | h
    · have hm := TreeMap.mem_toList_iff_getElem?_eq_some.mpr h
      exact ⟨hc.bs_cons_id q hm, (hc.bs_cons_rec q hm).2⟩
    · exact h
  have hpend : ∀ q ∈ es'.bridge.pending.toList, q.1 < 256 ^ 8 ∧
      q.2.amount < 256 ^ 32 ∧ q.2.maxFee < 256 ^ 32 ∧ q.2.position < 256 ^ 8 ∧
        q.2.wdId < 256 ^ 8 := by
    intro q hq
    have hg := TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
    rw [hbr] at hg
    rcases pending_cases _ _ _ hb hw q.1 q.2 hg with h | ⟨h₁, h₂, hf, h₃, h₄⟩
    · have hm := TreeMap.mem_toList_iff_getElem?_eq_some.mpr h
      exact ⟨hc.bs_pend_id q hm, (hc.bs_pend_wd q hm).2⟩
    · exact ⟨h₁, h₂, hf, by rw [h₃]; omega, h₄⟩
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
      · exact Nat.lt_of_le_of_lt h (by decide)
    lp_pol := hpols
    bs_cons_id := fun q hq => (hcons q hq).1
    bs_cons_rec := fun q hq => ⟨q.2.resource.toNat_lt, (hcons q hq).2⟩
    bs_pend_id := fun q hq => (hpend q hq).1
    bs_pend_wd := fun q hq => ⟨q.2.resource.toNat_lt, (hpend q hq).2⟩
    bs_nxt := runtimeStep_nextWdId_fits cfg _ es' _ st hc.bs_nxt hok
    budget_val := runtimeStep_budgetsFit cfg _ es' _ st hc.budget_val hok
    gov_room := fun q hq => hrooms q.1 q.2 (TreeMap.mem_toList_iff_getElem?_eq_some.mp hq)
    gov_effect := fun q hq => heffects q.1 q.2 (TreeMap.mem_toList_iff_getElem?_eq_some.mp hq)
    swap_pool := hpool
    swap_round := fun q hq => hrounds q.1 q.2 (TreeMap.mem_toList_iff_getElem?_eq_some.mp hq)
    swap_order := fun q hq => horders q.1 q.2 (TreeMap.mem_toList_iff_getElem?_eq_some.mp hq)
    jury_pool := fun q hq => hjury q.1 q.2 (TreeMap.mem_toList_iff_getElem?_eq_some.mp hq)
    deal_fits := fun q hq => hdeals q.1 q.2 (TreeMap.mem_toList_iff_getElem?_eq_some.mp hq) }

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
  | @step p q pos st es' hpos hok hnext ih =>
    have hle : pos + 1 ≤ q.idx := runtimeReachable_idx_le hnext
    have hroom₁ : HeadRoom p (pos - p.idx + (q.idx - (pos + 1)) + 1) := hroom.mono (by omega)
    exact ih (canonicalBounds_step cfg p pos es' st _ hgen hpos hroom₁ hok)
      (headRoom_step cfg p pos es' st _ hpos hroom₁ hok)

end Runtime
end LegalKernel
