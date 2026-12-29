-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Bridge.GasPoolCover
import LegalKernel.Deals.Book
import LegalKernel.Runtime.GovernanceReachable
import LegalKernel.Runtime.L1Deposits
import LegalKernel.Runtime.SwapReachable

/-!
# LegalKernel.Runtime.DealReachable — deals and juries, along a trace

Genesis Plan §8.13; remediation plan JL.2, statements in
`docs/planning/statements/sp5.md`.

What every submission the runtime folds keeps, from a state without deals:

* `deal_always_closes`: from 24 days after its last turn anyone can close a
  deal, and the court has the money.
* `close_pays_what_is_held`: a deal pays exactly what the court holds for
  it.
* `deals_kept`: every deal is a good one, so that what `Deals/Book.lean` says
  of a good deal (`ruling_is_an_offer`, `loser_pays`, `result_final`) holds of
  each.
* `jury_fixed_at_opening`: who may ever judge a deal is fixed when it is
  opened.
* `juror_is_drawn`: who may vote.  `ballot_names_l1_draw`
  (`Runtime/ActionList.lean`) adds that the draw is L1's.
* `juror_votes_once`: no juror's ballot in a deal is logged twice.
* `court_holds_what_it_owes`: the court has the money of every open deal.
* `tally_is_ballots`: a jury's count is the ballots logged.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Runtime

open LegalKernel.Authority
open LegalKernel.Authority.PolicyTable
open LegalKernel.Bridge
open LegalKernel.Deals
open LegalKernel.Governance
open Std

/-! ## Who may take from the court -/

/-- **The policy guards the court**: nobody signs for it, and no action but a
    deal's takes from it. -/
def CourtGuardedPolicy (P : AuthorityPolicy) : Prop :=
  ∀ signer act, P.authorized signer act → signer ≠ courtActor ∧
    ((∀ a, act ≠ .deal a) → ∀ d ∈ act.debits signer, d.2 ≠ courtActor)

/-- **The binary's table guards the court.** -/
@[api] theorem binaryTable_courtGuarded : CourtGuardedPolicy binaryTable.toPolicy := by
  intro signer act hauth
  obtain ⟨_, hne, _, hu, hbind⟩ := (binaryTable_authorized_iff signer act).1 hauth
  refine ⟨hne, fun h_other => ?_⟩
  have h_reserve : ammReserveActor ≠ courtActor := by decide
  have h_pool : gasPoolActor ≠ courtActor := by decide
  cases act with
  | deal a => exact absurd rfl (h_other a)
  | room a =>
    intro d hd
    cases h : a.payment? with
    | none => simp [Action.debits, h] at hd
    | some p =>
      obtain ⟨r, treasury, recipient, amount⟩ := p
      simp only [Action.debits, h, Option.map_some, Option.toList_some, List.mem_singleton] at hd
      subst hd
      exact a.payment?_ne h (by decide : courtActor < _)
  | swap a => cases a <;> simp_all [Action.debits, Swaps.SwapAction.payment]
  | _ =>
    simp_all [signerBinding, Action.debits, Action.principal?, unbackedMoverTags, Action.tag]

/-! ## One step -/

/-- A position's turn, as a number. -/
private theorem turnOf_toNat {idx : Nat} (h : idx < 2 ^ 64) :
    (turnOf idx).toNat = idx / slotsPerTurn := by
  unfold turnOf
  rw [UInt64.toNat_ofNat_of_lt']
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h

/-- What the court has after an account paid into it. -/
private theorem court_paid {s : State} {r : ResourceId} {payer : ActorId} {x : Amount}
    (h : payer ≠ courtActor) (r' : ResourceId) :
    getBalance ((Laws.payOut r payer [(courtActor, x)]).apply_impl s) r' courtActor =
      getBalance s r' courtActor + if r = r' then x else 0 := by
  by_cases h_r : r = r'
  · subst h_r
    show getBalance (setBalance _ r courtActor (getBalance (Laws.debited r payer _ s) r courtActor
      + x)) r courtActor = _
    rw [getBalance_setBalance_same, ite_eq_left rfl, Laws.debited,
      getBalance_setBalance_other _ _ _ _ _ _ (.inr h)]
  · rw [Laws.getBalance_payOut_of_not_named _ _ _ _ _ _ (.inl h_r), ite_eq_right h_r]; rfl

/-- What the court has after it paid. -/
private theorem court_pays {s : State} {r : ResourceId} {cs : Laws.Credits} (r' : ResourceId) :
    getBalance s r' courtActor ≤
      getBalance ((Laws.payOut r courtActor cs).apply_impl s) r' courtActor +
        if r = r' then cs.total else 0 := by
  have h := Laws.getBalance_le_creditAll r r' courtActor cs (Laws.debited r courtActor cs.total s)
  by_cases h_r : r = r'
  · subst h_r
    rw [ite_eq_left rfl]
    rw [Laws.debited, getBalance_setBalance_same] at h
    exact Nat.sub_le_iff_le_add.mp h
  · rw [ite_eq_right h_r]
    rw [Laws.debited, getBalance_setBalance_other _ _ _ _ _ _ (.inl h_r)] at h
    exact h

/-- What a deal action does to the court's balance. -/
private theorem court_step {s : State} {signer : ActorId} {a : DealAction}
    (h_signer : signer ≠ courtActor) (hpre : ((Action.deal a).toTransition signer).pre s)
    (r : ResourceId) :
    getBalance s r courtActor + a.paysIn signer r ≤
      getBalance (step_impl s ((Action.deal a).toTransition signer)) r courtActor
        + a.paysOut signer r := by
  unfold step_impl
  rw [ite_eq_left hpre]
  cases a <;>
    simp only [Action.toTransition, DealAction.payment?, DealAction.paysIn, DealAction.paysOut,
      h_signer, ne_eq, not_false_eq_true, and_true, and_false, ite_false, not_true_eq_false,
      Nat.add_zero]
  case openPool | setPlace | accept => exact Nat.le_refl _
  case openDeal | offer | appeal =>
    rw [court_paid h_signer]
    exact Nat.le_refl _
  all_goals exact court_pays r

/-- An action other than a deal's, or a room's that opens one, leaves the
    deals alone. -/
private theorem nextDeals_other {now : Turn} {action : Action} {signer : ActorId}
    {s s' : DealState} (h : nextDeals now action signer s = some s')
    (h_deal : ∀ a, action ≠ .deal a) (h_room : ∀ room n t, action ≠ .room (.enact room n (.deal t))) :
    s' = s := by
  unfold nextDeals at h
  split at h
  · exact absurd rfl (h_deal _)
  · exact absurd rfl (h_room _ _ _)
  · exact (Option.some.inj h).symm

/-- What holds of the deals along a run. -/
private structure CourtBooks (es : ExtendedState) (idx : Nat) : Prop where
  kept : Kept es.deals (idx / slotsPerTurn)
  solvent : ∀ r, es.deals.owed r ≤ getBalance es.base r courtActor

/-- An accepted step keeps the court's books. -/
private theorem runtimeStep_courtBooks {cfg : RuntimeConfig}
    (hguard : CourtGuardedPolicy cfg.policy) {es es' : ExtendedState} {from_ idx : Nat}
    {st : LedgerAction} (h_from : from_ ≤ idx) (h_idx : idx < 2 ^ 64)
    (hok : runtimeStep cfg es idx st = .ok es') (h : CourtBooks es from_) :
    CourtBooks es' (idx + 1) := by
  obtain ⟨hbase, _, _, _, _, _, _, _, hd⟩ := runtimeStep_fields cfg es es' idx st hok
  obtain ⟨hadm, _⟩ := (runtimeStep_ok_iff cfg es es' idx st).1 hok
  have hpre : (st.action.toTransition st.signer).pre es.base := hadm.1.2.2.1
  have h_now := turnOf_toNat h_idx
  have h_kept : Kept es.deals (turnOf idx).toNat :=
    h_now ▸ h.kept.mono (Nat.div_le_div_right h_from)
  have h_later {s : DealState} (h : Kept s (turnOf idx).toNat) :
      Kept s ((idx + 1) / slotsPerTurn) :=
    h.mono (h_now ▸ Nat.div_le_div_right (Nat.le_succ idx))
  -- An action that does not touch the deals leaves the court at least what it has.
  have h_other (h_deals : es'.deals = es.deals) (h_free : ∀ a, st.action ≠ .deal a) :
      CourtBooks es' (idx + 1) := by
    refine ⟨h_deals ▸ h_later h_kept, fun r => ?_⟩
    rw [h_deals, hbase]
    refine Nat.le_trans (h.solvent r) (balance_nondecreasing_of_not_debited _ _ _ _ _ fun hd => ?_)
    rcases hadm.authorized_or_deposit with h_auth | h_dep
    · exact (hguard _ _ h_auth).2 h_free _ hd rfl
    · unfold LedgerAction.depositId? at h_dep
      cases h_a : st.action <;> rw [h_a] at h_dep hd <;>
        first | cases h_dep; done | exact List.not_mem_nil hd
  obtain ⟨action, signer, origin⟩ := st
  cases action with
  | deal a =>
    have h_signer : signer ≠ courtActor := (hguard _ _
      (hadm.authorized_or_deposit.resolve_right nofun)).1
    obtain ⟨h_kept', h_owed⟩ := owed_apply h_signer h_kept hd
    refine ⟨h_later h_kept', fun r => ?_⟩
    have h₁ := h_owed r
    have h₂ := court_step h_signer hpre r
    have h₃ := h.solvent r
    rw [hbase]
    exact Nat.le_of_add_le_add_right (b := a.paysOut signer r)
      (Nat.le_trans (Nat.le_of_eq h₁) (Nat.le_trans (Nat.add_le_add_right h₃ _) h₂))
  | room a =>
    by_cases h_deal : ∃ room n t, a = .enact room n (.deal t)
    · obtain ⟨room, n, t, rfl⟩ := h_deal
      replace hd : (if t.payer = treasuryOf room then
        es.deals.openDeal (turnOf idx) n t else none) = some es'.deals := hd
      split at hd
      · obtain ⟨h_kept', h_owed⟩ := h_kept.openDeal hd
        refine ⟨h_later h_kept', fun r => ?_⟩
        have h_treasury : treasuryOf room ≠ courtActor := treasuryOf_ne (by decide) room
        rw [h_owed, hbase]
        refine Nat.le_trans (Nat.add_le_add_right (h.solvent r) _) (Nat.le_of_eq ?_)
        unfold step_impl
        rw [ite_eq_left hpre]
        simp only [Action.toTransition, RoomAction.payment?, Laws.transfer]
        by_cases h_r : t.resource = r
        · subst h_r
          rw [ite_eq_left rfl, getBalance_setBalance_same,
            getBalance_setBalance_other _ _ _ _ _ _ (.inr h_treasury)]
        · rw [ite_eq_right h_r, getBalance_setBalance_other _ _ _ _ _ _ (.inl h_r),
            getBalance_setBalance_other _ _ _ _ _ _ (.inl h_r)]; rfl
      · cases hd
    · exact h_other (nextDeals_other hd nofun
        fun _ _ _ h => h_deal ⟨_, _, _, Action.room.inj h⟩) nofun
  | _ => exact h_other (Option.some.inj hd).symm nofun

/-- Without deals the court owes nothing. -/
private theorem courtBooks_empty {es : ExtendedState} (h : es.deals = .empty) (idx : Nat) :
    CourtBooks es idx := by
  refine ⟨fun n d hd => ?_, fun r => ?_⟩
  · rw [h] at hd; simp [DealState.deal?, DealState.empty] at hd
  · rw [h]; exact Nat.zero_le _

/-- **A run keeps the court's books.** -/
private theorem runtimeFold_courtBooks (cfg : RuntimeConfig)
    (hguard : CourtGuardedPolicy cfg.policy) (p : ReplayPoint) (log : List (Nat × LedgerAction))
    (h_empty : p.state.deals = .empty) (h_fits : (runtimeFold cfg p log).idx ≤ 2 ^ 64) :
    CourtBooks (runtimeFold cfg p log).state (runtimeFold cfg p log).idx := by
  have h := runtimeFold_induction (cfg := cfg)
    (motive := fun p q _ => p.idx ≤ q.idx ∧
      (q.idx ≤ 2 ^ 64 → CourtBooks p.state p.idx → CourtBooks q.state q.idx))
    (fun _ => ⟨Nat.le_refl _, fun _ h => h⟩)
    (fun p pos st es' q logged h_pos hok ih => by
      have h_le : pos + 1 ≤ q.idx := ih.1
      exact ⟨by omega, fun h_fits h =>
        ih.2 h_fits (runtimeStep_courtBooks hguard h_pos (by omega) hok h)⟩) p log
  exact h.2 h_fits (courtBooks_empty h_empty _)

/-! ## How a deal ends -/

/-- **Every deal a run leaves is a good one**, so `Deal.ruling_is_an_offer`
    speaks of all of them. -/
@[api] theorem deals_kept (cfg : RuntimeConfig) (hguard : CourtGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction)) (h_empty : p.state.deals = .empty)
    (h_fits : (runtimeFold cfg p log).idx ≤ 2 ^ 64) :
    Kept (runtimeFold cfg p log).state.deals ((runtimeFold cfg p log).idx / slotsPerTurn) :=
  (runtimeFold_courtBooks cfg hguard p log h_empty h_fits).kept

/-- **The court holds what it owes.**  After any run, what the court has of a
    resource covers what its open deals hold of it.  It may have more: anybody
    can send it money. -/
@[headline "JL" "The court holds the money of every open deal"]
theorem court_holds_what_it_owes (cfg : RuntimeConfig) (hguard : CourtGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction)) (h_empty : p.state.deals = .empty)
    (h_fits : (runtimeFold cfg p log).idx ≤ 2 ^ 64) (r : ResourceId) :
    (runtimeFold cfg p log).state.deals.owed r ≤
      getBalance (runtimeFold cfg p log).state.base r courtActor :=
  (runtimeFold_courtBooks cfg hguard p log h_empty h_fits).solvent r

/-- What a deal holds, the court has. -/
private theorem held_le_court {es : ExtendedState} {idx : Nat} (h : CourtBooks es idx) {n : DealId}
    {d : Deal} (hd : es.deals.deal? n = some d) :
    d.held ≤ getBalance es.base d.terms.resource courtActor := by
  have := Swaps.le_weigh (fun _ (d' : Deal) => if d'.terms.resource = d.terms.resource then d'.held
    else 0) hd
  rw [ite_eq_left rfl] at this
  exact Nat.le_trans this (h.solvent _)

/-- **Every deal ends.**  In any turn from 24 days after its last one, anyone
    can close it, whatever its sides, its jurors and its pool's keeper did or
    did not do; and the court has what it pays. -/
@[headline "JL" "Anyone can close a deal 24 days after its last turn"]
theorem deal_always_closes (cfg : RuntimeConfig) (hguard : CourtGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction)) (h_empty : p.state.deals = .empty)
    (h_fits : (runtimeFold cfg p log).idx ≤ 2 ^ 64) {n : DealId} {d : Deal}
    (hd : (runtimeFold cfg p log).state.deals.deal? n = some d) {now : Turn}
    (h_now : (runtimeFold cfg p log).idx / slotsPerTurn ≤ now.toNat)
    (h_late : d.terms.last.toNat + 24 * dayTurns ≤ now.toNat) (anyone : ActorId) :
    ∃ appellant toPayer toPayee toAppellant,
      (nextDeals now (.deal (.close n d.terms.resource d.terms.payee appellant
        toPayer toPayee toAppellant)) anyone (runtimeFold cfg p log).state.deals).isSome ∧
      toPayer + toPayee + toAppellant ≤
        getBalance (runtimeFold cfg p log).state.base d.terms.resource courtActor := by
  have h := runtimeFold_courtBooks cfg hguard p log h_empty h_fits
  obtain ⟨g, _⟩ := h.kept.mono h_now n d hd
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp (Deal.result_isSome g (by
    unfold answerTurns juryTurns; omega))
  refine ⟨d.appellant, (d.split res).1, (d.split res).2.1, (d.split res).2.2, ?_, ?_⟩
  · simp [nextDeals, DealAction.apply, hd, hres, guard]
  · rw [Deal.split_sum g res (Deal.result_share_le g hres)]
    exact held_le_court h hd

/-- **Money in is money out.**  However and whenever a deal is closed, by
    whomever, it pays exactly what the court holds for it. -/
@[headline "JL" "A deal pays exactly what is held for it"]
theorem close_pays_what_is_held (cfg : RuntimeConfig) (hguard : CourtGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction)) (h_empty : p.state.deals = .empty)
    (h_fits : (runtimeFold cfg p log).idx ≤ 2 ^ 64) {n : DealId} {d : Deal}
    (hd : (runtimeFold cfg p log).state.deals.deal? n = some d) {now : Turn} {signer : ActorId}
    {resource : ResourceId} {payee appellant : ActorId}
    {toPayer toPayee toAppellant : Amount}
    (h_close : (nextDeals now (.deal (.close n resource payee appellant toPayer toPayee
      toAppellant)) signer (runtimeFold cfg p log).state.deals).isSome) :
    resource = d.terms.resource ∧ toPayer + toPayee + toAppellant = d.held := by
  obtain ⟨g, _⟩ := (runtimeFold_courtBooks cfg hguard p log h_empty h_fits).kept n d hd
  obtain ⟨s', h_close⟩ := Option.isSome_iff_exists.mp h_close
  simp only [nextDeals, DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
    guard_eq_some] at h_close
  obtain ⟨e, he, res, hres, _, ⟨h_resource, _, _, h_split⟩, _⟩ := h_close
  cases hd.symm.trans he
  refine ⟨h_resource, ?_⟩
  rw [← Deal.split_sum g res (Deal.close_share_le g hres), ← h_split]

/-! ## The jurors -/

/-- A step keeps the places numbered, and does to the jurors of open deals
    what `sits_apply` says. -/
private theorem runtimeStep_sits {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es') (h : es.deals.Numbered) :
    es'.deals.Numbered ∧ ∀ q i,
      (∀ m', es'.deals.place? q i = some m' → ∀ {opened start : Turn}, opened ≤ turnOf idx →
        m'.sits opened start = true →
          ∃ m, es.deals.place? q i = some m ∧ m.actor = m'.actor ∧ m.sits opened start = true) ∧
      ∀ m, es.deals.place? q i = some m → ∃ m', es'.deals.place? q i = some m' ∧ m'.actor = m.actor ∧
        ∀ {opened start : Turn}, opened ≤ turnOf idx → m.sits opened start = true →
          m'.sits opened start = true ∨
            st.signer = m.actor ∧ st.action = .deal (.setPlace q i 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, hd⟩ := runtimeStep_fields cfg es es' idx st hok
  by_cases h_deal : ∃ a, st.action = .deal a
  · obtain ⟨a, h_a⟩ := h_deal
    rw [h_a] at hd ⊢
    simpa only [Action.deal.injEq] using sits_apply h hd
  -- Whatever else happens, the pools and the places stay.
  have h_same : es'.deals.pools = es.deals.pools ∧ es'.deals.places = es.deals.places := by
    by_cases h_room : ∃ room n t, st.action = .room (.enact room n (.deal t))
    · obtain ⟨room, n, t, h_r⟩ := h_room
      rw [h_r] at hd
      simp only [nextDeals] at hd
      split at hd
      · simp only [DealState.openDeal, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at hd
        obtain ⟨_, _, _, _, hd⟩ := hd
        rw [← hd]; exact ⟨rfl, rfl⟩
      · cases hd
    · rw [nextDeals_other hd (fun a h => h_deal ⟨a, h⟩) fun _ _ _ h => h_room ⟨_, _, _, h⟩]
      exact ⟨rfl, rfl⟩
  unfold DealState.Numbered DealState.place? DealState.pool? at *
  rw [h_same.1, h_same.2]
  exact ⟨h, fun q i => ⟨fun m hm _ _ _ hs => ⟨m, hm, rfl, hs⟩,
    fun m hm => ⟨m, hm, rfl, fun _ hs => .inl hs⟩⟩⟩

/-- **Who may judge a deal is fixed when it is opened.**  Take any deal that is
    open after a run, and any run after it, whatever the pool's keeper does in
    it.  Whoever may sit on the deal's juries at its end could already; and
    whoever could still may, or has left the pool by their own action.
    Strategy: `sits_apply` at every step, whose turn is after the deal's. -/
@[headline "JL" "Who may judge a deal is fixed when it is opened"]
theorem jury_fixed_at_opening (cfg : RuntimeConfig) (hguard : CourtGuardedPolicy cfg.policy)
    (p : ReplayPoint) (before later : List (Nat × LedgerAction))
    (h_empty : p.state.deals = .empty) {q : ReplayPoint} (h_q : q = runtimeFold cfg p before)
    (h_fits : (runtimeFold cfg q later).idx ≤ 2 ^ 64) {n : DealId} {d : Deal}
    (hd : q.state.deals.deal? n = some d) (place : UInt64) (start : Turn) :
    (∀ m', (runtimeFold cfg q later).state.deals.place? d.terms.pool place = some m' →
      m'.sits d.opened start = true →
        ∃ m, q.state.deals.place? d.terms.pool place = some m ∧ m.actor = m'.actor ∧
          m.sits d.opened start = true) ∧
    ∀ m, q.state.deals.place? d.terms.pool place = some m → m.sits d.opened start = true →
      ∃ m', (runtimeFold cfg q later).state.deals.place? d.terms.pool place = some m' ∧
        m'.actor = m.actor ∧ (m'.sits d.opened start = true ∨
          ∃ st ∈ runtimeFoldLogged cfg q later, st.signer = m.actor ∧
            st.action = .deal (.setPlace d.terms.pool place 0)) := by
  have h_idx : q.idx ≤ (runtimeFold cfg q later).idx :=
    Nat.le_trans (Nat.le_add_right _ _) (runtimeFold_idx_ge cfg q later)
  have h_books := runtimeFold_courtBooks cfg hguard p before h_empty (by rw [← h_q]; omega)
  rw [← h_q] at h_books
  have h_opened := (h_books.kept n d hd).1.begun
  have h_numbered : q.state.deals.Numbered := by
    rw [h_q]
    refine runtimeFold_induction (cfg := cfg)
      (motive := fun p q _ => p.state.deals.Numbered → q.state.deals.Numbered)
      (fun _ h => h) (fun _ _ _ _ _ _ _ hok ih h => ih (runtimeStep_sits hok h).1) p before ?_
    rw [h_empty]
    intro q i h
    simp [DealState.place?, DealState.empty] at h
  clear hd h_q h_books h_idx
  have h := (runtimeFold_induction (cfg := cfg)
    (motive := fun q r logged => q.idx ≤ r.idx ∧ (r.idx ≤ 2 ^ 64 →
      d.opened.toNat ≤ q.idx / slotsPerTurn → q.state.deals.Numbered →
      (∀ m', r.state.deals.place? d.terms.pool place = some m' → m'.sits d.opened start = true →
        ∃ m, q.state.deals.place? d.terms.pool place = some m ∧ m.actor = m'.actor ∧
          m.sits d.opened start = true) ∧
      ∀ m, q.state.deals.place? d.terms.pool place = some m →
        ∃ m', r.state.deals.place? d.terms.pool place = some m' ∧ m'.actor = m.actor ∧
          (m.sits d.opened start = true → m'.sits d.opened start = true ∨ ∃ st ∈ logged, st.signer = m.actor ∧
            st.action = .deal (.setPlace d.terms.pool place 0))))
    ?_ ?_ q later).2 h_fits h_opened h_numbered
  · exact ⟨h.1, fun m hm hs => let ⟨m', hm', e, h_keep⟩ := h.2 m hm; ⟨m', hm', e, h_keep hs⟩⟩
  · exact fun q => ⟨Nat.le_refl _, fun _ _ _ =>
      ⟨fun m h hs => ⟨m, h, rfl, hs⟩, fun m h => ⟨m, h, rfl, .inl⟩⟩⟩
  · intro q pos st es' r logged h_pos hok ⟨h_le, ih⟩
    have h_le : pos + 1 ≤ r.idx := h_le
    refine ⟨by omega, fun h_fits h_opened h_numbered => ?_⟩
    have h_now : d.opened.toNat ≤ pos / slotsPerTurn :=
      Nat.le_trans h_opened (Nat.div_le_div_right h_pos)
    have h_turn : d.opened ≤ turnOf pos := by
      rw [UInt64.le_iff_toNat_le, turnOf_toNat (by omega)]; exact h_now
    obtain ⟨h_numbered', h_step⟩ := runtimeStep_sits hok h_numbered
    obtain ⟨h_back, h_on⟩ := h_step d.terms.pool place
    obtain ⟨ih_back, ih_on⟩ := ih h_fits
      (Nat.le_trans h_now (Nat.div_le_div_right (Nat.le_succ pos))) h_numbered'
    refine ⟨fun m' hm' hs => ?_, fun m hm => ?_⟩
    · obtain ⟨m₁, hm₁, e₁, hs₁⟩ := ih_back m' hm' hs
      obtain ⟨m, hm, e, hs⟩ := h_back m₁ hm₁ h_turn hs₁
      exact ⟨m, hm, e.trans e₁, hs⟩
    · obtain ⟨m₁, hm₁, e₁, h_keep⟩ := h_on m hm
      obtain ⟨m', hm', e, h⟩ := ih_on m₁ hm₁
      refine ⟨m', hm', e.trans e₁, fun hs => ?_⟩
      rcases h_keep h_turn hs with hs₁ | h_left
      · exact (h hs₁).imp_right fun ⟨st, h_mem, h_s, h_a⟩ =>
          ⟨st, List.mem_cons_of_mem _ h_mem, h_s.trans e₁, h_a⟩
      · exact .inr ⟨st, List.mem_cons_self, h_left⟩

/-- **Nobody chooses a juror, and no side judges its own case.**  An accepted
    ballot is from the juror of the place drawn for its seat, in the pool the
    deal's terms name, who was there 28 days before the deal; the draw is one
    L1 made after the case began; the juror is no side of the deal, and has
    not voted in it. -/
@[headline "JL" "Only a drawn juror votes, and never in its own case"]
theorem juror_is_drawn (cfg : RuntimeConfig) (es es' : ExtendedState) (idx : Nat)
    (st : LedgerAction) {n : DealId} {pool : PoolId} {ap : Bool} {seat place period random : UInt64}
    {choice : Side} {resource : ResourceId} {pay : Amount}
    (h_act : st.action = .deal (.ballot n pool ap seat place period random choice resource pay))
    (hok : runtimeStep cfg es idx st = .ok es') :
    ∃ d r m, es.deals.deal? n = some d ∧ d.round ap = some r ∧
      es.deals.place? d.terms.pool place = some m ∧ m.actor = st.signer ∧
      m.since.toNat + standingTurns ≤ d.opened.toNat ∧
      pick random n ap seat % d.places.toNat = place.toNat ∧
      r.start.toNat / drawTurns + 1 < period.toNat ∧
      st.signer ≠ d.terms.payer ∧ st.signer ≠ d.terms.agent ∧ st.signer ≠ d.terms.payee ∧
      es.deals.ballot? n st.signer = none ∧ es'.deals.ballot? n st.signer = some choice := by
  obtain ⟨_, _, _, _, _, _, _, _, hd⟩ := runtimeStep_fields cfg es es' idx st hok
  rw [h_act] at hd
  simp only [nextDeals, DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
    guard_eq_some, Option.pure_def, Option.some.injEq] at hd
  obtain ⟨d, hd, r, hr, m, hm, _, ⟨rfl, _, _, _, _, h_period, _, _, _, _, h_pick, h_actor, h_sits,
    h_side, h_payer, h_none⟩, hs⟩ := hd
  have h_since : m.since.toNat + standingTurns ≤ d.opened.toNat := by
    simp only [Place.sits, Bool.and_eq_true, decide_eq_true_eq] at h_sits; exact h_sits.1.1
  refine ⟨d, r, m, hd, hr, hm, h_actor, h_since, h_pick, ?_, h_payer, ?_, ?_, h_none, ?_⟩
  · rw [h_period]; exact Nat.lt_succ_self _
  · rintro h; simp [Deal.sideOf, h] at h_side
  · rintro h; simp only [Deal.sideOf, h] at h_side; split at h_side <;> simp at h_side
  · rw [← hs]; simp [DealState.ballot?]

/-- **A ballot names a draw L1 still has.**  A case is over 11 days after it
    began, and its draw is one of the two periods after. -/
@[api] theorem ballot_draw_recent {s s' : DealState} {now : Turn} {signer : ActorId}
    (h : Kept s now.toNat) {n : DealId} {pool : PoolId} {ap : Bool}
    {seat place period random : UInt64} {choice : Side} {resource : ResourceId} {pay : Amount}
    (ha : (DealAction.ballot n pool ap seat place period random choice resource pay).apply now signer s
      = some s') :
    now.toNat / periodTurns < period.toNat + drawPeriods := by
  simp only [DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some] at ha
  obtain ⟨d, hd, r, hr, m, hm, _, ⟨_, h_open, h_ap, _, _, h_period, _⟩, _⟩ := ha
  obtain ⟨g, _⟩ := h n d hd
  have h_start : now.toNat < r.start.toNat + juryTurns + dayTurns := by
    unfold Deal.result at h_open
    cases ap
    · simp only [Deal.round, Bool.false_eq_true, ite_false] at hr
      have h_ap : d.appeal = none := by simpa using h_ap
      rw [hr, h_ap] at h_open
      dsimp only at h_open
      rcases h_dec : r.decided with _ | ⟨t, w⟩ <;> rw [h_dec] at h_open <;> dsimp only at h_open <;>
        split at h_open
      · cases h_open
      · unfold juryTurns dayTurns at *; omega
      · cases h_open
      · have := (g.first r hr).1.timely t w h_dec
        unfold juryTurns dayTurns at *; omega
    · simp only [Deal.round, ite_true, Option.map_eq_some_iff] at hr
      obtain ⟨⟨r', b⟩, hr, rfl⟩ := hr
      obtain ⟨_, _, f, t, w, hf, h_dec, _⟩ := g.appeal r' b hr
      rw [hf] at h_open
      dsimp only at h_open
      rw [h_dec, hr] at h_open
      dsimp only at h_open
      split at h_open <;> split at h_open
      · cases h_open
      · next h =>
        exact Nat.lt_of_lt_of_le (Nat.not_le.mp fun h' => h (.inr (.inr h'))) (Nat.le_add_right _ _)
      · cases h_open
      · next h => exact Nat.lt_of_lt_of_le (Nat.not_le.mp h) (Nat.le_add_right _ _)
  rw [h_period]
  unfold JuryRound.drawPeriod periodTurns drawPeriods drawTurns juryTurns dayTurns at *
  omega

/-- The ballot an entry of the log casts in a deal, and whose. -/
def dealBallot (st : LedgerAction) : Option (DealId × ActorId) :=
  match st.action with
  | .deal a => a.ballotKey st.signer
  | _ => none

/-- **One vote for a juror**: along any run, no account's ballot in a deal is
    logged twice, the appeal included. -/
@[headline "JL" "A juror votes once in a deal"]
theorem juror_votes_once (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction)) :
    ((runtimeFoldLogged cfg p log).filterMap dealBallot).Nodup := by
  refine (logged_once cfg dealBallot (fun es k => (es.deals.ballot? k.1 k.2).isSome) ?_ p log).1
  intro es es' idx st hok
  obtain ⟨_, _, _, _, _, _, _, _, hd⟩ := runtimeStep_fields cfg es es' idx st hok
  obtain ⟨action, signer, origin⟩ := st
  by_cases h_deal : ∃ a, action = .deal a
  · obtain ⟨a, rfl⟩ := h_deal
    obtain ⟨h_new, h_old⟩ := ballot_apply hd
    refine ⟨fun k hk => ⟨by simp [(h_new k hk).1], (h_new k hk).2⟩, fun k hk => ?_⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
    simp [h_old _ _ _ hv]
  · have h_key : dealBallot ⟨action, signer, origin⟩ = none := by
      unfold dealBallot; split
      · next h => exact absurd ⟨_, h⟩ h_deal
      · rfl
    refine ⟨fun k hk => absurd (h_key.symm.trans hk) nofun, fun k hk => ?_⟩
    by_cases h_room : ∃ room n t, action = .room (.enact room n (.deal t))
    · obtain ⟨room, n, t, rfl⟩ := h_room
      replace hd : (if t.payer = treasuryOf room then
        es.deals.openDeal (turnOf idx) n t else none) = some es'.deals := hd
      split at hd
      · simp only [DealState.openDeal, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at hd
        obtain ⟨_, _, _, _, h⟩ := hd
        rw [← h]; exact hk
      · cases hd
    · rw [nextDeals_other hd (fun a h => h_deal ⟨a, h⟩) fun _ _ _ h => h_room ⟨_, _, _, h⟩]
      exact hk

/-! ## The tallies -/

/-- The name of a deal has been taken: its payer's count is past it, or its
    room enacted the proposal that opened it. -/
private def Taken (es : ExtendedState) (n : DealId) : Prop :=
  (n.1 < firstTreasury ∧ ∃ c, es.deals.count? n.1 = some c ∧ n.2 < c) ∨
    ∃ room pr, n.1 = treasuryOf room ∧ room < firstTreasury ∧
      es.governance.proposal? room n.2 = some pr ∧ pr.outcome = .enacted

/-- What the tallies need of a state. -/
private structure Tallied (es : ExtendedState) (idx : Nat) : Prop extends CourtBooks es idx where
  rooms : RoomsNumbered es.governance
  taken : ∀ n, (es.deals.deal? n).isSome → Taken es n

/-- What a step does to a deal's name and votes. -/
private theorem runtimeStep_tallied {cfg : RuntimeConfig} (hguard : CourtGuardedPolicy cfg.policy)
    {es es' : ExtendedState} {from_ idx : Nat} {st : LedgerAction} (h_from : from_ ≤ idx)
    (h_idx : idx < 2 ^ 64) (hok : runtimeStep cfg es idx st = .ok es') (h : Tallied es from_) :
    Tallied es' (idx + 1) ∧ ∀ n,
      (Taken es n → Taken es' n ∧ ((es'.deals.deal? n).isSome → (es.deals.deal? n).isSome)) ∧
      ((es'.deals.deal? n).isSome ∨ es.deals.deal? n = none → es'.deals.cast n =
        es.deals.cast n + if (dealBallot st).any (·.1 = n) then 1 else 0) := by
  have h_books := runtimeStep_courtBooks hguard h_from h_idx hok h.toCourtBooks
  have h_rooms := runtimeStep_numbered hok h.rooms
  obtain ⟨_, _, _, _, _, _, hg, _, hd⟩ := runtimeStep_fields cfg es es' idx st hok
  have h_enacted {n : DealId} (h_n : ∃ room pr, n.1 = treasuryOf room ∧ room < firstTreasury ∧
      es.governance.proposal? room n.2 = some pr ∧ pr.outcome = .enacted) : Taken es' n := by
    obtain ⟨room, pr, h₁, h₂, h₃, h₄⟩ := h_n
    exact .inr ⟨room, pr, h₁, h₂, (runtimeStep_proposal hok room n.2).2.1 pr h₃ h₄, h₄⟩
  obtain ⟨action, signer, origin⟩ := st
  -- A step that leaves the deals alone.
  have h_other (h_eq : es'.deals = es.deals)
      (h_none : dealBallot ⟨action, signer, origin⟩ = none) :
      Tallied es' (idx + 1) ∧ ∀ n,
        (Taken es n → Taken es' n ∧ ((es'.deals.deal? n).isSome → (es.deals.deal? n).isSome)) ∧
        ((es'.deals.deal? n).isSome ∨ es.deals.deal? n = none → es'.deals.cast n = es.deals.cast n +
          if (dealBallot ⟨action, signer, origin⟩).any (·.1 = n) then 1 else 0) := by
    have h_taken (n : DealId) (h_n : Taken es n) : Taken es' n := by
      rcases h_n with h_n | h_n
      · exact .inl (h_eq ▸ h_n)
      · exact h_enacted h_n
    rw [h_none, h_eq]
    exact ⟨⟨h_books, h_rooms, fun n h_n => h_taken n (h.taken n (h_eq ▸ h_n))⟩,
      fun n => ⟨fun h_n => ⟨h_taken n h_n, id⟩, fun _ => rfl⟩⟩
  by_cases h_deal : ∃ a, action = .deal a
  · obtain ⟨a, rfl⟩ := h_deal
    replace hd : a.apply (turnOf idx) signer es.deals = some es'.deals := hd
    have h_now := turnOf_toNat h_idx
    have h_kept : Kept es.deals (turnOf idx).toNat :=
      h_now ▸ h.kept.mono (Nat.div_le_div_right h_from)
    have h_taken (n : DealId) (h_n : Taken es n) : Taken es' n := by
      rcases h_n with ⟨h_low, c, hc, h_lt⟩ | h_n
      · obtain ⟨c', hc', h_le⟩ := count_apply hd hc
        exact .inl ⟨h_low, c', hc', UInt64.lt_of_lt_of_le h_lt h_le⟩
      · exact h_enacted h_n
    -- The account that opens a deal is not a treasury.
    have h_low {number : UInt64} {t : DealTerms} (h_a : a = .openDeal number t) :
        signer < firstTreasury := by
      subst h_a
      exact (nextGovernance_other hg nofun).2 signer (List.mem_singleton.mpr rfl)
    refine ⟨⟨h_books, h_rooms, fun n h_n => ?_⟩, fun n => ⟨fun h_n => ⟨h_taken n h_n, fun h_new => ?_⟩,
      cast_apply h_kept hd n⟩⟩
    · rcases deal_from_apply hd h_n with h_old | ⟨⟨t, h_a, _⟩, h_1, _, h_count, h_lt⟩
      · exact h_taken n (h.taken n h_old)
      · exact .inl ⟨h_1 ▸ h_low h_a, _, h_1 ▸ h_count, h_lt⟩
    · rcases deal_from_apply hd h_new with h_old | ⟨⟨t, h_a, _⟩, h_1, h_2, _, _⟩
      · exact h_old
      · exfalso
        rcases h_n with ⟨_, c, hc, h_lt⟩ | ⟨room, _, h_1', _⟩
        · rw [h_1] at hc
          rw [h_2, hc] at h_lt
          exact UInt64.lt_irrefl _ h_lt
        · exact treasuryOf_ne (h_low h_a) room (h_1'.symm.trans h_1)
  have h_none : dealBallot ⟨action, signer, origin⟩ = none := by
    unfold dealBallot; split
    · next h => exact absurd ⟨_, h⟩ h_deal
    · rfl
  by_cases h_room : ∃ room n t, action = .room (.enact room n (.deal t))
  · obtain ⟨room, number, t, rfl⟩ := h_room
    replace hd : (if t.payer = treasuryOf room then
      es.deals.openDeal (turnOf idx) number t else none) = some es'.deals := hd
    split at hd
    case isFalse => cases hd
    case isTrue h_payer =>
    obtain ⟨pr, h_pr, h_pending, h_pr'⟩ := runtimeStep_payout hok
    have h_low : room < firstTreasury := h.rooms.proposals _ _ h_pr
    have h_cast := cast_openDeal hd
    simp only [DealState.openDeal, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
      Option.pure_def, Option.some.injEq] at hd
    obtain ⟨_, _, _, _, hd⟩ := hd
    have h_deals (n : DealId) (h_n : (es'.deals.deal? n).isSome) :
        n = (treasuryOf room, number) ∨ (es.deals.deal? n).isSome := by
      rw [← hd] at h_n
      unfold DealState.deal? at h_n ⊢
      rw [TreeMap.getElem?_insert] at h_n
      split at h_n
      · next h => exact .inl (h_payer ▸ (LawfulEqCmp.compare_eq_iff_eq.mp h).symm)
      · exact .inr h_n
    have h_taken (n : DealId) (h_n : Taken es n) : Taken es' n := by
      rcases h_n with h_n | h_n
      · exact .inl (by rw [← hd]; exact h_n)
      · exact h_enacted h_n
    refine ⟨⟨h_books, h_rooms, fun n h_n => ?_⟩, fun n => ⟨fun h_n => ⟨h_taken n h_n, fun h_new => ?_⟩,
      fun _ => by rw [h_none]; exact h_cast n⟩⟩
    · rcases h_deals n h_n with rfl | h_old
      · exact .inr ⟨room, _, rfl, h_low, h_pr', rfl⟩
      · exact h_taken n (h.taken n h_old)
    · rcases h_deals n h_new with rfl | h_old
      · exfalso
        rcases h_n with ⟨h_1, _⟩ | ⟨room', pr₀, h_1, h_low', h_pr₀, h_en⟩
        · exact treasuryOf_ne h_1 room rfl
        · cases treasuryOf_injective h_low h_low' h_1
          cases h_pr.symm.trans h_pr₀
          rw [h_pending] at h_en; cases h_en
      · exact h_old
  · exact h_other (nextDeals_other hd (fun a h => h_deal ⟨a, h⟩)
      fun _ _ _ h => h_room ⟨_, _, _, h⟩) h_none

/-- **A tally is the ballots cast.**  What the two juries of an open deal have
    counted is the number of ballots the run logged in it.  Strategy: a step
    adds the ballot it logs, and a closed deal's name is never taken again. -/
@[headline "JL" "A jury's count is the ballots cast"]
theorem tally_is_ballots (cfg : RuntimeConfig) (hguard : CourtGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction)) (h_empty : p.state.deals = .empty)
    (h_rooms : p.state.governance = .empty) (h_fits : (runtimeFold cfg p log).idx ≤ 2 ^ 64)
    {n : DealId} {d : Deal} (hd : (runtimeFold cfg p log).state.deals.deal? n = some d) :
    d.first.elim 0 (·.cast) + d.appeal.elim 0 (·.1.cast) =
      ((runtimeFoldLogged cfg p log).filterMap dealBallot |>.filter (·.1 = n)).length := by
  have h := runtimeFold_induction (cfg := cfg)
    (motive := fun p q logged => p.idx ≤ q.idx ∧ (q.idx ≤ 2 ^ 64 → Tallied p.state p.idx →
      (Taken p.state n → (q.state.deals.deal? n).isSome → (p.state.deals.deal? n).isSome) ∧
      ((q.state.deals.deal? n).isSome → q.state.deals.cast n = p.state.deals.cast n +
        ((logged.filterMap dealBallot).filter (·.1 = n)).length)))
    (fun _ => ⟨Nat.le_refl _, fun _ _ => ⟨fun _ => id, fun _ => rfl⟩⟩)
    (fun p pos st es' q logged h_pos hok ih => by
      have h_le : pos + 1 ≤ q.idx := ih.1
      refine ⟨by omega, fun h_fits h => ?_⟩
      obtain ⟨h', h_step⟩ := runtimeStep_tallied hguard h_pos (by omega) hok h
      obtain ⟨h_keep, h_cast⟩ := h_step n
      obtain ⟨ih_keep, ih_cast⟩ := ih.2 h_fits h'
      refine ⟨fun h_n h_q => (h_keep h_n).2 (ih_keep (h_keep h_n).1 h_q), fun h_q => ?_⟩
      -- A deal that is there at the end is there after this step, or was never opened.
      have h_one : es'.deals.cast n =
          p.state.deals.cast n + if (dealBallot st).any (·.1 = n) then 1 else 0 := by
        refine h_cast (Classical.or_iff_not_imp_left.mpr fun h_now => ?_)
        refine Option.not_isSome_iff_eq_none.mp fun h_old => h_now ?_
        exact ih_keep (h_keep (h.taken n h_old)).1 h_q
      rw [ih_cast h_q, h_one, List.filterMap_cons]
      cases h_b : dealBallot st with
      | none => simp
      | some k =>
        simp only [Option.any_some, decide_eq_true_eq, List.filter_cons]
        split <;> simp <;> omega)
    p log
  have h_start : Tallied p.state p.idx :=
    ⟨courtBooks_empty h_empty p.idx,
      by rw [h_rooms]; constructor <;> intro k _ h <;> simp [GovernanceState.empty] at h,
      fun n h => by rw [h_empty] at h; simp [DealState.deal?, DealState.empty] at h⟩
  have h_cast := (h.2 h_fits h_start).2 (by rw [hd]; rfl)
  rw [show p.state.deals.cast n = 0 by
    rw [h_empty]; simp [DealState.cast, DealState.deal?, DealState.empty], Nat.zero_add,
    DealState.cast, hd] at h_cast
  exact h_cast

end Runtime
end LegalKernel
