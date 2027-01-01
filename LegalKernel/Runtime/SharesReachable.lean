-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Runtime.AgentReachable

/-!
# LegalKernel.Runtime.SharesReachable — a payment to all members, along any run

Genesis Plan §8.14; design `docs/planning/agent_laws_design.md` §6.

* `share_paid_once`: no member gets two shares of one payment.
* `share_always_paid`: and each who is owed one can be paid it in time.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Runtime

open LegalKernel.Agents
open LegalKernel.Authority
open LegalKernel.Governance
open Std

/-! ## Reading the log -/

/-- A payment to all members that an action enacts for `room`: the proposal's
    number, the kind of money, one share, how many, and for how many turns. -/
def sharesVote (room : RoomId) (st : LedgerAction) :
    Option (ProposalId × ResourceId × Amount × UInt64 × UInt64) :=
  match st.action with
  | .room (.enact k n (.shares resource each count window)) =>
    if k = room then some (n, resource, each, count, window) else none
  | _ => none

/-- The member of `room` that an action pays its share. -/
def sharePaid (room : RoomId) (st : LedgerAction) : Option ActorId :=
  match st.action with
  | .agent (.payShare k member _ _) => if k = room then some member else none
  | _ => none

/-- The vote that `sharesVote` reads. -/
private theorem sharesVote_eq {room : RoomId} {st : LedgerAction}
    {b : ProposalId × ResourceId × Amount × UInt64 × UInt64} (h : sharesVote room st = some b) :
    st.action = .room (.enact room b.1 (.shares b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2)) := by
  unfold sharesVote at h
  split at h
  · next h_action =>
    split at h
    · next h_k => cases h; rw [h_action, h_k]
    · cases h
  · cases h

/-- The payment that `sharePaid` reads. -/
private theorem sharePaid_eq {room : RoomId} {st : LedgerAction} {a : ActorId}
    (h : sharePaid room st = some a) : ∃ r x, st.action = .agent (.payShare room a r x) := by
  unfold sharePaid at h
  split at h
  · next h_action =>
    split at h
    · next h_k => cases h; exact ⟨_, _, by rw [h_action, h_k]⟩
    · cases h
  · cases h

/-! ## One step -/

/-- **What an accepted payment of a share met**, and the two records it
    changes. -/
theorem runtimeStep_payShare {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {signer : ActorId} {origin : Origin} {room : RoomId} {member : ActorId}
    {resource : ResourceId} {amount : Amount}
    (hok : runtimeStep cfg es idx ⟨.agent (.payShare room member resource amount), signer, origin⟩
      = .ok es') :
    ∃ p joined, es.laws.get? (.shares room) = some p ∧
      es.governance.role? room member = some joined ∧ joined < p.opened ∧
      es.laws.get? (.lastShare room member) ≠ some p.number ∧
      resource = p.resource ∧ amount = p.each ∧
      es'.laws.get? (.shares room) =
        (if p.left = 1 then none else some { p with left := p.left - 1 }) ∧
      es'.laws.get? (.lastShare room member) = some p.number ∧
      ∀ k, k ≠ .shares room → k ≠ .lastShare room member → es'.laws.get? k = es.laws.get? k := by
  obtain ⟨v, hv, hw⟩ := runtimeStep_laws hok
  simp only [lawRule, AgentAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
    guard_eq_some, Option.pure_def, Option.some.injEq, Records.declared, Records.reader,
    Action.lawWrites, Action.lawReads, List.map_cons, List.map_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, ite_true] at hv
  obtain ⟨p, hp, joined, h_role, _, ⟨h₁, h₂, _, h₃, h₄⟩, rfl⟩ := hv
  refine ⟨p, joined, hp, h_role, h₁, h₂, h₃, h₄, ?_, ?_, fun k hk hk' => ?_⟩
  · exact (hw _).trans (ite_eq_left List.mem_cons_self)
  · exact (hw _).trans (ite_eq_left (List.mem_cons_of_mem _ List.mem_cons_self))
  · rw [hw, ite_eq_right (by simpa [Action.lawWrites] using ⟨hk, hk'⟩)]

/-- **What an accepted return of shares met**, and the record it ends. -/
theorem runtimeStep_returnShares {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {signer : ActorId} {origin : Origin} {room : RoomId} {resource : ResourceId} {amount : Amount}
    (hok : runtimeStep cfg es idx ⟨.agent (.returnShares room resource amount), signer, origin⟩
      = .ok es') :
    ∃ p, es.laws.get? (.shares room) = some p ∧ p.last < turnOf idx ∧ resource = p.resource ∧
      amount = p.each * p.left.toNat ∧ es'.laws.get? (.shares room) = none ∧
      ∀ k ≠ .shares room, es'.laws.get? k = es.laws.get? k := by
  obtain ⟨v, hv, hw⟩ := runtimeStep_laws hok
  simp only [lawRule, AgentAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
    guard_eq_some, Option.pure_def, Option.some.injEq, Records.declared, Records.reader,
    Action.lawWrites, Action.lawReads, List.map_cons, List.map_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, ite_true] at hv
  obtain ⟨p, hp, _, ⟨h₁, h₂, h₃⟩, rfl⟩ := hv
  refine ⟨p, hp, h₁, h₂, h₃, ?_, fun k hk => ?_⟩
  · exact (hw _).trans (ite_eq_left List.mem_cons_self)
  · rw [hw, ite_eq_right (by simpa [Action.lawWrites] using hk)]

/-- **What an enacted payment to all members met**, and the record it opens. -/
theorem runtimeStep_enactShares {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {signer : ActorId} {origin : Origin} {room : RoomId} {n : ProposalId} {resource : ResourceId}
    {each : Amount} {count window : UInt64}
    (hok : runtimeStep cfg es idx ⟨.room (.enact room n (.shares resource each count window)), signer,
      origin⟩ = .ok es') :
    ∃ pr, es.governance.proposal? room n = some pr ∧ es.laws.get? (.shares room) = none ∧
      (turnOf idx).toNat + window.toNat < 2 ^ 64 ∧
      es'.laws.get? (.shares room) =
        some ⟨n, resource, each, pr.opened, count, turnOf idx + window⟩ ∧
      ∀ k ≠ .shares room, es'.laws.get? k = es.laws.get? k := by
  obtain ⟨v, hv, hw⟩ := runtimeStep_laws hok
  simp only [lawRule, enactLaw, Option.bind_eq_bind, Option.bind_eq_some_iff,
    guard_eq_some, Option.pure_def, Option.some.injEq, Records.declared, Records.reader,
    Action.lawWrites, Action.lawReads, List.map_cons, List.map_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hv
  obtain ⟨pr, hp, _, ⟨h₁, h₂⟩, rfl⟩ := hv
  refine ⟨pr, hp, h₁, h₂, ?_, fun k hk => ?_⟩
  · exact (hw _).trans (ite_eq_left List.mem_cons_self)
  · rw [hw, ite_eq_right (by simpa [Action.lawWrites] using hk)]

/-- Only a payment of a share writes who had one. -/
private theorem lastShare_not_written {room : RoomId} {st : LedgerAction}
    (h_paid : sharePaid room st = none) (a : ActorId) : .lastShare room a ∉ st.action.lawWrites := by
  obtain ⟨action, signer, origin⟩ := st
  cases action with
  | agent a =>
    cases a with
    | payShare k => intro h; simp_all [Action.lawWrites, sharePaid]
    | _ => simp [Action.lawWrites]
  | room a =>
    rcases a with _ | _ | _ | _ | _ | ⟨k, _, _ | _ | _ | _ | _ | _ | _⟩
    all_goals simp [Action.lawWrites]
  | _ => simp [Action.lawWrites]

/-- What any other step leaves of the shares of a room. -/
private theorem runtimeStep_shares_other {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es') {room : RoomId}
    (h_vote : sharesVote room st = none) (h_paid : sharePaid room st = none)
    (h_return : ∀ r x, st.action ≠ .agent (.returnShares room r x)) :
    es'.laws.get? (.shares room) = es.laws.get? (.shares room) ∧
      ∀ a, es'.laws.get? (.lastShare room a) = es.laws.get? (.lastShare room a) := by
  obtain ⟨v, _, hw⟩ := runtimeStep_laws hok
  obtain ⟨action, signer, origin⟩ := st
  have h_shares : .shares room ∉ action.lawWrites := by
    cases action with
    | agent a =>
      cases a with
      | payShare k => intro h; simp_all [Action.lawWrites, sharePaid]
      | returnShares k r x =>
        intro h
        simp only [Action.lawWrites, List.mem_singleton, LawKey.shares.injEq] at h
        exact h_return r x (by rw [h])
      | _ => simp [Action.lawWrites]
    | room a =>
      rcases a with _ | _ | _ | _ | _ | ⟨k, _, _ | _ | _ | _ | _ | _ | _⟩
      all_goals intro h; simp_all [Action.lawWrites, sharesVote]
    | _ => simp [Action.lawWrites]
  exact ⟨(hw _).trans (ite_eq_right h_shares), fun a => (hw _).trans (ite_eq_right (lastShare_not_written h_paid a))⟩

/-! ## At most one share -/

/-- **Nobody has two shares.**  Take any payment to all members that a run
    enacted, and everything accepted after it until the room's next one: no
    member was paid twice.  Strategy: each member's record names the last
    payment it had a share of. -/
@[headline "GL.9" "No member gets two shares of one payment"]
theorem share_paid_once (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction))
    {room : RoomId} {before after : List (Nat × LedgerAction)} {voted : Nat} {vote : LedgerAction}
    (h_run : runtimeFoldPlaced cfg p log = before ++ (voted, vote) :: after)
    (h_vote : (sharesVote room vote).isSome)
    (h_last : ∀ e ∈ after, sharesVote room e.2 = none) :
    (after.filterMap (sharePaid room ·.2)).Nodup := by
  obtain ⟨b, h_vote⟩ := Option.isSome_iff_exists.mp h_vote
  refine ((runtimeFold_since (cfg := cfg) (vote := sharesVote room) (I := fun _ => True)
    (P := fun q _ b after =>
      (∀ s, q.state.laws.get? (.shares room) = some s → s.number = b.1) ∧
      (∀ a ∈ after.filterMap (sharePaid room ·.2),
        q.state.laws.get? (.lastShare room a) = some b.1) ∧
      (after.filterMap (sharePaid room ·.2)).Nodup)
    (fun _ _ _ _ _ _ _ => trivial) ?_ ?_ p log trivial h_run h_vote h_last).2).2.2
  · intro q pos st es' b _ hok h_vote _
    refine ⟨fun s hs => ?_, nofun, List.nodup_nil⟩
    obtain ⟨action, signer, origin⟩ := st
    obtain rfl := sharesVote_eq h_vote
    obtain ⟨pr, _, _, _, hw, _⟩ := runtimeStep_enactShares hok
    cases hw.symm.trans hs; rfl
  · intro q voted b after pos st es' _ hok h_vote _ ⟨h_number, h_paid, h_nodup⟩
    rw [List.filterMap_append]
    cases h_pay : sharePaid room st with
    | none =>
      simp only [List.filterMap_cons, h_pay, List.filterMap_nil, List.append_nil]
      by_cases h_return : ∃ r x, st.action = .agent (.returnShares room r x)
      · obtain ⟨action, signer, origin⟩ := st
        obtain ⟨r, x, rfl⟩ := h_return
        obtain ⟨_, _, _, _, _, hw, ho⟩ := runtimeStep_returnShares hok
        exact ⟨fun s hs => (nomatch hw.symm.trans hs),
          fun a ha => (ho (.lastShare room a) nofun).trans (h_paid a ha), h_nodup⟩
      · obtain ⟨h₁, h₂⟩ := runtimeStep_shares_other hok h_vote h_pay fun r x h => h_return ⟨r, x, h⟩
        exact ⟨fun s hs => h_number s (h₁ ▸ hs), fun a ha => (h₂ a).trans (h_paid a ha), h_nodup⟩
    | some m =>
      simp only [List.filterMap_cons, h_pay, List.filterMap_nil]
      obtain ⟨action, signer, origin⟩ := st
      obtain ⟨r, x, h⟩ := sharePaid_eq h_pay
      obtain rfl := h
      obtain ⟨s, _, hs, _, _, h_new, _, _, hw, hw', ho⟩ := runtimeStep_payShare hok
      have h_s := h_number s hs
      refine ⟨fun s' hs' => ?_, fun a ha => ?_, ?_⟩
      · rw [hw] at hs'
        split at hs' <;> cases hs'
        exact h_s
      · by_cases h_a : a = m
        · rw [h_a, hw', h_s]
        · refine (ho (.lastShare room a) nofun (by simp [h_a])).trans (h_paid a ?_)
          rcases List.mem_append.mp ha with ha | ha
          · exact ha
          · exact absurd (List.mem_singleton.mp ha) h_a
      · refine List.nodup_append.mpr ⟨h_nodup, by simp, fun a ha b hb h_ab => ?_⟩
        rw [List.mem_singleton.mp hb] at h_ab
        exact h_new (h_s ▸ h_paid m (h_ab ▸ ha))

/-! ## Who is owed a share -/

/-- The account joined the room before that turn and is still a member. -/
def JoinedBefore (g : GovernanceState) (room : RoomId) (opened : Turn) (a : ActorId) : Prop :=
  ∃ joined, g.role? room a = some joined ∧ joined < opened

/-- **The counts of members are right**: a room has no more members than it
    counts, and no more accounts could vote on a payment to all of them than it
    is for. -/
structure Electorates (g : GovernanceState) (turn : Nat) : Prop where
  /-- Of the rooms. -/
  members : ∀ k (l : List ActorId), l.Nodup → (∀ a ∈ l, g.role? k a ≠ none) → l ≠ [] →
    ∃ r, g.room? k = some r ∧ l.length ≤ r.members.toNat
  /-- No proposal is from the future. -/
  opened : ∀ k n p, g.proposal? k n = some p → p.opened.toNat ≤ turn
  /-- Of the payments to all members. -/
  voted : ∀ k n p r each count window, g.proposal? k n = some p →
    p.effect = .shares r each count window → 0 < each ∧ 0 < count.toNat ∧
      ∀ l : List ActorId, l.Nodup → (∀ a ∈ l, JoinedBefore g k p.opened a) → l.length ≤ count.toNat

/-- Nobody joins in the past. -/
private theorem joinedBefore_of_apply {now : Turn} {signer : ActorId} {a : RoomAction}
    {g g' : GovernanceState} (h : a.apply now signer g = some g') {k : RoomId} {opened : Turn}
    (h_opened : opened.toNat ≤ now.toNat) {m : ActorId} (h_m : JoinedBefore g' k opened m) :
    JoinedBefore g k opened m := by
  obtain ⟨joined, h_role, h_lt⟩ := h_m
  refine ⟨joined, ?_, h_lt⟩
  rcases a with _ | ⟨k₀, a₀, _ | _⟩ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _⟩
  all_goals
    simp only [RoomAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
      Option.pure_def, Option.some.injEq] at h
    repeat (first | subst h | obtain ⟨_, h⟩ := h)
  case setRole.true =>
    unfold GovernanceState.role? at h_role ⊢
    rcases get_insert_cases _ _ _ _ _ h_role with ⟨_, rfl⟩ | h_role
    · exact absurd (UInt64.lt_iff_toNat_lt.mp h_lt) (Nat.not_lt.mpr h_opened)
    · exact h_role
  case setRole.false =>
    unfold GovernanceState.role? at h_role ⊢
    rw [TreeMap.getElem?_erase] at h_role
    split at h_role
    · cases h_role
    · exact h_role
  all_goals exact h_role

/-- Rooms that count as before, the same members or fewer, and proposals that
    were there: the counts stay right. -/
private theorem Electorates.mono {g g' : GovernanceState} {turn turn' : Nat} (h : Electorates g turn)
    (h_turn : turn ≤ turn')
    (h_rooms : ∀ k r, g.room? k = some r → ∃ r', g'.room? k = some r' ∧ r'.members = r.members)
    (h_roles : g'.roles = g.roles)
    (h_proposals : ∀ k n p', g'.proposal? k n = some p' →
      ∃ p, g.proposal? k n = some p ∧ p'.effect = p.effect ∧ p'.opened = p.opened) :
    Electorates g' turn' := by
  have h_role (k : RoomId) (a : ActorId) : g'.role? k a = g.role? k a := by
    unfold GovernanceState.role?; rw [h_roles]
  refine ⟨fun k l h_l h_in h_ne => ?_, fun k n p' hp => ?_, fun k n p' r each count window hp h_eff => ?_⟩
  · obtain ⟨r, hr, h_len⟩ := h.members k l h_l (fun a ha => h_role k a ▸ h_in a ha) h_ne
    obtain ⟨r', hr', h_eq⟩ := h_rooms k r hr
    exact ⟨r', hr', h_eq ▸ h_len⟩
  · obtain ⟨p, hp, _, h_eq⟩ := h_proposals k n p' hp
    exact h_eq ▸ Nat.le_trans (h.opened k n p hp) h_turn
  · obtain ⟨p, hp, h_eq, h_opened⟩ := h_proposals k n p' hp
    obtain ⟨h₁, h₂, h₃⟩ := h.voted k n p r each count window hp (h_eq ▸ h_eff)
    refine ⟨h₁, h₂, fun l h_l h_in => h₃ l h_l fun a ha => ?_⟩
    obtain ⟨joined, h_a, h_lt⟩ := h_in a ha
    exact ⟨joined, h_role k a ▸ h_a, h_opened ▸ h_lt⟩

/-- **A room action keeps the counts right.** -/
theorem Electorates.apply {now : Turn} {signer : ActorId} {a : RoomAction} {g g' : GovernanceState}
    {turn : Nat} (h : Electorates g turn) (h_turn : turn ≤ now.toNat)
    (hg : a.apply now signer g = some g') : Electorates g' now.toNat := by
  have h_joined {k : RoomId} {opened : Turn} (h_opened : opened.toNat ≤ turn) {m : ActorId}
      (h_m : JoinedBefore g' k opened m) : JoinedBefore g k opened m :=
    joinedBefore_of_apply hg (Nat.le_trans h_opened h_turn) h_m
  -- The proposals are the ones before.
  have h_voted (h_same : g'.proposals = g.proposals) :
      (∀ k n p, g'.proposal? k n = some p → p.opened.toNat ≤ now.toNat) ∧
      ∀ k n p r each count window, g'.proposal? k n = some p →
        p.effect = .shares r each count window → 0 < each ∧ 0 < count.toNat ∧
          ∀ l : List ActorId, l.Nodup → (∀ a ∈ l, JoinedBefore g' k p.opened a) →
            l.length ≤ count.toNat := by
    unfold GovernanceState.proposal?
    rw [h_same]
    refine ⟨fun k n p hp => Nat.le_trans (h.opened k n p hp) h_turn,
      fun k n p r each count window hp h_eff => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := h.voted k n p r each count window hp h_eff
    exact ⟨h₁, h₂, fun l h_l h_in => h₃ l h_l fun a ha => h_joined (h.opened k n p hp) (h_in a ha)⟩
  -- A proposal is replaced by one with the same effect, of the same turn.
  have h_replaced {k₀ : RoomId} {n₀ : ProposalId} {p₀ p₁ : Proposal} {rooms : TreeMap RoomId Room compare}
      {votes : _} (h_eq : g' = { g with rooms, proposals := g.proposals.insert (k₀, n₀) p₁, votes })
      (h_rooms : ∀ k r, g.room? k = some r → ∃ r', rooms[k]? = some r' ∧ r'.members = r.members)
      (hp₀ : g.proposal? k₀ n₀ = some p₀) (h_eff : p₁.effect = p₀.effect)
      (h_opened : p₁.opened = p₀.opened) : Electorates g' now.toNat := by
    subst h_eq
    refine h.mono h_turn h_rooms rfl fun k n p' hp' => ?_
    rcases get_insert_cases _ _ _ _ _ hp' with ⟨h_k, rfl⟩ | hp'
    · cases h_k; exact ⟨p₀, hp₀, h_eff, h_opened⟩
    · exact ⟨p', hp', rfl, rfl⟩
  have h_same_rooms (k : RoomId) (r : Room) (hr : g.room? k = some r) :
      ∃ r', g.rooms[k]? = some r' ∧ r'.members = r.members := ⟨r, hr, rfl⟩
  rcases a with ⟨k₀, _, _, _, _, _, _⟩ | ⟨k₀, a₀, _ | _⟩ | ⟨k₀, n₀, effect⟩ | _ | _ | ⟨k₀, _, _ | _ | _ | _ | _ | _ | _⟩
  all_goals
    simp only [RoomAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
      Option.pure_def, Option.some.injEq] at hg
  case openRoom =>
    obtain ⟨_, ⟨_, h_free, _⟩, rfl⟩ := hg
    refine ⟨fun k l h_l h_in h_ne => ?_, (h_voted rfl).1, (h_voted rfl).2⟩
    obtain ⟨r, hr, h_len⟩ := h.members k l h_l h_in h_ne
    refine ⟨r, ?_, h_len⟩
    have h_k : k₀ ≠ k := fun h_k => by rw [← h_k, h_free] at hr; cases hr
    unfold GovernanceState.room? at hr ⊢
    rw [TreeMap.getElem?_insert, ite_eq_right (by simpa using h_k)]; exact hr
  case setRole.true =>
    obtain ⟨r₀, hr₀, _, ⟨_, h_new, h_fits⟩, rfl⟩ := hg
    refine ⟨fun k l h_l h_in h_ne => ?_, (h_voted rfl).1, (h_voted rfl).2⟩
    have h_members : (r₀.members + 1).toNat = r₀.members.toNat + 1 := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h_fits
    -- Without the new one they were members before.
    have h_before (a : ActorId) (ha : a ∈ l.erase a₀) : g.role? k a ≠ none := by
      obtain ⟨h_a, ha⟩ := (List.Nodup.mem_erase_iff h_l).mp ha
      have := h_in a ha
      unfold GovernanceState.role? at this ⊢
      rwa [TreeMap.getElem?_insert, ite_eq_right (by simpa using fun _ => Ne.symm h_a)] at this
    by_cases h_k : k₀ = k
    · subst h_k
      refine ⟨{ r₀ with members := r₀.members + 1 }, by simp [GovernanceState.room?], ?_⟩
      have h_len : l.length ≤ (l.erase a₀).length + 1 := by rw [List.length_erase]; split <;> omega
      rw [h_members]
      by_cases h_nil : l.erase a₀ = []
      · rw [h_nil] at h_len; exact Nat.le_trans h_len (by simp)
      · obtain ⟨r, hr, h_le⟩ := h.members k₀ _ (h_l.erase a₀) h_before h_nil
        cases hr₀.symm.trans hr
        omega
    · obtain ⟨r, hr, h_len⟩ := h.members k l h_l (fun a ha => by
        have := h_in a ha
        unfold GovernanceState.role? at this ⊢
        rwa [TreeMap.getElem?_insert, ite_eq_right (by simp [h_k])] at this) h_ne
      refine ⟨r, ?_, h_len⟩
      unfold GovernanceState.room? at hr ⊢
      rw [TreeMap.getElem?_insert, ite_eq_right (by simpa using h_k)]; exact hr
  case setRole.false =>
    obtain ⟨r₀, hr₀, _, ⟨_, h_old⟩, rfl⟩ := hg
    refine ⟨fun k l h_l h_in h_ne => ?_, (h_voted rfl).1, (h_voted rfl).2⟩
    have h_before (a : ActorId) (ha : a ∈ l) : g.role? k a ≠ none ∧ (k₀ = k → a ≠ a₀) := by
      have := h_in a ha
      unfold GovernanceState.role? at this ⊢
      rw [TreeMap.getElem?_erase] at this
      split at this
      · exact absurd rfl this
      · next h_ne => exact ⟨this, fun h_k h_a => h_ne (by simp [h_k, h_a])⟩
    by_cases h_k : k₀ = k
    · subst h_k
      refine ⟨{ r₀ with members := r₀.members - 1 }, by simp [GovernanceState.room?], ?_⟩
      obtain ⟨r, hr, h_len⟩ := h.members k₀ (a₀ :: l)
        (List.nodup_cons.mpr ⟨fun ha => (h_before a₀ ha).2 rfl rfl, h_l⟩)
        (fun a ha => (List.mem_cons.mp ha).elim (fun h_a => h_a ▸ h_old) fun ha => (h_before a ha).1)
        nofun
      cases hr₀.symm.trans hr
      rw [List.length_cons] at h_len
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_add_left 1 _) h_len))]
      exact Nat.le_sub_of_add_le h_len
    · obtain ⟨r, hr, h_len⟩ := h.members k l h_l (fun a ha => (h_before a ha).1) h_ne
      refine ⟨r, ?_, h_len⟩
      unfold GovernanceState.room? at hr ⊢
      rw [TreeMap.getElem?_insert, ite_eq_right (by simpa using h_k)]; exact hr
  case propose =>
    obtain ⟨r₀, hr₀, _, ⟨_, h_free, h_valid⟩, rfl⟩ := hg
    have h_old {k : RoomId} {n : ProposalId} {p : Proposal}
        (hp : (g.proposals.insert (k₀, n₀) ⟨effect, r₀.ruleFor effect, now, r₀.members, 0, 0, 0,
          .pending⟩)[(k, n)]? = some p) : k = k₀ ∧ p.effect = effect ∧ p.opened = now ∨
            g.proposal? k n = some p := by
      rcases get_insert_cases _ _ _ _ _ hp with ⟨h_k, rfl⟩ | hp
      · cases h_k; exact .inl ⟨rfl, rfl, rfl⟩
      · exact .inr hp
    refine ⟨h.members, fun k n p hp => ?_, fun k n p r each count window hp h_eff => ?_⟩
    · rcases h_old hp with ⟨_, _, h_now⟩ | hp
      · exact Nat.le_of_eq (congrArg _ h_now)
      · exact Nat.le_trans (h.opened k n p hp) h_turn
    · rcases h_old hp with ⟨rfl, rfl, _⟩ | hp
      · rw [h_eff] at h_valid
        simp only [Effect.valid, Bool.and_eq_true, decide_eq_true_eq] at h_valid
        obtain ⟨⟨⟨h_count, h_some⟩, h_each⟩, _⟩ := h_valid
        refine ⟨h_each, UInt64.lt_iff_toNat_lt.mp h_some, fun l h_l h_in => ?_⟩
        by_cases h_nil : l = []
        · rw [h_nil]; exact Nat.zero_le _
        · obtain ⟨r, hr, h_len⟩ := h.members k l h_l (fun a ha => by
            obtain ⟨_, h_a, _⟩ := h_in a ha
            exact fun h_none => nomatch h_a.symm.trans h_none) h_nil
          cases hr₀.symm.trans hr
          exact h_count ▸ h_len
      · obtain ⟨h₁, h₂, h₃⟩ := h.voted k n p r each count window hp h_eff
        exact ⟨h₁, h₂, h₃⟩
  case castVote choice =>
    obtain ⟨_, _, p₀, hp₀, _, _, hg⟩ := hg
    exact h_replaced hg.symm h_same_rooms hp₀ (by cases choice <;> rfl) (by cases choice <;> rfl)
  case cancelProposal =>
    obtain ⟨_, _, p₀, hp₀, _, _, hg⟩ := hg
    exact h_replaced hg.symm h_same_rooms hp₀ rfl rfl
  case enact.payout | enact.deal | enact.agent | enact.allowance | enact.shares =>
    obtain ⟨p₀, hp₀, _, _, hg⟩ := hg
    exact h_replaced hg.symm h_same_rooms hp₀ rfl rfl
  case enact.charter | enact.officers =>
    obtain ⟨p₀, hp₀, _, _, r₀, hr₀, hg⟩ := hg
    refine h_replaced hg.symm (fun k r hr => ?_) hp₀ rfl rfl
    rw [TreeMap.getElem?_insert]
    split
    · next h_k =>
      cases LawfulEqCmp.eq_of_compare h_k
      cases hr₀.symm.trans hr
      exact ⟨_, rfl, rfl⟩
    · exact ⟨r, hr, rfl⟩

/-- The account is owed a share of the payment `p` of `room`. -/
def OwedShare (es : ExtendedState) (room : RoomId) (p : Shares) (a : ActorId) : Prop :=
  JoinedBefore es.governance room p.opened a ∧ es.laws.get? (.lastShare room a) ≠ some p.number

/-- **What a payment to all members of `room` that is under way promises**: its
    money is set aside, and there is a share for everyone who is owed one. -/
structure SharesCovered (es : ExtendedState) (turn : Nat) (room : RoomId) (p : Shares) : Prop where
  /-- The room has a number that gives it an account of its own. -/
  numbered : room < roomLimit
  /-- A share is not nothing. -/
  some_each : 0 < p.each
  /-- The money for the shares left is there. -/
  money : p.each * p.left.toNat ≤ getBalance es.base p.resource (setAsideOf room)
  /-- Members voted for it. -/
  enacted : ∃ pr, es.governance.proposal? room p.number = some pr ∧ pr.outcome = .enacted
  /-- It was proposed in the past. -/
  opened : p.opened.toNat ≤ turn
  /-- There are shares left for all who are owed one. -/
  owed : ∀ l : List ActorId, l.Nodup → (∀ a ∈ l, OwedShare es room p a) → l.length ≤ p.left.toNat

/-- **Every payment to all members is covered**, at any point of a run. -/
structure SharesKept (q : ReplayPoint) : Prop where
  /-- The rooms' numbers are below the limit. -/
  numbered : RoomsNumbered q.state.governance
  /-- So are the numbers of those with an agent. -/
  agents : ∀ k g, q.state.laws.get? (.agent k) = some g → k < roomLimit
  /-- The counts are right. -/
  electorates : Electorates q.state.governance (q.idx / slotsPerTurn)
  /-- The payments under way are covered. -/
  covered : ∀ k p, q.state.laws.get? (.shares k) = some p →
    SharesCovered q.state (q.idx / slotsPerTurn) k p
  /-- Nobody has a share of a payment that was not enacted. -/
  paid : ∀ k a n, q.state.laws.get? (.lastShare k a) = some n →
    ∃ pr, q.state.governance.proposal? k n = some pr ∧ pr.outcome = .enacted

/-- The number that names a room's other account. -/
private theorem setAside_number {room : RoomId} (h : room < roomLimit) :
    roomLimit ||| room < firstTreasury ∧ ¬ roomLimit ||| room < roomLimit ∧
      ∀ k, k < roomLimit → setAsideOf k = setAsideOf room → k = room := by
  have hval {c : RoomId} (hc : c < roomLimit) :
      (roomLimit ||| c).toNat = 2 ^ 62 + c.toNat := by
    have h : c.toNat < 2 ^ 62 := UInt64.lt_iff_toNat_lt.mp hc
    rw [UInt64.toNat_or]
    exact (Nat.two_pow_add_eq_or_of_lt h 1).symm
  have hlt {c : RoomId} (hc : c < roomLimit) : roomLimit ||| c < firstTreasury := by
    have : c.toNat < 2 ^ 62 := UInt64.lt_iff_toNat_lt.mp hc
    rw [UInt64.lt_iff_toNat_lt, hval hc]
    change _ < 2 ^ 63
    omega
  refine ⟨hlt h, ?_, fun k hk h_eq => ?_⟩
  · rw [UInt64.lt_iff_toNat_lt, hval h]
    exact Nat.not_lt.mpr (Nat.le_add_right _ _)
  · have := congrArg UInt64.toNat (treasuryOf_injective (hlt hk) (hlt h) h_eq)
    rw [hval hk, hval h] at this
    exact UInt64.toNat_inj.mp (Nat.add_left_cancel this)

/-- Who is still a member after a step and joined before it, was one before. -/
private theorem joinedBefore_of_step {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es') {k : RoomId} {opened : Turn}
    (h_opened : opened.toNat ≤ (turnOf idx).toNat) {a : ActorId}
    (h : JoinedBefore es'.governance k opened a) : JoinedBefore es.governance k opened a := by
  obtain ⟨_, _, _, _, _, _, hg, _⟩ := runtimeStep_fields cfg es es' idx st hok
  obtain ⟨action, signer, origin⟩ := st
  cases action with
  | room a => exact joinedBefore_of_apply hg h_opened h
  | agent a => exact nextGovernance_agent hg ▸ h
  | _ => exact (nextGovernance_other hg (by simp) (by simp)).1 ▸ h

/-- A step keeps the counts right. -/
private theorem electorates_step {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es') {turn : Nat}
    (h_turn : turn ≤ (turnOf idx).toNat) (h : Electorates es.governance turn) :
    Electorates es'.governance (turnOf idx).toNat := by
  obtain ⟨_, _, _, _, _, _, hg, _⟩ := runtimeStep_fields cfg es es' idx st hok
  have h_same : Electorates es.governance (turnOf idx).toNat :=
    h.mono h_turn (fun _ r hr => ⟨r, hr, rfl⟩) rfl fun _ _ p hp => ⟨p, hp, rfl, rfl⟩
  obtain ⟨action, signer, origin⟩ := st
  cases action with
  | room a => exact h.apply h_turn hg
  | agent a => exact nextGovernance_agent hg ▸ h_same
  | _ => exact (nextGovernance_other hg (by simp) (by simp)).1 ▸ h_same

/-- An account has an agent only where members voted for one. -/
private theorem agent_numbered {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es')
    (h_rooms : RoomsNumbered es.governance)
    (h : ∀ k g, es.laws.get? (.agent k) = some g → k < roomLimit) :
    ∀ k g, es'.laws.get? (.agent k) = some g → k < roomLimit := by
  intro k g hg
  have h_new := (runtimeStep_agent hok k).1
  rw [hg] at h_new
  cases h_vote : agentVote k st with
  | none =>
    cases h_old : es.laws.get? (.agent k) with
    | none => rw [h_vote, h_old] at h_new; cases h_new
    | some g => exact h k g h_old
  | some _ =>
    obtain ⟨action, signer, origin⟩ := st
    unfold agentVote at h_vote
    split at h_vote
    · next h_action =>
      obtain rfl := h_action
      split at h_vote
      · next h_k =>
        obtain ⟨_, hp, _⟩ := runtimeStep_enact hok
        exact h_k ▸ h_rooms.proposals _ _ hp
      · cases h_vote
    · cases h_vote

/-- **What a step takes from the money set aside by `room`**: nothing, but for
    a share paid or the shares returned. -/
private theorem setAside_step {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es')
    (h_rooms : RoomsNumbered es.governance)
    (h_agents : ∀ k g, es.laws.get? (.agent k) = some g → k < roomLimit)
    (h_shares : ∀ k p, es.laws.get? (.shares k) = some p → k < roomLimit)
    {room : RoomId} (h_room : room < roomLimit) (r : ResourceId)
    (h_return : ∀ r x, st.action ≠ .agent (.returnShares room r x)) :
    getBalance es.base r (setAsideOf room) ≤ getBalance es'.base r (setAsideOf room) +
      match st.action with
      | .agent (.payShare k _ _ x) => if k = room then x else 0
      | _ => 0 := by
  obtain ⟨h_lt, h_not, h_inj⟩ := setAside_number h_room
  refine Nat.le_trans (runtimeStep_treasury hok h_rooms h_lt r) (Nat.add_le_add_left ?_ _)
  have h_other {k : RoomId} (hk : k < roomLimit) : treasuryOf k ≠ treasuryOf (roomLimit ||| room) :=
    fun h => h_not (treasuryOf_injective (lt_firstTreasury hk) h_lt h ▸ hk)
  obtain ⟨action, signer, origin⟩ := st
  cases action with
  | room a =>
    have h_none : payoutFrom (roomLimit ||| room) r ⟨.room a, signer, origin⟩ = none := by
      unfold payoutFrom
      split
      · next k n effect h_action =>
        cases h_action
        obtain ⟨_, hp, _⟩ := runtimeStep_enact hok
        split
        · exact ite_eq_right fun ⟨h_k, _⟩ => h_not (h_k ▸ h_rooms.proposals _ _ hp)
        · rfl
      · rfl
    rw [h_none]
    exact Nat.le_refl _
  | agent a =>
    cases a with
    | spend k =>
      obtain ⟨g, _, hg, _⟩ := runtimeStep_spend hok
      simp [payoutFrom, agentTakes, AgentAction.payment?, h_other (h_agents k g hg)]
    | trade k =>
      obtain ⟨g, hg, _⟩ := runtimeStep_trade hok
      simp [payoutFrom, agentTakes, AgentAction.payment?, h_other (h_agents k g hg)]
    | pauseAgent => simp [payoutFrom, agentTakes, AgentAction.payment?]
    | payShare k a r' x =>
      obtain ⟨p, _, hp, _⟩ := runtimeStep_payShare hok
      by_cases h_k : k = room
      · simp only [payoutFrom, agentTakes, AgentAction.payment?, h_k, ite_true, Option.elim_none,
          Nat.zero_add]
        split
        · exact Nat.le_refl _
        · exact Nat.zero_le _
      · have h_ne : setAsideOf k ≠ treasuryOf (roomLimit ||| room) := fun h =>
          h_k (h_inj k (h_shares k p hp) h)
        simp [payoutFrom, agentTakes, AgentAction.payment?, h_ne, h_k]
    | returnShares k r' x =>
      obtain ⟨p, hp, _⟩ := runtimeStep_returnShares hok
      have h_ne : setAsideOf k ≠ treasuryOf (roomLimit ||| room) := fun h =>
        h_return r' x (by rw [h_inj k (h_shares k p hp) h])
      simp [payoutFrom, agentTakes, AgentAction.payment?, h_ne]
  | _ => exact Nat.le_refl _

/-- The money that an enacted payment to all members sets aside. -/
private theorem setAside_enact {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {signer : ActorId} {origin : Origin} {room : RoomId} {n : ProposalId} {resource : ResourceId}
    {each : Amount} {count window : UInt64}
    (hok : runtimeStep cfg es idx ⟨.room (.enact room n (.shares resource each count window)), signer,
      origin⟩ = .ok es') : each * count.toNat ≤ getBalance es'.base resource (setAsideOf room) := by
  have h_pre : (Laws.transfer resource (treasuryOf room) (setAsideOf room)
      (each * count.toNat)).pre es.base := ((runtimeStep_ok_iff cfg es es' idx _).1 hok).1.1.2.2.1
  rw [(runtimeStep_fields cfg es es' idx _ hok).1]
  change _ ≤ getBalance (step_impl es.base
    (Laws.transfer resource (treasuryOf room) (setAsideOf room) (each * count.toNat))) _ _
  unfold step_impl
  rw [ite_eq_left h_pre]
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (getBalance_setBalance_same ..).symm)

/-- Whose record names a payment had a share of it before, or gets one now. -/
private theorem lastShare_step {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es') {k : RoomId} {a : ActorId}
    {n : ProposalId} (h : es'.laws.get? (.lastShare k a) = some n) :
    es.laws.get? (.lastShare k a) = some n ∨
      sharePaid k st = some a ∧ ∃ p, es.laws.get? (.shares k) = some p ∧ p.number = n := by
  cases h_pay : sharePaid k st with
  | some m =>
    obtain ⟨action, signer, origin⟩ := st
    obtain ⟨r, x, h_action⟩ := sharePaid_eq h_pay
    obtain rfl := h_action
    obtain ⟨p, _, hp, _, _, _, _, _, _, hw, ho⟩ := runtimeStep_payShare hok
    by_cases h_m : a = m
    · subst h_m; exact .inr ⟨rfl, p, hp, Option.some.inj (hw.symm.trans h)⟩
    · exact .inl ((ho (.lastShare k a) nofun (by simp [h_m])).symm.trans h)
  | none =>
    refine .inl ?_
    obtain ⟨v, _, hw⟩ := runtimeStep_laws hok
    rwa [hw, ite_eq_right (lastShare_not_written h_pay a)] at h

/-- The record of a payment under way in `room` after a step, in the three ways
    it can come about: enacted now, a share of it paid now, or left alone with
    the money it had. -/
private theorem covered_step {cfg : RuntimeConfig} {q : ReplayPoint} {es' : ExtendedState} {pos : Nat}
    {st : LedgerAction} (h_pos : q.idx ≤ pos) (h_fits : pos < 2 ^ 64)
    (hok : runtimeStep cfg q.state pos st = .ok es') (h : SharesKept q) (k : RoomId) (p : Shares)
    (hp : es'.laws.get? (.shares k) = some p) :
    SharesCovered es' ((pos + 1) / slotsPerTurn) k p := by
  have h_now := turnOf_toNat h_fits
  have h_turn : q.idx / slotsPerTurn ≤ (turnOf pos).toNat := h_now ▸ Nat.div_le_div_right h_pos
  have h_next : (turnOf pos).toNat ≤ (pos + 1) / slotsPerTurn :=
    h_now ▸ Nat.div_le_div_right (Nat.le_succ pos)
  have h_enacted {n : ProposalId} (h : ∃ pr, q.state.governance.proposal? k n = some pr ∧
      pr.outcome = .enacted) : ∃ pr, es'.governance.proposal? k n = some pr ∧ pr.outcome = .enacted :=
    h.elim fun pr h => ⟨pr, (runtimeStep_proposal hok k n).2.1 pr h.1 h.2, h.2⟩
  have h_money {k : RoomId} (hk : k < roomLimit) (r : ResourceId) (h_return) :=
    setAside_step hok h.numbered h.agents (fun k p hp => (h.covered k p hp).numbered) hk r h_return
  cases h_vote : sharesVote k st with
  | some b =>
    obtain ⟨action, signer, origin⟩ := st
    obtain rfl := sharesVote_eq h_vote
    obtain ⟨pr, h_pr, _, _, hw, _⟩ := runtimeStep_enactShares hok
    obtain ⟨pr', h_pr', h_eff, _, h_done⟩ := runtimeStep_enact hok
    cases h_pr.symm.trans h_pr'
    cases hw.symm.trans hp
    obtain ⟨h_each, _, h_count⟩ := h.electorates.voted k _ pr _ _ _ _ h_pr h_eff
    have h_opened := Nat.le_trans (h.electorates.opened k _ pr h_pr) h_turn
    exact ⟨h.numbered.proposals _ _ h_pr, h_each, setAside_enact hok, ⟨_, h_done, rfl⟩,
      Nat.le_trans h_opened h_next,
      fun l h_l h_in => h_count l h_l fun a ha => joinedBefore_of_step hok h_opened (h_in a ha).1⟩
  | none =>
    cases h_pay : sharePaid k st with
    | some m =>
      obtain ⟨action, signer, origin⟩ := st
      obtain ⟨r, x, h_action⟩ := sharePaid_eq h_pay
      obtain rfl := h_action
      obtain ⟨s, joined, hs, h_role, h_lt, h_new, rfl, rfl, hw, hw', ho⟩ := runtimeStep_payShare hok
      have hc := h.covered k s hs
      rw [hw] at hp
      split at hp
      · cases hp
      cases hp
      have h_opened := Nat.le_trans hc.opened h_turn
      have h_owed (l : List ActorId) (h_l : l.Nodup)
          (h_in : ∀ a ∈ l, OwedShare es' k { s with left := s.left - 1 } a) :
          l.length + 1 ≤ s.left.toNat := by
        refine hc.owed (m :: l) (List.nodup_cons.mpr ⟨fun hm => (h_in m hm).2 hw', h_l⟩) fun a ha => ?_
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨⟨joined, h_role, h_lt⟩, h_new⟩
        · obtain ⟨h_a, h_a'⟩ := h_in a ha
          refine ⟨joinedBefore_of_step hok h_opened h_a, fun h_old => h_a' ?_⟩
          by_cases h_m : a = m
          · rw [h_m]; exact hw'
          · exact (ho (.lastShare k a) nofun (by simp [h_m])).trans h_old
      have h_left : (s.left - 1).toNat = s.left.toNat - 1 :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (h_owed [] List.nodup_nil nofun))
      refine ⟨hc.numbered, hc.some_each, ?_, h_enacted hc.enacted, Nat.le_trans h_opened h_next, fun l h_l h_in => ?_⟩
      · have h_le := h_money hc.numbered s.resource (by simp)
        have h_had := hc.money
        simp only [ite_true] at h_le
        change s.each * (s.left - 1).toNat ≤ _
        rw [h_left, Nat.mul_sub_one]
        exact Nat.sub_le_iff_le_add.mpr (Nat.le_trans h_had h_le)
      · change _ ≤ (s.left - 1).toNat
        rw [h_left]
        exact Nat.le_sub_of_add_le (h_owed l h_l h_in)
    | none =>
      have h_return : ∀ r x, st.action ≠ .agent (.returnShares k r x) := fun r x h_action => by
        obtain ⟨action, signer, origin⟩ := st
        obtain rfl := h_action
        obtain ⟨_, _, _, _, _, hw, _⟩ := runtimeStep_returnShares hok
        cases hw.symm.trans hp
      obtain ⟨h₁, h₂⟩ := runtimeStep_shares_other hok h_vote h_pay h_return
      have hc := h.covered k p (h₁ ▸ hp)
      have h_opened := Nat.le_trans hc.opened h_turn
      refine ⟨hc.numbered, hc.some_each, ?_, h_enacted hc.enacted, Nat.le_trans h_opened h_next, fun l h_l h_in =>
        hc.owed l h_l fun a ha => ⟨joinedBefore_of_step hok h_opened (h_in a ha).1,
          h₂ a ▸ (h_in a ha).2⟩⟩
      refine Nat.le_trans hc.money (Nat.le_trans (h_money hc.numbered p.resource h_return) ?_)
      refine Nat.le_of_eq (Nat.add_eq_left.mpr ?_)
      split
      · next h_action => exact ite_eq_right fun h_k => by simp [sharePaid, h_action, h_k] at h_pay
      · rfl

/-- **A step keeps every payment covered.** -/
private theorem SharesKept.step {cfg : RuntimeConfig} {q : ReplayPoint} {es' : ExtendedState}
    {pos : Nat} {st : LedgerAction} (h_pos : q.idx ≤ pos) (h_fits : pos < 2 ^ 64)
    (hok : runtimeStep cfg q.state pos st = .ok es') (h : SharesKept q) : SharesKept ⟨pos + 1, es'⟩ := by
  have h_now := turnOf_toNat h_fits
  have h_turn : q.idx / slotsPerTurn ≤ (turnOf pos).toNat := h_now ▸ Nat.div_le_div_right h_pos
  refine ⟨runtimeStep_numbered hok h.numbered, agent_numbered hok h.numbered h.agents, ?_,
    covered_step h_pos h_fits hok h, fun k a n hn => ?_⟩
  · exact (electorates_step hok h_turn h.electorates).mono
      (h_now ▸ Nat.div_le_div_right (Nat.le_succ pos))
      (fun _ r hr => ⟨r, hr, rfl⟩) rfl fun _ _ p hp => ⟨p, hp, rfl, rfl⟩
  · suffices h_old : ∃ pr, q.state.governance.proposal? k n = some pr ∧ pr.outcome = .enacted by
      obtain ⟨pr, hp, h_done⟩ := h_old
      exact ⟨pr, (runtimeStep_proposal hok k n).2.1 pr hp h_done, h_done⟩
    rcases lastShare_step hok hn with hn | ⟨_, p, hp, rfl⟩
    · exact h.paid k a n hn
    · exact (h.covered k p hp).enacted

/-- What holds since a payment to all members was enacted: it is under way as it
    was voted, or everyone has had a share, or its time is over. -/
private structure SharesSince (room : RoomId) (q : ReplayPoint) (voted : Nat)
    (b : ProposalId × ResourceId × Amount × UInt64 × UInt64)
    (after : List (Nat × LedgerAction)) : Prop where
  fits : voted / slotsPerTurn + b.2.2.2.2.toNat < 2 ^ 64
  paid : ∀ a, q.state.laws.get? (.lastShare room a) = some b.1 →
    a ∈ after.filterMap (sharePaid room ·.2)
  state : ∃ pr, q.state.governance.proposal? room b.1 = some pr ∧ pr.outcome = .enacted ∧
    pr.opened.toNat ≤ q.idx / slotsPerTurn ∧
    ((∃ p, q.state.laws.get? (.shares room) = some p ∧ p.number = b.1 ∧ p.resource = b.2.1 ∧
        p.each = b.2.2.1 ∧ p.opened = pr.opened ∧
        p.last.toNat = voted / slotsPerTurn + b.2.2.2.2.toNat) ∨
      (q.state.laws.get? (.shares room) = none ∧
        ∀ a, JoinedBefore q.state.governance room pr.opened a →
          q.state.laws.get? (.lastShare room a) = some b.1) ∨
      voted / slotsPerTurn + b.2.2.2.2.toNat < q.idx / slotsPerTurn)

/-- **Everyone who is owed a share can be paid it.**  Take any payment to all
    members that a run enacted, and everything accepted after it until the
    room's next one.  Whoever was a member when it was proposed, still is, and
    has not been paid, can be paid in any turn up to the last one that was
    voted: whoever sends that payment, the ledger's rule accepts it, and the
    money for it is set aside.  Strategy: at every point of a run there are as
    many shares left as members owed one, and the money for all of them. -/
@[headline "GL.9" "Every member who is owed a share can be paid it"]
theorem share_always_paid (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction))
    (h_fits : (runtimeFold cfg p log).idx ≤ 2 ^ 64) (h_laws : p.state.laws = ∅)
    (h_rooms : p.state.governance = .empty)
    {room : RoomId} {before after : List (Nat × LedgerAction)} {voted : Nat} {vote : LedgerAction}
    {n : ProposalId} {resource : ResourceId} {each : Amount} {count window : UInt64}
    (h_run : runtimeFoldPlaced cfg p log = before ++ (voted, vote) :: after)
    (h_vote : sharesVote room vote = some (n, resource, each, count, window))
    (h_last : ∀ e ∈ after, sharesVote room e.2 = none) :
    let es := (runtimeFold cfg p log).state
    ∃ pr, es.governance.proposal? room n = some pr ∧
      ∀ member, JoinedBefore es.governance room pr.opened member →
        member ∉ after.filterMap (sharePaid room ·.2) →
        ∀ now : Turn, (runtimeFold cfg p log).idx / slotsPerTurn ≤ now.toNat →
          now.toNat ≤ voted / slotsPerTurn + window.toNat → ∀ signer,
          (nextLaws now (.agent (.payShare room member resource each)) signer es.base
            es.records).isSome ∧
          0 < each ∧ each ≤ getBalance es.base resource (setAsideOf room) := by
  intro es
  have ⟨h_kept, h_since⟩ : ((runtimeFold cfg p log).idx ≤ 2 ^ 64 → SharesKept (runtimeFold cfg p log)) ∧
      ((runtimeFold cfg p log).idx ≤ 2 ^ 64 → SharesSince room (runtimeFold cfg p log) voted
        (n, resource, each, count, window) after) := by
    refine runtimeFold_since (cfg := cfg) (vote := sharesVote room)
      (I := fun q => q.idx ≤ 2 ^ 64 → SharesKept q)
      (P := fun q v b after => q.idx ≤ 2 ^ 64 → SharesSince room q v b after)
      (fun q pos st es' h_pos hok h h_fits => (h (by simp only at h_fits; omega)).step h_pos h_fits hok)
      ?_ ?_ p log ?_ h_run h_vote h_last
    · intro q pos st es' b h_pos hok h_vote h h_fits
      have h_fits : pos < 2 ^ 64 := h_fits
      have h := h (by omega)
      have h_now := turnOf_toNat h_fits
      obtain ⟨action, signer, origin⟩ := st
      obtain rfl := sharesVote_eq h_vote
      obtain ⟨pr, h_pr, _, h_window, hw, ho⟩ := runtimeStep_enactShares hok
      obtain ⟨pr', h_pr', _, h_pending, h_done⟩ := runtimeStep_enact hok
      cases h_pr.symm.trans h_pr'
      refine ⟨h_now ▸ h_window, fun a ha => ?_, _, h_done, rfl, ?_,
        .inl ⟨_, hw, rfl, rfl, rfl, rfl, ?_⟩⟩
      · obtain ⟨pr'', h_pr'', h_enacted⟩ := h.paid room a _ ((ho (.lastShare room a) nofun).symm.trans ha)
        cases h_pr.symm.trans h_pr''
        rw [h_pending] at h_enacted; cases h_enacted
      · exact Nat.le_trans (h.electorates.opened _ _ pr h_pr) (Nat.div_le_div_right (by simp only; omega))
      · rw [UInt64.toNat_add, Nat.mod_eq_of_lt h_window, h_now]
    · intro q voted b after pos st es' h_pos hok h_vote h_kept h h_fits
      have h_fits : pos < 2 ^ 64 := h_fits
      have h_kept := h_kept (by omega)
      obtain ⟨h_window, h_paid, pr, h_pr, h_enacted, h_opened, h_state⟩ := h (by omega)
      have h_now := turnOf_toNat h_fits
      have h_turn : q.idx / slotsPerTurn ≤ pos / slotsPerTurn := Nat.div_le_div_right h_pos
      have h_next : pos / slotsPerTurn ≤ (pos + 1) / slotsPerTurn := Nat.div_le_div_right (Nat.le_succ pos)
      have h_before {a : ActorId} (h_a : JoinedBefore es'.governance room pr.opened a) :
          JoinedBefore q.state.governance room pr.opened a :=
        joinedBefore_of_step hok (h_now ▸ Nat.le_trans h_opened h_turn) h_a
      refine ⟨h_window, fun a ha => ?_, pr, (runtimeStep_proposal hok room _).2.1 pr h_pr h_enacted,
        h_enacted, Nat.le_trans h_opened (Nat.le_trans h_turn h_next), ?_⟩
      · rw [List.filterMap_append, List.mem_append]
        rcases lastShare_step hok ha with ha | ⟨h_pay, _⟩
        · exact .inl (h_paid a ha)
        · exact .inr (by simp [h_pay])
      · rcases h_state with ⟨s, hs, h_n, h_r, h_each, h_s, h_end⟩ | ⟨h_none, h_all⟩ | h_over
        · cases h_pay : sharePaid room st with
          | none =>
            by_cases h_return : ∃ r x, st.action = .agent (.returnShares room r x)
            · obtain ⟨action, signer, origin⟩ := st
              obtain ⟨r, x, rfl⟩ := h_return
              obtain ⟨s', hs', h_late, _⟩ := runtimeStep_returnShares hok
              cases hs.symm.trans hs'
              have h_late := UInt64.lt_iff_toNat_lt.mp h_late
              rw [h_end, h_now] at h_late
              exact .inr (.inr (Nat.lt_of_lt_of_le h_late h_next))
            · have h_same := (runtimeStep_shares_other hok h_vote h_pay
                fun r x h => h_return ⟨r, x, h⟩).1
              exact .inl ⟨s, h_same.trans hs, h_n, h_r, h_each, h_s, h_end⟩
          | some m =>
            obtain ⟨action, signer, origin⟩ := st
            obtain ⟨r, x, h_action⟩ := sharePaid_eq h_pay
            obtain rfl := h_action
            obtain ⟨s', joined, hs', h_role, h_lt, h_new, _, _, hw, hw', ho⟩ := runtimeStep_payShare hok
            cases hs.symm.trans hs'
            by_cases h_one : s.left = 1
            · refine .inr (.inl ⟨hw.trans (ite_eq_left h_one), fun a h_a => ?_⟩)
              by_cases h_m : a = m
              · rw [h_m, ← h_n]; exact hw'
              · refine (ho (.lastShare room a) nofun (by simp [h_m])).trans ?_
                rw [← h_n]
                refine Classical.byContradiction fun h_a' => ?_
                have h_two := (h_kept.covered room s hs).owed [m, a] (by simp [Ne.symm h_m])
                  fun c hc => by
                    rcases List.mem_cons.mp hc with rfl | hc
                    · exact ⟨⟨joined, h_role, h_lt⟩, h_new⟩
                    · cases List.mem_singleton.mp hc; exact ⟨h_s ▸ h_before h_a, h_a'⟩
                rw [h_one] at h_two
                exact Nat.not_succ_le_self 1 h_two
            · exact .inl ⟨_, hw.trans (ite_eq_right h_one), h_n, h_r, h_each, h_s, h_end⟩
        · refine .inr (.inl ?_)
          have h_pay : sharePaid room st = none := by
            refine Option.eq_none_iff_forall_ne_some.mpr fun m h_pay => ?_
            obtain ⟨action, signer, origin⟩ := st
            obtain ⟨r, x, h_action⟩ := sharePaid_eq h_pay
            obtain rfl := h_action
            obtain ⟨_, _, hs, _⟩ := runtimeStep_payShare hok
            cases h_none.symm.trans hs
          obtain ⟨h₁, h₂⟩ := runtimeStep_shares_other hok h_vote h_pay fun r x h_action => by
            obtain ⟨action, signer, origin⟩ := st
            obtain rfl := h_action
            obtain ⟨_, hs, _⟩ := runtimeStep_returnShares hok
            cases h_none.symm.trans hs
          exact ⟨h₁.trans h_none, fun a h_a => (h₂ a).trans (h_all a (h_before h_a))⟩
        · exact .inr (.inr (Nat.lt_of_lt_of_le h_over (Nat.le_trans h_turn h_next)))
    · have h_get (k : LawKey) : p.state.laws.get? k = none := by rw [h_laws]; rfl
      have h_absurd {α : Prop} {k : LawKey} {v : k.Value} (h : p.state.laws.get? k = some v) : α :=
        nomatch (h_get k).symm.trans h
      refine fun _ => ⟨?_, fun _ _ h => h_absurd h, ?_, fun _ _ h => h_absurd h, fun _ _ _ h => h_absurd h⟩
      · rw [h_rooms]; constructor <;> simp [GovernanceState.empty]
      · rw [h_rooms]
        refine ⟨fun k l _ h_in h_ne => ?_, fun k n p h => ?_, fun k n p _ _ _ _ h => ?_⟩
        · obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil h_ne
          exact absurd (by simp [GovernanceState.role?, GovernanceState.empty]) (h_in a (by simp))
        all_goals simp [GovernanceState.proposal?, GovernanceState.empty] at h
  obtain ⟨h_window, h_paid, pr, h_pr, _, _, h_state⟩ := h_since h_fits
  refine ⟨pr, h_pr, fun member h_member h_unpaid now h_from h_to signer => ?_⟩
  rcases h_state with ⟨s, hs, rfl, rfl, rfl, h_opened, h_end⟩ | ⟨_, h_all⟩ | h_over
  · have hc := (h_kept h_fits).covered room s hs
    have h_new : es.laws.get? (.lastShare room member) ≠ some s.number :=
      fun h => h_unpaid (h_paid member h)
    have h_left := hc.owed [member] (by simp) fun a ha => by
      cases List.mem_singleton.mp ha; exact ⟨h_opened ▸ h_member, h_new⟩
    refine ⟨?_, hc.some_each, Nat.le_trans (Nat.le_mul_of_pos_right _ h_left) hc.money⟩
    obtain ⟨joined, h_role, h_lt⟩ := h_member
    rw [← h_opened] at h_lt
    replace h_role : (runtimeFold cfg p log).state.governance.roles[(room, member)]? = some joined := h_role
    have h_in_time : now ≤ s.last := UInt64.le_iff_toNat_le.mpr (h_end ▸ h_to)
    simp [nextLaws, lawRule, AgentAction.apply, Records.declared, Records.reader, Action.lawWrites,
      Action.lawReads, Records.get, ExtendedState.records, es, hs, h_role, h_lt, h_new, h_in_time, guard]
  · exact absurd (h_paid member (h_all member h_member)) h_unpaid
  · exact absurd (Nat.lt_of_lt_of_le h_over h_from) (Nat.not_lt.mpr h_to)

end Runtime
end LegalKernel
