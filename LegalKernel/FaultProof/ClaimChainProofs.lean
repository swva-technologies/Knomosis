-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.FaultProof.ClaimChain
import LegalKernel.Meta.Attributes

/-!
LegalKernel.FaultProof.ClaimChainProofs: what the claim chain guarantees
(remediation plan RF.3; `docs/planning/refutation_protocol_design.md` §8).

This module is **not** part of the trusted computing base.
-/

namespace LegalKernel
namespace FaultProof
namespace ClaimChain

variable {Root : Type}

/-! ## The truth -/

/-- What the ledger does with a segment. -/
structure Ledger (Root : Type) where
  /-- The root after the segment, from the root before it. -/
  after : SegmentId → Root → Root

/-- The root after `n` segments of a turn. -/
def Ledger.runSegments (L : Ledger Root) (period turn : Nat) : Nat → Root → Root
  | 0, r => r
  | n + 1, r => L.after ⟨period, turn, n⟩ (L.runSegments period turn n r)

/-- The root after `n` turns of a period. -/
def Ledger.runTurns (L : Ledger Root) (c : ClaimChain Root) (period : Nat) : Nat → Root → Root
  | 0, r => r
  | t + 1, r => L.runSegments period t (c.segments period t) (L.runTurns c period t r)

/-- The true root before a period. -/
def Ledger.rootAt (L : Ledger Root) (c : ClaimChain Root) : Nat → Root
  | 0 => c.genesis
  | p + 1 => L.runTurns c p periodTurns (L.rootAt c p)

/-- The true root before a segment. -/
def Ledger.before (L : Ledger Root) (c : ClaimChain Root) (s : SegmentId) : Root :=
  L.runSegments s.period s.turn s.segment (L.runTurns c s.period s.turn (L.rootAt c s.period))

/-- A turn with no batch does nothing. -/
def Ledger.Idle (L : Ledger Root) (c : ClaimChain Root) : Prop :=
  ∀ s r, c.slots (s.period * periodTurns + s.turn) = 0 → L.after s r = r

/-- A claim whose every root is the true one. -/
structure Claim.IsTrue (L : Ledger Root) (c : ClaimChain Root) (k : Claim Root) : Prop where
  /-- It starts at the true root. -/
  start : k.start = L.rootAt c k.period
  /-- And has the true root after every segment. -/
  roots : ∀ s : SegmentId, s.period = k.period → c.isSegment s = true →
    k.element s.place = some (L.after s (L.before c s))

/-- **What is asked of a refuter**: after a true root, it refutes exactly
    what is not the true root after the segment.  `refute_sound` and
    `refute_complete` say it of `refuteSegment`. -/
def Refuter.Decides (R : Refuter Root) (L : Ledger Root) (c : ClaimChain Root) : Prop :=
  ∀ (s : SegmentId) (post : Option Root), c.isSegment s = true →
    (R.refuted s (some (L.before c s)) post = true ↔ post ≠ some (L.after s (L.before c s)))

/-- A turn has a segment. -/
theorem segments_pos (c : ClaimChain Root) (p t : Nat) : 0 < c.segments p t :=
  Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)

/-- What it takes to be a segment. -/
theorem isSegment_iff {c : ClaimChain Root} {s : SegmentId} : c.isSegment s = true ↔
    s.turn < periodTurns ∧ s.segment < c.segments s.period s.turn := decide_eq_true_iff

/-- The last segment of a turn. -/
theorem isSegment_last (c : ClaimChain Root) {p t : Nat} (h : t < periodTurns) :
    c.isSegment ⟨p, t, c.segments p t - 1⟩ = true :=
  isSegment_iff.mpr ⟨h, Nat.sub_lt (c.segments_pos p t) Nat.one_pos⟩

/-- The true root after a turn is the one after its last segment. -/
theorem Ledger.runTurns_succ (L : Ledger Root) (c : ClaimChain Root) (p t : Nat) :
    L.runTurns c p (t + 1) (L.rootAt c p) =
      L.after ⟨p, t, c.segments p t - 1⟩ (L.before c ⟨p, t, c.segments p t - 1⟩) := by
  have h : c.segments p t = c.segments p t - 1 + 1 := by have := c.segments_pos p t; omega
  show L.runSegments p t (c.segments p t) _ = _
  rw [h]; rfl

/-- A claim has the true root before a segment if it has the true one after
    each segment that comes earlier. -/
theorem before_eq {L : Ledger Root} {c : ClaimChain Root} {k : Claim Root}
    (h_start : k.start = L.rootAt c k.period) (t j : Nat) (h_t : t < periodTurns)
    (h_j : j < c.segments k.period t)
    (h : ∀ t' j', (t' < t ∨ t' = t ∧ j' < j) → j' < c.segments k.period t' →
      k.element (SegmentId.place ⟨k.period, t', j'⟩) =
        some (L.after ⟨k.period, t', j'⟩ (L.before c ⟨k.period, t', j'⟩))) :
    c.before k ⟨k.period, t, j⟩ = some (L.before c ⟨k.period, t, j⟩) := by
  match j, t with
  | j + 1, t => exact h t j (.inr ⟨rfl, Nat.lt_succ_self j⟩) (Nat.lt_of_succ_lt h_j)
  | 0, 0 => exact congrArg some h_start
  | 0, t + 1 =>
    refine (h t (c.segments k.period t - 1) (.inl (Nat.lt_succ_self t))
      (Nat.sub_lt (c.segments_pos _ t) Nat.one_pos)).trans ?_
    exact congrArg some (L.runTurns_succ c k.period t).symm

/-- A true claim has the true root before every segment. -/
theorem Claim.IsTrue.before {L : Ledger Root} {c : ClaimChain Root} {k : Claim Root}
    (h : k.IsTrue L c) {s : SegmentId} (h_p : s.period = k.period) (h_s : c.isSegment s = true) :
    c.before k s = some (L.before c s) := by
  obtain ⟨p, t, j⟩ := s
  obtain rfl : p = k.period := h_p
  obtain ⟨h_t, h_j⟩ := isSegment_iff.mp h_s
  replace h_t : t < periodTurns := h_t
  refine before_eq h.start t j h_t h_j fun t' j' h_lt h_j' => h.roots _ rfl ?_
  exact isSegment_iff.mpr ⟨by show t' < _; omega, h_j'⟩

/-- **A claim that starts at the true root and cannot be refuted anywhere is
    true.** -/
theorem isTrue_of_not_refuted {R : Refuter Root} {L : Ledger Root} {c : ClaimChain Root}
    (h_R : R.Decides L c) {k : Claim Root} (h_start : k.start = L.rootAt c k.period)
    (h : ∀ s : SegmentId, s.period = k.period → c.isSegment s = true →
      R.refuted s (c.before k s) (k.element s.place) = false) : k.IsTrue L c := by
  suffices ∀ t j, t < periodTurns → j < c.segments k.period t →
      k.element (SegmentId.place ⟨k.period, t, j⟩) =
        some (L.after ⟨k.period, t, j⟩ (L.before c ⟨k.period, t, j⟩)) by
    refine ⟨h_start, ?_⟩
    rintro ⟨p, t, j⟩ h_p h_s
    obtain rfl : p = k.period := h_p
    obtain ⟨h_t, h_j⟩ := isSegment_iff.mp h_s
    exact this t j h_t h_j
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih_t =>
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih_j =>
      intro h_t h_j
      have h_s : c.isSegment ⟨k.period, t, j⟩ = true := isSegment_iff.mpr ⟨h_t, h_j⟩
      have h_no := h _ rfl h_s
      rw [before_eq h_start t j h_t h_j fun t' j' h_lt h_j' => by
        rcases h_lt with h_lt | ⟨rfl, h_lt⟩
        · exact ih_t t' h_lt j' (Nat.lt_trans h_lt h_t) h_j'
        · exact ih_j j' h_lt h_t h_j'] at h_no
      refine Classical.byContradiction fun h_ne => ?_
      rw [(h_R _ _ h_s).mpr h_ne] at h_no
      cases h_no

/-- The end root of a true claim is the true root before the next
    period. -/
theorem Claim.IsTrue.endRoot {L : Ledger Root} {c : ClaimChain Root} {k : Claim Root}
    (h : k.IsTrue L c) : c.endRoot k = some (L.rootAt c (k.period + 1)) := by
  have h_last := L.runTurns_succ c k.period (periodTurns - 1)
  rw [show periodTurns - 1 + 1 = periodTurns from rfl] at h_last
  unfold Ledger.rootAt
  rw [h_last]
  exact h.roots ⟨k.period, periodTurns - 1, _⟩ rfl (isSegment_last c (by decide))

/-- A period with no batch leaves the root as it is. -/
theorem Ledger.rootAt_empty {L : Ledger Root} {c : ClaimChain Root} (h_idle : L.Idle c) {p : Nat}
    (h : c.hasBatch p = false) : L.rootAt c (p + 1) = L.rootAt c p := by
  have h_zero : ∀ t < periodTurns, c.slots (p * periodTurns + t) = 0 := by
    intro t ht
    have := (List.any_eq_false.mp h) t (List.mem_range.mpr ht)
    simpa using this
  have h_seg : ∀ t < periodTurns, ∀ n r, L.runSegments p t n r = r := by
    intro t ht n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro r
      have h_id := h_idle ⟨p, t, n⟩ (L.runSegments p t n r) (h_zero t ht)
      exact h_id.trans (ih r)
  have : ∀ n ≤ periodTurns, L.runTurns c p n (L.rootAt c p) = L.rootAt c p := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun hn => (h_seg n hn _ _).trans (ih (Nat.le_of_lt hn))
  exact this _ (Nat.le_refl _)

/-! ## What a transaction can do -/

variable [DecidableEq Root]

/-- Why a bond may go. -/
inductive Burns (R : Refuter Root) (c : ClaimChain Root) (t : Transaction Root) (bond : Nat) :
    Prop where
  /-- L1 refuted a root claimed under it. -/
  | refuted (k : Claim Root) (s : SegmentId) (h_k : c.claimOf bond s.period = some k)
      (h_since : k.since.isSome = true) (h_marker : c.marker ≤ s.period)
      (h_s : c.isSegment s = true)
      (h : R.refuted s (c.before k s) (k.element s.place) = true)
  /-- A claim under it starts at another root than the settled one. -/
  | start (k : Claim Root) (period : Nat) (root : Root) (h_k : c.claimOf bond period = some k)
      (h_root : c.rootBefore period = some root) (h : k.start ≠ root)
  /-- A claim under it has another root than the one its period settled by. -/
  | settled (k : Claim Root) (s : SegmentId) (x : Settled Root)
      (h_k : c.claimOf bond s.period = some k) (h_x : c.settled[s.period]? = some x)
      (h_since : k.since.isSome = true) (h_s : c.isSegment s = true)
      (h : k.element s.place ≠ x.elements[s.place]?.join)
  /-- Its owner took it back. -/
  | released (h_t : t = .release bond) (h_free : c.isFree bond = true)

/-- The nine things an accepted transaction can do. -/
inductive Effect (R : Refuter Root) (c : ClaimChain Root) (t : Transaction Root) :
    ClaimChain Root → Prop where
  /-- More slots in a turn that is still open. -/
  | record (turn n : Nat) (h : c.now.block < turnCloses turn)
      (h_ring : turn / periodTurns < c.marker + openPeriods) :
      Effect R c t { c with slots := fun t => if t = turn then c.slots t + n else c.slots t }
  /-- Fresh blobs for a period. -/
  | postAgain (period : Nat) :
      Effect R c t { c with reposted := fun p => if p = period then c.now.block else c.reposted p }
  /-- One more bond. -/
  | bond : Effect R c t { c with bonds := c.nextBond :: c.bonds, nextBond := c.nextBond + 1 }
  /-- A new claim, or a longer one. -/
  | put (k : Claim Root) (h_bond : k.bond ∈ c.bonds) (h_marker : c.marker ≤ k.period)
      (h_batch : c.hasBatch k.period = true) (h_closed : periodCloses k.period ≤ c.now.block)
      (h_open : c.now.block < exitOpens k.period) (h_since : ∀ m, k.since = some m → m = c.now)
      (h_rivals : k.rivals = [])
      (h_old : ∀ k₀, c.claimOf k.bond k.period = some k₀ → k₀.since = none) :
      Effect R c t (c.putClaim k)
  /-- A bond less. -/
  | burn (bond : Nat) (h : Burns R c t bond) : Effect R c t (c.burn bond)
  /-- A rival shown. -/
  | rival (k k' : Claim Root) (s : SegmentId) (h_k : c.claimOf k.bond s.period = some k)
      (h_k' : c.claimOf k'.bond s.period = some k') (h_s : c.isSegment s = true)
      (h_since : k'.since.isSome = true) (h_start : k.start = k'.start)
      (h_ne : k.element s.place ≠ k'.element s.place) :
      Effect R c t { c with claims := c.claims.map fun x =>
        if x.bond = k.bond ∧ x.period = s.period then { x with rivals := k'.bond :: x.rivals }
        else x }
  /-- A period settled by a claim. -/
  | settleClaim (k : Claim Root) (root : Root) (h_open : c.closed = none)
      (h_t : t = .settle (some k.bond)) (h_k : c.claimOf k.bond c.marker = some k)
      (h_can : c.canSettle k = true) (h_root : c.endRoot k = some root) :
      Effect R c t { c with settled := c.settled ++ [⟨root, c.now, k.elements⟩] }
  /-- An empty period settled. -/
  | settleEmpty (root : Root) (h_closed : periodCloses c.marker ≤ c.now.block)
      (h_empty : c.hasBatch c.marker = false) (h_root : c.rootBefore c.marker = some root) :
      Effect R c t { c with settled := c.settled ++ [⟨root, c.now, []⟩] }
  /-- Notice given. -/
  | notice (h_batch : c.hasBatch c.marker = true) (h_block : exitOpens c.marker ≤ c.now.block) :
      Effect R c t { c with notice := some (c.marker, c.now) }
  /-- The chain closed. -/
  | close (m : Moment) (h_notice : c.notice = some (c.marker, m))
      (h_time : m + noticeBlocks ≤ c.now) : Effect R c t { c with closed := some c.now }

omit [DecidableEq Root] in
/-- A claim found for a bond and a period is one of the claims, theirs. -/
theorem claimOf_some {c : ClaimChain Root} {b p : Nat} {k : Claim Root}
    (h : c.claimOf b p = some k) : k ∈ c.claims ∧ k.bond = b ∧ k.period = p :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- An accepted transaction does one of them. -/
theorem act_effect {R : Refuter Root} {c c' : ClaimChain Root} {t : Transaction Root}
    (h : c.act R t = some c') : Effect R c t c' := by
  cases t <;> simp only [act] at h
  case' settle b => cases b <;> simp only at h
  case record turn n blob =>
    obtain ⟨⟨_, _, _, h₁, h₂, _⟩, h⟩ := guard_bind_eq_some.mp h
    cases h
    exact .record turn n h₁ (h₂)
  case postAgain p =>
    obtain ⟨_, h⟩ := guard_bind_eq_some.mp h
    cases h
    exact .postAgain p
  case bond =>
    obtain ⟨_, h⟩ := guard_bind_eq_some.mp h
    cases h
    exact .bond
  case claim b p start elements last =>
    obtain ⟨⟨_, h_c⟩, h⟩ := guard_bind_eq_some.mp h
    obtain ⟨h_b, h_m, h_h, h_cl, _, h_end⟩ := of_decide_eq_true h_c
    have h_since (m : Moment) (h : (if last then some c.now else none) = some m) : m = c.now := by
      split at h <;> cases h
      rfl
    cases h_o : c.claimOf b p with
    | none =>
      simp only [h_o] at h
      obtain ⟨_, h⟩ := guard_bind_eq_some.mp h
      cases h
      exact .put _ h_b h_m h_h h_cl h_end h_since rfl fun k₀ h₀ => by rw [h_o] at h₀; cases h₀
    | some k =>
      simp only [h_o] at h
      obtain ⟨⟨h_s, _⟩, h⟩ := guard_bind_eq_some.mp h
      obtain ⟨_, h⟩ := guard_bind_eq_some.mp h
      cases h
      exact .put _ h_b h_m h_h h_cl h_end h_since rfl fun k₀ h₀ => by rw [h_o] at h₀; cases h₀; exact h_s
  case join b p start other =>
    obtain ⟨⟨_, h_c, h_o⟩, h⟩ := guard_bind_eq_some.mp h
    obtain ⟨h_b, h_m, h_h, h_cl, _, h_end⟩ := of_decide_eq_true h_c
    obtain ⟨k, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, h⟩ := guard_bind_eq_some.mp h
    cases h
    exact .put _ h_b h_m h_h h_cl h_end (fun _ h => (Option.some.inj h).symm) rfl fun k₀ h₀ => by rw [h_o] at h₀; cases h₀
  case refute b s =>
    obtain ⟨k, h_k, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h⟩ := guard_bind_eq_some.mp h
    cases h
    exact .burn b (.refuted k s h_k h₁ h₂ h₃ h₄)
  case showRival b r s =>
    obtain ⟨k, h_k, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k', h_k', h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, _, h₁, h₂, h₃, h₄, _⟩, h⟩ := guard_bind_eq_some.mp h
    cases h
    obtain rfl := (claimOf_some h_k).2.1
    obtain rfl := (claimOf_some h_k').2.1
    exact .rival k k' s h_k h_k' h₁ h₂ h₃ h₄
  case burnStart b p =>
    obtain ⟨k, h_k, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨root, h_root, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, h₁⟩, h⟩ := guard_bind_eq_some.mp h
    cases h
    exact .burn b (.start k p root h_k h_root h₁)
  case burnSettled b s =>
    obtain ⟨k, h_k, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x, h_x, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, h₁, h₂, _, h₃⟩, h⟩ := guard_bind_eq_some.mp h
    cases h
    exact .burn b (.settled k s x h_k h_x h₁ h₂ h₃)
  case settle.some b =>
      obtain ⟨h_open, h⟩ := guard_bind_eq_some.mp h
      obtain ⟨k, h_k, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨h_can, h⟩ := guard_bind_eq_some.mp h
      obtain ⟨root, h_root, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain rfl := (claimOf_some h_k).2.1
      exact .settleClaim k root h_open rfl h_k h_can h_root
  case settle.none =>
      obtain ⟨⟨_, h₁, h₂⟩, h⟩ := guard_bind_eq_some.mp h
      obtain ⟨root, h_root, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact .settleEmpty root h₁ (by simpa using h₂) h_root
  case release b =>
    obtain ⟨⟨_, h₁⟩, h⟩ := guard_bind_eq_some.mp h
    cases h
    exact .burn b (.released rfl h₁)
  case giveNotice =>
    obtain ⟨⟨_, h₁, h₂, _⟩, h⟩ := guard_bind_eq_some.mp h
    cases h
    exact .notice h₁ h₂
  case close =>
    obtain ⟨⟨_, h₁⟩, h⟩ := guard_bind_eq_some.mp h
    cases h
    obtain ⟨⟨p, m⟩, h_n, h₁⟩ := (Option.any_eq_true _ _).mp h₁
    obtain ⟨rfl, h₂⟩ := of_decide_eq_true h₁
    exact .close m h_n h₂

/-! ## What always holds -/

/-- What holds of every chain that began empty. -/
structure Inv (c : ClaimChain Root) : Prop where
  /-- A bond has one claim for a period. -/
  unique : ∀ k ∈ c.claims, ∀ k' ∈ c.claims, k.bond = k'.bond → k.period = k'.period → k = k'
  /-- A claim has a live bond. -/
  bonded : ∀ k ∈ c.claims, k.bond ∈ c.bonds
  /-- A claimed period is closed and has a batch. -/
  over : ∀ k ∈ c.claims, periodCloses k.period ≤ c.now.block ∧ c.hasBatch k.period = true
  /-- Bonds are numbered in order. -/
  fresh : ∀ b ∈ c.bonds, b < c.nextBond
  /-- Batches lie within reach of the marker. -/
  ring : ∀ turn, c.slots turn ≠ 0 → turn / periodTurns < c.marker + openPeriods
  /-- A living rival has a claim that differs. -/
  rivals : ∀ k ∈ c.claims, ∀ r ∈ k.rivals, r < c.nextBond ∧ (r ∈ c.bonds → c.marker ≤ k.period →
    ∃ k' ∈ c.claims, k'.bond = r ∧ k'.period = k.period ∧ k'.since.isSome = true ∧
      k'.start = k.start ∧ ∃ s : SegmentId, s.period = k.period ∧ c.isSegment s = true ∧
        k.element s.place ≠ k'.element s.place)

/-- A later chain keeps what an earlier one says of closed turns. -/
structure Later (c c' : ClaimChain Root) : Prop where
  /-- Both start from one root. -/
  genesis : c'.genesis = c.genesis
  /-- Time does not go back. -/
  now : c.now ≤ c'.now
  /-- A closed turn takes nothing more. -/
  slots : ∀ turn, turnCloses turn ≤ c.now.block → c'.slots turn = c.slots turn

omit [DecidableEq Root] in
/-- Every turn of a closed period is closed. -/
theorem turnCloses_le {p t b : Nat} (h_t : t < periodTurns) (h : periodCloses p ≤ b) :
    turnCloses (p * periodTurns + t) ≤ b := by
  refine Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _) h
  rw [Nat.succ_mul]
  omega

namespace Later

variable {c c' c'' : ClaimChain Root}

omit [DecidableEq Root]

/-- Nothing has happened. -/
theorem refl (c : ClaimChain Root) : Later c c := ⟨rfl, Moment.le_refl _, fun _ _ => rfl⟩

/-- One after the other. -/
theorem trans (h : Later c c') (h' : Later c' c'') : Later c c'' where
  genesis := h'.genesis.trans h.genesis
  now := Moment.le_trans h.now h'.now
  slots turn ht := (h'.slots turn (Nat.le_trans ht h.now.1)).trans (h.slots turn ht)

/-- The segments of a closed period stay. -/
theorem segments (h : Later c c') {p t : Nat} (h_t : t < periodTurns)
    (h_p : periodCloses p ≤ c.now.block) : c'.segments p t = c.segments p t := by
  unfold ClaimChain.segments; rw [h.slots _ (turnCloses_le h_t h_p)]

/-- Whether a segment is one of a closed period stays. -/
theorem isSegment (h : Later c c') {s : SegmentId} (h_p : periodCloses s.period ≤ c.now.block) :
    c'.isSegment s = c.isSegment s := by
  rw [Bool.eq_iff_iff, isSegment_iff, isSegment_iff]
  refine and_congr_right fun h_t => ?_
  rw [h.segments h_t h_p]

/-- Whether a closed period has a batch stays. -/
theorem hasBatch (h : Later c c') {p : Nat} (h_p : periodCloses p ≤ c.now.block) :
    c'.hasBatch p = c.hasBatch p := by
  rw [Bool.eq_iff_iff]
  simp only [ClaimChain.hasBatch, List.any_eq_true, List.mem_range]
  refine exists_congr fun t => and_congr_right fun h_t => ?_
  rw [h.slots _ (turnCloses_le h_t h_p)]

/-- What a claim says of the root before a segment of a closed period
    stays. -/
theorem before (h : Later c c') (k : Claim Root) {s : SegmentId}
    (h_p : periodCloses k.period ≤ c.now.block) (h_t : s.turn < periodTurns) :
    c'.before k s = c.before k s := by
  obtain ⟨p, t, j⟩ := s
  match j, t with
  | _ + 1, _ => rfl
  | 0, 0 => rfl
  | 0, t + 1 =>
    show c'.turnEnd k t = c.turnEnd k t
    unfold turnEnd
    rw [h.segments (Nat.lt_of_succ_lt h_t) h_p]

/-- So does the end root of its claims. -/
theorem endRoot (h : Later c c') {k : Claim Root} (h_p : periodCloses k.period ≤ c.now.block) :
    c'.endRoot k = c.endRoot k := by
  unfold ClaimChain.endRoot turnEnd
  rw [h.segments (by decide) h_p]

end Later

/-- A transaction leads to a later chain. -/
theorem Effect.later {R : Refuter Root} {c c' : ClaimChain Root} {t : Transaction Root}
    (h : Effect R c t c') : Later c c' := by
  cases h with
  | record turn n h h_ring =>
    refine ⟨rfl, Moment.le_refl _, fun turn' h' => ite_eq_right fun h_eq => ?_⟩
    subst h_eq; omega
  | _ => exact ⟨rfl, Moment.le_refl _, fun _ _ => rfl⟩

omit [DecidableEq Root] in
/-- A claim is found under its bond and period. -/
theorem Inv.claimOf {c : ClaimChain Root} (h : c.Inv) {k : Claim Root} (h_k : k ∈ c.claims) :
    c.claimOf k.bond k.period = some k := by
  cases h_f : c.claimOf k.bond k.period with
  | none => exact absurd (List.find?_eq_none.mp h_f k h_k) (by simp)
  | some k' =>
    obtain ⟨h₁, h₂, h₃⟩ := claimOf_some h_f
    rw [h.unique k' h₁ k h_k h₂ h₃]

omit [DecidableEq Root] in
/-- What the claims are once a new one has its place. -/
theorem mem_putClaim {c : ClaimChain Root} {k x : Claim Root} : x ∈ (c.putClaim k).claims ↔
    x = k ∨ x ∈ c.claims ∧ ¬ (x.bond = k.bond ∧ x.period % ringPeriods = k.period % ringPeriods) := by
  simp only [putClaim, List.mem_cons, List.mem_filter, decide_eq_true_iff]

omit [DecidableEq Root] in
/-- What the claims are once a bond is gone. -/
theorem mem_burn {c : ClaimChain Root} {b : Nat} {x : Claim Root} :
    x ∈ (c.burn b).claims ↔ x ∈ c.claims ∧ x.bond ≠ b := by simp [burn]

omit [DecidableEq Root] in
/-- An untouched chain. -/
theorem Inv.init (g : Root) : (init g).Inv := by
  constructor <;> simp [ClaimChain.init]

omit [DecidableEq Root] in
/-- Waiting changes nothing. -/
theorem Inv.wait {c : ClaimChain Root} (h : c.Inv) {now : Moment} (h_b : c.now ≤ now) :
    ({ c with now } : ClaimChain Root).Inv where
  unique := h.unique
  bonded := h.bonded
  over k hk := ⟨Nat.le_trans (h.over k hk).1 h_b.1, (h.over k hk).2⟩
  fresh := h.fresh
  ring := h.ring
  rivals := h.rivals

omit [DecidableEq Root] in
/-- A claimed period lies within reach of the marker. -/
theorem Inv.near {c : ClaimChain Root} (h : c.Inv) {p : Nat} (h_p : c.hasBatch p = true) :
    p < c.marker + openPeriods := by
  obtain ⟨t, h_t, h_s⟩ := List.any_eq_true.mp h_p
  have h_t := List.mem_range.mp h_t
  have := h.ring _ (by simpa using h_s)
  simp only [periodTurns] at *
  omega

/-- It holds after every transaction. -/
theorem Inv.effect {R : Refuter Root} {c c' : ClaimChain Root} {t : Transaction Root}
    (h : c.Inv) (e : Effect R c t c') : c'.Inv := by
  have h_later := e.later
  have h_over : ∀ k ∈ c.claims, periodCloses k.period ≤ c'.now.block ∧ c'.hasBatch k.period = true :=
    fun k hk => ⟨Nat.le_trans (h.over k hk).1 h_later.now.1,
      by rw [h_later.hasBatch (h.over k hk).1]; exact (h.over k hk).2⟩
  cases e with
  | record turn n h_open h_ring =>
    refine ⟨h.unique, h.bonded, h_over, h.fresh, fun turn' h' => ?_, fun k hk r hr => ?_⟩
    · by_cases h_eq : turn' = turn
      · exact h_eq ▸ h_ring
      · exact h.ring turn' (by simpa [h_eq] using h')
    · refine ⟨(h.rivals k hk r hr).1, fun hb hm => ?_⟩
      obtain ⟨k', h₁, h₂, h₃, h₄, h₅, s, h₆, h₇, h₈⟩ := (h.rivals k hk r hr).2 hb hm
      refine ⟨k', h₁, h₂, h₃, h₄, h₅, s, h₆, ?_, h₈⟩
      rw [h_later.isSegment (h₆ ▸ (h.over k hk).1)]; exact h₇
  | postAgain => exact ⟨h.unique, h.bonded, h_over, h.fresh, h.ring, h.rivals⟩
  | bond =>
    refine ⟨h.unique, fun k hk => List.mem_cons_of_mem _ (h.bonded k hk), h_over, ?_, h.ring, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h.fresh b hb)
    · intro k hk r hr
      obtain ⟨h_lt, h_r⟩ := h.rivals k hk r hr
      refine ⟨Nat.lt_succ_of_lt h_lt, fun hb => h_r ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd h_lt (Nat.lt_irrefl _)
      · exact hb
  | put k h_bond h_marker h_batch h_closed h_open h_since h_rivals h_old =>
    refine ⟨?_, ?_, ?_, h.fresh, h.ring, ?_⟩
    · intro a ha b hb h₁ h₂
      rcases mem_putClaim.mp ha with rfl | ⟨ha, hna⟩ <;> rcases mem_putClaim.mp hb with rfl | ⟨hb, hnb⟩
      · rfl
      · exact absurd ⟨h₁.symm, by rw [h₂]⟩ hnb
      · exact absurd ⟨h₁, by rw [h₂]⟩ hna
      · exact h.unique a ha b hb h₁ h₂
    · intro x hx
      rcases mem_putClaim.mp hx with rfl | ⟨hx, _⟩
      · exact h_bond
      · exact h.bonded x hx
    · intro x hx
      rcases mem_putClaim.mp hx with rfl | ⟨hx, _⟩
      · exact ⟨h_closed, h_batch⟩
      · exact h.over x hx
    · intro x hx r hr
      rcases mem_putClaim.mp hx with rfl | ⟨hx, _⟩
      · rw [h_rivals] at hr; cases hr
      · refine ⟨(h.rivals x hx r hr).1, fun hb hm => ?_⟩
        obtain ⟨k', h₁, h₂, h₃, h₄, h₅⟩ := (h.rivals x hx r hr).2 hb hm
        refine ⟨k', mem_putClaim.mpr (.inr ⟨h₁, fun ⟨h_b, h_p⟩ => ?_⟩), h₂, h₃, h₄, h₅⟩
        -- The rival's place could only go to a claim of its own period.
        have h_near := h.near h_batch
        have h_near' := h.near (h.over x hx).2
        have h_eq : k'.period = k.period := by
          simp only [ringPeriods, openPeriods, Bridge.drawPeriods] at *
          have : c.marker ≤ x.period := hm
          omega
        have := h_old k' (by rw [← h_b, ← h_eq]; exact h.claimOf h₁)
        rw [this] at h₄; cases h₄
  | burn b h_burns =>
    refine ⟨fun x hx y hy => h.unique x (mem_burn.mp hx).1 y (mem_burn.mp hy).1, ?_,
      fun x hx => h_over x (mem_burn.mp hx).1, fun x hx => h.fresh x (List.mem_filter.mp hx).1,
      h.ring, ?_⟩
    · exact fun x hx => List.mem_filter.mpr
        ⟨h.bonded x (mem_burn.mp hx).1, decide_eq_true (mem_burn.mp hx).2⟩
    · intro x hx r hr
      refine ⟨(h.rivals x (mem_burn.mp hx).1 r hr).1, fun hb hm => ?_⟩
      obtain ⟨hb, h_ne⟩ := List.mem_filter.mp hb
      obtain ⟨k', h₁, h₂, h₃⟩ := (h.rivals x (mem_burn.mp hx).1 r hr).2 hb hm
      exact ⟨k', mem_burn.mpr ⟨h₁, h₂ ▸ of_decide_eq_true h_ne⟩, h₂, h₃⟩
  | rival k k' s h_k h_k' h_s h_since h_start h_ne =>
    obtain ⟨h_mem, -, h_p⟩ := claimOf_some h_k
    obtain ⟨h_mem', -, h_p'⟩ := claimOf_some h_k'
    -- A claim keeps all but its rivals.
    have shown {P : Claim Root → Prop} (h_P : ∀ x ∈ c.claims, ∀ rs, P { x with rivals := rs }) :
        ∀ y ∈ c.claims.map (fun x => if x.bond = k.bond ∧ x.period = s.period
          then { x with rivals := k'.bond :: x.rivals } else x), P y := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      split
      · exact h_P x hx _
      · exact h_P x hx x.rivals
    have there (x : Claim Root) (hx : x ∈ c.claims) : ∃ rs, { x with rivals := rs } ∈
        c.claims.map fun x => if x.bond = k.bond ∧ x.period = s.period
          then { x with rivals := k'.bond :: x.rivals } else x := by
      by_cases h_x : x.bond = k.bond ∧ x.period = s.period
      · exact ⟨k'.bond :: x.rivals, List.mem_map.mpr ⟨x, hx, ite_eq_left h_x⟩⟩
      · exact ⟨x.rivals, List.mem_map.mpr ⟨x, hx, ite_eq_right h_x⟩⟩
    refine ⟨?_, shown fun x hx _ => h.bonded x hx, shown fun x hx _ => h.over x hx, h.fresh, h.ring,
      ?_⟩
    · intro y hy y' hy' h₁ h₂
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hy'
      have : x = x' := h.unique x hx x' hx' (by split at h₁ <;> split at h₁ <;> exact h₁)
        (by split at h₂ <;> split at h₂ <;> exact h₂)
      rw [this]
    · intro y hy r hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      by_cases h_x : x.bond = k.bond ∧ x.period = s.period
      · rw [ite_eq_left h_x] at hr ⊢
        obtain rfl : x = k := h.unique x hx k h_mem h_x.1 (h_x.2.trans h_p.symm)
        rcases List.mem_cons.mp hr with rfl | hr
        · refine ⟨h.fresh _ (h.bonded k' h_mem'), fun _ _ => ?_⟩
          obtain ⟨rs, h_rs⟩ := there k' h_mem'
          exact ⟨_, h_rs, rfl, h_p'.trans h_p.symm, h_since, h_start.symm, s, h_p.symm, h_s, h_ne⟩
        · refine ⟨(h.rivals x hx r hr).1, fun hb hm => ?_⟩
          obtain ⟨z, h₁, h₂⟩ := (h.rivals x hx r hr).2 hb hm
          obtain ⟨rs, h_rs⟩ := there z h₁
          exact ⟨_, h_rs, h₂⟩
      · rw [ite_eq_right h_x] at hr ⊢
        refine ⟨(h.rivals x hx r hr).1, fun hb hm => ?_⟩
        obtain ⟨z, h₁, h₂⟩ := (h.rivals x hx r hr).2 hb hm
        obtain ⟨rs, h_rs⟩ := there z h₁
        exact ⟨_, h_rs, h₂⟩
  | settleClaim | settleEmpty =>
    all_goals
      refine ⟨h.unique, h.bonded, h_over, h.fresh, fun turn ht => ?_, fun k hk r hr => ?_⟩
      · have := h.ring turn ht
        simp only [marker, List.length_append, List.length_singleton] at *
        omega
      · refine ⟨(h.rivals k hk r hr).1, fun hb hm => (h.rivals k hk r hr).2 hb ?_⟩
        simp only [marker, List.length_append, List.length_singleton] at *
        omega
  | notice | close => exact ⟨h.unique, h.bonded, h_over, h.fresh, h.ring, h.rivals⟩

/-! ## A run -/

/-- An accepted transaction leads to a later chain, on which the invariant
    holds. -/
theorem step_inv {R : Refuter Root} {c c' : ClaimChain Root} {now : Moment}
    {t : Transaction Root} (h : c.Inv) (h_step : c.step R now t = some c') :
    c.now ≤ now ∧ Effect R { c with now } t c' ∧ Later c c' ∧ c'.Inv := by
  unfold step at h_step
  split at h_step
  · next h_b =>
    have e := act_effect h_step
    have h_wait : Later c { c with now } := ⟨rfl, h_b, fun _ _ => rfl⟩
    exact ⟨h_b, e, h_wait.trans e.later, (h.wait h_b).effect e⟩
  · cases h_step

/-- The chain after one transaction, taken or refused. -/
def next (R : Refuter Root) (c : ClaimChain Root) (t : Moment × Transaction Root) : ClaimChain Root :=
  (c.step R t.1 t.2).getD c

/-- One transaction, taken or refused. -/
theorem next_inv (R : Refuter Root) {c : ClaimChain Root} (t : Moment × Transaction Root)
    (h : c.Inv) : Later c (c.next R t) ∧ (c.next R t).Inv := by
  unfold next
  cases h_step : c.step R t.1 t.2 with
  | none => exact ⟨.refl c, h⟩
  | some c' => exact ⟨(step_inv h h_step).2.2.1, (step_inv h h_step).2.2.2⟩

/-- A run leads to a later chain, on which the invariant holds. -/
theorem run_inv (R : Refuter Root) (ts : List (Moment × Transaction Root)) :
    ∀ {c : ClaimChain Root}, c.Inv → Later c (c.run R ts) ∧ (c.run R ts).Inv := by
  induction ts with
  | nil => exact fun h => ⟨.refl _, h⟩
  | cons t ts ih =>
    intro c h
    have h₁ := next_inv R t h
    have h₂ := ih h₁.2
    exact ⟨h₁.1.trans h₂.1, h₂.2⟩

/-- A property of every segment of a period can be checked. -/
instance decidableSegments (c : ClaimChain Root) (period : Nat) (P : SegmentId → Prop)
    [DecidablePred P] :
    Decidable (∀ s : SegmentId, s.period = period → c.isSegment s = true → P s) :=
  decidable_of_iff (∀ t < periodTurns, ∀ j < c.segments period t, P ⟨period, t, j⟩)
    ⟨fun h s h_p h_s => by
      obtain ⟨h_t, h_j⟩ := isSegment_iff.mp h_s
      subst h_p; exact h s.turn h_t s.segment h_j,
     fun h t h_t j h_j => h ⟨period, t, j⟩ rfl (isSegment_iff.mpr ⟨h_t, h_j⟩)⟩

/-- **Somebody watches.**  At every transaction of the run, a claim that
    could settle the period at the marker and has stood its time cannot be
    refuted anywhere: whoever watches did it before. -/
def Watched (R : Refuter Root) : ClaimChain Root → List (Moment × Transaction Root) → Prop
  | _, [] => True
  | c, t :: ts =>
    (∀ k ∈ c.claims, k.period = c.marker → some k.start = c.rootBefore c.marker →
      k.since.any (· + standBlocks ≤ t.1) = true → ∀ s : SegmentId, s.period = k.period →
        c.isSegment s = true → R.refuted s (c.before k s) (k.element s.place) = false) ∧
    Watched R (c.next R t) ts

/-- A run is watched or not, and it can be checked. -/
instance decidableWatched (R : Refuter Root) :
    (c : ClaimChain Root) → (ts : List (Moment × Transaction Root)) → Decidable (Watched R c ts)
  | _, [] => .isTrue trivial
  | c, t :: ts =>
    have := decidableWatched R (c.next R t) ts
    inferInstanceAs (Decidable (_ ∧ _))

/-- What is settled is true, seen from a later chain `f`. -/
structure Truthful (L : Ledger Root) (c f : ClaimChain Root) : Prop where
  /-- A settled period is closed and its root is the true one. -/
  roots : ∀ p x, c.settled[p]? = some x → periodCloses p ≤ c.now.block ∧ x.root = L.rootAt f (p + 1)
  /-- So is every root of the claim it settled by. -/
  elements : ∀ (s : SegmentId) (x : Settled Root), c.settled[s.period]? = some x →
    f.hasBatch s.period = true → f.isSegment s = true →
      x.elements[s.place]?.join = some (L.after s (L.before f s))

omit [DecidableEq Root] in
/-- The root before a period at or behind the marker is the true one. -/
theorem Truthful.rootBefore {L : Ledger Root} {f c : ClaimChain Root} (h : c.Truthful L f)
    (h_g : f.genesis = c.genesis) {p : Nat} {r : Root} (h_r : c.rootBefore p = some r) :
    r = L.rootAt f p := by
  cases p with
  | zero => exact (Option.some.inj h_r).symm.trans h_g.symm
  | succ p =>
    obtain ⟨x, h_x, rfl⟩ := Option.map_eq_some_iff.mp h_r
    exact (h.roots p x h_x).2

/-- Settling keeps it, while somebody watches. -/
theorem Truthful.effect {R : Refuter Root} {L : Ledger Root} {f c c' : ClaimChain Root}
    {t : Transaction Root} (h : c.Truthful L f) (h_inv : c.Inv) (h_later : Later c f)
    (h_R : R.Decides L f) (h_idle : L.Idle f)
    (h_watch : ∀ k ∈ c.claims, k.period = c.marker → some k.start = c.rootBefore c.marker →
      k.since.any (· + standBlocks ≤ c.now) = true → ∀ s : SegmentId, s.period = k.period →
        c.isSegment s = true → R.refuted s (c.before k s) (k.element s.place) = false)
    (e : Effect R c t c') : c'.Truthful L f := by
  -- One more settled period.
  have more (x : Settled Root) (h_closed : periodCloses c.marker ≤ c.now.block)
      (h_root : x.root = L.rootAt f (c.marker + 1))
      (h_el : ∀ s : SegmentId, s.period = c.marker → f.hasBatch s.period = true →
        f.isSegment s = true → x.elements[s.place]?.join = some (L.after s (L.before f s))) :
      ({ c with settled := c.settled ++ [x] } : ClaimChain Root).Truthful L f := by
    have split {p : Nat} {y : Settled Root} (h_y : (c.settled ++ [x])[p]? = some y) :
        c.settled[p]? = some y ∨ p = c.marker ∧ y = x := by
      rw [List.getElem?_append] at h_y
      split at h_y
      · exact .inl h_y
      · obtain ⟨h_lt, h_eq⟩ := List.getElem?_eq_some_iff.mp h_y
        have h_lt' : p - c.settled.length < 1 := h_lt
        refine .inr ⟨by unfold marker; omega, ?_⟩
        rw [← h_eq]; simp
    refine ⟨fun p y h_y => ?_, fun s y h_y => ?_⟩
    · rcases split h_y with h_y | ⟨rfl, rfl⟩
      · exact h.roots p y h_y
      · exact ⟨h_closed, h_root⟩
    · rcases split h_y with h_y | ⟨h_p, rfl⟩
      · exact h.elements s y h_y
      · exact h_el s h_p
  cases e with
  | settleClaim k root h_open h_t h_k h_can h_root =>
    obtain ⟨h_mem, -, h_p⟩ := claimOf_some h_k
    simp only [canSettle, Bool.and_eq_true, decide_eq_true_iff] at h_can
    obtain ⟨⟨⟨⟨-, h_start⟩, h_since⟩, -⟩, -⟩ := h_can
    have h_closed := (h_inv.over k h_mem).1
    have h_true : k.IsTrue L f := by
      refine isTrue_of_not_refuted h_R ?_ fun s h_s h_seg => ?_
      · rw [h_p]; exact h.rootBefore h_later.genesis h_start.symm
      · rw [h_later.before k h_closed (isSegment_iff.mp h_seg).1]
        rw [h_later.isSegment (h_s ▸ h_closed)] at h_seg
        exact h_watch k h_mem h_p h_start h_since s h_s h_seg
    refine more _ (h_p ▸ h_closed) ?_ fun s h_s h_b h_seg => h_true.roots s (h_s.trans h_p.symm) h_seg
    rw [← h_later.endRoot h_closed, h_true.endRoot, h_p] at h_root
    exact (Option.some.inj h_root).symm
  | settleEmpty root h_closed h_empty h_root =>
    rw [← h_later.hasBatch h_closed] at h_empty
    refine more _ h_closed ?_ fun s h_s h_b => ?_
    · rw [L.rootAt_empty h_idle h_empty]
      exact h.rootBefore h_later.genesis h_root
    · rw [h_s, h_empty] at h_b; cases h_b
  | _ => exact ⟨h.roots, h.elements⟩

/-- Along a watched run everything settled is true. -/
theorem run_truthful {R : Refuter Root} {L : Ledger Root} {f : ClaimChain Root}
    (h_R : R.Decides L f) (h_idle : L.Idle f) (ts : List (Moment × Transaction Root)) :
    ∀ {c : ClaimChain Root}, c.Inv → c.Truthful L f → Later (c.run R ts) f → Watched R c ts →
      (c.run R ts).Truthful L f := by
  induction ts with
  | nil => exact fun _ h _ _ => h
  | cons t ts ih =>
    intro c h_inv h h_later h_watch
    have h₁ := next_inv R t h_inv
    refine ih (c := c.next R t) h₁.2 ?_ h_later h_watch.2
    have h_f : Later (c.next R t) f := (run_inv R ts h₁.2).1.trans h_later
    unfold next at h_f ⊢
    cases h_step : c.step R t.1 t.2 with
    | none => exact h
    | some c' =>
      rw [h_step] at h_f
      obtain ⟨h_b, e, -, -⟩ := step_inv h_inv h_step
      refine Truthful.effect (c := { c with now := t.1 }) ⟨?_, h.elements⟩ (h_inv.wait h_b)
        (e.later.trans h_f) h_R h_idle h_watch.1 e
      exact fun p x h_x => ⟨Nat.le_trans (h.roots p x h_x).1 h_b.1, (h.roots p x h_x).2⟩

omit [DecidableEq Root] in
/-- Nothing is settled at first. -/
theorem Truthful.init (L : Ledger Root) (f : ClaimChain Root) (g : Root) :
    (init g).Truthful L f := by
  constructor <;> simp [ClaimChain.init]

/-- **Every settled root is the true one**, if one honest party watches.

    The run is any sequence of transactions by anybody.  The refuter is
    right about what follows a true root (`refute_sound`,
    `refute_complete`), and whoever watches gets a refutation in before a
    false claim has stood its seven days. -/
@[headline "RF" "Every settled root is true"]
theorem settled_root_true (R : Refuter Root) (L : Ledger Root) (genesis : Root)
    (ts : List (Moment × Transaction Root)) (h_R : R.Decides L ((init genesis).run R ts))
    (h_idle : L.Idle ((init genesis).run R ts)) (h_watch : Watched R (init genesis) ts) :
    ∀ p x, ((init genesis).run R ts).settled[p]? = some x →
      x.root = L.rootAt ((init genesis).run R ts) (p + 1) :=
  fun p x h => ((run_truthful h_R h_idle ts (.init genesis) (.init L _ genesis) (.refl _)
    h_watch).roots p x h).2

/-! ## Honest claims -/

/-- The claims under a bond are true, seen from a later chain `f`.  One that
    still waits for blobs has only its start to be true. -/
def BondTrue (L : Ledger Root) (c f : ClaimChain Root) (bond : Nat) : Prop :=
  ∀ k ∈ c.claims, k.bond = bond →
    k.start = L.rootAt f k.period ∧ (k.since.isSome = true → k.IsTrue L f)

/-- They are, all along a run. -/
def Honest (R : Refuter Root) (L : Ledger Root) (f : ClaimChain Root) (bond : Nat) :
    ClaimChain Root → List (Moment × Transaction Root) → Prop
  | c, [] => c.BondTrue L f bond
  | c, t :: ts => c.BondTrue L f bond ∧ Honest R L f bond (c.next R t) ts

/-- A claim is true or not, and it can be checked. -/
instance decidableIsTrue (L : Ledger Root) (c : ClaimChain Root) (k : Claim Root) :
    Decidable (k.IsTrue L c) :=
  decidable_of_iff (k.start = L.rootAt c k.period ∧ ∀ s : SegmentId, s.period = k.period →
    c.isSegment s = true → k.element s.place = some (L.after s (L.before c s)))
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.start, h.roots⟩⟩

/-- So can the claims of a bond, all along a run. -/
instance decidableHonest (R : Refuter Root) (L : Ledger Root) (f : ClaimChain Root) (bond : Nat) :
    (c : ClaimChain Root) → (ts : List (Moment × Transaction Root)) →
      Decidable (Honest R L f bond c ts)
  | c, [] => inferInstanceAs (Decidable (∀ k ∈ c.claims, _))
  | c, t :: ts =>
    have := decidableHonest R L f bond (c.next R t) ts
    inferInstanceAs (Decidable ((∀ k ∈ c.claims, _) ∧ _))

omit [DecidableEq Root] in
/-- A claim's roots, as L1 reads them at a segment of a closed period, are the
    true ones. -/
private theorem read_true {L : Ledger Root} {c f : ClaimChain Root} {k : Claim Root}
    (h_later : Later c f) (h_closed : periodCloses k.period ≤ c.now.block) (h : k.IsTrue L f)
    {s : SegmentId} (h_p : s.period = k.period) (h_s : c.isSegment s = true) :
    f.isSegment s = true ∧ c.before k s = some (L.before f s) ∧
      k.element s.place = some (L.after s (L.before f s)) := by
  have h_f : f.isSegment s = true := by rw [h_later.isSegment (h_p ▸ h_closed)]; exact h_s
  refine ⟨h_f, ?_, h.roots s h_p h_f⟩
  rw [← h_later.before k h_closed (isSegment_iff.mp h_s).1]
  exact h.before h_p h_f

omit [DecidableEq Root] in
/-- Nobody but its owner can take a bond with true claims away. -/
private theorem not_burns {R : Refuter Root} {L : Ledger Root} {c f : ClaimChain Root}
    {t : Transaction Root} {bond : Nat} (h_R : R.Decides L f) (h_later : Later c f) (h_inv : c.Inv)
    (h_truthful : c.Truthful L f) (h_true : c.BondTrue L f bond) (h_t : t ≠ .release bond) :
    ¬ Burns R c t bond := by
  intro h
  cases h with
  | refuted k s h_k h_since h_marker h_s h =>
    obtain ⟨h_mem, h_b, h_p⟩ := claimOf_some h_k
    obtain ⟨h_f, h_before, h_el⟩ := read_true h_later (h_inv.over k h_mem).1
      ((h_true k h_mem h_b).2 h_since) h_p.symm h_s
    rw [h_before, h_el] at h
    exact (h_R s _ h_f).mp h rfl
  | start k p root h_k h_root h =>
    obtain ⟨h_mem, h_b, h_p⟩ := claimOf_some h_k
    exact h ((h_true k h_mem h_b).1.trans
      (h_p ▸ (h_truthful.rootBefore h_later.genesis h_root).symm))
  | settled k s x h_k h_x h_since h_s h =>
    obtain ⟨h_mem, h_b, h_p⟩ := claimOf_some h_k
    obtain ⟨h_closed, h_batch⟩ := h_inv.over k h_mem
    obtain ⟨h_f, -, h_el⟩ := read_true h_later h_closed ((h_true k h_mem h_b).2 h_since)
      h_p.symm h_s
    refine h (h_el.trans (h_truthful.elements s x h_x ?_ h_f).symm)
    rw [← h_p, h_later.hasBatch h_closed]; exact h_batch
  | released h h_free => exact h_t h

/-- A transaction that takes no bond with true claims leaves the bond and its
    claims in place. -/
private theorem safe_effect {R : Refuter Root} {L : Ledger Root} {c c' f : ClaimChain Root}
    {t : Transaction Root} {bond : Nat} (h_R : R.Decides L f) (h_later : Later c f) (h_inv : c.Inv)
    (h_truthful : c.Truthful L f) (h_true : c.BondTrue L f bond) (h_t : t ≠ .release bond)
    (h_live : bond ∈ c.bonds) (e : Effect R c t c') :
    bond ∈ c'.bonds ∧ c.marker ≤ c'.marker ∧
      ∀ k ∈ c.claims, k.bond = bond → k.since.isSome = true → c.marker ≤ k.period →
        ∃ rs, { k with rivals := rs } ∈ c'.claims := by
  cases e with
  | bond =>
    exact ⟨List.mem_cons_of_mem _ h_live, Nat.le_refl _, fun k hk _ _ _ => ⟨k.rivals, hk⟩⟩
  | put k h_bond h_marker h_batch h_closed h_open h_since h_rivals h_old =>
    refine ⟨h_live, Nat.le_refl _, fun x hx h_b h_since h_x => ?_⟩
    refine ⟨x.rivals, mem_putClaim.mpr (.inr ⟨hx, fun ⟨h₁, h₂⟩ => ?_⟩)⟩
    have h_near := h_inv.near h_batch
    have h_near' := h_inv.near (h_inv.over x hx).2
    have h_eq : x.period = k.period := by
      simp only [ringPeriods, openPeriods, Bridge.drawPeriods] at *
      omega
    have := h_old x (by rw [← h₁, ← h_eq]; exact h_inv.claimOf hx)
    rw [this] at h_since; cases h_since
  | burn b h =>
    have h_ne : bond ≠ b := by
      rintro rfl; exact not_burns h_R h_later h_inv h_truthful h_true h_t h
    exact ⟨List.mem_filter.mpr ⟨h_live, decide_eq_true h_ne⟩, Nat.le_refl _,
      fun k hk h_b _ _ => ⟨k.rivals, mem_burn.mpr ⟨hk, h_b ▸ h_ne⟩⟩⟩
  | rival k k' s h_k h_k' h_s h_since h_start h_ne =>
    refine ⟨h_live, Nat.le_refl _, fun x hx _ _ _ => ?_⟩
    by_cases h_x : x.bond = k.bond ∧ x.period = s.period
    · exact ⟨k'.bond :: x.rivals, List.mem_map.mpr ⟨x, hx, ite_eq_left h_x⟩⟩
    · exact ⟨x.rivals, List.mem_map.mpr ⟨x, hx, ite_eq_right h_x⟩⟩
  | settleClaim | settleEmpty =>
    all_goals
      refine ⟨h_live, ?_, fun k hk _ _ _ => ⟨k.rivals, hk⟩⟩
      simp only [marker, List.length_append]; omega
  | _ => exact ⟨h_live, Nat.le_refl _, fun k hk _ _ _ => ⟨k.rivals, hk⟩⟩

/-- The same along a run. -/
private theorem safe_run {R : Refuter Root} {L : Ledger Root} {f : ClaimChain Root} {bond : Nat}
    (h_R : R.Decides L f) (h_idle : L.Idle f) (ts : List (Moment × Transaction Root)) :
    ∀ {c : ClaimChain Root}, c.Inv → c.Truthful L f → Later (c.run R ts) f → Watched R c ts →
      Honest R L f bond c ts → (∀ b, (b, .release bond) ∉ ts) → bond ∈ c.bonds →
      bond ∈ (c.run R ts).bonds ∧ c.marker ≤ (c.run R ts).marker ∧
        ∀ k ∈ c.claims, k.bond = bond → k.since.isSome = true → (c.run R ts).marker ≤ k.period →
          ∃ rs, { k with rivals := rs } ∈ (c.run R ts).claims := by
  induction ts with
  | nil => exact fun _ _ _ _ _ _ h => ⟨h, Nat.le_refl _, fun k hk _ _ _ => ⟨k.rivals, hk⟩⟩
  | cons t ts ih =>
    intro c h_inv h h_later h_watch h_honest h_kept h_live
    have h₁ := next_inv R t h_inv
    have h_f : Later (c.next R t) f := (run_inv R ts h₁.2).1.trans h_later
    have h_truthful : (c.next R t).Truthful L f :=
      run_truthful h_R h_idle [t] h_inv h h_f ⟨h_watch.1, trivial⟩
    have h_one : bond ∈ (c.next R t).bonds ∧ c.marker ≤ (c.next R t).marker ∧
        ∀ k ∈ c.claims, k.bond = bond → k.since.isSome = true → c.marker ≤ k.period →
          ∃ rs, { k with rivals := rs } ∈ (c.next R t).claims := by
      unfold next at h_f ⊢
      cases h_step : c.step R t.1 t.2 with
      | none => exact ⟨h_live, Nat.le_refl _, fun k hk _ _ _ => ⟨k.rivals, hk⟩⟩
      | some c' =>
        rw [h_step] at h_f
        obtain ⟨h_b, e, -, -⟩ := step_inv h_inv h_step
        refine safe_effect (c := { c with now := t.1 }) h_R (e.later.trans h_f) (h_inv.wait h_b)
          ⟨fun p x h_x => ?_, h.elements⟩ h_honest.1 (fun h_t => ?_) h_live e
        · exact ⟨Nat.le_trans (h.roots p x h_x).1 h_b.1, (h.roots p x h_x).2⟩
        · exact h_kept t.1 (h_t ▸ List.mem_cons_self)
    obtain ⟨h₂, h₃, h₄⟩ := ih h₁.2 h_truthful h_later h_watch.2 h_honest.2
      (fun b hb => h_kept b (List.mem_cons_of_mem _ hb)) h_one.1
    refine ⟨h₂, Nat.le_trans h_one.2.1 h₃, fun k hk h_b h_since h_m => ?_⟩
    have h_m' := Nat.le_trans h₃ h_m
    obtain ⟨rs, h_rs⟩ := h_one.2.2 k hk h_b h_since (Nat.le_trans h_one.2.1 h_m')
    exact h₄ { k with rivals := rs } h_rs h_b h_since h_m

omit [DecidableEq Root] in
/-- A run and then another are one run. -/
theorem run_append [DecidableEq Root] (R : Refuter Root) (c : ClaimChain Root)
    (ts us : List (Moment × Transaction Root)) : c.run R (ts ++ us) = (c.run R ts).run R us :=
  List.foldl_append

/-- A watched run is watched to its end. -/
private theorem watched_append {R : Refuter Root} (ts us : List (Moment × Transaction Root)) :
    ∀ {c : ClaimChain Root}, Watched R c (ts ++ us) → Watched R c ts ∧ Watched R (c.run R ts) us := by
  induction ts with
  | nil => exact fun h => ⟨trivial, h⟩
  | cons t ts ih => exact fun h => ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩

/-- **An honest bond is safe.**  While every claim under a bond is true and
    its owner does not take it back, nobody can make L1 burn it, and no claim
    under it goes before its period has settled.  All that can change of a
    claim is the list of rivals shown against it. -/
@[headline "RF" "An honest claimant loses nothing"]
theorem honest_bond_safe (R : Refuter Root) (L : Ledger Root) (genesis : Root)
    (ts us : List (Moment × Transaction Root)) (bond : Nat)
    (h_R : R.Decides L ((init genesis).run R (ts ++ us)))
    (h_idle : L.Idle ((init genesis).run R (ts ++ us)))
    (h_watch : Watched R (init genesis) (ts ++ us))
    (h_live : bond ∈ ((init genesis).run R ts).bonds)
    (h_honest : Honest R L ((init genesis).run R (ts ++ us)) bond ((init genesis).run R ts) us)
    (h_kept : ∀ now, (now, .release bond) ∉ us) :
    bond ∈ ((init genesis).run R (ts ++ us)).bonds ∧
      ∀ k ∈ ((init genesis).run R ts).claims, k.bond = bond → k.since.isSome = true →
        ((init genesis).run R (ts ++ us)).marker ≤ k.period →
          ∃ rivals, { k with rivals } ∈ ((init genesis).run R (ts ++ us)).claims := by
  obtain ⟨h_w₁, h_w₂⟩ := watched_append ts us h_watch
  have h_inv := (run_inv R ts (.init genesis)).2
  have h_split := run_append R (init genesis) ts us
  have h_later : Later ((init genesis).run R ts) ((init genesis).run R (ts ++ us)) := by
    rw [h_split]; exact (run_inv R us h_inv).1
  have h_truthful := run_truthful h_R h_idle ts (.init genesis) (.init L _ genesis) h_later h_w₁
  have h := safe_run h_R h_idle us h_inv h_truthful (by rw [← h_split]; exact .refl _) h_w₂
    h_honest h_kept h_live
  rw [← h_split] at h
  exact ⟨h.1, h.2.2⟩

/-- A guard that holds. -/
private theorem bind_guard {p : Prop} [Decidable p] {β : Type} {f : Unit → Option β} (h : p) :
    (guard p >>= f) = f () := by
  unfold guard; rw [ite_eq_left h]; rfl

/-- A true claim whose time is over settles, or a rival of it can be refuted;
    seen from a later chain `f`. -/
theorem Inv.settles_or_refutes {R : Refuter Root} {L : Ledger Root} {c f : ClaimChain Root}
    (h_inv : c.Inv) (h_truthful : c.Truthful L f) (h_later : Later c f) (h_R : R.Decides L f)
    (h_open : c.closed = none) {k : Claim Root} (h_k : k ∈ c.claims) (h_next : k.period = c.marker)
    (h_true : k.IsTrue L f) {now : Moment} (h_now : c.now ≤ now)
    (h_time : k.since.any (· + standBlocks ≤ now) = true) :
    (∃ c', c.step R now (.settle (some k.bond)) = some c' ∧
      c'.settled = c.settled ++ [⟨L.rootAt f (k.period + 1), now, k.elements⟩]) ∨
    ∃ r ∈ k.rivals, r ∈ c.bonds ∧ ∃ s c', s.period = c.marker ∧
      c.step R now (.refute r s) = some c' ∧ r ∉ c'.bonds := by
  by_cases h_rivals : ∀ r ∈ k.rivals, r ∉ c.bonds
  · refine .inl ⟨{ c with now, settled := c.settled ++
      [⟨L.rootAt f (k.period + 1), now, k.elements⟩] }, ?_, rfl⟩
    have h_root : c.rootBefore c.marker = some k.start := by
      have : ∃ r, c.rootBefore c.marker = some r := by
        unfold marker
        cases h_l : c.settled.length with
        | zero => exact ⟨_, rfl⟩
        | succ n =>
          exact ⟨_, by simp only [rootBefore]; rw [List.getElem?_eq_getElem (by omega)]; rfl⟩
      obtain ⟨r, h_r⟩ := this
      rw [h_r, h_truthful.rootBefore h_later.genesis h_r, h_true.start, h_next]
    have h_end := h_true.endRoot
    rw [h_later.endRoot (h_inv.over k h_k).1] at h_end
    have h_can : ({ c with now } : ClaimChain Root).canSettle k = true := by
      unfold canSettle
      have h₁ : decide (k.period = c.marker ∧ some k.start = c.rootBefore c.marker) = true :=
        decide_eq_true ⟨h_next, h_root.symm⟩
      have h₂ : k.rivals.all (fun r => decide (r ∉ c.bonds)) = true :=
        List.all_eq_true.mpr fun r hr => decide_eq_true (h_rivals r hr)
      have h₃ : (c.endRoot k).isSome = true := by rw [h_end]; rfl
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨h₁, h_time⟩, h₂⟩, h₃⟩
    have h_find : c.claimOf k.bond c.marker = some k := h_next ▸ h_inv.claimOf h_k
    unfold step
    rw [ite_eq_left h_now]
    simp only [act]
    rw [bind_guard h_open]
    refine Option.bind_eq_some_iff.mpr ⟨k, h_find, ?_⟩
    rw [bind_guard h_can]
    exact Option.bind_eq_some_iff.mpr ⟨_, h_end, rfl⟩
  · obtain ⟨r, h_r, h_live⟩ : ∃ r ∈ k.rivals, r ∈ c.bonds := by simpa using h_rivals
    refine .inr ⟨r, h_r, h_live, ?_⟩
    obtain ⟨k', h_k', h_b, h_p, h_since, h_start, s, h_s, h_seg, h_ne⟩ :=
      (h_inv.rivals k h_k r h_r).2 h_live (Nat.le_of_eq h_next.symm)
    have h_closed := (h_inv.over k' h_k').1
    have seg {s : SegmentId} (h : s.period = k'.period) : f.isSegment s = c.isSegment s :=
      h_later.isSegment (h ▸ h_closed)
    -- The rival is false, so it can be refuted somewhere.
    have h_false : ¬ k'.IsTrue L f := fun h => h_ne <| by
      have h_seg := (seg (h_s.trans h_p.symm)).trans h_seg
      rw [h_true.roots s h_s h_seg, h.roots s (h_s.trans h_p.symm) h_seg]
    obtain ⟨s', h_p', h_seg', h_ref⟩ : ∃ s : SegmentId, s.period = k'.period ∧
        c.isSegment s = true ∧ R.refuted s (c.before k' s) (k'.element s.place) = true := by
      refine Classical.byContradiction fun h_none => h_false ?_
      refine isTrue_of_not_refuted h_R (h_start.trans (h_p ▸ h_true.start)) fun s h₁ h₂ => ?_
      rw [h_later.before k' h_closed (isSegment_iff.mp h₂).1]
      exact Bool.eq_false_iff.mpr fun h₃ => h_none ⟨s, h₁, (seg h₁).symm.trans h₂, h₃⟩
    refine ⟨s', ({ c with now } : ClaimChain Root).burn r, h_p'.trans (h_p.trans h_next), ?_,
      by simp [burn]⟩
    have h_find : c.claimOf r s'.period = some k' := by rw [h_p', ← h_b]; exact h_inv.claimOf h_k'
    unfold step
    rw [ite_eq_left h_now]
    simp only [act]
    refine Option.bind_eq_some_iff.mpr ⟨k', h_find, ?_⟩
    rw [bind_guard ⟨h_since, Nat.le_of_eq (h_p'.trans (h_p.trans h_next)).symm, h_seg', h_ref⟩]
    rfl

/-- **A true claim settles.**  Once the period before it has settled and it
    has stood its time, one transaction settles it at the true root, or one
    transaction burns the bond of a rival that was shown against it.  Rivals
    can be shown only until a day before the end of its time, and a burned one
    never comes back, so it settles when the last of them is gone. -/
@[headline "RF" "A true claim settles"]
theorem true_claim_settles (R : Refuter Root) (L : Ledger Root) (genesis : Root)
    (ts : List (Moment × Transaction Root)) (h_R : R.Decides L ((init genesis).run R ts))
    (h_idle : L.Idle ((init genesis).run R ts)) (h_watch : Watched R (init genesis) ts)
    (h_open : ((init genesis).run R ts).closed = none) (k : Claim Root)
    (h_k : k ∈ ((init genesis).run R ts).claims)
    (h_next : k.period = ((init genesis).run R ts).marker)
    (h_true : k.IsTrue L ((init genesis).run R ts)) (now : Moment)
    (h_now : ((init genesis).run R ts).now ≤ now)
    (h_time : k.since.any (· + standBlocks ≤ now) = true) :
    (∃ c, ((init genesis).run R ts).step R now (.settle (some k.bond)) = some c ∧
      c.settled = ((init genesis).run R ts).settled ++
        [⟨L.rootAt ((init genesis).run R ts) (k.period + 1), now, k.elements⟩]) ∨
    ∃ r ∈ k.rivals, r ∈ ((init genesis).run R ts).bonds ∧ ∃ s c,
      ((init genesis).run R ts).step R now (.refute r s) = some c ∧ r ∉ c.bonds :=
  have h_inv := (run_inv R ts (.init genesis)).2
  (h_inv.settles_or_refutes
    (run_truthful h_R h_idle ts (.init genesis) (.init L _ genesis) (.refl _) h_watch) (.refl _)
    h_R h_open h_k h_next h_true h_now h_time).imp_right
      fun ⟨r, h_r, h_live, s, c, _, h⟩ => ⟨r, h_r, h_live, s, c, h⟩

end ClaimChain
end FaultProof
end LegalKernel
