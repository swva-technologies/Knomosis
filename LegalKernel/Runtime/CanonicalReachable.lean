-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.FaultProof.Commit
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
  well-formed start: only a registered key, a declared policy, a
  deposit id and a withdrawal id can make a cell too wide
  (`stateCellsWellFormed_iff`), and `Authority.widthGate` refuses each.
* `canonicalBounds_of_runtimeReachable` also needs room to grow.  Map
  sizes, nonces, the budget epoch and the log index rise by a bounded
  amount per step, so they stay under their heads only for a trace that
  is short enough.  `HeadRoom p k` says `p` has room for `k` more steps.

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
      withdrawalIdFits st.action es = true := by
  have hgate := widthGate_of_runtimeStep_ok cfg es es' idx st hok
  unfold widthGate at hgate
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
  exact ⟨hgate.1.1.1, hgate.1.1.2, hgate.1.2⟩

/-! ## The cell root's widths -/

/-- The cells whose width a state can get wrong: a registered key, a
    declared policy, and the two `Nat`-keyed bridge maps.  Every other
    key is a `UInt64` and every other value has a fixed width. -/
private structure CellsFit (es : ExtendedState) : Prop where
  registry : ∀ (a : ActorId) (pk : PublicKey), es.registry[a]? = some pk → 9 + pk.size < 256 ^ 8
  policy : ∀ (a : ActorId) (p : LocalPolicy), es.localPolicies[a]? = some p →
    (LocalPolicy.encode p).length < 256 ^ 8
  consumed : ∀ (d : DepositId) r, es.bridge.consumed[d]? = some r → d < 256 ^ 32
  pending : ∀ (w : WithdrawalId) r, es.bridge.pending[w]? = some r → w < 256 ^ 32

private theorem bytes_length (b : ByteArray) :
    (Encodable.encode (T := ByteArray) b).length = 9 + b.size := by
  show (cborHeadEncode cbeTagBytes _ ++ b.data.toList).length = _
  rw [List.length_append, cborHeadEncode_length, Array.length_toList]
  rfl

/-- The size of a packed stream is its length. -/
private theorem size_mk (l : Stream) : (ByteArray.mk l.toArray).size = l.length := by
  show l.toArray.size = l.length
  simp

private theorem depositRecord_length (r : DepositRecord) :
    (Bridge.DepositRecord.encode r).length = 84 := by
  simp [Bridge.DepositRecord.encode, encodeAmount_length, nat_encode_length]

private theorem pendingWithdrawal_length (w : PendingWithdrawal) :
    (Bridge.PendingWithdrawal.encode w).length = 89 := by
  simp [Bridge.PendingWithdrawal.encode, encodeAmount_length, nat_encode_length,
    bytes_length, EthAddress.toBytes_size]

private theorem toNat_key (u : UInt64) : u.toNat < 256 ^ 32 :=
  Nat.lt_of_lt_of_le u.toNat_lt (by decide)

/-- `StateCellsWellFormed` is exactly `CellsFit`.  Strategy: forwards,
    each of the four entries enumerates a tag; backwards, a case split
    on the tag, where every other case is a fixed width. -/
private theorem stateCellsWellFormed_iff (es : ExtendedState) :
    StateCellsWellFormed es ↔ CellsFit es := by
  constructor
  · intro h
    refine ⟨fun a pk hg => ?_, fun a p hg => ?_, fun d r hg => ?_, fun w r hg => ?_⟩
    · have := (h _ (registry_tag_enumerated es a pk hg)).2
      simp only [getCellValue, hg] at this
      simpa [size_mk, bytes_length] using this
    · have := (h _ (localPolicy_tag_enumerated es a p hg)).2
      simp only [getCellValue, hg] at this
      simpa [size_mk] using this
    · exact (h _ (bridgeConsumed_tag_enumerated es d r hg)).1.1
    · exact (h _ (bridgePending_tag_enumerated es w r hg)).1.1
  · intro h t ht
    have key0 : (0 : Nat) < 256 ^ 32 := by decide
    cases t with
    | balance r a =>
      exact ⟨⟨toNat_key r, toNat_key a⟩, by
        simp [getCellValue, size_mk, encodeAmount_length]⟩
    | nonce a =>
      exact ⟨⟨toNat_key a, key0⟩, by simp [getCellValue, size_mk, nat_encode_length]⟩
    | registry a =>
      refine ⟨⟨toNat_key a, key0⟩, ?_⟩
      cases hg : es.registry[a]? with
      | none => simp [getCellValue, hg]
      | some pk =>
        have := h.registry a pk hg
        simp only [getCellValue, hg]
        simpa [size_mk, bytes_length] using this
    | localPolicy a =>
      refine ⟨⟨toNat_key a, key0⟩, ?_⟩
      cases hg : es.localPolicies[a]? with
      | none => simp [getCellValue, hg]
      | some p =>
        have := h.policy a p hg
        simp only [getCellValue, hg]
        simpa [size_mk] using this
    | bridgeConsumed d =>
      obtain ⟨r, hg⟩ : ∃ r, es.bridge.consumed[d]? = some r := by
        cases hg : es.bridge.consumed[d]? with
        | some r => exact ⟨r, rfl⟩
        | none => simp_all [stateCellTags, singletonCellTags]
      refine ⟨⟨h.consumed d r hg, key0⟩, ?_⟩
      simp only [getCellValue, hg]
      split
      · simp [size_mk, depositRecord_length]
      · simp
    | bridgePending w =>
      obtain ⟨r, hg⟩ : ∃ r, es.bridge.pending[w]? = some r := by
        cases hg : es.bridge.pending[w]? with
        | some r => exact ⟨r, rfl⟩
        | none => simp_all [stateCellTags, singletonCellTags]
      refine ⟨⟨h.pending w r hg, key0⟩, ?_⟩
      simp [getCellValue, hg, size_mk, pendingWithdrawal_length]
    | epochBudget a =>
      exact ⟨⟨toNat_key a, key0⟩, by simp [getCellValue, size_mk, nat_encode_length]⟩
    | budgetPolicy =>
      refine ⟨⟨key0, key0⟩, ?_⟩
      cases hp : es.budgetPolicy
      simp only [getCellValue, hp]
      simp [size_mk, Encodable.encode, BudgetPolicy.encode, cborHeadEncode_length]
    | bridgeNextWdId | bridgeBoldCircuitClosed | bridgeBoldTvlCap
    | bridgeBoldTotalLockedValue | bridgeAmmDisabled =>
      exact ⟨⟨key0, key0⟩, by
        simp [getCellValue, size_mk, nat_encode_length, encodeAmount_length]⟩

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
    (hb : Action.fieldsBounded action) (hw : withdrawalIdFits action es = true)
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

/-- **Every cell of a reached state fits the cell root's widths.**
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
    obtain ⟨hb, hk, hw⟩ := runtimeStep_gate cfg p.state es' p.idx st hok
    obtain ⟨_, _, _, hr, hl, hbr, _⟩ := runtimeStep_fields cfg p.state es' p.idx st hok
    have widen : (256 : Nat) ^ 8 ≤ 256 ^ 32 := by decide
    refine ⟨fun a pk hg => ?_, fun a pol hg => ?_, fun d r hg => ?_, fun w r hg => ?_⟩
    · rw [hr] at hg
      rcases registry_cases _ _ hk a pk hg with h | h
      · exact hfit.registry a pk h
      · rw [h]; decide
    · rw [hl] at hg
      rcases policy_cases _ _ _ hb a pol hg with h | h
      · exact hfit.policy a pol h
      · exact Nat.lt_of_le_of_lt (LocalPolicy.encode_size_bound pol h) (by decide)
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
    (hcf : CollisionFreeOn (stateCommitSmtPreimages q₁.state q₂.state) Runtime.hashBytes)
    (heq : commitExtendedState q₁.state = commitExtendedState q₂.state) (t : CellTag) :
    getCellValue q₁.state t = getCellValue q₂.state t :=
  commitExtendedState_determines_cells _ _
    (stateCellsWellFormed_of_runtimeReachable cfg p q₁ hgen h₁)
    (stateCellsWellFormed_of_runtimeReachable cfg p q₂ hgen h₂) hcf heq t

/-! ## Room to grow -/

/-- The number of balance entries `s` holds for resource `r`. -/
def holderCount (s : State) (r : ResourceId) : Nat := (s.balances[r]?.getD ∅).size

/-- `HeadRoom p k`: `k` more steps from `p` cannot overflow an 8-byte
    head.  Per step a balance map gains at most four entries (a swap
    writes four), the budget table two (the payer and the credited
    actor), and every other map, the nonces, the epoch and the log index
    one.  A resource's balances are framed as one byte string of
    `9 + 42 * n` bytes, so its room is measured in bytes. -/
structure HeadRoom (p : ReplayPoint) (k : Nat) : Prop where
  /-- The log index, which a withdrawal records. -/
  index : p.idx + k ≤ 256 ^ 8
  /-- The resources that hold balances. -/
  resources : p.state.base.balances.size + 4 * k < 256 ^ 8
  /-- Each resource's framed balances. -/
  holders : ∀ r, 9 + 42 * (holderCount p.state.base r + 4 * k) < 256 ^ 8
  /-- The nonce ledger's entries. -/
  nonces : p.state.nonces.next.size + k < 256 ^ 8
  /-- Each actor's next nonce. -/
  nonce : ∀ a, expectsNonce p.state a + k < 256 ^ 8
  /-- The registered keys. -/
  registry : p.state.registry.size + k < 256 ^ 8
  /-- The declared policies. -/
  policies : p.state.localPolicies.size + k < 256 ^ 8
  /-- The consumed deposits. -/
  consumed : p.state.bridge.consumed.size + k < 256 ^ 8
  /-- The pending withdrawals. -/
  pending : p.state.bridge.pending.size + k < 256 ^ 8
  /-- The budget cells. -/
  budgets : p.state.epochBudgets.size + 2 * k < 256 ^ 8
  /-- The budget epoch. -/
  epoch : ∀ ft ac ce el, p.state.budgetPolicy = .bounded ft ac ce el → ce + k < 256 ^ 8

/-- Room for a longer trace is room for a shorter one. -/
@[api] theorem HeadRoom.mono {p : ReplayPoint} {k k' : Nat} (h : HeadRoom p k)
    (hle : k' ≤ k) : HeadRoom p k' where
  index := Nat.le_trans (Nat.add_le_add_left hle _) h.index
  resources := by have := h.resources; omega
  holders := fun r => by have := h.holders r; omega
  nonces := by have := h.nonces; omega
  nonce := fun a => Nat.lt_of_le_of_lt (Nat.add_le_add_left hle _) (h.nonce a)
  registry := Nat.lt_of_le_of_lt (Nat.add_le_add_left hle _) h.registry
  policies := Nat.lt_of_le_of_lt (Nat.add_le_add_left hle _) h.policies
  consumed := by have := h.consumed; omega
  pending := by have := h.pending; omega
  budgets := by have := h.budgets; omega
  epoch := fun ft ac ce el hp => by have := h.epoch ft ac ce el hp; omega

/-! ### Balances -/

/-- `s'` has at most `n` more resources than `s`, and at most `n` more
    holders of each. -/
private def GrowsBy (n : Nat) (s s' : State) : Prop :=
  s'.balances.size ≤ s.balances.size + n ∧ ∀ r, holderCount s' r ≤ holderCount s r + n

private theorem growsBy_refl (n : Nat) (s : State) : GrowsBy n s s :=
  ⟨Nat.le_add_right _ _, fun _ => Nat.le_add_right _ _⟩

/-- One more write, one more entry. -/
private theorem growsBy_setBalance {n : Nat} {s s' : State} (r : ResourceId) (a : ActorId)
    (v : Amount) (h : GrowsBy n s s') : GrowsBy (n + 1) s (setBalance s' r a v) := by
  refine ⟨?_, fun r' => ?_⟩
  · exact Nat.le_trans TreeMap.size_insert_le (Nat.succ_le_succ h.1)
  · have h' := h.2 r'
    unfold holderCount setBalance at *
    simp only [TreeMap.getElem?_insert]
    split
    · next hc =>
      cases LawfulEqCmp.eq_of_compare hc
      simp only [Option.getD_some]
      exact Nat.le_trans TreeMap.size_insert_le (Nat.succ_le_succ h')
    · exact Nat.le_succ_of_le h'

private theorem GrowsBy.mono {n m : Nat} {s s' : State} (h : GrowsBy n s s') (hle : n ≤ m) :
    GrowsBy m s s' :=
  ⟨Nat.le_trans h.1 (Nat.add_le_add_left hle _),
    fun r => Nat.le_trans (h.2 r) (Nat.add_le_add_left hle _)⟩

/-- `a` holds an entry for `r`. -/
private def Holds (s : State) (r : ResourceId) (a : ActorId) : Prop :=
  ∃ bm, s.balances[r]? = some bm ∧ a ∈ bm

/-- Rewriting a held entry adds none, and drops no holder. -/
private theorem holds_setBalance {s : State} {r : ResourceId} {a : ActorId} (v : Amount)
    (h : Holds s r a) :
    GrowsBy 0 s (setBalance s r a v) ∧
      ∀ a', Holds s r a' → Holds (setBalance s r a v) r a' := by
  obtain ⟨bm, hbm, ha⟩ := h
  have hr : r ∈ s.balances := by
    rw [TreeMap.mem_iff_isSome_getElem?, hbm]; rfl
  refine ⟨⟨?_, fun r' => ?_⟩, fun a' h' => ?_⟩
  · unfold setBalance
    simp [TreeMap.size_insert, hr]
  · unfold holderCount setBalance
    simp only [TreeMap.getElem?_insert]
    split
    · next hc =>
      cases LawfulEqCmp.eq_of_compare hc
      simp [hbm, TreeMap.size_insert, ha]
    · exact Nat.le_refl _
  · obtain ⟨bm', hbm', ha'⟩ := h'
    rw [hbm] at hbm'
    cases hbm'
    refine ⟨bm.insert a v, ?_, ?_⟩
    · unfold setBalance
      simp [hbm]
    · exact TreeMap.mem_insert.mpr (.inr ha')

/-- Crediting actors that already hold the resource adds no entry.
    Strategy: induction on the recipients, carrying that the rest still
    hold it. -/
private theorem growsBy_bulk (r : ResourceId) (credit : State → ActorId × Amount → Amount) :
    ∀ (xs : List (ActorId × Amount)) (s : State), (∀ kv ∈ xs, Holds s r kv.1) →
      GrowsBy 0 s (xs.foldl (fun s' kv => setBalance s' r kv.1 (credit s' kv)) s) := by
  intro xs
  induction xs with
  | nil => intro s _; exact growsBy_refl 0 s
  | cons kv rest ih =>
    intro s h
    obtain ⟨hg, hkeep⟩ := holds_setBalance (credit s kv) (h kv List.mem_cons_self)
    have ht := ih _ (fun kv' hm => hkeep _ (h kv' (List.mem_cons_of_mem _ hm)))
    exact ⟨Nat.le_trans ht.1 hg.1, fun r' => Nat.le_trans (ht.2 r') (hg.2 r')⟩

/-- Every bulk recipient already holds the resource. -/
private theorem bulkRecipients_holds (s : State) (r : ResourceId) (excluded : ActorId) :
    ∀ kv ∈ Laws.bulkRecipients s r excluded, Holds s r kv.1 := by
  intro kv hkv
  have hm := TreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_filter.mp hkv).1
  cases hbm : s.balances[r]? with
  | none => rw [hbm] at hm; simp at hm
  | some bm =>
    rw [hbm] at hm
    exact ⟨bm, hbm, TreeMap.mem_iff_isSome_getElem?.mpr
      (by rw [show bm[kv.1]? = some kv.2 from hm]; rfl)⟩

/-- A law writes at most four new balance entries.  Strategy: count the
    `setBalance` writes; the bulk laws rewrite entries that exist. -/
private theorem growsBy_step_impl (s : State) (action : Action) (signer : ActorId) :
    GrowsBy 4 s (step_impl s (Action.toTransition action signer)) := by
  unfold step_impl
  split
  · have w0 := growsBy_refl 0 s
    cases action with
    | freezeResource _ | replaceKey _ _ | dispute _ | disputeWithdraw _ | verdict _
    | rollback _ | registerIdentity _ _ | declareLocalPolicy _ | revokeLocalPolicy
    | faultProofChallenge _ | faultProofResolution _ _ => exact growsBy_refl 4 s
    | mint _ _ _ | reward _ _ _ | deposit _ _ _ _ | burn _ _ _ | withdraw _ _ _ _ =>
      exact (growsBy_setBalance _ _ _ w0).mono (by decide)
    | transfer _ _ _ _ | topUpActionBudget _ _ _ _ | topUpActionBudgetFor _ _ _ _ _
    | claimBudgetRefund _ _ _ _ | reclaimAmmReserves _ _ _ _ =>
      exact (growsBy_setBalance _ _ _ (growsBy_setBalance _ _ _ w0)).mono (by decide)
    | depositWithFee _ _ _ _ _ _ _ _ =>
      exact (growsBy_setBalance _ _ _ (growsBy_setBalance _ _ _
        (growsBy_setBalance _ _ _ w0))).mono (by decide)
    | reserveSwap _ _ _ _ _ _ =>
      exact growsBy_setBalance _ _ _ (growsBy_setBalance _ _ _
        (growsBy_setBalance _ _ _ (growsBy_setBalance _ _ _ w0)))
    | distributeOthers r excluded amount =>
      exact (growsBy_bulk r (fun s' kv => getBalance s' r kv.1 + amount) _ s
        (bulkRecipients_holds s r excluded)).mono (by decide)
    | proportionalDilute r excluded total =>
      exact (growsBy_bulk r (fun s' kv => getBalance s' r kv.1
          + total * kv.2 / sumOthers s r excluded) _ s
        (bulkRecipients_holds s r excluded)).mono (by decide)
  · exact growsBy_refl 4 s

/-- A resource's framed balances take `9 + 42 * n` bytes. -/
private theorem balanceMap_size (bm : BalanceMap) :
    (BalanceMap.encodeAsBytes bm).size = 9 + 42 * bm.size := by
  have body : ∀ l : List (Nat × AmountValue),
      (l.foldr (fun p acc => Encodable.encode p.1 ++ Encodable.encode p.2 ++ acc) []).length
        = 42 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih =>
      have h₂ : (Encodable.encode p.2).length = 33 := encodeAmount_length p.2.val
      simp only [List.foldr_cons, List.length_append, ih, h₂, nat_encode_length,
        List.length_cons]
      omega
  unfold BalanceMap.encodeAsBytes BalanceMap.encode encodeSortedPairs
  rw [size_mk, List.length_append, cborHeadEncode_length, body, List.length_map,
    TreeMap.length_toList]

/-! ### Budgets -/

/-- A budget table of at most `n` cells, none ahead of the 8-byte head. -/
private def SeenFit (n : Nat) (ebs : EpochBudgetState) : Prop :=
  ebs.size ≤ n ∧ ∀ (a : ActorId) (b : ActorBudget), ebs[a]? = some b → b.lastSeenEpoch < 256 ^ 8

private theorem seenFit_normalise {n : Nat} {ebs : EpochBudgetState} (h : SeenFit n ebs)
    (a : ActorId) (now ft : Nat) (hnow : now < 256 ^ 8) :
    ((ebs[a]?.getD ActorBudget.empty).normalise now ft).lastSeenEpoch < 256 ^ 8 := by
  rw [ActorBudget.normalise_lastSeenEpoch_eq_max]
  refine Nat.max_lt.mpr ⟨?_, hnow⟩
  cases hc : ebs[a]? with
  | none => decide
  | some b => exact h.2 a b hc

private theorem seenFit_insert {n : Nat} {ebs : EpochBudgetState} (h : SeenFit n ebs)
    (a : ActorId) (b : ActorBudget) (hb : b.lastSeenEpoch < 256 ^ 8) :
    SeenFit (n + 1) (ebs.insert a b) := by
  refine ⟨Nat.le_trans TreeMap.size_insert_le (Nat.succ_le_succ h.1), fun a' b' hg => ?_⟩
  rcases get_insert_cases _ _ _ _ _ hg with ⟨_, rfl⟩ | h'
  · exact hb
  · exact h.2 a' b' h'

private theorem seenFit_consume {n : Nat} {ebs ebs' : EpochBudgetState} (h : SeenFit n ebs)
    (a : ActorId) (now ft cost : Nat) (hnow : now < 256 ^ 8)
    (hc : ebs.consume a now ft cost = some ebs') : SeenFit (n + 1) ebs' := by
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

private theorem seenFit_grant {n : Nat} {ebs : EpochBudgetState} (h : SeenFit n ebs)
    (signer : ActorId) (action : Action) (now ft : Nat) (hnow : now < 256 ^ 8) :
    SeenFit (n + 1) (budgetGrant signer action ft now ebs) := by
  cases action <;> first
    | exact ⟨Nat.le_succ_of_le h.1, h.2⟩
    | exact seenFit_insert h _ _ (seenFit_normalise h _ now ft hnow)

/-- A step adds at most two budget cells: the payer's and the credited
    actor's.  Strategy: the budgeted apply is a consume, unless the
    signer is the bridge, followed by at most one grant. -/
private theorem runtimeStep_seenFit (cfg : RuntimeConfig) (es es' : ExtendedState)
    (idx : Nat) (st : SignedAction) (ft ac ce el n : Nat)
    (hpol : (es.withAdvancedEpoch idx).budgetPolicy = .bounded ft ac ce el)
    (hce : ce < 256 ^ 8) (h : SeenFit n es.epochBudgets)
    (hok : runtimeStep cfg es idx st = .ok es') : SeenFit (n + 2) es'.epochBudgets := by
  have mono : ∀ {ebs}, SeenFit (n + 1) ebs → SeenFit (n + 2) ebs :=
    fun h => ⟨Nat.le_succ_of_le h.1, h.2⟩
  rw [runtimeStep_ok_eq cfg es es' idx st hok]
  unfold stepFunction productionApplyBudget
  rw [hpol]
  dsimp only
  split
  · exact mono (seenFit_grant h _ _ _ _ hce)
  · split
    · have : (productionApply (es.withAdvancedEpoch idx) st idx).epochBudgets
          = es.epochBudgets := by
        unfold productionApply
        exact kernelOnlyApply_epochBudgets _ st
      rw [this]
      exact ⟨Nat.le_add_right_of_le h.1, h.2⟩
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

/-- A registry write adds at most one key. -/
private theorem registry_size_le (kr : KeyRegistry) (action : Action) :
    (applyActionToRegistry kr action).size ≤ kr.size + 1 := by
  cases action <;> first
    | exact Nat.le_succ _
    | exact TreeMap.size_insert_le

/-- A local-policy write adds at most one policy. -/
private theorem policies_size_le (lp : LocalPolicies) (signer : ActorId) (action : Action) :
    (applyActionToLocalPolicies lp signer action).size ≤ lp.size + 1 := by
  cases action <;> first
    | exact Nat.le_succ _
    | exact TreeMap.size_insert_le
    | exact Nat.le_succ_of_le TreeMap.size_erase_le

/-- A bridge write adds at most one record to each map and leaves the
    two value caps alone. -/
private theorem bridge_grows (bs : BridgeState) (action : Action) (idx : Nat) :
    (applyActionToBridgeState bs action idx).consumed.size ≤ bs.consumed.size + 1 ∧
    (applyActionToBridgeState bs action idx).pending.size ≤ bs.pending.size + 1 ∧
    (applyActionToBridgeState bs action idx).boldTvlCap = bs.boldTvlCap ∧
    (applyActionToBridgeState bs action idx).boldTotalLockedValue
      = bs.boldTotalLockedValue := by
  cases action <;> first
    | exact ⟨Nat.le_succ _, Nat.le_succ _, rfl, rfl⟩
    | exact ⟨TreeMap.size_insert_le, Nat.le_succ _, rfl, rfl⟩
    | exact ⟨Nat.le_succ _, TreeMap.size_insert_le, rfl, rfl⟩

/-- A budget table read by membership. -/
private theorem seenFit_of_canonical {es : ExtendedState} (hc : ExtendedState.CanonicalBounds es) :
    SeenFit es.epochBudgets.size es.epochBudgets :=
  ⟨Nat.le_refl _, fun a b hg =>
    (hc.eb_val (a, b) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr hg)).1⟩

/-- One step uses up one unit of head room. -/
private theorem headRoom_step (cfg : RuntimeConfig) (p : ReplayPoint) (es' : ExtendedState)
    (st : SignedAction) (k : Nat) (hc : ExtendedState.CanonicalBounds p.state) (hroom : HeadRoom p (k + 1))
    (hok : runtimeStep cfg p.state p.idx st = .ok es') : HeadRoom ⟨p.idx + 1, es'⟩ k := by
  obtain ⟨hbase, hnon, hnext, hr, hl, hbr, hbp⟩ := runtimeStep_fields cfg _ es' _ st hok
  obtain ⟨hres, hhold⟩ := growsBy_step_impl p.state.base st.action st.signer
  obtain ⟨hcons, hpend, _, _⟩ := bridge_grows p.state.bridge st.action p.idx
  obtain ⟨ft, ac, ce, ce', el, hpol, hpol', hce⟩ := withAdvancedEpoch_policy p.state p.idx
  have hep := hroom.epoch ft ac ce el hpol
  have hseen := runtimeStep_seenFit cfg _ es' _ st ft ac ce' el _ hpol' (by omega)
    (seenFit_of_canonical hc) hok
  have h₁ := hroom.index
  have h₂ := hroom.resources
  have h₃ := hroom.nonces
  have h₄ := hroom.registry
  have h₅ := hroom.policies
  have h₆ := hroom.consumed
  have h₇ := hroom.pending
  have h₈ := hroom.budgets
  have hns : es'.nonces.next.size ≤ p.state.nonces.next.size + 1 := by
    rw [hnext]; exact TreeMap.size_insert_le
  have hrs := registry_size_le p.state.registry st.action
  have hls := policies_size_le p.state.localPolicies st.signer st.action
  have hbs := hseen.1
  refine ⟨?_, ?_, fun r => ?_, ?_, fun a => ?_, ?_, ?_, ?_, ?_, ?_, fun ft₂ ac₂ ce₂ el₂ h => ?_⟩
  · show p.idx + 1 + k ≤ _; omega
  · show es'.base.balances.size + _ < _; rw [hbase]; omega
  · show 9 + 42 * (holderCount es'.base r + 4 * k) < _
    have h₉ := hroom.holders r
    have := hhold r
    rw [hbase]; omega
  · show es'.nonces.next.size + k < _; omega
  · refine Nat.lt_of_le_of_lt (Nat.add_le_add_right (hnon a) k) ?_
    rw [Nat.add_assoc, Nat.add_comm 1 k]
    exact hroom.nonce a
  · exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (hr ▸ hrs) k) (by omega)
  · exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (hl ▸ hls) k) (by omega)
  · show es'.bridge.consumed.size + k < _; rw [hbr]; omega
  · show es'.bridge.pending.size + k < _; rw [hbr]; omega
  · show es'.epochBudgets.size + 2 * k < _; omega
  · change es'.budgetPolicy = _ at h
    rw [hbp, hpol'] at h
    cases h
    omega

/-- One step from a canonical state with room for it reaches a canonical
    state.  Strategy: the sizes, nonces and epoch come from the room the
    post-state still has (`headRoom_step`); each remaining entry is an
    old one or one the width gate checked; balances by
    `balancesBounded_of_runtimeReachable`. -/
private theorem canonicalBounds_step (cfg : RuntimeConfig) (p : ReplayPoint)
    (es' : ExtendedState) (st : SignedAction) (k : Nat) (hc : ExtendedState.CanonicalBounds p.state)
    (hroom : HeadRoom p (k + 1)) (hok : runtimeStep cfg p.state p.idx st = .ok es') :
    ExtendedState.CanonicalBounds es' := by
  have hroom' := headRoom_step cfg p es' st k hc hroom hok
  obtain ⟨hb, hk, hw⟩ := runtimeStep_gate cfg _ es' _ st hok
  obtain ⟨_, _, _, hr, hl, hbr, hbp⟩ := runtimeStep_fields cfg _ es' _ st hok
  obtain ⟨_, _, htvl, hlock⟩ := bridge_grows p.state.bridge st.action p.idx
  obtain ⟨ft, ac, ce, ce', el, hpol, hpol', hce⟩ := withAdvancedEpoch_policy p.state p.idx
  have hbp₀ := hc.bp_val ft ac ce el hpol
  have hep := hroom.epoch ft ac ce el hpol
  have hce' : ce' < 256 ^ 8 := by omega
  have hseen := runtimeStep_seenFit cfg _ es' _ st ft ac ce' el _ hpol' hce'
    (seenFit_of_canonical hc) hok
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
  have hsize : ∀ q ∈ es'.base.balances.toList, holderCount es'.base q.1 = q.2.size := by
    intro q hq
    have hg := TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
    unfold holderCount
    rw [hg]; rfl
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
    base_outer_len := by
      have := hroom'.resources; rw [TreeMap.length_toList]; dsimp only at this; omega
    base_inner_len := fun q hq => by
      have := hroom'.holders q.1
      dsimp only at this
      rw [hsize q hq] at this
      rw [TreeMap.length_toList]; omega
    base_amt := canonicalBounds_base_amt_of_balancesBounded es' hbal
    base_inner_size := fun q hq => by
      have := hroom'.holders q.1
      dsimp only at this
      rw [hsize q hq] at this
      rw [balanceMap_size]; omega
    nonces_len := by
      have := hroom'.nonces; rw [TreeMap.length_toList]; dsimp only at this; omega
    nonces_val := fun q hq => by
      have := hroom'.nonce q.1
      have hg := TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
      unfold expectsNonce at this
      dsimp only at this
      rw [hg, Option.getD_some] at this
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ k) this
    registry_len := by
      have := hroom'.registry; rw [TreeMap.length_toList]; dsimp only at this; omega
    registry_size := fun q hq => by
      have hg := TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
      rw [hr] at hg
      rcases registry_cases _ _ hk q.1 q.2 hg with h | h
      · exact hc.registry_size q (TreeMap.mem_toList_iff_getElem?_eq_some.mpr h)
      · rw [h]; decide
    lp_len := by
      have := hroom'.policies; rw [TreeMap.length_toList]; dsimp only at this; omega
    lp_size := fun q hq => by
      unfold LocalPolicy.encodeAsBytes
      rw [size_mk]
      exact Nat.lt_of_le_of_lt (LocalPolicy.encode_size_bound q.2 (hpols q hq)) (by decide)
    lp_pol := hpols
    bs_cons_len := by
      have := hroom'.consumed; rw [TreeMap.length_toList]; dsimp only at this; omega
    bs_cons_id := fun q hq => (hcons q hq).1
    bs_cons_size := fun q _ => by
      unfold Bridge.DepositRecord.encodeAsBytes
      rw [size_mk, depositRecord_length]; decide
    bs_cons_rec := fun q hq => ⟨q.2.resource.toNat_lt, (hcons q hq).2⟩
    bs_pend_len := by
      have := hroom'.pending; rw [TreeMap.length_toList]; dsimp only at this; omega
    bs_pend_id := fun q hq => (hpend q hq).1
    bs_pend_size := fun q _ => by
      unfold Bridge.PendingWithdrawal.encodeAsBytes
      rw [size_mk, pendingWithdrawal_length]; decide
    bs_pend_wd := fun q hq => ⟨q.2.resource.toNat_lt, (hpend q hq).2⟩
    bs_nxt := runtimeStep_nextWdId_fits cfg _ es' _ st hc.bs_nxt hok
    bs_tvlCap := by rw [hbr, htvl]; exact hc.bs_tvlCap
    bs_totalLocked := by rw [hbr, hlock]; exact hc.bs_totalLocked
    eb_len := by
      have := hroom'.budgets; rw [TreeMap.length_toList]; dsimp only at this; omega
    eb_val := fun q hq => by
      have hg := TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
      exact ⟨hseen.2 q.1 q.2 hg, hfit q.1 q.2 hg⟩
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

/-- **Every sub-state encoding of a reached state fits its heads.**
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
      (headRoom_step cfg p es' st _ hgen hroom₁ hok)

end Runtime
end LegalKernel
