-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Bridge.RuntimeAccounting
import LegalKernel.Bridge.PolicyTables
import LegalKernel.FaultProof.SlotVerifier
import LegalKernel.Meta.Attributes

/-!
LegalKernel.Runtime.L1Deposits — deposits enter the ledger from L1's own
record, with no signature (remediation plan AD.3, Genesis Plan §7.4).

The bridge keeps a record of the deposits it accepted, and a deposit's id
is its place in it.  The action list names a deposit by that id alone, so
whoever posts the list has no say in what is credited, to whom, or whether
it is.

The bridge refuses at deposit time what the ledger would refuse
(`BridgeAccepts`), which is why nothing has to be reclaimed later.
-/

namespace LegalKernel.Runtime

open LegalKernel.Authority LegalKernel.Bridge LegalKernel.Encoding LegalKernel.FaultProof
  LegalKernel.Laws

/-- A deposit as the bridge records it. -/
structure L1Deposit where
  /-- The depositor's account number, from the L1 inbox's address book. -/
  recipient : ActorId
  /-- What was deposited. -/
  resource : ResourceId
  /-- What the depositor gets. -/
  userAmount : Amount
  /-- What buys action budget; zero for a plain deposit. -/
  poolAmount : Amount
  /-- The part of `poolAmount` that goes to the swap pool. -/
  seedAmount : Amount

namespace L1Deposit

/-- The ledger's entry for the deposit: all of it, under its resource. -/
def entry (d : L1Deposit) : DepositRecord := ⟨d.resource, d.userAmount + d.poolAmount⟩

/-- The budget it buys. -/
def units (d : L1Deposit) : Nat := (d.poolAmount - d.seedAmount) / weiPerBudgetUnit

/-- The action that credits it. -/
def action (d : L1Deposit) (id : DepositId) : Action :=
  if d.poolAmount = 0 then .deposit d.resource d.recipient d.userAmount id
  else .depositWithFee d.recipient d.userAmount d.poolAmount id d.seedAmount

/-- The credit as the ledger runs it: the bridge's, and unsigned. -/
def ledgerAction (d : L1Deposit) (id : DepositId) : LedgerAction :=
  ⟨d.action id, bridgeActor, .queued⟩

end L1Deposit

/-- How much of resource `r` was ever deposited. -/
def depositedOnL1 (record : List L1Deposit) (r : ResourceId) : Nat :=
  (record.map fun d => d.entry.amountAt r).sum

/-- What the bridge's checks at deposit time make true of its record. -/
structure BridgeAccepts (bridged : List ResourceId) (record : List L1Deposit) : Prop where
  /-- It takes bridged assets only. -/
  bridged : ∀ d ∈ record, d.resource ∈ bridged
  /-- Ids fit eight bytes. -/
  ids : record.length ≤ 2 ^ 64
  /-- Budget is bought with ETH, and the swap pool's part is a part. -/
  fee : ∀ d ∈ record, d.poolAmount ≠ 0 → d.resource = 0 ∧ d.seedAmount ≤ d.poolAmount
  /-- The sum of all deposits of a resource fits an amount. -/
  bounded : ∀ r, depositedOnL1 record r < maxAmount

/-- One entry of the action list. -/
inductive ListEntry where
  /-- Slots of a posting or of a relayed batch, and its rates. -/
  | posted (rates : SlotRates) (slots : List Stream)
  /-- An action from the queue, under its caller's account. -/
  | queued (account : ActorId) (action : Action)
  /-- The deposit with this id. -/
  | deposit (id : DepositId)
  deriving DecidableEq

/-- The id a deposit entry names. -/
def ListEntry.depositId? : ListEntry → Option DepositId
  | .deposit id => some id
  | _ => none

/-- Is it a slot of the turn's holder? -/
def ListEntry.byHolder : ListEntry → Bool
  | .posted rates _ => !rates.relayed
  | _ => false

/-- What an entry does to the ledger.  A deposit the bridge has no record
    of does nothing. -/
def ListEntry.run (cfg : RuntimeConfig) (record : List L1Deposit) (es : ExtendedState)
    (idx : Nat) : ListEntry → ExtendedState
  | .posted rates slots => slotStep cfg es idx rates slots
  | .queued account action => runOrSkip cfg es idx ⟨action, account, .queued⟩
  | .deposit id => match record[id]? with
    | some d => runOrSkip cfg es idx (d.ledgerAction id)
    | none => es

/-- The action an entry holds, if any. -/
def ListEntry.action? (record : List L1Deposit) (es : ExtendedState) :
    ListEntry → Option LedgerAction
  | .posted rates slots => (headResult postedCodec slots).map (·.toLedger es rates)
  | .queued account action => some ⟨action, account, .queued⟩
  | .deposit id => record[id]?.map (·.ledgerAction id)

/-- What an entry does is what its action does. -/
theorem ListEntry.run_eq_action (cfg : RuntimeConfig) (record : List L1Deposit) (es : ExtendedState)
    (idx : Nat) (e : ListEntry) :
    e.run cfg record es idx = ((e.action? record es).map (runOrSkip cfg es idx)).getD es := by
  cases e with
  | posted rates slots =>
    simp only [ListEntry.run, slotStep, ListEntry.action?]
    cases headResult postedCodec slots <;> rfl
  | queued => rfl
  | deposit id =>
    simp only [ListEntry.run, ListEntry.action?]
    cases record[id]? <;> rfl

/-- The ledger after a list of entries, each with its position. -/
def runList (cfg : RuntimeConfig) (record : List L1Deposit) (genesis : ExtendedState)
    (list : List (Nat × ListEntry)) : ExtendedState :=
  list.foldl (fun es e => e.2.run cfg record es e.1) genesis

/-- What the deployment fixes so that only L1 can speak for the bridge. -/
structure DepositsFromL1 (cfg : RuntimeConfig) (T : PolicyTable) (bridged : List ResourceId)
    (genesis : ExtendedState) : Prop where
  /-- The policy is the table. -/
  policy : cfg.policy = T.toPolicy
  /-- Nothing but the bridge makes or destroys a bridged asset. -/
  backed : BridgeBackedPolicy bridged T
  /-- The table lets the bridge credit deposits. -/
  credits : ∀ d : L1Deposit, d.resource ∈ bridged → ∀ id,
    cfg.policy.authorized bridgeActor (d.action id)
  /-- Nobody else may set the bridge's key. -/
  keyless : ∀ signer pk, signer ≠ bridgeActor →
    ¬ cfg.policy.authorized signer (.replaceKey bridgeActor pk)
  /-- The books agree at genesis. -/
  books : BridgeGenesisOk bridged genesis
  /-- Nothing was credited yet. -/
  fresh : genesis.bridge.consumed = ∅
  /-- The bridge has no key. -/
  noKey : genesis.registry[bridgeActor]? = none
  /-- The bridge has no policy of its own. -/
  noPolicy : genesis.localPolicies[bridgeActor]? = none

/-- The binary's table is such a policy: it lets the bridge credit deposits,
    and an account's key is nobody else's to set. -/
@[api] theorem depositsFromL1_binaryTable {cfg : RuntimeConfig} {genesis : ExtendedState}
    (h_policy : cfg.policy = binaryTable.toPolicy)
    (h_books : BridgeGenesisOk bridgedResources genesis)
    (h_fresh : genesis.bridge.consumed = ∅)
    (h_key : genesis.registry[bridgeActor]? = none)
    (h_local : genesis.localPolicies[bridgeActor]? = none) :
    DepositsFromL1 cfg binaryTable bridgedResources genesis where
  policy := h_policy
  backed := binaryTable_bridgeBacked
  credits d _ id := by
    rw [h_policy]
    show binaryTable.permits bridgeActor (d.action id) = true
    unfold L1Deposit.action
    split <;> rfl
  keyless signer pk h_other h := by
    rw [h_policy, binaryTable_authorized_iff] at h
    have := h.2.2.2.1
    simp only [Action.principal?, Option.all_some, beq_iff_eq] at this
    exact h_other this.symm
  books := h_books
  fresh := h_fresh
  noKey := h_key
  noPolicy := h_local

/-! ## One step -/

/-- What the bridge ledger, the keys and the local policies are after an
    accepted step. -/
private theorem runtimeStep_fields {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es') :
    es'.bridge = applyActionToBridgeState es.bridge st.action idx ∧
    es'.registry = applyActionToRegistry es.registry st.action ∧
    es'.localPolicies = applyActionToLocalPolicies es.localPolicies st.signer st.action := by
  obtain ⟨h, happ⟩ := (runtimeStep_ok_iff ..).mp hok
  have h_eq := apply_bridge_admissible_with_budget_eq_with_budgets happ
  refine ⟨?_, ?_, ?_⟩ <;> rw [h_eq]
  · rfl
  · obtain ⟨action, signer, ⟨nonce, sig⟩ | _⟩ := st <;> rfl
  · obtain ⟨action, signer, ⟨nonce, sig⟩ | _⟩ := st <;> rfl

/-- What credit `id` adds to resource `r`. -/
private def creditAt (record : List L1Deposit) (r : ResourceId) (id : DepositId) : Nat :=
  match record[id]? with
  | some d => d.entry.amountAt r
  | none => 0

/-- What holds of the ledger once the deposits `done` had their turn. -/
private structure Credited (bridged : List ResourceId) (record : List L1Deposit)
    (done : List DepositId) (es : ExtendedState) : Prop where
  books : BridgeGenesisOk bridged es
  noKey : es.registry[bridgeActor]? = none
  noPolicy : es.localPolicies[bridgeActor]? = none
  total : ∀ r, totalDeposited es r ≤ (done.map (creditAt record r)).sum
  consumed : ∀ id e, es.bridge.consumed[id]? = some e →
    id ∈ done ∧ record[id]?.map L1Deposit.entry = some e

/-- Books stay in agreement over one accepted step. -/
private theorem books_step {cfg : RuntimeConfig} {T : PolicyTable} {bridged : List ResourceId}
    (h_policy : cfg.policy = T.toPolicy) (h_backed : BridgeBackedPolicy bridged T)
    {es es' : ExtendedState} {idx : Nat} {st : LedgerAction}
    (hok : runtimeStep cfg es idx st = .ok es') (h : BridgeGenesisOk bridged es) :
    BridgeGenesisOk bridged es' :=
  chain_conserves cfg bridged T h_policy h_backed ⟨idx, es⟩ ⟨idx + 1, es'⟩
    (.step idx st es' (Nat.le_refl _) hok (.refl _)) h

/-- An action of anybody but the bridge credits no deposit and leaves the
    bridge without a key. -/
private theorem credited_other {cfg : RuntimeConfig} {T : PolicyTable}
    {bridged : List ResourceId} {genesis : ExtendedState}
    (hd : DepositsFromL1 cfg T bridged genesis) {record : List L1Deposit}
    {done : List DepositId} {es : ExtendedState} (h : Credited bridged record done es)
    (idx : Nat) (st : LedgerAction) (h_signer : st.signer ≠ bridgeActor) :
    Credited bridged record done (runOrSkip cfg es idx st) := by
  unfold runOrSkip
  split
  case h_2 => exact h
  case h_1 es' hok =>
    obtain ⟨h_bridge, h_reg, h_pol⟩ := runtimeStep_fields hok
    obtain ⟨h_adm, _⟩ := (runtimeStep_ok_iff ..).mp hok
    have h_only : Action.isBridgeOnly st.action = false := by
      cases h_b : Action.isBridgeOnly st.action with
      | false => rfl
      | true => exact absurd (h_adm.2.2.2.2.1 h_b) h_signer
    have h_auth := h_adm.1.1
    have h_consumed : es'.bridge.consumed = es.bridge.consumed := by
      rw [h_bridge]
      cases h_a : st.action <;> rw [h_a] at h_only <;>
        first | rfl | simp [Action.isBridgeOnly] at h_only
    refine ⟨books_step hd.policy hd.backed hok h.books, ?_, ?_, fun r => ?_, fun id e => ?_⟩
    · rw [h_reg]
      cases h_a : st.action <;> rw [h_a] at h_only h_auth <;>
        first | exact h.noKey | simp [Action.isBridgeOnly] at h_only | skip
      next actor pk =>
        have h_ne : actor ≠ bridgeActor := fun h_eq => hd.keyless st.signer pk h_signer (h_eq ▸ h_auth)
        simp only [applyActionToRegistry]
        rw [Std.TreeMap.getElem?_insert]
        simp only [Std.compare_eq_iff_eq, h_ne, if_false]
        exact h.noKey
    · rw [h_pol]
      cases h_a : st.action <;>
        simp only [applyActionToLocalPolicies, LocalPolicies.declare, LocalPolicies.revoke,
          Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase, Std.compare_eq_iff_eq,
          h_signer, if_false, h.noPolicy]
    · have := h.total r
      unfold totalDeposited at this ⊢; rwa [h_consumed]
    · rw [h_consumed]; exact h.consumed id e

/-- A signed action of the bridge itself is refused: the bridge has no key. -/
private theorem credited_signed {cfg : RuntimeConfig} {T : PolicyTable}
    {bridged : List ResourceId} {genesis : ExtendedState}
    (hd : DepositsFromL1 cfg T bridged genesis) {record : List L1Deposit}
    {done : List DepositId} {es : ExtendedState} (h : Credited bridged record done es)
    (idx : Nat) (st : SignedAction) (terms : Terms) :
    Credited bridged record done (runOrSkip cfg es idx (st.toLedger terms)) := by
  by_cases h_signer : st.signer = bridgeActor
  · unfold runOrSkip
    split
    case h_2 => exact h
    case h_1 es' hok =>
      obtain ⟨h_adm, _⟩ := (runtimeStep_ok_iff ..).mp hok
      obtain ⟨_, pk, h_pk, _⟩ := h_adm.1.2.1
      rw [show (st.toLedger terms).signer = bridgeActor from h_signer, h.noKey] at h_pk
      cases h_pk
  · exact credited_other hd h idx _ h_signer

/-- A deposit's action, seen by the bridge ledger. -/
private theorem deposit_bridge (d : L1Deposit) (id : DepositId) (b : BridgeState) (idx : Nat)
    (h_fee : d.poolAmount ≠ 0 → d.resource = 0) :
    applyActionToBridgeState b (d.action id) idx = b.markConsumed id d.entry := by
  unfold L1Deposit.action L1Deposit.entry
  split
  · next h => simp [applyActionToBridgeState, h]
  · next h => simp [applyActionToBridgeState, h_fee h]

/-- A recorded deposit that is credited is credited as recorded. -/
private theorem credited_deposit {cfg : RuntimeConfig} {T : PolicyTable}
    {bridged : List ResourceId} {genesis : ExtendedState}
    (hd : DepositsFromL1 cfg T bridged genesis) {record : List L1Deposit}
    (h_acc : BridgeAccepts bridged record)
    {done : List DepositId} {es : ExtendedState} (h : Credited bridged record done es)
    (idx : Nat) {id : DepositId} {d : L1Deposit} (h_rec : record[id]? = some d) :
    Credited bridged record (id :: done) (runOrSkip cfg es idx (d.ledgerAction id)) := by
  have h_mem := List.mem_of_getElem? h_rec
  unfold runOrSkip
  split
  case h_2 =>
    exact ⟨h.books, h.noKey, h.noPolicy,
      fun r => Nat.le_trans (h.total r) (by simp),
      fun id' e he => ⟨List.mem_cons_of_mem _ (h.consumed id' e he).1, (h.consumed id' e he).2⟩⟩
  case h_1 es' hok =>
    obtain ⟨h_bridge, h_reg, h_pol⟩ := runtimeStep_fields hok
    have h_new : es.bridge.consumed.contains id = false := by
      obtain ⟨⟨_, h6, h6b, _⟩, _⟩ := (runtimeStep_ok_iff ..).mp hok
      by_cases h_pool : d.poolAmount = 0
      · exact h6 d.resource d.recipient d.userAmount id (if_pos h_pool)
      · exact h6b d.recipient d.userAmount d.poolAmount id d.seedAmount (if_neg h_pool)
    rw [show (d.ledgerAction id).action = d.action id from rfl,
      deposit_bridge d id _ _ fun hp => (h_acc.fee d h_mem hp).1] at h_bridge
    refine ⟨books_step hd.policy hd.backed hok h.books, ?_, ?_, fun r => ?_, fun id' e => ?_⟩
    · rw [h_reg]
      simp only [L1Deposit.ledgerAction, L1Deposit.action]
      split <;> exact h.noKey
    · rw [h_pol]
      simp only [L1Deposit.ledgerAction, L1Deposit.action]
      split <;> exact h.noPolicy
    · have h_total := h.total r
      unfold totalDeposited at h_total ⊢
      rw [h_bridge]
      show (es.bridge.consumed.insert id d.entry).foldl _ _ ≤ _
      rw [ledgerSum_insert_absent (fun e => DepositRecord.amountAt e r) _ _ _
        (by rw [← Std.TreeMap.contains_iff_mem, h_new]; exact Bool.false_ne_true)]
      rw [List.map_cons, List.sum_cons, Nat.add_comm]
      simp only [creditAt, h_rec] at h_total ⊢
      exact Nat.add_le_add_left h_total _
    · rw [h_bridge]
      show (es.bridge.consumed.insert id d.entry)[id']? = some e → _
      rw [Std.TreeMap.getElem?_insert]
      split
      · next h_id =>
        obtain rfl := Std.compare_eq_iff_eq.mp h_id
        rintro ⟨⟩
        exact ⟨List.mem_cons_self, by rw [h_rec]; rfl⟩
      · exact fun he => ⟨List.mem_cons_of_mem _ (h.consumed id' e he).1, (h.consumed id' e he).2⟩

/-! ## A whole list -/

/-- The ids a list names. -/
def depositIds (list : List (Nat × ListEntry)) : List DepositId :=
  list.filterMap fun e => e.2.depositId?

/-- Every queued entry acts for an account the inbox gave out, which is never
    the bridge's (`Inbox.queued_acts_only_as_caller`). -/
def QueuedByCallers (list : List (Nat × ListEntry)) : Prop :=
  ∀ idx account action, (idx, ListEntry.queued account action) ∈ list → account ≠ bridgeActor

/-- A list keeps it. -/
private theorem credited_runList {cfg : RuntimeConfig} {T : PolicyTable}
    {bridged : List ResourceId} {genesis : ExtendedState}
    (hd : DepositsFromL1 cfg T bridged genesis) {record : List L1Deposit}
    (h_acc : BridgeAccepts bridged record) :
    ∀ (list : List (Nat × ListEntry)), QueuedByCallers list →
      ∀ (done : List DepositId) (es : ExtendedState), Credited bridged record done es →
        Credited bridged record ((depositIds list).reverse ++ done)
          (runList cfg record es list) := by
  intro list
  induction list with
  | nil => intro _ done es h; exact h
  | cons e list ih =>
    intro h_who done es h
    have h_tail : QueuedByCallers list := fun i a x hx => h_who i a x (List.mem_cons_of_mem _ hx)
    obtain ⟨idx, entry⟩ := e
    show Credited bridged record _ (runList cfg record (entry.run cfg record es idx) list)
    cases entry with
    | posted rates slots =>
      refine ih h_tail done _ ?_
      simp only [ListEntry.run, slotStep]
      split
      · exact h
      · exact credited_signed hd h idx _ _
    | queued account action =>
      exact ih h_tail done _
        (credited_other hd h idx _ (h_who idx account action List.mem_cons_self))
    | deposit id =>
      have h_ids : (depositIds ((idx, ListEntry.deposit id) :: list)).reverse ++ done =
          (depositIds list).reverse ++ (id :: done) := by
        simp [depositIds, ListEntry.depositId?]
      rw [h_ids]
      refine ih h_tail (id :: done) _ ?_
      simp only [ListEntry.run]
      split
      · next d h_rec => exact credited_deposit hd h_acc h idx h_rec
      · exact ⟨h.books, h.noKey, h.noPolicy, fun r => Nat.le_trans (h.total r) (by simp),
          fun id' e he =>
            ⟨List.mem_cons_of_mem _ (h.consumed id' e he).1, (h.consumed id' e he).2⟩⟩

/-- Genesis has it. -/
private theorem credited_genesis {cfg : RuntimeConfig} {T : PolicyTable}
    {bridged : List ResourceId} {genesis : ExtendedState}
    (hd : DepositsFromL1 cfg T bridged genesis) (record : List L1Deposit) :
    Credited bridged record [] genesis := by
  refine ⟨hd.books, hd.noKey, hd.noPolicy, fun r => ?_, fun id e h => ?_⟩
  · unfold totalDeposited; rw [hd.fresh]; exact Nat.le_refl 0
  · rw [hd.fresh, show (∅ : Std.TreeMap _ _ _)[id]? = none from Std.TreeMap.getElem?_emptyc] at h
    cases h

/-- Distinct deposits come to no more than the record. -/
private theorem credits_le_record (record : List L1Deposit) (r : ResourceId) :
    ∀ ids : List Nat, ids.Nodup →
      (ids.map (creditAt record r)).sum ≤ depositedOnL1 record r := by
  suffices ∀ (n : Nat) (ids : List Nat), ids.Nodup →
      (∀ id ∈ ids, id < n ∨ creditAt record r id = 0) →
      (ids.map (creditAt record r)).sum ≤ ((List.range n).map (creditAt record r)).sum by
    intro ids h_nodup
    refine Nat.le_trans (this record.length ids h_nodup fun id _ => ?_) (Nat.le_of_eq ?_)
    · by_cases h : id < record.length
      · exact .inl h
      · exact .inr (by simp [creditAt, List.getElem?_eq_none (Nat.le_of_not_lt h)])
    · unfold depositedOnL1
      congr 1
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp only [List.length_map] at h2
      simp [creditAt, List.getElem?_eq_getElem h2]
  intro n
  induction n with
  | zero =>
    intro ids _ h_zero
    have : ids.map (creditAt record r) = ids.map fun _ => 0 := List.map_congr_left fun id h_id =>
      (h_zero id h_id).resolve_left (Nat.not_lt_zero _)
    rw [this, List.map_const', List.sum_replicate_nat]; exact Nat.le_of_eq (Nat.mul_zero _)
  | succ n ih =>
    intro ids h_nodup h_small
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases h_in : n ∈ ids
    · have h_perm := (List.perm_cons_erase h_in).map (creditAt record r)
      have := ih (ids.erase n) (h_nodup.erase n) fun id h_id => by
        obtain ⟨h_ne, h_id⟩ := (h_nodup.mem_erase_iff).mp h_id
        exact (h_small id h_id).imp_left fun h => by omega
      rw [h_perm.sum_nat]
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
      omega
    · exact Nat.le_trans (ih ids h_nodup fun id h_id =>
        (h_small id h_id).imp_left fun h => by
          have : id ≠ n := fun h_eq => h_in (h_eq ▸ h_id)
          omega) (Nat.le_add_right _ _)

/-- **Nothing is credited but what L1 recorded.**  Whatever a list holds,
    every credit in the ledger's books belongs to a deposit the list named
    by its id, with the resource and the amount the bridge wrote down.  An
    action that merely claims to be a deposit does nothing. -/
@[headline "AD" "Only a deposit made on L1 is credited"]
theorem only_recorded_deposits_credited {cfg : RuntimeConfig} {T : PolicyTable}
    {bridged : List ResourceId} {genesis : ExtendedState} {record : List L1Deposit}
    {list : List (Nat × ListEntry)}
    (h_deployment : DepositsFromL1 cfg T bridged genesis)
    (h_record : BridgeAccepts bridged record) (h_callers : QueuedByCallers list) :
    ∀ id entry, (runList cfg record genesis list).bridge.consumed[id]? = some entry →
      id ∈ depositIds list ∧ record[id]?.map L1Deposit.entry = some entry := by
  intro id entry h
  have := (credited_runList h_deployment h_record list h_callers []
    genesis (credited_genesis h_deployment record)).consumed id entry h
  simpa using this

/-- Room beside the whole supply is room beside one balance. -/
private theorem amountBounded_of_supply (s : State) (r : ResourceId) (a : ActorId)
    (amount : Amount) (h : TotalSupply s r + amount < maxAmount) : AmountBounded s r a amount :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (getBalance_le_totalSupply s r a) _) h

/-- A deposit on books that agree fits every amount it adds to. -/
private theorem deposit_pre {bridged : List ResourceId} {es : ExtendedState} {d : L1Deposit}
    {id : DepositId} (h_books : BridgeGenesisOk bridged es) (h_res : d.resource ∈ bridged)
    (h_fee : d.poolAmount ≠ 0 → d.resource = 0 ∧ d.seedAmount ≤ d.poolAmount)
    (h_room : totalDeposited es d.resource + (d.userAmount + d.poolAmount) < maxAmount) :
    (Action.toTransition (d.action id) bridgeActor).pre es.base := by
  have h_supply : TotalSupply es.base d.resource + (d.userAmount + d.poolAmount) < maxAmount := by
    have h : totalWithdrawn es d.resource + TotalSupply es.base d.resource =
      totalDeposited es d.resource := h_books.2 _ h_res
    omega
  unfold L1Deposit.action
  split
  · exact amountBounded_of_supply _ _ _ _ (by omega)
  · next h_pool =>
    obtain ⟨h_zero, h_seed⟩ := h_fee h_pool
    rw [h_zero] at h_supply
    have h_part : @LE.le Nat _ d.seedAmount d.poolAmount := h_seed
    have t1 := totalSupply_setBalance es.base 0 d.recipient
      (getBalance es.base 0 d.recipient + d.userAmount)
    generalize h_s1 : setBalance es.base 0 d.recipient
      (getBalance es.base 0 d.recipient + d.userAmount) = s1 at t1
    have t2 := totalSupply_setBalance s1 0 gasPoolActor
      (getBalance s1 0 gasPoolActor + (d.poolAmount - d.seedAmount))
    generalize h_s2 : setBalance s1 0 gasPoolActor
      (getBalance s1 0 gasPoolActor + (d.poolAmount - d.seedAmount)) = s2 at t2
    show AmountBounded _ _ _ _ ∧ AmountBounded _ _ _ _ ∧ _ ∧ AmountBounded _ _ _ _
    rw [h_s1, h_s2]
    refine ⟨?_, ?_, h_seed, ?_⟩ <;> exact amountBounded_of_supply _ _ _ _ (by omega)

/-- **A deposit the bridge took is always credited.**  At its place in the
    list the ledger accepts it, whatever the poster put before it.

    `h_budget` is the one thing the bridge cannot see: the action budget the
    account already has leaves room for what the deposit buys, below 2^64
    units of one gwei. -/
@[headline "AD" "A deposit the bridge took is always credited"]
theorem deposit_always_applies {cfg : RuntimeConfig} {T : PolicyTable}
    {bridged : List ResourceId} {genesis : ExtendedState} {record : List L1Deposit}
    {list : List (Nat × ListEntry)}
    (h_deployment : DepositsFromL1 cfg T bridged genesis)
    (h_record : BridgeAccepts bridged record) (h_callers : QueuedByCallers list)
    (h_once : (depositIds list).Nodup)
    (before after : List (Nat × ListEntry)) (idx : Nat) (id : DepositId) (d : L1Deposit)
    (h_list : list = before ++ (idx, .deposit id) :: after) (h_taken : record[id]? = some d)
    (h_budget : (runList cfg record genesis before).budgets.balance d.recipient + d.units
      < 2 ^ 64) :
    ∃ es', runtimeStep cfg (runList cfg record genesis before) idx (d.ledgerAction id) =
      .ok es' := by
  subst h_list
  have h_mem := List.mem_of_getElem? h_taken
  have h := credited_runList h_deployment h_record before
    (fun i a x hx => h_callers i a x (List.mem_append_left _ hx)) []
    genesis (credited_genesis h_deployment record)
  rw [List.append_nil] at h
  generalize runList cfg record genesis before = es at h h_budget ⊢
  have h_ids : depositIds (before ++ (idx, ListEntry.deposit id) :: after) =
      depositIds before ++ id :: depositIds after := by
    simp [depositIds, ListEntry.depositId?]
  rw [h_ids] at h_once
  have h_new : id ∉ depositIds before := fun h_in =>
    (List.nodup_append.mp h_once).2.2 id h_in id List.mem_cons_self rfl
  have h_before : (id :: (depositIds before).reverse).Nodup :=
    List.nodup_cons.mpr ⟨by simpa using h_new,
      List.pairwise_reverse.mpr ((List.nodup_append.mp h_once).1.imp Ne.symm)⟩
  have h_unused : es.bridge.consumed.contains id = false := by
    cases h_c : es.bridge.consumed[id]? with
    | none => rw [Std.TreeMap.contains_eq_isSome_getElem?, h_c]; rfl
    | some e => exact absurd (by simpa using (h.consumed id e h_c).1) h_new
  have h_fee := h_record.fee d h_mem
  have h_room : totalDeposited es d.resource + (d.userAmount + d.poolAmount) < maxAmount := by
    have h1 := credits_le_record record d.resource _ h_before
    have h2 := h_record.bounded d.resource
    have h3 := h.total d.resource
    simp only [List.map_cons, List.sum_cons, creditAt, h_taken, DepositRecord.amountAt,
      L1Deposit.entry, if_true] at h1
    omega
  have h_adm : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId es
      (d.ledgerAction id) := by
    refine ⟨⟨h_deployment.credits d (h_record.bridged d h_mem) id, trivial,
      deposit_pre h.books (h_record.bridged d h_mem) h_fee h_room, .inr ?_⟩, ?_⟩
    · simp [LocalPolicies.lookup, L1Deposit.ledgerAction, h.noPolicy, LocalPolicy.empty,
        LocalPolicy.permits]
    · simp only [L1Deposit.ledgerAction, L1Deposit.action]
      split <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | (intros; simp_all; done) | simp [Action.tag, bulkTags]
  have h_id : id < 256 ^ 8 :=
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h_taken).1 h_record.ids
  have h_width : widthGate (d.ledgerAction id) es = true := by
    unfold L1Deposit.ledgerAction L1Deposit.action L1Deposit.units at *
    unfold maxAmount at h_room
    have h_both : d.userAmount + d.poolAmount < 256 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h_room
    have h_user : d.userAmount < 256 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h_both
    have h_pool' : d.poolAmount < 256 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h_both
    have h_r := d.resource.toNat_lt
    have h_a := d.recipient.toNat_lt
    split
    · simp only [widthGate, widthGateAt, registeredKeyFits, withdrawalIdFits, budgetCreditFits,
        budgetCredit, budgetCreditTo, Terms.payTo, LedgerAction.terms, Action.fieldsBounded, Bool.and_true, Bool.true_or,
        BEq.rfl, decide_eq_true_eq]
      exact ⟨h_r, h_a, h_user, h_id⟩
    · next h_pool =>
      simp only [widthGate, widthGateAt, registeredKeyFits, withdrawalIdFits, budgetCreditFits,
        budgetCredit, budgetCreditTo, Terms.payTo, LedgerAction.terms, Action.fieldsBounded, Bool.and_true, Bool.true_or,
        BEq.rfl, if_true, ite_self, Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨h_a, h_both, h_id, Nat.lt_of_le_of_lt (h_fee h_pool).2 h_pool'⟩, h_budget⟩
  have h_top : topUpGate (d.action id) bridgeActor es = true := by
    unfold L1Deposit.action; split <;> rfl
  have h_gov : nextGovernance (Governance.turnOf idx) (d.action id) bridgeActor es.governance =
      some es.governance := by
    unfold L1Deposit.action; split <;> rfl
  have h_sold : budgetSold (d.action id) = 0 := by
    unfold L1Deposit.action; split <;> rfl
  obtain ⟨_, h_pays⟩ : ∃ b, nextBudgets (d.ledgerAction id).terms (d.action id) bridgeActor
      es.budgets = some b := by
    rw [← Option.ne_none_iff_exists', ne_eq, nextBudgets_eq_none_iff, h_sold]
    exact Nat.not_lt_zero _
  exact ⟨_, (runtimeStep_ok_iff ..).mpr ⟨h_adm, apply_bridge_admissible_with_budget_eq_some_iff.mpr
    ⟨h_width, h_top, rfl, _, h_pays, _, h_gov, rfl⟩⟩⟩

end LegalKernel.Runtime
