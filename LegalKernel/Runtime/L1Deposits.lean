-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Bridge.RuntimeAccounting
import LegalKernel.Bridge.InboxSchedule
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

/-- The credit as the ledger runs it. -/
def ledgerAction (d : L1Deposit) (id : DepositId) : LedgerAction :=
  ⟨d.action id, bridgeActor, .deposited⟩

/-- It credits that deposit. -/
theorem depositId?_ledgerAction (d : L1Deposit) (id : DepositId) :
    (d.ledgerAction id).depositId? = some id := by
  by_cases h : d.poolAmount = 0 <;> simp [ledgerAction, action, LedgerAction.depositId?, h]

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

/-! ## The draws a ballot names

A juror's ballot says what L1 drew for its case (`Deals.DealAction.ballot`).
Whether that is so is asked where L1's list is read, because the ledger does
not hold the draws: an entry with a false one holds no action. -/

/-- The oldest draw a ballot may name, in periods before its own.  No case is
    open for as long (`Runtime.ballot_draw_recent`), and L1 keeps the draws
    for as long after the last dispute about a turn. -/
def drawPeriods : Nat := 32

/-- The draw an action names: its period, and what was drawn. -/
def namedDraw? : Action → Option (Nat × UInt64)
  | .deal (.ballot _ _ _ _ _ period random _ _ _) => some (period.toNat, random)
  | _ => none

/-- **Is a draw that the action names the one L1 recorded?**  `draws` has the
    lowest 8 bytes of what L1 drew for each period. -/
def trueDraw (draws : Nat → Option UInt64) (turn : Nat) (action : Action) : Bool :=
  (namedDraw? action).all fun (period, random) =>
    turn / periodTurns < period + drawPeriods && draws period = some random

/-- The entry, or one that holds nothing where it names a false draw. -/
def ListEntry.drawn (draws : Nat → Option UInt64) (turn : Nat) (e : ListEntry) : ListEntry :=
  if (e.action? [] .empty).all (trueDraw draws turn ·.action) then e else .posted {} []

/-- **What an entry runs names no draw but L1's.** -/
theorem ListEntry.trueDraw_of_drawn {draws : Nat → Option UInt64} {turn : Nat} {e : ListEntry}
    {record : List L1Deposit} {es : ExtendedState} {st : LedgerAction}
    (h : (e.drawn draws turn).action? record es = some st) : trueDraw draws turn st.action := by
  unfold ListEntry.drawn at h
  split at h
  · next h_true =>
    cases e with
    | posted rates slots =>
      obtain ⟨p, h_p, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [ListEntry.action?, h_p, Option.map_some, Option.all_some] at h_true
      exact h_true
    | queued => cases h; simpa [ListEntry.action?] using h_true
    | deposit id =>
      obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp h
      unfold trueDraw L1Deposit.ledgerAction L1Deposit.action
      dsimp only
      split <;> rfl
  · have h_none : headResult postedCodec [] = none := by decide +kernel
    simp [ListEntry.action?, h_none] at h

/-- It still names the deposit it named. -/
theorem ListEntry.depositId?_drawn (draws : Nat → Option UInt64) (turn : Nat) (e : ListEntry) :
    (e.drawn draws turn).depositId? = e.depositId? := by
  cases e with
  | deposit => rfl
  | _ => unfold ListEntry.drawn; split <;> rfl

/-- The ledger after a list of entries, each with its position. -/
def runList (cfg : RuntimeConfig) (record : List L1Deposit) (genesis : ExtendedState)
    (list : List (Nat × ListEntry)) : ExtendedState :=
  list.foldl (fun es e => e.2.run cfg record es e.1) genesis

/-- What the deployment fixes so that its books are L1's. -/
structure DepositsFromL1 (cfg : RuntimeConfig) (T : PolicyTable) (bridged : List ResourceId)
    (genesis : ExtendedState) : Prop where
  /-- The policy is the table. -/
  policy : cfg.policy = T.toPolicy
  /-- Nothing but the bridge makes or destroys a bridged asset. -/
  backed : BridgeBackedPolicy bridged T
  /-- The books agree at genesis. -/
  books : BridgeGenesisOk bridged genesis
  /-- Nothing was credited yet. -/
  fresh : genesis.bridge.consumed = ∅

/-! ## One step -/

/-- What an accepted step makes of the bridge ledger. -/
private theorem runtimeStep_bridge {cfg : RuntimeConfig} {es es' : ExtendedState} {idx : Nat}
    {st : LedgerAction} (hok : runtimeStep cfg es idx st = .ok es') :
    es'.bridge = applyActionToBridgeState es.bridge st.action idx := by
  obtain ⟨_, happ⟩ := (runtimeStep_ok_iff ..).mp hok
  rw [apply_bridge_admissible_with_budget_eq_with_budgets happ]
  rfl

/-- What credit `id` adds to resource `r`. -/
def creditAt (record : List L1Deposit) (r : ResourceId) (id : DepositId) : Nat :=
  match record[id]? with
  | some d => d.entry.amountAt r
  | none => 0

/-- What holds of the ledger once the deposits `done` had their turn. -/
private structure Credited (bridged : List ResourceId) (record : List L1Deposit)
    (done : List DepositId) (es : ExtendedState) : Prop where
  books : BridgeGenesisOk bridged es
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

/-- What is not from L1's record of deposits credits none. -/
private theorem credited_other {cfg : RuntimeConfig} {T : PolicyTable}
    {bridged : List ResourceId} {genesis : ExtendedState}
    (hd : DepositsFromL1 cfg T bridged genesis) {record : List L1Deposit}
    {done : List DepositId} {es : ExtendedState} (h : Credited bridged record done es)
    (idx : Nat) (st : LedgerAction) (h_origin : st.origin ≠ .deposited) :
    Credited bridged record done (runOrSkip cfg es idx st) := by
  unfold runOrSkip
  split
  case h_2 => exact h
  case h_1 es' hok =>
    obtain ⟨h_adm, _⟩ := (runtimeStep_ok_iff ..).mp hok
    have h_none := mt h_adm.2.1.mpr h_origin
    have h_consumed : es'.bridge.consumed = es.bridge.consumed := by
      rw [runtimeStep_bridge hok]
      unfold LedgerAction.depositId? at h_none
      cases h_a : st.action <;> rw [h_a] at h_none <;>
        first | rfl | exact absurd rfl h_none
    refine ⟨books_step hd.policy hd.backed hok h.books, fun r => ?_, fun id e => ?_⟩
    · have := h.total r
      unfold totalDeposited at this ⊢; rwa [h_consumed]
    · rw [h_consumed]; exact h.consumed id e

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
    exact ⟨h.books,
      fun r => Nat.le_trans (h.total r) (by simp),
      fun id' e he => ⟨List.mem_cons_of_mem _ (h.consumed id' e he).1, (h.consumed id' e he).2⟩⟩
  case h_1 es' hok =>
    have h_bridge := runtimeStep_bridge hok
    have h_new : es.bridge.consumed.contains id = false :=
      ((runtimeStep_ok_iff ..).mp hok).1.depositIdFresh (d.depositId?_ledgerAction id)
    rw [show (d.ledgerAction id).action = d.action id from rfl,
      deposit_bridge d id _ _ fun hp => (h_acc.fee d h_mem hp).1] at h_bridge
    refine ⟨books_step hd.policy hd.backed hok h.books, fun r => ?_, fun id' e => ?_⟩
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

/-- A list keeps it. -/
private theorem credited_runList {cfg : RuntimeConfig} {T : PolicyTable}
    {bridged : List ResourceId} {genesis : ExtendedState}
    (hd : DepositsFromL1 cfg T bridged genesis) {record : List L1Deposit}
    (h_acc : BridgeAccepts bridged record) :
    ∀ (list : List (Nat × ListEntry)) (done : List DepositId) (es : ExtendedState),
      Credited bridged record done es →
        Credited bridged record ((depositIds list).reverse ++ done)
          (runList cfg record es list) := by
  intro list
  induction list with
  | nil => intro done es h; exact h
  | cons e list ih =>
    intro done es h
    obtain ⟨idx, entry⟩ := e
    show Credited bridged record _ (runList cfg record (entry.run cfg record es idx) list)
    cases entry with
    | posted rates slots =>
      refine ih done _ ?_
      simp only [ListEntry.run, slotStep]
      split
      · exact h
      · exact credited_other hd h idx _ nofun
    | queued account action =>
      exact ih done _ (credited_other hd h idx _ nofun)
    | deposit id =>
      have h_ids : (depositIds ((idx, ListEntry.deposit id) :: list)).reverse ++ done =
          (depositIds list).reverse ++ (id :: done) := by
        simp [depositIds, ListEntry.depositId?]
      rw [h_ids]
      refine ih (id :: done) _ ?_
      simp only [ListEntry.run]
      split
      · next d h_rec => exact credited_deposit hd h_acc h idx h_rec
      · exact ⟨h.books, fun r => Nat.le_trans (h.total r) (by simp),
          fun id' e he =>
            ⟨List.mem_cons_of_mem _ (h.consumed id' e he).1, (h.consumed id' e he).2⟩⟩

/-- Genesis has it. -/
private theorem credited_genesis {cfg : RuntimeConfig} {T : PolicyTable}
    {bridged : List ResourceId} {genesis : ExtendedState}
    (hd : DepositsFromL1 cfg T bridged genesis) (record : List L1Deposit) :
    Credited bridged record [] genesis := by
  refine ⟨hd.books, fun r => ?_, fun id e h => ?_⟩
  · unfold totalDeposited; rw [hd.fresh]; exact Nat.le_refl 0
  · rw [hd.fresh, show (∅ : Std.TreeMap _ _ _)[id]? = none from Std.TreeMap.getElem?_emptyc] at h
    cases h

/-- Distinct deposits come to no more than the record. -/
theorem credits_le_record (record : List L1Deposit) (r : ResourceId) :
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

/-- The books agree after any list. -/
theorem books_runList {cfg : RuntimeConfig} {T : PolicyTable} {bridged : List ResourceId}
    {genesis : ExtendedState} {record : List L1Deposit} (list : List (Nat × ListEntry))
    (h_deployment : DepositsFromL1 cfg T bridged genesis)
    (h_record : BridgeAccepts bridged record) :
    BridgeGenesisOk bridged (runList cfg record genesis list) :=
  (credited_runList h_deployment h_record list [] genesis
    (credited_genesis h_deployment record)).books

/-- **Nothing is credited but what L1 recorded.**  Whatever a list holds,
    every credit in the ledger's books belongs to a deposit the list named
    by its id, with the resource and the amount the bridge wrote down.  A
    deposit that somebody signed or queued does nothing. -/
@[headline "AD" "Only a deposit made on L1 is credited"]
theorem only_recorded_deposits_credited {cfg : RuntimeConfig} {T : PolicyTable}
    {bridged : List ResourceId} {genesis : ExtendedState} {record : List L1Deposit}
    {list : List (Nat × ListEntry)}
    (h_deployment : DepositsFromL1 cfg T bridged genesis)
    (h_record : BridgeAccepts bridged record) :
    ∀ id entry, (runList cfg record genesis list).bridge.consumed[id]? = some entry →
      id ∈ depositIds list ∧ record[id]?.map L1Deposit.entry = some entry := by
  intro id entry h
  have := (credited_runList h_deployment h_record list []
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
    (h_record : BridgeAccepts bridged record)
    (h_once : (depositIds list).Nodup)
    (before after : List (Nat × ListEntry)) (idx : Nat) (id : DepositId) (d : L1Deposit)
    (h_list : list = before ++ (idx, .deposit id) :: after) (h_taken : record[id]? = some d)
    (h_budget : (runList cfg record genesis before).budgets.balance d.recipient + d.units
      < 2 ^ 64) :
    ∃ es', runtimeStep cfg (runList cfg record genesis before) idx (d.ledgerAction id) =
      .ok es' := by
  subst h_list
  have h_mem := List.mem_of_getElem? h_taken
  have h := credited_runList h_deployment h_record before []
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
      L1Deposit.entry, ite_true] at h1
    omega
  have h_adm : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId es
      (d.ledgerAction id) := by
    have h_ne : (d.ledgerAction id).depositId? = some id := d.depositId?_ledgerAction id
    refine ⟨⟨fun h => absurd rfl h, trivial,
      deposit_pre h.books (h_record.bridged d h_mem) h_fee h_room, fun h => absurd rfl h⟩,
      ⟨fun _ => by rw [h_ne]; rfl, fun _ => rfl⟩, fun id' h_id => ?_, fun _ => ?_⟩
    · rw [h_ne] at h_id; cases h_id; exact h_unused
    · unfold L1Deposit.ledgerAction L1Deposit.action
      split <;> simp [Action.tag, bulkTags]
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
        BEq.rfl, ite_true, ite_self, Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨h_a, h_both, h_id, Nat.lt_of_le_of_lt (h_fee h_pool).2 h_pool'⟩,
        Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (_ + ·) (ite_self 0))) h_budget⟩
  have h_top : topUpGate (d.action id) bridgeActor es = true := by
    unfold L1Deposit.action; split <;> rfl
  have h_gov : nextGovernance (Governance.turnOf idx) (d.action id) bridgeActor es.governance =
      some es.governance := by
    unfold L1Deposit.action; split <;> rfl
  have h_swaps : nextSwaps (Governance.turnOf idx) (d.action id) bridgeActor es.base es.swaps =
      some es.swaps := by
    unfold L1Deposit.action; split <;> rfl
  have h_deals : nextDeals (Governance.turnOf idx) (d.action id) bridgeActor es.deals =
      some es.deals := by
    unfold L1Deposit.action; split <;> rfl
  have h_sold : budgetSold (d.action id) = 0 := by
    unfold L1Deposit.action; split <;> rfl
  obtain ⟨_, h_pays⟩ : ∃ b, nextBudgets (d.ledgerAction id).terms (d.action id) bridgeActor
      es.budgets = some b := by
    rw [← Option.ne_none_iff_exists', ne_eq, nextBudgets_eq_none_iff, h_sold]
    exact Nat.not_lt_zero _
  exact ⟨_, (runtimeStep_ok_iff ..).mpr ⟨h_adm, apply_bridge_admissible_with_budget_eq_some_iff.mpr
    ⟨h_width, h_top, rfl, _, h_pays, _, h_gov, _, h_swaps, _, h_deals, rfl⟩⟩⟩

end LegalKernel.Runtime
