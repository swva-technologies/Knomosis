-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel.Bridge.GasPoolCover
import LegalKernel.Bridge.RuntimeAccounting
import LegalKernel.Bridge.InboxSchedule
import LegalKernel.Bridge.PolicyTables
import LegalKernel.FaultProof.SlotVerifier
import LegalKernel.Runtime.ReplayProtection
import LegalKernel.Meta.Attributes

/-!
LegalKernel.Runtime.L1Deposits — deposits enter the ledger from L1's own
record, with no signature (remediation plan AD.3, Genesis Plan §7.4).

The bridge keeps a record of the deposits it accepted, and a deposit's id
is its place in it.  The action list names a deposit by that id alone, so
whoever posts the list has no say in what is credited, to whom, or whether
it is.

The ledger counts the deposits it credited, and takes only the one that
comes next.  So one deposit that it refused would hold up all that follow.
None is: the bridge refuses at deposit time what the ledger would refuse
(`BridgeAccepts`), and the list names the deposits in order
(`L1Inbox.actionList_deposits_in_order`).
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

/-- How much of resource `r` it brought. -/
def amountAt (d : L1Deposit) (r : ResourceId) : Nat :=
  if d.resource = r then d.userAmount + d.poolAmount else 0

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
  (record.map (·.amountAt r)).sum

/-- What the bridge's checks at deposit time make true of its record. -/
structure BridgeAccepts (bridged : List ResourceId) (record : List L1Deposit) : Prop where
  /-- It takes bridged assets only. -/
  bridged : ∀ d ∈ record, d.resource ∈ bridged
  /-- The count of them fits eight bytes. -/
  ids : record.length < 2 ^ 64
  /-- Budget is bought with ETH, and the swap pool's part is a part. -/
  fee : ∀ d ∈ record, d.poolAmount ≠ 0 → d.resource = 0 ∧ d.seedAmount ≤ d.poolAmount
  /-- The sum of all deposits of a resource fits an amount. -/
  bounded : ∀ r, depositedOnL1 record r < maxAmount
  /-- The ETH among them buys less than `2 ^ 64` units of budget: there are
      not 18 billion ETH. -/
  eth : depositedOnL1 record 0 < 2 ^ 64 * weiPerBudgetUnit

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

/-! ## The terms of an entry -/

/-- How many slots the action takes that the first of `slots` starts, or 0. -/
def claimedSlots (slots : List Stream) : Nat :=
  ((headResult postedCodec slots).map PostedAction.slots).getD 0

/-- What an entry costs its signer and pays the poster if it runs.  Only what
    is posted costs budget. -/
def ListEntry.terms : ListEntry → Terms
  | .posted rates slots => rates.terms (claimedSlots slots)
  | .queued .. | .deposit _ => {}

/-- The action of an entry runs under the entry's terms, up to who is paid
    nothing. -/
@[api] theorem ListEntry.action_terms (record : List L1Deposit) (es : ExtendedState)
    (e : ListEntry) (st : LedgerAction) (h : e.action? record es = some st) :
    st.terms = e.terms := by
  cases e with
  | posted rates slots =>
    simp only [ListEntry.action?, Option.map_eq_some_iff] at h
    obtain ⟨p, h_p, rfl⟩ := h
    simp [ListEntry.terms, claimedSlots, h_p, PostedAction.toLedger, SignedAction.toLedger,
      LedgerAction.terms]
  | queued => cases h; rfl
  | deposit id =>
    simp only [ListEntry.action?, Option.map_eq_some_iff] at h
    obtain ⟨d, _, rfl⟩ := h
    rfl

/-! ## The draws a ballot names

A juror's ballot says what L1 drew for its case (`Deals.DealAction.ballot`).
Whether that is so is asked where L1's list is read, because the ledger does
not hold the draws: an entry with a false one holds no action. -/

/-- The draw an action names: its period, and what was drawn. -/
def namedDraw? : Action → Option (Nat × UInt64)
  | .deal (.ballot _ _ _ _ _ period random _ _ _) => some (period.toNat, random)
  | _ => none

/-- **Is a draw that the action names the one L1 recorded?**  `draws` has the
    lowest 8 bytes of what L1 drew for each period.  L1 draws for a period in
    the one before; an action can name the draw once its period has begun. -/
def trueDraw (draws : Nat → Option UInt64) (turn : Nat) (action : Action) : Bool :=
  (namedDraw? action).all fun (period, random) =>
    period ≤ turn / periodTurns && turn / periodTurns < period + drawPeriods &&
      draws period = some random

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

/-- What a genesis is like so that the ledger's books are L1's. -/
structure DepositsFromL1 (bridged : List ResourceId) (genesis : ExtendedState) : Prop where
  /-- Nobody has any of what comes from L1. -/
  books : BridgeBooks bridged (fun _ => 0) genesis
  /-- Nothing was credited yet. -/
  fresh : genesis.bridge.nextDeposit = 0

/-! ## One step -/

/-- One more deposit of the record. -/
private theorem depositedOnL1_take_succ {record : List L1Deposit} {id : Nat} {d : L1Deposit}
    (h : record[id]? = some d) (r : ResourceId) :
    depositedOnL1 (record.take (id + 1)) r = depositedOnL1 (record.take id) r + d.amountAt r := by
  unfold depositedOnL1
  rw [List.take_add_one, h]
  simp

/-- The first deposits are part of them all. -/
theorem depositedOnL1_take_le (record : List L1Deposit) (n : Nat) (r : ResourceId) :
    depositedOnL1 (record.take n) r ≤ depositedOnL1 record r := by
  have h : depositedOnL1 (record.take n ++ record.drop n) r = depositedOnL1 (record.take n) r +
      depositedOnL1 (record.drop n) r := by
    simp only [depositedOnL1, List.map_append, List.sum_append]
  rw [List.take_append_drop] at h
  omega

/-- What holds of the ledger all along: its books are those of the deposits
    that it counted. -/
private structure Credited (bridged : List ResourceId) (record : List L1Deposit)
    (es : ExtendedState) : Prop where
  books : BridgeBooks bridged (depositedOnL1 (record.take es.bridge.nextDeposit)) es
  counted : es.bridge.nextDeposit ≤ record.length

/-- A deposit credits what it brought. -/
private theorem credited_action (d : L1Deposit) (id : DepositId)
    (h_fee : d.poolAmount ≠ 0 → d.resource = 0) (r : ResourceId) :
    (d.action id).credited r = d.amountAt r := by
  unfold L1Deposit.action L1Deposit.amountAt
  split
  · next h => simp [Action.credited, h]
  · next h => simp [Action.credited, h_fee h]

/-- What an entry names, its action credits. -/
private theorem ListEntry.depositId?_action {record : List L1Deposit} {es : ExtendedState}
    {e : ListEntry} {st : LedgerAction} {id : DepositId} (h_a : e.action? record es = some st)
    (h_origin : st.origin = .deposited) (h_id : st.depositId? = some id) :
    e = .deposit id ∧ ∃ d, record[id]? = some d ∧ st = d.ledgerAction id := by
  cases e with
  | posted => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h_a; cases h_origin
  | queued => cases h_a; cases h_origin
  | deposit id' =>
    obtain ⟨d, h_d, rfl⟩ := Option.map_eq_some_iff.mp h_a
    rw [d.depositId?_ledgerAction] at h_id
    cases h_id
    exact ⟨rfl, d, h_d, rfl⟩

/-- **An entry keeps the books**, and counts a deposit only if it names it. -/
private theorem credited_run {cfg : RuntimeConfig} {bridged : List ResourceId}
    {record : List L1Deposit} (h_acc : BridgeAccepts bridged record) {es : ExtendedState}
    (h : Credited bridged record es) (idx : Nat) (e : ListEntry) :
    Credited bridged record (e.run cfg record es idx) ∧
      ((e.run cfg record es idx).bridge.nextDeposit = es.bridge.nextDeposit ∨
        e.depositId? = some es.bridge.nextDeposit ∧
          (e.run cfg record es idx).bridge.nextDeposit = es.bridge.nextDeposit + 1) := by
  rw [ListEntry.run_eq_action]
  cases h_a : e.action? record es with
  | none => exact ⟨h, .inl rfl⟩
  | some st =>
    show Credited bridged record (runOrSkip cfg es idx st) ∧ _
    simp only [Option.map_some, Option.getD_some, runOrSkip]
    split
    case h_2 => exact ⟨h, .inl rfl⟩
    case h_1 es' hok =>
      have h_books := bridgeBooks_runtimeStep hok h.books
      obtain ⟨h_next, h_count⟩ := runtimeStep_nextDeposit hok
      cases h_id : st.depositId? with
      | none =>
        rw [h_id] at h_count
        have h_zero : (fun r => depositedOnL1 (record.take es.bridge.nextDeposit) r +
            st.action.credited r) = depositedOnL1 (record.take es.bridge.nextDeposit) := by
          funext r
          unfold LedgerAction.depositId? at h_id
          cases h_act : st.action <;> rw [h_act] at h_id <;> first | rfl | cases h_id
        rw [h_zero] at h_books
        have h_same : es'.bridge.nextDeposit = es.bridge.nextDeposit := h_count
        exact ⟨⟨h_same ▸ h_books, h_same ▸ h.counted⟩, .inl h_same⟩
      | some id =>
        have h_origin := ((runtimeStep_ok_iff ..).mp hok).1.2.1.mpr (by rw [h_id]; rfl)
        obtain ⟨rfl, d, h_d, rfl⟩ := ListEntry.depositId?_action h_a h_origin h_id
        obtain rfl := h_next id h_id
        rw [h_id] at h_count
        have h_more : es'.bridge.nextDeposit = es.bridge.nextDeposit + 1 := h_count
        refine ⟨⟨?_, ?_⟩, .inr ⟨rfl, h_more⟩⟩
        · rw [h_more]
          have h_sum : depositedOnL1 (record.take (es.bridge.nextDeposit + 1)) = fun r =>
              depositedOnL1 (record.take es.bridge.nextDeposit) r +
                (d.ledgerAction es.bridge.nextDeposit).action.credited r := funext fun r => by
            rw [depositedOnL1_take_succ h_d, L1Deposit.ledgerAction, credited_action _ _ fun hp =>
              (h_acc.fee d (List.mem_of_getElem? h_d) hp).1]
          rw [h_sum]; exact h_books
        · rw [h_more]; exact (List.getElem?_eq_some_iff.mp h_d).1

/-! ## A whole list -/

/-- The ids a list names. -/
def depositIds (list : List (Nat × ListEntry)) : List DepositId :=
  list.filterMap fun e => e.2.depositId?

/-- A list keeps the books, and the ledger counts what it names. -/
private theorem credited_runList {cfg : RuntimeConfig} {bridged : List ResourceId}
    {record : List L1Deposit} (h_acc : BridgeAccepts bridged record) :
    ∀ (list : List (Nat × ListEntry)) (es : ExtendedState), Credited bridged record es →
      Credited bridged record (runList cfg record es list) ∧
        ∀ id, es.bridge.nextDeposit ≤ id →
          id < (runList cfg record es list).bridge.nextDeposit → id ∈ depositIds list
  | [], _, h => ⟨h, fun _ h_le h_lt => absurd h_lt (Nat.not_lt.mpr h_le)⟩
  | (idx, e) :: list, es, h => by
    obtain ⟨h', h_next⟩ := credited_run (cfg := cfg) h_acc h idx e
    obtain ⟨h_end, h_named⟩ := credited_runList h_acc list _ h'
    refine ⟨h_end, fun id h_le h_lt => ?_⟩
    have h_tail (h_in : id ∈ depositIds list) : id ∈ depositIds ((idx, e) :: list) := by
      obtain ⟨x, h_x, h_id⟩ := List.mem_filterMap.mp h_in
      exact List.mem_filterMap.mpr ⟨x, List.mem_cons_of_mem _ h_x, h_id⟩
    rcases h_next with h_same | ⟨h_e, h_more⟩
    · exact h_tail (h_named id (h_same ▸ h_le) h_lt)
    · rcases Nat.eq_or_lt_of_le h_le with rfl | h_gt
      · exact List.mem_filterMap.mpr ⟨_, List.mem_cons_self, h_e⟩
      · exact h_tail (h_named id (h_more ▸ h_gt) h_lt)

/-- Genesis has it. -/
private theorem credited_genesis {bridged : List ResourceId} {genesis : ExtendedState}
    (hd : DepositsFromL1 bridged genesis) (record : List L1Deposit) :
    Credited bridged record genesis := by
  refine ⟨?_, ?_⟩ <;> rw [hd.fresh]
  · exact hd.books
  · exact Nat.zero_le _

/-- **Nothing is credited but what L1 recorded.**  Whatever a list holds, the
    ledger has counted a beginning of the bridge's record: deposits that the
    list named, each once.  And of every bridged resource, what circulates and
    what was withdrawn is what those deposits brought.  A deposit that
    somebody signed or queued does nothing. -/
@[headline "AD" "Only a deposit made on L1 is credited"]
theorem only_recorded_deposits_credited {cfg : RuntimeConfig}
    {bridged : List ResourceId} {genesis : ExtendedState} {record : List L1Deposit}
    {list : List (Nat × ListEntry)}
    (h_deployment : DepositsFromL1 bridged genesis)
    (h_record : BridgeAccepts bridged record) :
    let es := runList cfg record genesis list
    let counted := es.bridge.nextDeposit
    counted ≤ record.length ∧ (∀ id < counted, id ∈ depositIds list) ∧
      ∀ r ∈ bridged, totalWithdrawn es r + TotalSupply es.base r =
        depositedOnL1 (record.take counted) r := by
  obtain ⟨h, h_named⟩ := credited_runList (cfg := cfg) h_record list genesis
    (credited_genesis h_deployment record)
  exact ⟨h.counted, fun id h_lt => h_named id (h_deployment.fresh ▸ Nat.zero_le _) h_lt,
    h.books.2⟩

/-! ## No deposit is refused -/

/-- Room beside the whole supply is room beside one balance. -/
private theorem amountBounded_of_supply (s : State) (r : ResourceId) (a : ActorId)
    (amount : Amount) (h : TotalSupply s r + amount < maxAmount) : AmountBounded s r a amount :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (getBalance_le_totalSupply s r a) _) h

/-- A deposit fits every amount it adds to. -/
private theorem deposit_pre {es : ExtendedState} {d : L1Deposit} {id : DepositId}
    (h_fee : d.poolAmount ≠ 0 → d.resource = 0 ∧ d.seedAmount ≤ d.poolAmount)
    (h_supply : TotalSupply es.base d.resource + (d.userAmount + d.poolAmount) < maxAmount) :
    (Action.toTransition (d.action id) bridgeActor).pre es.base := by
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

/-- The pool's ETH is worth at least all unspent budgets together. -/
private def PoolCovers (es : ExtendedState) : Prop :=
  weiPerBudgetUnit * es.budgets.total ≤ getBalance es.base 0 gasPoolActor

/-- An entry that pays its poster no more than it charges keeps the pool
    covering. -/
private theorem poolCovers_run {cfg : RuntimeConfig} (h_guard : PoolGuardedPolicy cfg.policy)
    {record : List L1Deposit} {es : ExtendedState} (h : PoolCovers es) (idx : Nat) (e : ListEntry)
    (h_pay : e.terms.pay ≤ e.terms.charge) : PoolCovers (e.run cfg record es idx) := by
  rw [ListEntry.run_eq_action]
  cases h_a : e.action? record es with
  | none => exact h
  | some st =>
    show PoolCovers (runOrSkip cfg es idx st)
    unfold runOrSkip
    split
    case h_2 => exact h
    case h_1 es' hok =>
      obtain ⟨hadm, happ⟩ := (runtimeStep_ok_iff ..).mp hok
      refine pool_covers_budget_step _ _ _ _ st idx hadm happ
        (hadm.authorized_or_deposit.elim (h_guard _ _) sparesPool_of_deposit) ?_ h
      rw [ListEntry.action_terms record es e st h_a]; exact h_pay

/-- **The next deposit applies**, where the books are those of the record and
    the pool covers the budgets. -/
private theorem next_deposit_applies {cfg : RuntimeConfig} {bridged : List ResourceId}
    {record : List L1Deposit} (h_acc : BridgeAccepts bridged record) {es : ExtendedState}
    (h : Credited bridged record es) (h_pool : PoolCovers es) (idx : Nat) {d : L1Deposit}
    (h_taken : record[es.bridge.nextDeposit]? = some d) :
    ∃ es', runtimeStep cfg es idx (d.ledgerAction es.bridge.nextDeposit) = .ok es' := by
  have h_mem := List.mem_of_getElem? h_taken
  have h_fee := h_acc.fee d h_mem
  -- All of a resource that is about is at most what was deposited of it.
  have h_room (r : ResourceId) (h_r : r ∈ bridged) :
      TotalSupply es.base r + d.amountAt r ≤ depositedOnL1 record r := by
    have h1 := h.books.2 r h_r
    have h2 := depositedOnL1_take_succ h_taken r
    have h3 := depositedOnL1_take_le record (es.bridge.nextDeposit + 1) r
    omega
  have h_supply : TotalSupply es.base d.resource + (d.userAmount + d.poolAmount) < maxAmount := by
    have h1 := h_room _ (h_acc.bridged d h_mem)
    have h2 := h_acc.bounded d.resource
    simp only [L1Deposit.amountAt, ite_true] at h1
    omega
  have h_next : (d.ledgerAction es.bridge.nextDeposit).depositId? = some es.bridge.nextDeposit :=
    d.depositId?_ledgerAction _
  have h_adm : BridgeAdmissibleWith cfg.verify cfg.policy cfg.deploymentId es
      (d.ledgerAction es.bridge.nextDeposit) := by
    refine ⟨⟨fun h => absurd rfl h, trivial, deposit_pre h_fee h_supply, fun h => absurd rfl h⟩,
      ⟨fun _ => by rw [h_next]; rfl, fun _ => rfl⟩, fun id' h_id => ?_⟩
    rw [h_next] at h_id; exact Option.some.inj h_id
  have h_id : es.bridge.nextDeposit + 1 < 256 ^ 8 :=
    Nat.lt_of_le_of_lt (List.getElem?_eq_some_iff.mp h_taken).1 h_acc.ids
  have h_budget (h_bought : d.poolAmount ≠ 0) :
      es.budgets.balance d.recipient + d.units < 2 ^ 64 := by
    have h_zero := (h_fee h_bought).1
    have h1 := h_room 0 (h_zero ▸ h_acc.bridged d h_mem)
    have h2 : @LE.le Nat _ (getBalance es.base 0 gasPoolActor) (TotalSupply es.base 0) :=
      getBalance_le_totalSupply es.base 0 gasPoolActor
    have h3 := h_acc.eth
    have h4 := Nat.mul_le_mul_left weiPerBudgetUnit (es.budgets.balance_le_total d.recipient)
    have h5 : weiPerBudgetUnit * d.units ≤ d.poolAmount :=
      Nat.le_trans (Nat.mul_div_le _ _) (Nat.sub_le _ _)
    have h6 : @LE.le Nat _ d.poolAmount (d.amountAt 0) := by
      simp only [L1Deposit.amountAt, h_zero, ite_true]; exact Nat.le_add_left _ _
    refine Nat.lt_of_mul_lt_mul_left (a := weiPerBudgetUnit) ?_
    unfold PoolCovers at h_pool
    rw [Nat.mul_add, Nat.mul_comm _ (2 ^ 64)]
    omega
  have h_width : widthGate (d.ledgerAction es.bridge.nextDeposit) es = true := by
    have h_both : d.userAmount + d.poolAmount < 256 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h_supply
    have h_user : d.userAmount < 256 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h_both
    have h_pool' : d.poolAmount < 256 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h_both
    have h_r := d.resource.toNat_lt
    have h_a := d.recipient.toNat_lt
    have h_id' : es.bridge.nextDeposit < 256 ^ 8 := Nat.lt_of_succ_lt h_id
    unfold L1Deposit.ledgerAction L1Deposit.action
    unfold L1Deposit.units at h_budget
    split
    · simp only [widthGate, widthGateAt, registeredKeyFits, countersFit, budgetCreditFits,
        budgetCredit, budgetCreditTo, Terms.payTo, LedgerAction.terms, Action.fieldsBounded,
        Bool.and_true, Bool.true_or, BEq.rfl, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨h_r, h_a, h_user, h_id'⟩, h_id⟩
    · next h_bought =>
      simp only [widthGate, widthGateAt, registeredKeyFits, countersFit, budgetCreditFits,
        budgetCredit, budgetCreditTo, Terms.payTo, LedgerAction.terms, Action.fieldsBounded,
        Bool.and_true, Bool.true_or, BEq.rfl, ite_true, ite_self, Nat.add_zero, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨⟨⟨h_a, h_both, h_id', Nat.lt_of_le_of_lt (h_fee h_bought).2 h_pool'⟩, h_id⟩,
        Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (_ + ·) (ite_self 0))) (h_budget h_bought)⟩
  have h_top : topUpGate (d.action es.bridge.nextDeposit) bridgeActor es = true := by
    unfold L1Deposit.action; split <;> rfl
  have h_rules : es.records.accepts (Governance.turnOf idx) (d.action es.bridge.nextDeposit)
      bridgeActor es.base = true := by
    unfold L1Deposit.action; split <;> rfl
  have h_sold : budgetSold (d.action es.bridge.nextDeposit) = 0 := by
    unfold L1Deposit.action; split <;> rfl
  obtain ⟨_, h_pays⟩ : ∃ b, nextBudgets (d.ledgerAction es.bridge.nextDeposit).terms
      (d.action es.bridge.nextDeposit) bridgeActor es.budgets = some b := by
    rw [← Option.ne_none_iff_exists', ne_eq, nextBudgets_eq_none_iff, h_sold]
    exact Nat.not_lt_zero _
  exact ⟨_, (runtimeStep_ok_iff ..).mpr ⟨h_adm, apply_bridge_admissible_with_budget_eq_some_iff.mpr
    ⟨h_width, h_top, rfl, h_rules, _, h_pays, rfl⟩⟩⟩

/-- A list that names the next `n` deposits, all of them made, in order, has
    them credited. -/
private theorem all_deposits_apply {cfg : RuntimeConfig} (h_guard : PoolGuardedPolicy cfg.policy)
    {bridged : List ResourceId} {record : List L1Deposit} (h_acc : BridgeAccepts bridged record) :
    ∀ (list : List (Nat × ListEntry)) (es : ExtendedState) (n : Nat),
      Credited bridged record es → PoolCovers es → (∀ e ∈ list, e.2.terms.pay ≤ e.2.terms.charge) →
      depositIds list = List.range' es.bridge.nextDeposit n →
      es.bridge.nextDeposit + n ≤ record.length →
        Credited bridged record (runList cfg record es list) ∧
          PoolCovers (runList cfg record es list) ∧
          (runList cfg record es list).bridge.nextDeposit = es.bridge.nextDeposit + n
  | [], es, n, h, h_pool, _, h_ids, _ => by
    have : n = 0 := by simpa [depositIds] using congrArg List.length h_ids.symm
    exact ⟨h, h_pool, by rw [this]; rfl⟩
  | (idx, e) :: list, es, n, h, h_pool, h_pay, h_ids, h_made => by
    obtain ⟨h', h_next⟩ := credited_run (cfg := cfg) h_acc h idx e
    have h_pool' := poolCovers_run (record := record) h_guard h_pool idx e
      (h_pay _ List.mem_cons_self)
    have h_pay' := fun x hx => h_pay x (List.mem_cons_of_mem _ hx)
    show Credited bridged record (runList cfg record (e.run cfg record es idx) list) ∧ _ ∧
      (runList cfg record (e.run cfg record es idx) list).bridge.nextDeposit = _
    cases h_e : e.depositId? with
    | none =>
      have h_same : (e.run cfg record es idx).bridge.nextDeposit = es.bridge.nextDeposit :=
        h_next.resolve_right fun h => by rw [h_e] at h; cases h.1
      have h_tail : depositIds list = List.range' es.bridge.nextDeposit n := by
        rw [← h_ids]; simp [depositIds, h_e]
      obtain ⟨h₁, h₂, h₃⟩ := all_deposits_apply h_guard h_acc list _ n h' h_pool' h_pay'
        (by rw [h_same]; exact h_tail) (by rw [h_same]; exact h_made)
      exact ⟨h₁, h₂, by rw [h₃, h_same]⟩
    | some id =>
      obtain rfl : e = .deposit id := by cases e <;> cases h_e; rfl
      obtain _ | n := n
      · simp [depositIds, h_e] at h_ids
      have h_cons : id :: depositIds list =
          es.bridge.nextDeposit :: List.range' (es.bridge.nextDeposit + 1) n := by
        rw [← List.range'_succ, ← h_ids]; simp [depositIds, h_e]
      obtain ⟨rfl, h_tail⟩ := List.cons.inj h_cons
      have h_lt : es.bridge.nextDeposit < record.length :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos n)) h_made
      have h_d := List.getElem?_eq_getElem h_lt
      obtain ⟨es', hok⟩ := next_deposit_applies (cfg := cfg) h_acc h h_pool idx h_d
      have h_more : ((ListEntry.deposit es.bridge.nextDeposit).run cfg record es idx).bridge.nextDeposit
          = es.bridge.nextDeposit + 1 := by
        simp only [ListEntry.run, h_d, runOrSkip, hok]
        have := (runtimeStep_nextDeposit hok).2
        rwa [L1Deposit.depositId?_ledgerAction] at this
      obtain ⟨h₁, h₂, h₃⟩ := all_deposits_apply h_guard h_acc list _ n h' h_pool' h_pay'
        (by rw [h_more]; exact h_tail)
        (by rw [h_more]; exact Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm _ 1 n)) h_made)
      exact ⟨h₁, h₂, by rw [h₃, h_more]; exact Nat.add_right_comm _ 1 n⟩

/-- **A deposit the bridge took is always credited.**  At its place in the
    list the ledger accepts it, whatever the posters put before it.  So no
    deposit holds up those that come after it.

    Asked are a list that names the deposits in order, as the inbox's does
    (`L1Inbox.actionList_deposits_in_order`), and pays no poster more than it
    charges (`L1Inbox.poster_pay_le_charges`), and a policy and a genesis with
    which the gas pool covers the budgets. -/
@[headline "AD" "A deposit the bridge took is always credited"]
theorem deposit_always_applies {cfg : RuntimeConfig} {bridged : List ResourceId}
    {genesis : ExtendedState} {record : List L1Deposit} {list : List (Nat × ListEntry)} {n : Nat}
    (h_deployment : DepositsFromL1 bridged genesis)
    (h_record : BridgeAccepts bridged record)
    (h_pool : PoolGuardedPolicy cfg.policy)
    (h_budgets : weiPerBudgetUnit * genesis.budgets.total ≤ getBalance genesis.base 0 gasPoolActor)
    (h_pay : ∀ e ∈ list, e.2.terms.pay ≤ e.2.terms.charge)
    (h_order : depositIds list = List.range n)
    (before after : List (Nat × ListEntry)) (idx : Nat) (id : DepositId) (d : L1Deposit)
    (h_list : list = before ++ (idx, .deposit id) :: after) (h_taken : record[id]? = some d) :
    ∃ es', runtimeStep cfg (runList cfg record genesis before) idx (d.ledgerAction id) =
      .ok es' := by
  subst h_list
  have h_ids : depositIds before ++ id :: depositIds after = List.range' 0 n := by
    rw [← List.range_eq_range', ← h_order]; simp [depositIds, ListEntry.depositId?]
  obtain ⟨m, _, h_before, h_rest⟩ := List.range'_eq_append_iff.mp h_ids.symm
  have h_id : id = m := by
    have := congrArg List.head? h_rest
    cases h_len : n - m <;> simp_all [List.range'_succ]
  obtain ⟨h, h_covers, h_next⟩ := all_deposits_apply h_pool h_record before genesis m
    (credited_genesis h_deployment record) h_budgets
    (fun e he => h_pay e (List.mem_append_left _ he)) (h_deployment.fresh ▸ h_before)
    (by rw [h_deployment.fresh, Nat.zero_add, ← h_id]
        exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp h_taken).1)
  rw [h_deployment.fresh, Nat.zero_add, ← h_id] at h_next
  subst h_next
  exact next_deposit_applies h_record h h_covers idx h_taken

end LegalKernel.Runtime
