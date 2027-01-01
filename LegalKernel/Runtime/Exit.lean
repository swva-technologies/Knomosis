-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.FaultProof.WithdrawalSale
import LegalKernel.Runtime.L1Deposits

/-!
LegalKernel.Runtime.Exit: what the bridge pays once the chain is closed
(remediation plan §10.7, BF.8a; Genesis Plan §15D.6).

A chain that cannot settle any more is closed by anybody, for good
(`ClaimChain.Transaction.close`).  From then on the bridge pays everybody
against the last settled root, and nothing after that root counts:

* an account's balance of each resource, and its unspent action budget at
  the price it was bought for, to the L1 address that the inbox gave the
  account's number to;
* the money of a room to the L1 address in its charter;
* a deposit that the root does not credit, back to the depositor;
* a swap order that is not settled, what its round pays it.  A period holds
  whole rounds, so every round in a settled root is over;
* a deal that is still open, what each party gets by its result, if that was
  final when the settled turns ended, and else as if nobody had decided
  (`Deals.Deal.lastResult`);
* a withdrawal in the root, to its owner, as before (`PayoutBook`).  No
  withdrawal is sold any more.

The swap pool's reserve and what the gas pool holds beyond the budgets have no
owner on L1 and stay locked.

Whoever wants to be paid shows the cells that say what it is owed, each with
a proof against the root.  `exit_claim_sound` says that what is paid is what
the ledger owes, `exit_claim_complete` that everything it owes can be shown,
and `exit_paid_once` that nothing is paid twice.  `Runtime/ExitCover.lean`
proves that the bridge holds enough for all of it.

This module is **not** part of the trusted computing base.
-/

namespace LegalKernel.Runtime

open LegalKernel.Authority LegalKernel.Bridge LegalKernel.FaultProof
open LegalKernel.Deals (DealId Deal)
open LegalKernel.Governance (firstTreasury Turn)
open LegalKernel.Swaps (RoundId paidIn)

/-! ## What is owed -/

/-- One thing the bridge may owe after the chain is closed. -/
inductive ExitClaim
  /-- What an account holds of a resource. -/
  | balance (resource : ResourceId) (account : ActorId)
  /-- An account's unspent action budget. -/
  | budget (account : ActorId)
  /-- A deposit that was not credited. -/
  | deposit (id : DepositId)
  /-- An account's order in a swap round, by the resource it paid in. -/
  | order (round : RoundId) (fromResource : ResourceId) (account : ActorId)
  /-- What a party of an open deal gets, and its account. -/
  | deal (deal : DealId) (party : Deal.Party) (account : ActorId)
  deriving Repr, DecidableEq

/-- A payment of the bridge. -/
structure Payment where
  /-- Who gets it. -/
  to : EthAddress
  /-- What is paid. -/
  resource : ResourceId
  /-- How much. -/
  amount : Nat
  deriving Repr, DecidableEq

/-- **Whom L1 pays for an account**: the address in the charter for a room's
    account, and the address that has the number for any other.  The gas pool,
    the court and the swap pool belong to nobody, and nothing is sent to the zero
    address. -/
def payee (book : AddressBook) (es : ExtendedState) (a : ActorId) : Option EthAddress :=
  let to :=
    if a = gasPoolActor ∨ a = courtActor ∨ a = ammReserveActor then none
    else if a < firstTreasury then book.lookupRev a
    else (es.governance.room? (a - firstTreasury)).map (·.exitAddress)
  to.filter (· ≠ EthAddress.zero)

/-- The payment of `amount` to an account; `none` for nothing. -/
def payTo (book : AddressBook) (es : ExtendedState) (a : ActorId) (r : ResourceId) (amount : Nat) :
    Option Payment :=
  if amount = 0 then none else (payee book es a).map (⟨·, r, amount⟩)

namespace ExitClaim

/-- **What the bridge pays for a claim** when the last settled state is `es`,
    and the last settled turn is before `now`; `none` if it pays nothing. -/
def payment (book : AddressBook) (record : List L1Deposit) (es : ExtendedState) (now : Turn) :
    ExitClaim → Option Payment
  | balance r a => payTo book es a r (getBalance es.base r a)
  | budget a => payTo book es a 0 (weiPerBudgetUnit * es.budgets.balance a)
  | deposit id => record[id]?.bind fun d =>
    if es.bridge.consumed[id]? = none then
      payTo book es d.recipient d.resource (d.userAmount + d.poolAmount)
    else none
  | order n r a => (es.swaps.round? n).bind fun round =>
    (es.swaps.order? n r a).bind fun order =>
      payTo book es a (paidIn r) (round.round.out r order.amount)
  | deal n party a => (es.deals.deal? n).bind fun d =>
    let (account, amount) := d.due (d.lastResult now) party
    if a = account then payTo book es a d.terms.resource amount else none

/-! ## Showing it on L1 -/

/-- The cells that name an account's payee: the room's, for a room's
    account. -/
def payeeCells (a : ActorId) : List CellTag :=
  if a < firstTreasury then [] else [.room (a - firstTreasury)]

/-- The cells that say what a claim is worth. -/
def cells (record : List L1Deposit) : ExitClaim → List CellTag
  | balance r a => .balance r a :: payeeCells a
  | budget a => .budget a :: payeeCells a
  | deposit id => match record[id]? with
    | some d => .bridgeConsumed id :: payeeCells d.recipient
    | none => []
  | order n r a => .swapOrder n r a :: .swapRound n :: payeeCells a
  | deal n _ a => .deal n :: payeeCells a

/-- A cell's bytes and the proof that the state has them. -/
abbrev Opening := ByteArray × SmtMultiProof

/-- **What L1 pays for a claim that is shown to it** by the openings of its
    cells against `root`; `none` if one does not verify. -/
def shown (H : ByteArray → ByteArray) (book : AddressBook) (record : List L1Deposit)
    (root : StateCommit) (now : Turn) (c : ExitClaim) (openings : List Opening) :
    Option Payment := do
  let ts := c.cells record
  guard (openings.length = ts.length ∧
    (ts.zip openings).all fun (t, v, p) => verifyStateCell H root t v p)
  let es ← openedState (fun t => ((ts.zip openings).lookup t).map (·.1)) ts
  c.payment book record es now

/-- The openings anybody can build from the state. -/
def openings (H : ByteArray → ByteArray) (record : List L1Deposit) (es : ExtendedState)
    (c : ExitClaim) : List Opening :=
  (c.cells record).map fun t => (getCellValue es t, proveStateCells H es [t])

/-- The cells whose keys the check tells apart: the claim's and those of the
    state. -/
def keyCells (record : List L1Deposit) (es : ExtendedState) (c : ExitClaim) : List CellTag :=
  c.cells record ++ stateCellTags es

/-- Every string whose collision could let a false claim through. -/
def preimages (H : ByteArray → ByteArray) (record : List L1Deposit) (es : ExtendedState)
    (c : ExitClaim) (openings : List Opening) : List ByteArray :=
  (((c.cells record).zip openings).flatMap fun (t, v, p) =>
      v :: getCellValue es t :: (p.preimages H [openedAt H t v] ++
        smtPreimages H smtDepth (stateCellEntries H es))) ++
    (c.keyCells record es).map cellKeyPreimage

/-- What a claim is worth is read from its cells alone. -/
theorem payment_congr (book : AddressBook) (record : List L1Deposit) {es es' : ExtendedState}
    (now : Turn) (c : ExitClaim) (h : ∀ t ∈ c.cells record, cellDatum es t = cellDatum es' t) :
    c.payment book record es now = c.payment book record es' now := by
  have h_payTo (a : ActorId) (h : ∀ t ∈ payeeCells a, cellDatum es t = cellDatum es' t) :
      payTo book es a = payTo book es' a := by
    have : payee book es a = payee book es' a := by
      unfold payee
      split
      · rfl
      · split
        · rfl
        · next h_a =>
          have := h (.room (a - firstTreasury)) (by simp [payeeCells, h_a])
          have : es.governance.room? _ = es'.governance.room? _ := CellDatum.record_inj this
          rw [this]
    funext r amount
    rw [payTo, payTo, this]
  cases c with
  | balance r a =>
    have h₁ : getBalance es.base r a = getBalance es'.base r a :=
      CellDatum.amount.inj (h (.balance r a) List.mem_cons_self)
    rw [payment, payment, h₁, h_payTo a fun t ht => h t (List.mem_cons_of_mem _ ht)]
  | budget a =>
    have h₁ : es.budgets.balance a = es'.budgets.balance a :=
      CellDatum.counter.inj (h (.budget a) List.mem_cons_self)
    rw [payment, payment, h₁, h_payTo a fun t ht => h t (List.mem_cons_of_mem _ ht)]
  | deposit id =>
    simp only [payment]
    cases h_d : record[id]? with
    | none => rfl
    | some d =>
      simp only [cells, h_d] at h
      have h₁ : es.bridge.consumed[id]? = es'.bridge.consumed[id]? :=
        CellDatum.deposit.inj (h (.bridgeConsumed id) List.mem_cons_self)
      rw [Option.bind_some, Option.bind_some, h₁,
        h_payTo d.recipient fun t ht => h t (List.mem_cons_of_mem _ ht)]
  | order n r a =>
    have h₁ : es.swaps.round? n = es'.swaps.round? n :=
      CellDatum.record_inj (h (.swapRound n) (List.mem_cons_of_mem _ List.mem_cons_self))
    have h₂ : es.swaps.order? n r a = es'.swaps.order? n r a :=
      CellDatum.record_inj (h (.swapOrder n r a) List.mem_cons_self)
    rw [payment, payment, h₁, h₂,
      h_payTo a fun t ht => h t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))]
  | deal n party a =>
    have h₁ : es.deals.deal? n = es'.deals.deal? n :=
      CellDatum.record_inj (h (.deal n) List.mem_cons_self)
    rw [payment, payment, h₁, h_payTo a fun t ht => h t (List.mem_cons_of_mem _ ht)]

/-- The keys of a claim's cells fit. -/
theorem cells_keyBounded {record : List L1Deposit} (h_ids : record.length ≤ 2 ^ 64)
    (c : ExitClaim) : ∀ t ∈ c.cells record, t.KeyBounded := by
  have h_payee (a : ActorId) (id : Nat) : .bridgeConsumed id ∉ payeeCells a ∧
      .bridgePending id ∉ payeeCells a := by unfold payeeCells; split <;> simp
  refine fun t ht => CellTag.keyBounded_of_bridge ?_ ?_ <;> rintro id rfl <;> cases c
  case refine_1.deposit d =>
    cases h_d : record[d]? with
    | none => simp [cells, h_d] at ht
    | some x =>
      obtain rfl : id = d := by simpa [cells, h_d, h_payee] using ht
      have := (List.getElem?_eq_some_iff.mp h_d).1
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le this h_ids) (by decide)
  case refine_2.deposit d => cases h_d : record[d]? <;> simp [cells, h_d, h_payee] at ht
  all_goals simp [cells, h_payee] at ht

/-- The openings of a list of cells that all have the state's bytes read as the
    state does. -/
private theorem lookup_openings (es : ExtendedState) :
    ∀ (ts : List CellTag) (openings : List Opening), openings.length = ts.length →
      (∀ x ∈ ts.zip openings, x.2.1 = getCellValue es x.1) →
        ∀ t ∈ ts, ((ts.zip openings).lookup t).map (·.1) = some (getCellValue es t)
  | t :: ts, o :: openings, h_len, h, u, h_u => by
    rw [List.zip_cons_cons, List.lookup_cons]
    split
    · next h_eq =>
      rw [eq_of_beq h_eq]
      exact congrArg some (h (t, o) List.mem_cons_self)
    · next h_ne =>
      refine lookup_openings es ts openings (Nat.succ.inj h_len)
        (fun x hx => h x (List.mem_cons_of_mem _ hx)) u ((List.mem_cons.mp h_u).resolve_left ?_)
      rintro rfl
      simp at h_ne

/-- Openings that have the state's bytes and verify pay what the state owes. -/
private theorem shown_eq {H : ByteArray → ByteArray} {book : AddressBook}
    {record : List L1Deposit} {es : ExtendedState} {root : StateCommit} {c : ExitClaim}
    {now : Turn} {openings : List Opening} (h_bounds : ExtendedState.CanonicalBounds es)
    (h_len : openings.length = (c.cells record).length)
    (h_all : ((c.cells record).zip openings).all fun (t, v, p) => verifyStateCell H root t v p)
    (h : ∀ x ∈ (c.cells record).zip openings, x.2.1 = getCellValue es x.1) :
    c.shown H book record root now openings = c.payment book record es now := by
  obtain ⟨es', h_es', h_datum⟩ := openedState_of_reads es h_bounds _ (c.cells record)
    (lookup_openings es _ openings h_len h)
  unfold shown
  simp only [h_es', guard, h_len, h_all, and_self, ite_true]
  exact payment_congr book record now c h_datum

/-- **The bridge pays only what the ledger owes.**  If a claim's openings pass
    against a state's root, what is paid is what that state owes by it. -/
@[headline "BF" "The exit pays only what the ledger owes"]
theorem exit_claim_sound {H : ByteArray → ByteArray} (hH : Hash32 H) (book : AddressBook)
    (record : List L1Deposit) (es : ExtendedState) (now : Turn) (c : ExitClaim)
    (openings : List Opening) (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_ids : record.length ≤ 2 ^ 64)
    (h_cf : CollisionFreeOn (c.preimages H record es openings) (cutHash H)) (p : Payment)
    (h : c.shown H book record (commitExtendedStateWith H es) now openings = some p) :
    c.payment book record es now = some p := by
  have h_shown := h
  obtain ⟨_, h_guard, -⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h_len, h_all⟩ : openings.length = (c.cells record).length ∧
      ((c.cells record).zip openings).all fun (t, v, p) =>
        verifyStateCell H (commitExtendedStateWith H es) t v p := by
    unfold guard at h_guard
    split at h_guard
    · assumption
    · cases h_guard
  obtain ⟨h_distinct, h_key⟩ := separated_shown hH
    (keyInjective_shown h_wf (cells_keyBounded h_ids c)
      ((collisionFreeOn_of_cutHash h_cf).mono fun _ hx => List.mem_append_right _ hx))
  rw [← shown_eq h_bounds h_len h_all fun x hx => ?_]
  · exact h_shown
  · refine verifyStateCell_sound hH es x.1 x.2.1 x.2.2 h_distinct
      (h_key _ (List.of_mem_zip hx).1) (h_cf.mono fun _ hy => ?_) (List.all_eq_true.mp h_all x hx)
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, hx, hy⟩)

/-- **Whatever the ledger owes can be shown**: the openings anybody can build
    from the last settled state pass, and the bridge pays what is owed. -/
@[headline "BF" "Everything the ledger owes can be claimed at the exit"]
theorem exit_claim_complete {H : ByteArray → ByteArray} (hH : Hash32 H) (book : AddressBook)
    (record : List L1Deposit) (es : ExtendedState) (now : Turn) (c : ExitClaim)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_ids : record.length ≤ 2 ^ 64)
    (h_cf : CollisionFreeOn ((c.keyCells record es).map cellKeyPreimage) H) :
    c.shown H book record (commitExtendedStateWith H es) now (c.openings H record es) =
      c.payment book record es now := by
  obtain ⟨h_distinct, h_key⟩ := separated_shown hH
    (keyInjective_shown h_wf (cells_keyBounded h_ids c) h_cf)
  have h_zip : (c.cells record).zip (c.openings H record es) =
      (c.cells record).map fun t => (t, getCellValue es t, proveStateCells H es [t]) := by
    unfold openings
    induction c.cells record with
    | nil => rfl
    | cons t ts ih => rw [List.map_cons, List.map_cons, List.zip_cons_cons, ih]
  refine shown_eq h_bounds (List.length_map _) ?_ fun x hx => ?_
  · rw [h_zip, List.all_map]
    exact List.all_eq_true.mpr fun t ht =>
      verifyStateCell_proveStateCells hH es t h_distinct (h_key t ht)
  · rw [h_zip] at hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    rfl

end ExitClaim

/-! ## The book -/

/-- What the bridge keeps of its payments. -/
structure ExitBook where
  /-- The withdrawals: sold and paid. -/
  withdrawals : PayoutBook := {}
  /-- The last settled root and the first turn after it, once the chain is
      closed. -/
  closed : Option (StateCommit × Turn) := none
  /-- What was paid after that, the newest first. -/
  paid : List (ExitClaim × Payment) := []
  deriving Repr, DecidableEq

namespace ExitBook

/-- What the exit has paid of a resource. -/
def paidOut (b : ExitBook) (r : ResourceId) : Nat :=
  (b.paid.map fun p => if p.2.resource = r then p.2.amount else 0).sum

/-- What anybody may ask of the bridge. -/
inductive Call where
  /-- Buy a withdrawal, or have one paid. -/
  | withdrawal (c : PayoutBook.Call)
  /-- Close the bridge.  It asks the claim chain, which says whether it may,
      which root settled last, and which turn comes after it. -/
  | close (root : StateCommit) (now : Turn)
  /-- Have a claim paid. -/
  | exit (claim : ExitClaim) (openings : List ExitClaim.Opening)
  deriving Repr

/-- **What a call does**; `none` if it is refused. -/
def act (H : ByteArray → ByteArray) (book : AddressBook) (record : List L1Deposit) (b : ExitBook) :
    Call → Option ExitBook
  | .withdrawal c => do
    guard (c.isBuy = true → b.closed = none)
    let withdrawals ← b.withdrawals.act H c
    some { b with withdrawals }
  | .close root now => do
    guard (b.closed = none)
    some { b with closed := some (root, now) }
  | .exit claim openings => do
    let (root, now) ← b.closed
    guard (b.paid.all (·.1 ≠ claim))
    let p ← claim.shown H book record root now openings
    some { b with paid := (claim, p) :: b.paid }

/-- A run of calls.  One that is refused changes nothing. -/
def run (H : ByteArray → ByteArray) (book : AddressBook) (record : List L1Deposit) (b : ExitBook)
    (calls : List Call) : ExitBook :=
  calls.foldl (fun b c => (b.act H book record c).getD b) b

/-- What a call shows the bridge is true of the last settled state `es`, whose
    root is `root` and whose last turn is the one before `now`.  For the ledger's own roots, `withdrawal_claim_sound` and
    `exit_claim_sound` say so. -/
def Call.OfLedger (H : ByteArray → ByteArray) (book : AddressBook) (record : List L1Deposit)
    (es : ExtendedState) (root : StateCommit) (now : Turn) : Call → Prop
  | .withdrawal c => c.OfLedger H es
  | .close root' now' => root' = root ∧ now' = now
  | .exit claim openings => ∀ p, claim.shown H book record root now openings = some p →
      claim.payment book record es now = some p

/-- What holds after every run. -/
private structure Good (H : ByteArray → ByteArray) (book : AddressBook) (record : List L1Deposit)
    (es : ExtendedState) (root : StateCommit) (now : Turn) (b : ExitBook) : Prop where
  withdrawals : ∃ calls : List PayoutBook.Call, (∀ c ∈ calls, c.OfLedger H es) ∧
    b.withdrawals = PayoutBook.run H {} calls
  root : ∀ r, b.closed = some r → r = (root, now)
  once : (b.paid.map (·.1)).Nodup
  owed : ∀ p ∈ b.paid, p.1.payment book record es now = some p.2

/-- A call keeps it. -/
private theorem Good.act {H : ByteArray → ByteArray} {book : AddressBook}
    {record : List L1Deposit} {es : ExtendedState} {root : StateCommit} {now : Turn} {b b' : ExitBook}
    {c : Call} (g : Good H book record es root now b) (h_c : c.OfLedger H book record es root now)
    (h : b.act H book record c = some b') : Good H book record es root now b' := by
  cases c with
  | withdrawal c =>
    obtain ⟨-, h⟩ := guard_bind_eq_some.mp h
    obtain ⟨w, h_w, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨calls, h_calls, h_run⟩ := g.withdrawals
    refine ⟨⟨calls ++ [c], fun x hx => ?_, ?_⟩, g.root, g.once, g.owed⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact h_calls x hx
      · exact List.mem_singleton.mp hx ▸ h_c
    · unfold PayoutBook.run at h_run ⊢
      rw [List.foldl_append, ← h_run]
      show w = (b.withdrawals.act H c).getD _
      rw [h_w]; rfl
  | close root' now' =>
    obtain ⟨-, h⟩ := guard_bind_eq_some.mp h
    cases h
    exact ⟨g.withdrawals, fun r h_r => (Option.some.inj h_r).symm.trans
      (Prod.ext h_c.1 h_c.2), g.once, g.owed⟩
  | exit claim openings =>
    obtain ⟨⟨root', now'⟩, h_root, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨h_new, h⟩ := guard_bind_eq_some.mp h
    obtain ⟨p, h_p, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    cases g.root _ h_root
    refine ⟨g.withdrawals, g.root, ?_, fun x hx => ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun h_mem => ?_, g.once⟩
      obtain ⟨x, hx, h_eq⟩ := List.mem_map.mp h_mem
      exact of_decide_eq_true (List.all_eq_true.mp h_new x hx) h_eq
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact h_c p h_p
      · exact g.owed x hx

/-- So does a run. -/
private theorem good_run {H : ByteArray → ByteArray} {book : AddressBook}
    {record : List L1Deposit} {es : ExtendedState} {root : StateCommit} {now : Turn} (calls : List Call)
    (h : ∀ c ∈ calls, c.OfLedger H book record es root now) :
    Good H book record es root now (run H book record {} calls) := by
  suffices ∀ (calls : List Call) (b : ExitBook), Good H book record es root now b →
      (∀ c ∈ calls, c.OfLedger H book record es root now) →
        Good H book record es root now (run H book record b calls) from
    this calls {} ⟨⟨[], nofun, rfl⟩, nofun, List.nodup_nil, nofun⟩ h
  intro calls
  induction calls with
  | nil => exact fun _ g _ => g
  | cons c calls ih =>
    intro b g h
    refine ih ((b.act H book record c).getD b) ?_ fun c' hc => h c' (List.mem_cons_of_mem _ hc)
    cases h_act : b.act H book record c with
    | none => exact g
    | some b' => exact g.act (h c List.mem_cons_self) h_act

/-- What is paid of the withdrawals is no more than the ledger let go of. -/
theorem withdrawals_covered {H : ByteArray → ByteArray} {book : AddressBook}
    {record : List L1Deposit} {es : ExtendedState} {root : StateCommit} {now : Turn} (calls : List Call)
    (h : ∀ c ∈ calls, c.OfLedger H book record es root now) (r : ResourceId) :
    (run H book record {} calls).withdrawals.paidOut r ≤ totalWithdrawn es r := by
  obtain ⟨payouts, h_payouts, h_eq⟩ := (good_run calls h).withdrawals
  rw [h_eq]
  exact (PayoutBook.sale_leaves_escrow payouts h_payouts).2 r

/-- **The exit pays each thing once.**  Whatever is asked of the bridge, in
    whatever order, before the chain is closed and after: no withdrawal is paid
    twice and no claim either; each withdrawal is the ledger's and went to its
    owner, and each claim was paid what the last settled state owes by it. -/
@[headline "BF" "The exit pays each thing once"]
theorem exit_paid_once {H : ByteArray → ByteArray} (book : AddressBook) (record : List L1Deposit)
    (es : ExtendedState) (root : StateCommit) (now : Turn) (calls : List Call)
    (h : ∀ c ∈ calls, c.OfLedger H book record es root now) :
    let b := run H book record {} calls
    (b.withdrawals.paid.map (·.wd.wdId)).Nodup ∧ (b.paid.map (·.1)).Nodup ∧
      (∀ p ∈ b.withdrawals.paid,
        es.bridge.pending[p.wd.wdId]? = some p.wd ∧ p.to = b.withdrawals.ownerOf p.wd) ∧
      ∀ p ∈ b.paid, p.1.payment book record es now = some p.2 := by
  have g := good_run calls h
  obtain ⟨payouts, h_payouts, h_eq⟩ := g.withdrawals
  have := PayoutBook.withdrawal_paid_once payouts h_payouts
  rw [← h_eq] at this
  exact ⟨this.1, g.once, this.2, g.owed⟩

end ExitBook
end LegalKernel.Runtime
