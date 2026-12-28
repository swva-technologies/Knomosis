<!--
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-->

# Statement packet SP5: deals and juries

Remediation plan §4.3 and §12.4; design note `docs/planning/jury_design.md`.

## Review record

- **2026-12-27.**  The owner approved the nine statements as written.
- **2026-12-27.**  The owner approved the nine statements over runs of the
  runtime, the four of the exit, and the three headlines that now name the
  field `deals`.
- **2026-12-28.**  The owner chose the jury fixes on cards: the jury fixed when
  a deal is opened, the draw from a fixed block, fifteen jurors on appeal and
  24 days.  The owner approved the two new headlines and the three
  changed ones below.  The
  statements on the model, and the model, stay as they were approved: they
  record the laws before these fixes.

The first nine speak of the model at the end of this packet, which has no
signatures, action prices, assets or encodings.  JL.2 restates them over runs
of the runtime, as SP2g's are.
Seven are proved on the model; two were only tested, on 300,000 attempted
random actions.

`Reached c now s` says that the laws lead from the empty state to `s`, the
last action being no later than turn `now`.  `c` is what L1 gives: the
randomness of each period, and the hash that draws from it.

## The statements on the model

### `deal_always_closes`
status: approved · unit: JL.2 · on the model: proved

Whoever is silent, the money does not stay stuck.

```lean
theorem deal_always_closes {c : Chance} {now : Nat} {s : St} (h : Reached c now s)
    {n : DealId} {d : Deal} (hd : s.deals[n]? = some d)
    (ht : d.terms.last + answer + 2 * limit + day ≤ now) (anyone : Acc) :
    ∃ split, (apply c now anyone s (.close n split)).isSome
```

### `close_pays_what_is_held`
status: approved · unit: JL.2 · on the model: proved

No ending creates money, loses money, or pays from another deal.

```lean
theorem close_pays_what_is_held {c : Chance} {now : Nat} {s s' : St} (h : Reached c now s)
    {n : DealId} {d : Deal} (hd : s.deals[n]? = some d) {signer : Acc} {split : List (Acc × Nat)}
    (hc : apply c now signer s (.close n split) = some s') :
    (split.map (·.2)).sum = d.held
```

### `ruling_is_an_offer`
status: approved · unit: JL.2 · on the model: proved

Jurors cannot invent a result.

```lean
theorem ruling_is_an_offer {d : Deal} {now : Nat} (h : d.Good now) {res : Deal.Result} {l : Side}
    (hr : d.result now = some res) (hl : res.loser = some l) :
    d.offer l.other = some res.share
```

### `loser_pays`
status: approved · unit: JL.2 · on the model: proved

After a ruling the winner loses nothing to fees. By the theorem on what is held, the loser pays them.

```lean
theorem loser_pays {d : Deal} {res : Deal.Result} :
    (res.loser = some .payee → (d.split res)[0]? =
        some (d.terms.payer, d.terms.amount - res.share + d.terms.deposit)) ∧
    (res.loser = some .payer → d.byPayee.isSome → (d.split res)[1]? =
        some (d.terms.payee, res.share + d.terms.deposit))
```

### `result_final`
status: approved · unit: JL.2 · on the model: proved

Nobody can wait for a better answer.

```lean
theorem result_final {d : Deal} {now t : Nat} {res : Deal.Result}
    (hr : d.result now = some res) (ht : now ≤ t) : d.result t = some res
```

### `juror_is_drawn`
status: approved · unit: JL.2 · on the model: proved

Nobody chooses a juror, and no side judges its own case.

```lean
theorem juror_is_drawn {c : Chance} {now : Nat} {s s' : St} {signer : Acc} {n : DealId}
    {ap : Bool} {seat place : Nat} {choice : Side} {pay : Nat}
    (h : apply c now signer s (.ballot n ap seat place choice pay) = some s') :
    ∃ d r m, s.deals[n]? = some d ∧
      d.round ap = some r ∧
      s.places[(d.terms.pool, place)]? = some m ∧ m.actor = signer ∧ m.since + standing ≤ r.start ∧
      r.drawn c n ap seat = some place ∧ (r.start / period + 1 < r.drawPeriod) ∧
      signer ≠ d.terms.payer ∧ signer ≠ d.terms.agent ∧ signer ≠ d.terms.payee ∧
      s.ballots[(n, signer)]? = none ∧ s'.ballots[(n, signer)]? = some choice
```

### `ballot_stays`
status: approved · unit: JL.2 · on the model: proved

With `juror_is_drawn`, whose ballot must be the first: one vote for a person, the appeal included.

```lean
theorem ballot_stays {c : Chance} {now : Nat} {s s' : St} {signer : Acc} {a : Act}
    (h : apply c now signer s a = some s') {k : DealId × Acc} {v : Side}
    (hk : s.ballots[k]? = some v) : s'.ballots[k]? = some v
```

### `CourtHoldsWhatItOwes`
status: approved · unit: JL.2 · on the model: tested, not proved

The court's balance is what its deals hold. In 300,000 attempted actions it never failed.

```lean
def CourtHoldsWhatItOwes : Prop :=
  ∀ (c : Chance) (now : Nat) (w : World), WorldReached c now w → w.get court = w.st.owed
```

### `TallyIsBallots`
status: approved · unit: JL.2 · on the model: tested, not proved

A tally is the ballots cast. Tested in the same runs.

```lean
def TallyIsBallots : Prop :=
  ∀ (c : Chance) (now : Nat) (s : St), Reached c now s → ∀ (n : DealId) (d : Deal), s.deals[n]? = some d →
    d.first.elim 0 (·.cast) + d.appeal.elim 0 (·.1.cast)
      = (s.ballots.toList.filter (·.1.1 = n)).length
```

## The statements over runs

What JL.2 and JL.3 prove about the runtime.  `runtimeFold cfg p log` is the
state after `log` was submitted from `p`, and `runtimeFoldLogged` what was
accepted of it.  `CourtGuardedPolicy` says that nobody signs for
the court, and that no action but a deal's takes money from it; the binary's policy has it
(`binaryTable_courtGuarded`).  A run starts without deals and stays below
position 2^64.

### `deal_always_closes`
status: approved · proved: `LegalKernel/Runtime/DealReachable.lean`

Adds that the court has the money that the closing pays.  24 days, not 18: a jury has ten days to decide, not seven, so that the jurors drawn first have a whole week alone.

```lean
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
        getBalance (runtimeFold cfg p log).state.base d.terms.resource courtActor
```

### `close_pays_what_is_held`
status: approved · proved: `LegalKernel/Runtime/DealReachable.lean`

Also names the resource.  A closing no longer names the pool, which it does not touch.

```lean
theorem close_pays_what_is_held (cfg : RuntimeConfig) (hguard : CourtGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction)) (h_empty : p.state.deals = .empty)
    (h_fits : (runtimeFold cfg p log).idx ≤ 2 ^ 64) {n : DealId} {d : Deal}
    (hd : (runtimeFold cfg p log).state.deals.deal? n = some d) {now : Turn} {signer : ActorId}
    {resource : ResourceId} {payee appellant : ActorId}
    {toPayer toPayee toAppellant : Amount}
    (h_close : (nextDeals now (.deal (.close n resource payee appellant toPayer toPayee
      toAppellant)) signer (runtimeFold cfg p log).state.deals).isSome) :
    resource = d.terms.resource ∧ toPayer + toPayee + toAppellant = d.held
```

### `ruling_is_an_offer`
status: approved · unit: JL.2 · proved: `LegalKernel/Deals/Book.lean`

Unchanged.  `deals_kept` proves `Deal.Good` of every deal of a run.

```lean
theorem ruling_is_an_offer {d : Deal} {now : Nat} (h : d.Good now) {t : Turn} {res : Result}
    {l : Side} (hr : d.result t = some res) (hl : res.loser = some l) :
    d.offer l.other = some res.share
```

### `loser_pays`
status: approved · unit: JL.2 · proved: `LegalKernel/Deals/Book.lean`

Unchanged.

```lean
theorem loser_pays {d : Deal} {res : Result} :
    (res.loser = some .payee →
      (d.split res).1 = d.terms.amount - res.share + d.terms.deposit) ∧
    (res.loser = some .payer → d.byPayee.isSome →
      (d.split res).2.1 = res.share + d.terms.deposit)
```

### `result_final`
status: approved · unit: JL.2 · proved: `LegalKernel/Deals/Book.lean`

Unchanged.

```lean
theorem result_final {d : Deal} {now later : Turn} {res : Result}
    (hr : d.result now = some res) (h_le : now ≤ later) : d.result later = some res
```

### `juror_is_drawn`
status: approved · proved: `LegalKernel/Runtime/DealReachable.lean`

The juror joined 28 days before the deal was opened, not before its jury was called, and the draw is among the places that the pool had when the deal was opened.  The ballot names L1's randomness: `ballot_names_l1_draw` (`Runtime/ActionList.lean`) proves that it is the number of the block that draws for that period.

```lean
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
      es.deals.ballot? n st.signer = none ∧ es'.deals.ballot? n st.signer = some choice
```

### `jury_fixed_at_opening`
status: approved · proved: `LegalKernel/Runtime/DealReachable.lean`

New.  Whatever a pool's keeper does after a deal is open, nobody who could not judge it becomes able to, and nobody who could stops, except by their own action.

```lean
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
            st.action = .deal (.setPlace d.terms.pool place 0))
```

### `draw_from_fixed_block`
status: approved · proved: `LegalKernel/Runtime/ActionList.lean`

New.  The number that draws a period's jurors and sequencers is the randomness of one fixed block of the period before, block 300 of its 1,800.  Any caller can show that block to the contract, and none can choose another.

```lean
theorem draw_from_fixed_block (R : InboxRules) (calls : List L1Call) {period random : Nat}
    (h : (period, random) ∈ (ofCalls R calls).draws) :
    ∃ before, period = before + 1 ∧ random = R.random (drawBlock before) ∧
      ∃ c ∈ calls, drawBlock before < c.block ∧ c.block < turnOpens (period * periodTurns)
```

### `juror_votes_once`
status: approved · unit: JL.2 · proved: `LegalKernel/Runtime/DealReachable.lean`

Replaces `ballot_stays`: no ballot of the same juror in the same deal is logged twice, the appeal included.

```lean
theorem juror_votes_once (cfg : RuntimeConfig) (p : ReplayPoint) (log : List (Nat × LedgerAction)) :
    ((runtimeFoldLogged cfg p log).filterMap dealBallot).Nodup
```

### `court_holds_what_it_owes`
status: approved · unit: JL.2 · proved: `LegalKernel/Runtime/DealReachable.lean`

Now proved, for every resource.  The court can have more than it owes, because anybody can send it money, so this is `≤` and not `=`.

```lean
theorem court_holds_what_it_owes (cfg : RuntimeConfig) (hguard : CourtGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction)) (h_empty : p.state.deals = .empty)
    (h_fits : (runtimeFold cfg p log).idx ≤ 2 ^ 64) (r : ResourceId) :
    (runtimeFold cfg p log).state.deals.owed r ≤
      getBalance (runtimeFold cfg p log).state.base r courtActor
```

### `tally_is_ballots`
status: approved · unit: JL.2 · proved: `LegalKernel/Runtime/DealReachable.lean`

Now proved.  The count is of the ballots that the run logged.

```lean
theorem tally_is_ballots (cfg : RuntimeConfig) (hguard : CourtGuardedPolicy cfg.policy)
    (p : ReplayPoint) (log : List (Nat × LedgerAction)) (h_empty : p.state.deals = .empty)
    (h_rooms : p.state.governance = .empty) (h_fits : (runtimeFold cfg p log).idx ≤ 2 ^ 64)
    {n : DealId} {d : Deal} (hd : (runtimeFold cfg p log).state.deals.deal? n = some d) :
    d.first.elim 0 (·.cast) + d.appeal.elim 0 (·.1.cast) =
      ((runtimeFoldLogged cfg p log).filterMap dealBallot |>.filter (·.1 = n)).length
```

## The exit, now with deals

A closed chain pays an open deal's parties by its result, if that was final
when the settled turns ended, and else as if nobody had decided
(`Deal.lastResult`).  Whether a result was final depends on the turn, so four
statements of SP4 get one more argument.

### `exit_claim_sound`
status: approved · unit: JL.3 · proved: `LegalKernel/Runtime/Exit.lean`

Adds `now`, the first turn after the last settled one.

```lean
theorem exit_claim_sound {H : ByteArray → ByteArray} (hH : Hash32 H) (book : AddressBook)
    (record : List L1Deposit) (es : ExtendedState) (now : Turn) (c : ExitClaim)
    (openings : List Opening) (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_ids : record.length ≤ 2 ^ 64)
    (h_cf : CollisionFreeOn (c.preimages H record es openings) (cutHash H)) (p : Payment)
    (h : c.shown H book record (commitExtendedStateWith H es) now openings = some p) :
    c.payment book record es now = some p
```

### `exit_claim_complete`
status: approved · unit: JL.3 · proved: `LegalKernel/Runtime/Exit.lean`

The same.

```lean
theorem exit_claim_complete {H : ByteArray → ByteArray} (hH : Hash32 H) (book : AddressBook)
    (record : List L1Deposit) (es : ExtendedState) (now : Turn) (c : ExitClaim)
    (h_wf : StateCellsWellFormed es) (h_bounds : ExtendedState.CanonicalBounds es)
    (h_ids : record.length ≤ 2 ^ 64)
    (h_cf : CollisionFreeOn ((c.keyCells record es).map cellKeyPreimage) H) :
    c.shown H book record (commitExtendedStateWith H es) now (c.openings H record es) =
      c.payment book record es now
```

### `exit_paid_once`
status: approved · unit: JL.3 · proved: `LegalKernel/Runtime/Exit.lean`

The same.

```lean
theorem exit_paid_once {H : ByteArray → ByteArray} (book : AddressBook) (record : List L1Deposit)
    (es : ExtendedState) (root : StateCommit) (now : Turn) (calls : List Call)
    (h : ∀ c ∈ calls, c.OfLedger H book record es root now) :
    let b := run H book record {} calls
    (b.withdrawals.paid.map (·.wd.wdId)).Nodup ∧ (b.paid.map (·.1)).Nodup ∧
      (∀ p ∈ b.withdrawals.paid,
        es.bridge.pending[p.wd.wdId]? = some p.wd ∧ p.to = b.withdrawals.ownerOf p.wd) ∧
      ∀ p ∈ b.paid, p.1.payment book record es now = some p.2
```

### `exit_covered`
status: approved · unit: JL.3 · proved: `LegalKernel/Runtime/ExitCover.lean`

The same, and three new conditions: nobody but a deal takes money from the court (`h_court`; the binary's policy guarantees it), the ledger starts without deals (`h_deals`), and positions are below 2^64 (`h_fits`; a deployment would need 64 billion years to pass it).

```lean
theorem exit_covered {H : ByteArray → ByteArray} {cfg : RuntimeConfig} {T : PolicyTable}
    {bridged : List ResourceId} {genesis : ExtendedState} {record : List L1Deposit}
    {list : List (Nat × ListEntry)}
    (h_deployment : DepositsFromL1 cfg T bridged genesis)
    (h_record : BridgeAccepts bridged record)
    (h_pool : PoolGuardedPolicy cfg.policy) (h_reserve : ReserveGuardedPolicy cfg.policy)
    (h_court : CourtGuardedPolicy cfg.policy)
    (h_budgets : weiPerBudgetUnit * genesis.budgets.total ≤ getBalance genesis.base 0 gasPoolActor)
    (h_swaps : genesis.swaps = .empty) (h_deals : genesis.deals = .empty)
    (h_order : list.Pairwise (·.1 < ·.1)) (h_fits : ∀ e ∈ list, e.1 < 2 ^ 64)
    (h_pay : ∀ e ∈ list, e.2.terms.pay ≤ e.2.terms.charge)
    (book : AddressBook) (root : StateCommit) (now : Turn) (calls : List ExitBook.Call)
    (h_calls : ∀ c ∈ calls, c.OfLedger H book record (runList cfg record genesis list) root now) :
    let b := ExitBook.run H book record {} calls
    ∀ r ∈ bridged, b.withdrawals.paidOut r + b.paidOut r ≤ depositedOnL1 record r
```

## Statements that name more fields

`treasury_outflow_requires_enactment` keeps its text; what it counts
(`payoutFrom`) now includes the money that a room puts into a deal.
`localPolicy_meta_action_independent`, `queued_ignores_nonce` and
`queued_needs_no_budget` list the parts of a state, and so also name `deals`.

## Definitions they use

`Deal.Good` holds of every deal in a reached state (proved on the model), so
the hypothesis of `ruling_is_an_offer` is no restriction.

```lean
/-- The states that the laws reach from an empty ledger, with the turn of the
    last action. -/
inductive Reached (c : Chance) : Nat → St → Prop
  | start (now : Nat) : Reached c now {}
  | wait {now t : Nat} {s : St} : Reached c now s → now ≤ t → Reached c t s
  | act {now : Nat} {s s' : St} (signer : Acc) (a : Act) :
      Reached c now s → apply c now signer s a = some s' → Reached c now s'

/-- How far a round is, and that its votes fit its size. -/
structure Round.Good (r : Round) (appeal : Bool) (now : Nat) : Prop where
  started : r.start ≤ now
  fits : r.cast ≤ size appeal
  undecided : r.decided = none → 2 * r.forPayer < size appeal ∧ 2 * r.forPayee < size appeal
  timely : ∀ t w, r.decided = some (t, w) → r.start ≤ t ∧ t < r.start + limit ∧ t ≤ now

/-- What holds of every deal the ledger keeps. -/
structure Deal.Good (d : Deal) (now : Nat) : Prop where
  valid : d.terms.valid
  payer : ∀ x, d.byPayer = some x → x ≤ d.terms.amount
  payee : ∀ x, d.byPayee = some x → x ≤ d.terms.amount
  offered : (d.byPayer.isSome ∨ d.byPayee.isSome) → d.offered < d.terms.last ∧ d.offered ≤ now
  first : ∀ r, d.first = some r → r.Good false now ∧ d.byPayer.isSome ∧ d.byPayee.isSome ∧
    r.start < d.offered + answer
  appeal : ∀ r a, d.appeal = some (r, a) → r.Good true now ∧
    ∃ f t w, d.first = some f ∧ f.decided = some (t, w) ∧ r.start < t + day

/-- The ledgers that the actions reach from one where the court holds nothing. -/
inductive WorldReached (c : Chance) : Nat → World → Prop
  | start (now : Nat) (w : World) : w.st = {} → w.get court = 0 → WorldReached c now w
  | wait {now t : Nat} {w : World} : WorldReached c now w → now ≤ t → WorldReached c t w
  | act {now : Nat} {w w' : World} (signer : Acc) (a : Act) : signer ≠ court →
      WorldReached c now w → w.step c now signer a = some w' → WorldReached c now w'

/-- What the court owes. -/
def St.owed (s : St) : Nat := (s.deals.toList.map (·.2.held)).sum
```

## The model

```lean
import LegalKernel.Governance.Action
/-! A runnable model of held deals and their juries (design draft). -/
namespace LegalKernel.Deals
open Std LegalKernel.Governance

abbrev Acc := Nat
/-- Turns in a day, and in a period of L1 randomness. -/
def day : Nat := 240
def period : Nat := 60
/-- Turns to answer the other side's offer, for a jury to decide, and between
    joining a pool and the first case. -/
def answer : Nat := 3 * day
def limit : Nat := 7 * day
def standing : Nat := 28 * day

/-- The account that holds every deal's money; no key is ever written for it. -/
def court : Acc := 2
inductive Side | payer | payee deriving Repr, DecidableEq, Inhabited
def Side.other : Side → Side | .payer => .payee | .payee => .payer
/-- Three jurors, and seven on appeal. -/
def size (appeal : Bool) : Nat := if appeal then 7 else 3

structure Pool where
  keeper : Acc
  places : Nat := 0
  maxDeal : Nat
  maxOpen : Nat
  opened : Nat := 0
  deriving Repr, DecidableEq
structure Place where
  actor : Acc
  since : Nat
  /-- The turn its juror left in. -/
  left : Option Nat := none
  deriving Repr, DecidableEq
structure Terms where
  payer : Acc
  /-- Who acts for the payer: itself, or a person its room named. -/
  agent : Acc
  payee : Acc
  pool : Nat
  amount : Nat
  /-- What the payee gets if nobody decides. -/
  fallback : Nat
  /-- The turn from which a deal nobody contested is paid by `fallback`. -/
  last : Nat
  minPay : Nat
  deriving Repr, DecidableEq
structure Round where
  /-- The turn the case or the appeal was complete in. -/
  start : Nat
  /-- How many places the pool had then. -/
  places : Nat
  forPayer : Nat := 0
  forPayee : Nat := 0
  /-- When one side had enough votes, and which. -/
  decided : Option (Nat × Side) := none
  deriving Repr, DecidableEq
def Round.cast (r : Round) : Nat := r.forPayer + r.forPayee
def Round.votes (r : Round) : Side → Nat | .payer => r.forPayer | .payee => r.forPayee

structure Deal where
  terms : Terms
  accepted : Bool := false
  /-- The payee's share that each side offers. -/
  byPayer : Option Nat := none
  byPayee : Option Nat := none
  /-- The turn of the first offer. -/
  offered : Nat := 0
  first : Option Round := none
  /-- The appeal's jury, and who appealed. -/
  appeal : Option (Round × Acc) := none
  deriving Repr, DecidableEq

/-- The most a jury of three can cost a side, which it deposits. -/
def Terms.deposit (t : Terms) : Nat := 3 * max t.minPay (t.amount / 30)

namespace Deal
def offer (d : Deal) : Side → Option Nat | .payer => d.byPayer | .payee => d.byPayee
/-- The first jury's round, or the appeal's. -/
def round (d : Deal) (appeal : Bool) : Option Round :=
  if appeal then d.appeal.map (·.1) else d.first
def gap (d : Deal) : Nat := d.byPayee.getD 0 - d.byPayer.getD 0
/-- A juror's pay: a thirtieth of the gap, so three get a tenth. -/
def pay (d : Deal) : Nat := max d.terms.minPay (d.gap / 30)
/-- The offers meet, or are no further apart than a jury costs. -/
def meets (d : Deal) : Bool := d.gap ≤ 3 * d.terms.minPay
def bond (d : Deal) : Nat := 7 * d.pay

/-- How a deal ends: the payee's share, and who lost a jury's ruling. -/
structure Result where
  share : Nat
  loser : Option Side := none
  deriving Repr, DecidableEq
def rule (d : Deal) (w : Side) : Result := ⟨(d.offer w).getD 0, some w.other⟩

/-- **How the deal ends**, once that is final in turn `now`. -/
def result (d : Deal) (now : Nat) : Option Result :=
  match d.first with
  | none =>
    match d.byPayer, d.byPayee with
    | none, none => if d.terms.last ≤ now then some ⟨if d.accepted then d.terms.fallback else 0, none⟩ else none
    | some x, none | none, some x => if d.offered + answer ≤ now then some ⟨x, none⟩ else none
    | some b, some a => some ⟨(a + b) / 2, none⟩
  | some r =>
    match r.decided with
    | none => if r.start + limit ≤ now then some ⟨d.terms.fallback, none⟩ else none
    | some (t, w) =>
      match d.appeal with
      | none => if t + day ≤ now then some (d.rule w) else none
      | some (r₂, _) =>
        match r₂.decided with
        | some (_, w₂) => some (d.rule w₂)
        | none => if r₂.start + limit ≤ now then some (d.rule w) else none

/-- What a side gives up when it ends the deal itself: the payer takes the
    payee's offer, or pays everything; the payee takes the payer's, or nothing. -/
def giveUp (d : Deal) : Side → Result
  | .payer => ⟨if d.accepted then d.byPayee.getD d.terms.amount else 0, none⟩
  | .payee => ⟨d.byPayer.getD 0, none⟩

/-- What the first jury was paid. -/
def firstFee (d : Deal) : Nat := d.pay * d.first.elim 0 (·.cast)
/-- What a side pays of it: all if it lost, half if nobody did. -/
def owes (d : Deal) (res : Result) (s : Side) : Nat :=
  match res.loser with
  | some l => if l = s then d.firstFee else 0
  | none => match s with
    | .payee => d.firstFee / 2
    | .payer => d.firstFee - d.firstFee / 2

/-- The split: the payer's part, the payee's, and what is left of the bond. -/
def split (d : Deal) (res : Result) : List (Acc × Nat) :=
  [(d.terms.payer, d.terms.amount - res.share + d.terms.deposit - d.owes res .payer),
   (d.terms.payee, res.share + (if d.byPayee.isSome then d.terms.deposit else 0) - d.owes res .payee)]
  ++ (d.appeal.map fun (r, a) => (a, d.bond - d.pay * r.cast)).toList

/-- What the court holds for the deal. -/
def held (d : Deal) : Nat :=
  d.terms.amount + d.terms.deposit + (if d.byPayee.isSome then d.terms.deposit else 0) - d.firstFee
    + (d.appeal.map fun (r, _) => d.bond - d.pay * r.cast).getD 0
def sideOf (d : Deal) (a : Acc) : Option Side :=
  if a = d.terms.agent then some .payer else if a = d.terms.payee then some .payee else none
end Deal

/-- A deal is named by its payer and the payer's count of deals. -/
abbrev DealId := Acc × Nat
structure St where
  pools : TreeMap Nat Pool := ∅
  places : TreeMap (Nat × Nat) Place (pairCmp compare compare) := ∅
  counts : TreeMap Acc Nat := ∅
  deals : TreeMap DealId Deal (pairCmp compare compare) := ∅
  /-- One ballot for a person in a deal, the appeal included. -/
  ballots : TreeMap (DealId × Acc) Side (pairCmp (pairCmp compare compare) compare) := ∅
  deriving Inhabited

inductive Act
  | openPool (pool maxDeal maxOpen : Nat)
  | setPlace (pool place : Nat) (actor : Option Acc)
  | openDeal (number : Nat) (terms : Terms)
  | accept (deal : DealId)
  | offer (deal : DealId) (share deposit : Nat)
  | ballot (deal : DealId) (appeal : Bool) (seat place : Nat) (choice : Side) (pay : Nat)
  | appeal (deal : DealId) (bond : Nat)
  | close (deal : DealId) (split : List (Acc × Nat))
  deriving Repr

/-- The payments an action makes; they follow from the action alone. -/
def Act.payments (signer : Acc) : Act → List (Acc × Acc × Nat)
  | .openDeal _ t => [(t.payer, court, t.amount + t.deposit)]
  | .offer _ _ deposit => [(signer, court, deposit)]
  | .ballot _ _ _ _ _ pay => [(court, signer, pay)]
  | .appeal _ bond => [(signer, court, bond)]
  | .close _ split => split.map fun (a, x) => (court, a, x)
  | _ => []

/-- What L1 gives the ledger: the randomness of a period, and the hash that
    draws from it. -/
structure Chance where
  draw : Nat → Option Nat
  pick : Nat → DealId → Bool → Nat → Nat

/-- The period whose randomness draws a round: L1 records it after the round's
    own period. -/
def Round.drawPeriod (r : Round) : Nat := r.start / period + 2
/-- The seats open in turn `now`: one set, and another for each day. -/
def Round.seats (r : Round) (appeal : Bool) (now : Nat) : Nat :=
  size appeal * (1 + (now - r.drawPeriod * period) / day)
/-- The place drawn for a seat. -/
def Round.drawn (c : Chance) (deal : DealId) (appeal : Bool) (r : Round) (seat : Nat) : Option Nat :=
  if r.places = 0 then none
  else (c.draw r.drawPeriod).map fun x => c.pick x deal appeal seat % r.places

def Round.vote (r : Round) (appeal : Bool) (now : Nat) (s : Side) : Round :=
  let r := match s with
    | .payer => { r with forPayer := r.forPayer + 1 }
    | .payee => { r with forPayee := r.forPayee + 1 }
  if r.decided = none ∧ size appeal < 2 * r.votes s then { r with decided := some (now, s) } else r

def Terms.valid (t : Terms) : Prop :=
  t.agent ≠ t.payee ∧ t.payer ≠ t.payee ∧ t.payer ≠ court ∧ t.agent ≠ court ∧ t.payee ≠ court ∧
    0 < t.amount ∧ t.fallback ≤ t.amount ∧ 0 < t.minPay ∧ 3 * t.minPay ≤ t.amount
instance (t : Terms) : Decidable t.valid := by unfold Terms.valid; infer_instance

/-- A place whose juror may sit in a round that started in turn `start`. -/
def Place.sits (m : Place) (start : Nat) : Bool :=
  m.since + standing ≤ start && m.left.all (start < ·)
/-- A place that nobody can still sit from. -/
def Place.free (m : Place) (now : Nat) : Bool := m.left.any (· + limit + day ≤ now)

/-- **The state after `signer` does this in turn `now`**, or `none`. -/
def apply (c : Chance) (now : Nat) (signer : Acc) (s : St) : Act → Option St
  | .openPool n maxDeal maxOpen => do
    guard (s.pools[n]? = none)
    return { s with pools := s.pools.insert n { keeper := signer, maxDeal, maxOpen } }
  | .setPlace n i (some a) => do
    let p ← s.pools[n]?
    guard (signer = p.keeper ∧ (i = p.places ∨ (s.places[(n, i)]?).any (·.free now)))
    return { s with
      pools := s.pools.insert n { p with places := max p.places (i + 1) }
      places := s.places.insert (n, i) ⟨a, now, none⟩ }
  | .setPlace n i none => do
    let p ← s.pools[n]?
    let m ← s.places[(n, i)]?
    guard ((signer = p.keeper ∨ signer = m.actor) ∧ m.left = none)
    return { s with places := s.places.insert (n, i) { m with left := some now } }
  | .openDeal n t => do
    guard (signer = t.payer ∧ t.valid ∧ n = s.counts.getD t.payer 0 ∧ now < t.last)
    return { s with
      counts := s.counts.insert t.payer (n + 1)
      deals := s.deals.insert (t.payer, n) { terms := t } }
  | .accept n => do
    let d ← s.deals[n]?
    let p ← s.pools[d.terms.pool]?
    guard (signer = d.terms.payee ∧ !d.accepted ∧ now < d.terms.last ∧
      d.terms.amount ≤ p.maxDeal ∧ p.opened + d.terms.amount ≤ p.maxOpen)
    return { s with
      deals := s.deals.insert n { d with accepted := true }
      pools := s.pools.insert d.terms.pool { p with opened := p.opened + d.terms.amount } }
  | .offer n share deposit => do
    let d ← s.deals[n]?
    let side ← d.sideOf signer
    let p ← s.pools[d.terms.pool]?
    guard (d.accepted ∧ d.result now = none ∧ d.offer side = none ∧ share ≤ d.terms.amount ∧
      deposit = (if side = .payee then d.terms.deposit else 0))
    let d := match side with
      | .payer => { d with byPayer := some share }
      | .payee => { d with byPayee := some share }
    let d := if d.offer side.other = none then { d with offered := now }
      else if d.meets then d else { d with first := some { start := now, places := p.places } }
    return { s with deals := s.deals.insert n d }
  | .ballot n appeal seat place choice pay => do
    let d ← s.deals[n]?
    let r ← d.round appeal
    let m ← s.places[(d.terms.pool, place)]?
    guard (d.result now = none ∧ (appeal = true ∨ d.appeal = none) ∧ pay = d.pay ∧
      r.drawPeriod * period ≤ now ∧ seat < r.seats appeal now ∧ r.cast < size appeal ∧
      r.drawn c n appeal seat = some place ∧ m.actor = signer ∧ m.sits r.start ∧
      d.sideOf signer = none ∧ signer ≠ d.terms.payer ∧ signer ≠ court ∧
      s.ballots[(n, signer)]? = none)
    let r := r.vote appeal now choice
    let d := if appeal then { d with appeal := d.appeal.map fun (_, a) => (r, a) }
      else { d with first := some r }
    return { s with
      deals := s.deals.insert n d
      ballots := s.ballots.insert (n, signer) choice }
  | .appeal n bond => do
    let d ← s.deals[n]?
    let side ← d.sideOf signer
    let r ← d.first
    let (_, w) ← r.decided
    let p ← s.pools[d.terms.pool]?
    guard (side = w.other ∧ d.appeal = none ∧ d.result now = none ∧ bond = d.bond)
    let d := { d with appeal := some ({ start := now, places := p.places }, signer) }
    return { s with deals := s.deals.insert n d }
  | .close n split => do
    let d ← s.deals[n]?
    let res ← d.result now <|> do
      guard (d.first = none)
      return d.giveUp (← d.sideOf signer)
    guard (split = d.split res)
    let s := { s with deals := s.deals.erase n }
    if d.accepted then
      let p ← s.pools[d.terms.pool]?
      return { s with
        pools := s.pools.insert d.terms.pool { p with opened := p.opened - d.terms.amount } }
    else return s

/-- The ledger with balances. -/
structure World where
  st : St := {}
  bal : TreeMap Acc Nat := ∅
def World.get (w : World) (a : Acc) : Nat := w.bal.getD a 0
def World.step (c : Chance) (now : Nat) (signer : Acc) (w : World) (a : Act) : Option World := do
  let st ← apply c now signer w.st a
  let bal ← (a.payments signer).foldlM (init := w.bal) fun b (src, dst, x) => do
    guard (x ≤ b.getD src 0)
    let b := b.insert src (b.getD src 0 - x)
    return b.insert dst (b.getD dst 0 + x)
  return ⟨st, bal⟩
end LegalKernel.Deals
```
