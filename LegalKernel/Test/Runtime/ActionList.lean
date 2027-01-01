-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/


import LegalKernel
import LegalKernel.Test.Framework

/-!
# Tests for the action list and the seats (plan unit SQ.1)

* A turn runs the queue, then the deposits, then what its holder posted.
* A posting that is not the holder's, not in time, not the first, or too
  long is refused, and so is a deposit that does not come from the bridge.
* A seat counts from the second period after it was taken, keeps its draw
  after it was given up, loses it when it is slashed, and its place is free
  a week after its last period.
-/

namespace LegalKernel.Test.Runtime
namespace ActionListTests

open LegalKernel
open LegalKernel.Authority
open LegalKernel.Bridge
open LegalKernel.Encoding
open LegalKernel.Runtime
open LegalKernel.Test

/-- Address `n`. -/
def address (n : Nat) : EthAddress :=
  ⟨n % ethAddressBound, Nat.mod_lt _ (by unfold ethAddressBound; exact Nat.two_pow_pos 160)⟩

/-- The bridge is address 1, and turns go around.  Block 2100,
    which draws for period 2, has the randomness 5. -/
def rules : InboxRules :=
  ⟨address 1, fun random turn => random + turn, (· / 420), (· = 125)⟩

/-- A call of address `n`. -/
def call (n block : Nat) (msg : L1Msg) : L1Call := ⟨address n, block, 80000, 10 ^ 9, 1, msg⟩

/-- `n` slots that hold nothing. -/
def blank (n : Nat) : List Stream := List.replicate n [0]

/-- Addresses 20 and 21 take a seat in period 0, and period 2 is drawn for
    in period 1.  Turn 120 is address 21's, turn 121 address 20's. -/
def seated : List L1Call :=
  [call 20 10 (.seat .enter), call 21 20 (.seat .enter), call 9 2200 .draw]

/-- An action and a deposit for turn 120, which its holder posts. -/
def filled : List L1Call :=
  seated ++ [call 11 3530 (.queue .revokeLocalPolicy 200),
    call 1 3531 (.deposit (address 12) 0 7 0 0), call 21 3601 (.post 120 (blank 8))]

/-- What each slot of a turn does: `q` an account's action, `d` a deposit,
    `p` as many slots of a posting as are left. -/
def shown (calls : List L1Call) (turn : Nat) : List (Nat × String) :=
  ((L1Inbox.ofCalls rules calls).turnList turn).filterMap fun (place, e) => match e with
    | .queued account _ => some (place, s!"q{account}")
    | .deposit id => some (place, s!"d{id}")
    | .posted _ [] => none
    | .posted _ slots => some (place, s!"p{slots.length}")

/-- The three ranges of a turn. -/
def ranges : TestCase := {
  name := "a turn runs the queue, then the deposits, then the posting"
  body := do
    let base := 120 * 3272
    let entries := [(base, "q4"), (base + 4, "d0")]
    assertEq (entries ++ (List.range 8).map fun i => (base + 8 + i, s!"p{8 - i}"))
      (shown filled 120) "all three"
    assertEq entries (shown (filled.dropLast) 120) "nobody posts"
    let twoBlobs := shown (seated ++ [call 21 3601 (.post 120 (blank 1032))]) 120
    assertEq [(base + 1023, "p1"), (base + 1024, "p8")] ((twoBlobs.drop 1023).take 2)
      "an action does not run on into the next blob"
    assertEq [] (shown filled 121) "the next turn is empty"
    let inbox := L1Inbox.ofCalls rules filled
    assertEq 16 (inbox.slotsOf 120) "its slots"
    assertEq (some 5) ((inbox.record[0]?).map (·.recipient.toNat)) "the depositor has an account"
    -- Later calls go to later turns.
    let later := filled ++ [call 11 3655 (.queue .revokeLocalPolicy 200),
      call 1 3655 (.deposit (address 11) 0 1 0 0)]
    assertEq (shown filled 120) (shown later 120) "turn 120 has closed"
    assertEq [(124 * 3272, "q4"), (124 * 3272 + 4, "d1")] (shown later 124) "they run in turn 124"
}

/-- Relayed batches stand between the deposits and the posting, in whole
    segments. -/
def relayed : TestCase := {
  name := "relayed batches run behind the deposits, whoever posts"
  body := do
    let base := 120 * 3272
    let relays := [call 31 3532 (.relay (blank 9) 200), call 32 3533 (.relay (blank 1) 200)]
    let quiet := filled.dropLast ++ relays
    let batches := (List.range 9).map (fun i => (base + 8 + i, s!"p{9 - i}")) ++ [(base + 20, "p1")]
    let entries := [(base, "q4"), (base + 4, "d0")] ++ batches
    assertEq entries (shown quiet 120) "nobody posts"
    assertEq (entries ++ [(base + 24, "p2"), (base + 25, "p1")])
      (shown (quiet ++ [call 21 3601 (.post 120 (blank 2))]) 120) "the holder comes last"
    let turnsOf (calls : List L1Call) : List (Nat × Nat × Nat) :=
      ((L1Inbox.ofCalls rules calls).relays.reverse.map (·.place)).map fun p =>
        (p.turn, p.first, p.slots)
    assertEq [(120, 0, 12), (120, 12, 4)] (turnsOf quiet) "their places"
    let full := quiet ++ [call 31 3534 (.relay (blank 1008) 200), call 31 3535 (.relay (blank 1) 200)]
    assertEq [(120, 0, 12), (120, 12, 4), (120, 16, 1008), (121, 0, 4)] (turnsOf full) "a full range"
    -- What the inbox does not take.
    let refused (c : L1Call) : Bool := turnsOf (quiet ++ [c]) == turnsOf quiet
    assertThat (refused (call 31 3535 (.relay [] 200))) "nothing"
    assertThat (refused (call 31 3535 (.relay (blank 1025) 200))) "more than a blob"
    assertThat (refused (call 31 3535 (.relay (blank 1009) 120))) "later than its caller accepts"
    assertThat (refused (call 31 3680 (.relay (blank 1) 200))) "a paused turn"
}

/-- A relayed batch costs what L1 took for its place too, more when it had to
    wait. -/
def relayPricing : TestCase := {
  name := "a relayed batch is priced with the fee for its place"
  body := do
    let known := seated ++ [call 31 3500 (.queue .revokeLocalPolicy 200)]
    let ratesOf (calls : List L1Call) : Option SlotRates :=
      (L1Inbox.ofCalls rules (known ++ calls)).relays[0]?.map (·.rates)
    let fees (fee : Nat) : PostingFees := ⟨4, 80000, 10 ^ 9, 1, some fee⟩
    let small := call 31 3532 (.relay (blank 9) 200)
    assertEq (some ((fees (12 * 2000 * 10 ^ 9)).rates 9)) (ratesOf [small]) "three segments"
    assertEq (some ((fees (12 * 2250 * 10 ^ 9)).rates 9))
      (ratesOf [call 31 3531 (.relay (blank 1024) 200), small]) "an eighth more, a turn later"
    assertEq (some true) ((ratesOf [small]).map (·.relayed)) "marked as relayed"
}

/-- What the inbox does not take. -/
def refusals : TestCase := {
  name := "only a turn's holder posts, once, in time and into the room that is left"
  body := do
    let posts (c : L1Call) (before := seated) : Bool :=
      (L1Inbox.ofCalls rules (before ++ [c])).postings.length >
        (L1Inbox.ofCalls rules before).postings.length
    assertThat (posts (call 21 3601 (.post 120 (blank 8)))) "the holder"
    assertThat (!posts (call 20 3601 (.post 120 (blank 8)))) "somebody else's seat"
    assertThat (!posts (call 21 3600 (.post 120 (blank 8)))) "the turn's opening block"
    assertThat (posts (call 21 3654 (.post 120 (blank 8)))) "its last block"
    assertThat (!posts (call 21 3655 (.post 120 (blank 8)))) "too late"
    assertThat (!posts (call 21 3601 (.post 120 []))) "nothing"
    assertThat (posts (call 21 3601 (.post 120 (blank 9)))) "part of a segment"
    assertThat (posts (call 21 3601 (.post 120 (blank 3272)))) "a whole turn"
    assertThat (!posts (call 21 3602 (.post 120 (blank 8))) filled) "twice"
    let entries := filled.dropLast
    assertThat (posts (call 21 3601 (.post 120 (blank 3264))) entries) "what the entries leave"
    assertThat (!posts (call 21 3601 (.post 120 (blank 3265))) entries) "one more than that"
    assertThat (posts (call 20 3691 (.post 123 (blank 8)))) "a later turn"
    assertThat (!posts (call 20 3751 (.post 125 (blank 8)))) "a paused turn"
    assertThat (!posts (call 21 5401 (.post 180 (blank 8)))) "a period nobody drew for"
    let deposits (caller : Nat) : Nat := (L1Inbox.ofCalls rules
      [call caller 0 (.deposit (address 12) 0 7 0 0)]).deposits.length
    assertEq (1, 0) (deposits 1, deposits 2) "only the bridge records deposits"
}

/-- What a posting costs is fixed by its own block and its size, and goes to
    its caller's account. -/
def pricing : TestCase := {
  name := "a posting is priced at its own block's fees and pays its caller's account"
  body := do
    let ratesOf (before : List L1Call) (slots : Nat) : SlotRates :=
      ((L1Inbox.ofCalls rules (before ++ [call 21 3601 (.post 120 (blank slots))])).postedIn 120).rates
    let fees (poster : ActorId) : PostingFees := ⟨poster, 80000, 10 ^ 9, 1, none⟩
    assertEq ((fees bridgeActor).rates 100) (ratesOf seated 100) "a caller without an account"
    let known := seated ++ [call 21 3500 (.queue .revokeLocalPolicy 200)]
    assertEq ((fees 4).rates 100) (ratesOf known 100) "one with an account"
    assertThat ((ratesOf known 1).price > (ratesOf known 100).price) "slots share the cost"
    let inbox := L1Inbox.ofCalls rules
      (known ++ [call 21 3601 (.post 120 (blank 100)), ⟨address 9, 3950, 0, 10 ^ 12, 10 ^ 12, .draw⟩])
    assertEq ((fees 4).rates 100) (inbox.postedIn 120).rates "later fees do not touch it"
}

/-- What a holder's slots pay.  A long action's slots cannot be claimed a
    second time by another action inside them. -/
def posterPay : TestCase := {
  name := "a turn pays for the slots that actions fill, each once"
  body := do
    let sig : Signature := ⟨Array.replicate wireSignatureSize 1⟩
    let slotsFor (action : Action) : List Stream := toSlots (PostedAction.encode ⟨action, 7, sig, {}⟩)
    let long := slotsFor (.declareLocalPolicy
      { clauses := [.requireRecipientIn 2 ((List.range 8).map (2 ^ 63 + ·.toUInt64))] })
    let short := slotsFor (.transfer 0 7 8 1)
    assertEq (2, 1) (long.length, short.length) "their slots"
    let paid (slots : List Stream) : Nat × Nat :=
      let inbox := L1Inbox.ofCalls rules (seated ++ [call 21 3601 (.post 120 slots)])
      let terms := (inbox.turnList 120).map (·.2.terms)
      ((terms.map (·.pay)).sum / (inbox.postedIn 120).rates.pay,
        (terms.map (·.charge)).sum / (inbox.postedIn 120).rates.price)
    assertEq (4, 4) (paid (short ++ blank 2 ++ long ++ short)) "all of them"
    assertEq (1, 1) (paid (long.take 1 ++ short)) "a cut action pays nothing"
    assertEq (0, 0) (paid (blank 3)) "nor does an empty slot"
}

/-- Who has a turn after some calls. -/
def holderAfter (calls : List L1Call) (turn : Nat) : Option Nat :=
  ((L1Inbox.ofCalls rules calls).holderOf rules turn).map (·.val)

/-- Seats and the draw. -/
def seats : TestCase := {
  name := "a seat is in the draw from the second period after it was taken"
  body := do
    let after (calls : List L1Call) : List (Option Nat) :=
      [120, 121, 122].map (holderAfter (seated ++ calls))
    assertEq [some 21, some 20, some 21] (after []) "in turn"
    assertEq (after []) (after [call 22 2250 (.seat .enter)]) "a seat taken too late"
    assertEq (after []) (after [call 21 2250 (.seat (.leave 1))]) "one given up"
    assertEq (after []) (after [call 9 2300 .draw]) "a second draw"
    assertEq [none, some 20, none] (after [call 9 3500 (.seat (.slash 1))]) "one slashed"
    -- Three seats, of which the first leaves in period 1: it is drawn in
    -- period 2 and not in 3, where the last seat has its place.
    let three := [call 20 10 (.seat .enter), call 21 20 (.seat .enter), call 22 30 (.seat .enter),
      call 20 2250 (.seat (.leave 0)), call 20 2260 (.seat (.leave 0)), call 9 2300 .draw,
      call 9 4000 .draw]
    assertEq [some 22, some 20, some 21] ([120, 121, 122].map (holderAfter three)) "its last period"
    assertEq [some 22, some 21, some 22] ([181, 182, 183].map (holderAfter three)) "its place is taken"
    let seatsAfter (calls : List L1Call) := (L1Inbox.ofCalls rules (three ++ calls)).seats
    assertEq [[0, 1, 2], [2, 1]] ([2, 3].map (seatsAfter []).drawn) "the lists"
    assertEq [2] ((seatsAfter [call 21 4100 (.seat (.leave 1))]).drawn 4) "the last one leaves"
    assertEq [2, 1, 3] ((seatsAfter [call 23 4100 (.seat .enter)]).drawn 4) "a new one"
    -- A bond is given back a week after the seat's last period, once.
    let gone (block id : Nat) := ((seatsAfter [call 9 block (.seat (.release id))]).seats.map (·.gone))
    assertEq (gone 55799 0, gone 55800 0, gone 55800 1)
      ([false, false, false], [true, false, false], [false, false, false]) "whose bond is free"
}

/-- When a draw is taken, and what it is. -/
def draws : TestCase := {
  name := "a period's draw is that of one block, whoever shows it and when"
  body := do
    let drawn (blocks : List Nat) : List (Nat × Nat) :=
      (L1Inbox.ofCalls rules (blocks.map (call 9 · .draw))).draws
    assertEq [] (drawn [1800, 2100]) "its block is not there yet"
    for block in [2101, 2200, 3599] do assertEq [(2, 5)] (drawn [block]) s!"shown in {block}"
    assertEq [(2, 5)] (drawn [2101, 2102]) "once"
    assertEq [] (drawn [3600]) "the period it was for has begun"
    assertEq [(3, 9), (2, 5)] (drawn [2101, 3901]) "the next one"
    let others := [call 11 2200 (.queue .revokeLocalPolicy 200), call 1 2200 (.deposit (address 12) 0 7 0 0)]
    assertEq [] (L1Inbox.ofCalls rules others).draws "no other call draws"
}

/-- The statements downstream units rely on. -/
def apiPins : TestCase := {
  name := "API pins"
  body := do
    let _ : ∀ (R : InboxRules) (calls : List L1Call) {period random : Nat},
        (period, random) ∈ (L1Inbox.ofCalls R calls).draws →
        ∃ before, period = before + 1 ∧ random = R.random (L1Inbox.drawBlock before) ∧
          ∃ c ∈ calls, L1Inbox.drawBlock before < c.block ∧ c.block < turnOpens (period * periodTurns) :=
      @L1Inbox.draw_from_fixed_block
    let _ : ∀ (R : InboxRules) (calls : List L1Call) (turns : Nat),
        ∃ n, depositIds ((L1Inbox.ofCalls R calls).actionList turns) = List.range n :=
      @L1Inbox.actionList_deposits_in_order
    let _ : ∀ (R : InboxRules) (calls : List L1Call) (turn : Nat),
        ∀ e ∈ (L1Inbox.ofCalls R calls).turnList turn, e.2.terms.pay ≤ e.2.terms.charge :=
      @L1Inbox.poster_pay_le_charges
    let _ : ∀ (R : InboxRules) (calls : List L1Call),
        let s := L1Inbox.ofCalls R calls
        (∀ p ∈ s.postings, ∃ before c after, calls = before ++ c :: after ∧
          c.msg = .post p.turn p.slots ∧
          10 * (10 ^ 9 * s.paidIn p.turn (s.entriesEnd p.turn) p.slots.length) ≤
            11 * (((L1Inbox.ofCalls R before).feesOf c).cost p.slots.length).wei) ∧
        ∀ r ∈ s.relays, ∃ before c after latest, calls = before ++ c :: after ∧
          c.msg = .relay r.slots latest ∧
          10 * (10 ^ 9 * s.paidIn r.place.turn (s.depositsEnd r.place.turn + r.place.first)
              r.slots.length) ≤
            11 * (((L1Inbox.ofCalls R before).relayFees c r.slots latest).cost
              r.slots.length).wei :=
      @L1Inbox.poster_pay_le_cost_plus_margin
    let _ : ∀ (R : InboxRules) (calls : List L1Call),
        ∀ r ∈ (L1Inbox.ofCalls R calls).relays, ∀ i < r.slots.length,
          (r.place.turn * Governance.slotsPerTurn + (L1Inbox.ofCalls R calls).depositsEnd r.place.turn +
              r.place.first + i,
            .posted r.rates (blobRest r.slots i)) ∈ (L1Inbox.ofCalls R calls).turnList r.place.turn :=
      @L1Inbox.relayed_included
    pure ()
}

/-- The suite. -/
def tests : List TestCase := [ranges, relayed, relayPricing, refusals, pricing, posterPay, seats, draws, apiPins]

end ActionListTests
end LegalKernel.Test.Runtime
