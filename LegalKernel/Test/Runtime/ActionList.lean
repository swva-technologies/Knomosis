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

/-- The bridge is address 1, and a try looks one place further. -/
def rules : InboxRules := ⟨address 1, fun random turn i => random + turn + i, (· = 125)⟩

/-- A call of address `n`. -/
def call (n block : Nat) (msg : L1Msg) (random : Nat := 5) : L1Call :=
  ⟨address n, block, random, 10 ^ 9, 1, msg⟩

/-- `n` slots that hold nothing. -/
def blank (n : Nat) : List Stream := List.replicate n [0]

/-- Addresses 20 and 21 take a seat in period 0, and period 2 is drawn for
    in period 1.  Turn 120 is address 21's, turn 121 address 20's. -/
def seated : List L1Call :=
  [call 20 10 (.seat (.enter 0)), call 21 20 (.seat (.enter 1)), call 9 1900 .draw]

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
    let entries := [(base, "q4"), (base + 8, "d0")]
    assertEq (entries ++ (List.range 8).map fun i => (base + 16 + i, s!"p{8 - i}"))
      (shown filled 120) "all three"
    assertEq entries (shown (filled.dropLast) 120) "nobody posts"
    let twoBlobs := shown (seated ++ [call 21 3601 (.post 120 (blank 1032))]) 120
    assertEq [(base + 1023, "p1"), (base + 1024, "p8")] ((twoBlobs.drop 1023).take 2)
      "an action does not run on into the next blob"
    assertEq [] (shown filled 121) "the next turn is empty"
    let inbox := L1Inbox.ofCalls rules filled
    assertEq 24 (inbox.slotsOf 120) "its slots"
    assertEq (some 5) ((inbox.record[0]?).map (·.recipient.toNat)) "the depositor has an account"
    -- Later calls go to later turns.
    let later := filled ++ [call 11 3655 (.queue .revokeLocalPolicy 200),
      call 1 3655 (.deposit (address 11) 0 1 0 0)]
    assertEq (shown filled 120) (shown later 120) "turn 120 has closed"
    assertEq [(124 * 3272, "q4"), (124 * 3272 + 8, "d1")] (shown later 124) "they run in turn 124"
}

/-- Relayed batches stand between the deposits and the posting, in whole
    segments. -/
def relayed : TestCase := {
  name := "relayed batches run behind the deposits, whoever posts"
  body := do
    let base := 120 * 3272
    let relays := [call 31 3532 (.relay (blank 9) 200), call 32 3533 (.relay (blank 1) 200)]
    let quiet := filled.dropLast ++ relays
    let batches := (List.range 9).map (fun i => (base + 16 + i, s!"p{9 - i}")) ++ [(base + 32, "p1")]
    let entries := [(base, "q4"), (base + 8, "d0")] ++ batches
    assertEq entries (shown quiet 120) "nobody posts"
    assertEq (entries ++ [(base + 40, "p2"), (base + 41, "p1")])
      (shown (quiet ++ [call 21 3601 (.post 120 (blank 2))]) 120) "the holder comes last"
    let turnsOf (calls : List L1Call) : List (Nat × Nat × Nat) :=
      ((L1Inbox.ofCalls rules calls).relays.reverse.map (·.place)).map fun p =>
        (p.turn, p.first, p.slots)
    assertEq [(120, 0, 16), (120, 16, 8)] (turnsOf quiet) "their places"
    let full := quiet ++ [call 31 3534 (.relay (blank 1000) 200), call 31 3535 (.relay (blank 1) 200)]
    assertEq [(120, 0, 16), (120, 16, 8), (120, 24, 1000), (121, 0, 8)] (turnsOf full) "a full range"
    -- What the inbox does not take.
    let refused (c : L1Call) : Bool := turnsOf (quiet ++ [c]) == turnsOf quiet
    assert (refused (call 31 3535 (.relay [] 200))) "nothing"
    assert (refused (call 31 3535 (.relay (blank 1025) 200))) "more than a blob"
    assert (refused (call 31 3535 (.relay (blank 1008) 120))) "later than its caller accepts"
    assert (refused (call 31 3680 (.relay (blank 1) 200))) "a paused turn"
}

/-- A relayed batch costs what L1 took for its place too, more when it had to
    wait. -/
def relayPricing : TestCase := {
  name := "a relayed batch is priced with the fee for its place"
  body := do
    let known := seated ++ [call 31 3500 (.queue .revokeLocalPolicy 200)]
    let ratesOf (calls : List L1Call) : Option SlotRates :=
      (L1Inbox.ofCalls rules (known ++ calls)).relays[0]?.map (·.rates)
    let fees (fee : Nat) : PostingFees := ⟨4, 10 ^ 9, 1, some fee⟩
    let small := call 31 3532 (.relay (blank 9) 200)
    assertEq (some ((fees (16 * 2000 * 10 ^ 9)).rates 9)) (ratesOf [small]) "two segments"
    assertEq (some ((fees (16 * 2250 * 10 ^ 9)).rates 9))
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
    assert (posts (call 21 3601 (.post 120 (blank 8)))) "the holder"
    assert (!posts (call 20 3601 (.post 120 (blank 8)))) "somebody else's seat"
    assert (!posts (call 21 3600 (.post 120 (blank 8)))) "the turn's opening block"
    assert (posts (call 21 3654 (.post 120 (blank 8)))) "its last block"
    assert (!posts (call 21 3655 (.post 120 (blank 8)))) "too late"
    assert (!posts (call 21 3601 (.post 120 []))) "nothing"
    assert (posts (call 21 3601 (.post 120 (blank 9)))) "part of a segment"
    assert (posts (call 21 3601 (.post 120 (blank 3272)))) "a whole turn"
    assert (!posts (call 21 3602 (.post 120 (blank 8))) filled) "twice"
    let entries := filled.dropLast
    assert (posts (call 21 3601 (.post 120 (blank 3256))) entries) "what the entries leave"
    assert (!posts (call 21 3601 (.post 120 (blank 3257))) entries) "one more than that"
    assert (posts (call 20 3691 (.post 123 (blank 8)))) "a later turn"
    assert (!posts (call 20 3751 (.post 125 (blank 8)))) "a paused turn"
    assert (!posts (call 21 5401 (.post 180 (blank 8)))) "a period nobody drew for"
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
    let fees (poster : ActorId) : PostingFees := ⟨poster, 10 ^ 9, 1, none⟩
    assertEq ((fees bridgeActor).rates 100) (ratesOf seated 100) "a caller without an account"
    let known := seated ++ [call 21 3500 (.queue .revokeLocalPolicy 200)]
    assertEq ((fees 4).rates 100) (ratesOf known 100) "one with an account"
    assert ((ratesOf known 1).price > (ratesOf known 100).price) "slots share the cost"
    let inbox := L1Inbox.ofCalls rules
      (known ++ [call 21 3601 (.post 120 (blank 100)), ⟨address 9, 3602, 5, 10 ^ 12, 10 ^ 12, .draw⟩])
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
    assertEq (after []) (after [call 22 1950 (.seat (.enter 2))]) "a seat taken too late"
    assertEq (after []) (after [call 21 1950 (.seat (.leave 1))]) "one given up"
    assertEq (after []) (after [call 9 1950 .draw 6]) "a second draw"
    assertEq (after []) (after [call 22 1950 (.seat (.enter 7))]) "a place past the end"
    assertEq [none, some 20, none] (after [call 9 3500 (.seat (.slash 1))]) "one slashed"
    -- Address 21 leaves in period 1, so it is drawn in period 2 and not in 3.
    let left := [call 21 1950 (.seat (.leave 1)), call 9 3700 .draw]
    assertEq (List.replicate 3 (some 20))
      ([180, 181, 182].map (holderAfter (seated ++ left))) "a vacant place is passed over"
    -- Its place is free a week after period 2, its last, for the draw of
    -- period 33.
    let taken (block : Nat) := left ++ [call 22 block (.seat (.enter 1)), call 9 57600 .draw]
    let place (block : Nat) : Option Nat :=
      (L1Inbox.ofCalls rules (seated ++ taken block)).seats[1]?.map (·.owner.val)
    assertEq (some 21, some 22) (place 55799, place 55800) "whose place it is"
    assertEq [some 22, some 20]
      ([1980, 1981].map (holderAfter (seated ++ taken 55800))) "it is drawn again"
}

/-- The statements downstream units rely on. -/
def apiPins : TestCase := {
  name := "API pins"
  body := do
    let _ : ∀ (R : InboxRules) (calls : List L1Call) (turns : Nat),
        4 + calls.length < 2 ^ 64 →
        QueuedByCallers ((L1Inbox.ofCalls R calls).actionList turns) ∧
          (depositIds ((L1Inbox.ofCalls R calls).actionList turns)).Nodup :=
      @L1Inbox.actionList_from_inbox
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
def tests : List TestCase := [ranges, relayed, relayPricing, refusals, pricing, posterPay, seats, apiPins]

end ActionListTests
end LegalKernel.Test.Runtime
