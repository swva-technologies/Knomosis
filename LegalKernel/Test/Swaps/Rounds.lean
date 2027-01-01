-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Test.Framework
import LegalKernel.Authority.SwapGate
import LegalKernel.Encoding.Swaps
import LegalKernel.FaultProof.StateCells
import LegalKernel.Laws.Transfer

/-!
# LegalKernel.Test.Swaps.Rounds — what an order and a settlement do, and refuse

A pool of 1,000,000 ETH units and 2,000,000 BOLD units takes orders both
ways in one round and pays them at one price in the next.  Each step
outside the rules is refused: an order for another round, of a third
resource, below the liquidity floor, past the band or short of its
minimum, and a settlement that is early, repeated or of another amount.
-/

namespace LegalKernel.Test.Swaps.Rounds

open LegalKernel.Authority
open LegalKernel.Bridge (ammReserveActor)
open LegalKernel.Encoding
open LegalKernel.FaultProof
open LegalKernel.Governance (Turn)
open LegalKernel.Swaps
open LegalKernel.Test

/-- One action of every kind. -/
def sampleSwapActions : List SwapAction :=
  [ .order 3 0 100 190, .order 3 1 (2 ^ 111) 0, .settle 3 0 7 199, .settle 2 1 8 (2 ^ 255 + 1) ]

/-- Balances and swaps, the parts of the state a swap touches. -/
private structure Ledger where
  base : State
  swaps : SwapState

/-- The reserve holds the pool; accounts 7 and 8 hold plenty of both. -/
private def funded (x y : Amount) : Ledger where
  base := [(0, ammReserveActor, x), (1, ammReserveActor, y), (0, 7, 500000), (1, 7, 500000),
      (0, 8, 500000), (1, 8, 500000)].foldl
    (fun b (r, a, v) => setBalance b r a v) genesisState
  swaps := .empty

private def pool : Ledger := funded 1000000 2000000

/-- One step: the swap state moves and the payment is made, or neither. -/
private def step (l : Ledger) (s : Turn × ActorId × SwapAction) : Option Ledger := do
  let (now, signer, a) := s
  let swaps ← nextSwaps now (.swap a) signer l.base l.swaps
  let (r, payer, payee, v) := a.payment signer
  guard (v ≤ getBalance l.base r payer)
  return { base := step_impl l.base (Laws.transfer r payer payee v), swaps }

private def accepts (label : String) (l : Ledger) (steps : List (Turn × ActorId × SwapAction)) :
    IO Ledger :=
  match steps.foldlM step l with
  | some l => pure l
  | none   => throw <| IO.userError s!"{label}: refused"

private def refuses (label : String) (l : Ledger) (steps : List (Turn × ActorId × SwapAction))
    (last : Turn × ActorId × SwapAction) : IO Unit := do
  let l ← accepts label l steps
  assertThat (step l last).isNone s!"{label}: accepted"

/-- Round 1, turns 2 and 3: 7 sells ETH twice, 8 sells BOLD. -/
private def ordered : List (Turn × ActorId × SwapAction) :=
  [ (2, 7, .order 1 0 4000 7800), (3, 8, .order 1 1 20000 9700), (3, 7, .order 1 0 6000 1) ]

/-- What 7 and 8 get: the price is 2,040,000 / 1,020,000, less 0.30%. -/
private def settled : List (Turn × ActorId × SwapAction) :=
  [ (4, 9, .settle 1 0 7 19940), (9, 8, .settle 1 1 8 9970) ]

private def balances (l : Ledger) : List Amount :=
  [(0, 7), (1, 7), (0, 8), (1, 8), (0, ammReserveActor), (1, ammReserveActor)].map
    fun (r, a) => getBalance l.base r a

/-- Test cases for the swap rounds. -/
def tests : List TestCase :=
  [ { name := "orders both ways settle at one price, and the pool keeps the fee"
    , body := do
        let l ← accepts "the orders" pool ordered
        assertEq (some 10000) ((l.swaps.order? 1 0 7).map (·.amount)) "7's two orders are one"
        assertEq (some 2) ((l.swaps.round? 1).map (·.orders)) "two orders to pay"
        let l ← accepts "both" l settled
        assertEq [490000, 519940, 509970, 480000, 1000030, 2000060] (balances l) "balances"
        assertEq (some ⟨1, .zero, 0, 0⟩) l.swaps.pool "nothing is owed"
        assertThat (l.swaps.rounds.isEmpty && l.swaps.orders.isEmpty) "nothing is left"
    }
  , { name := "the next round trades against what the pool does not owe"
    , body := do
        let l ← accepts "a second round" pool (ordered ++ [(4, 8, .order 2 1 5000 1)])
        assertEq (some ⟨2, ⟨1010000 - 9970, 2020000 - 19940, 0, 5000⟩, 9970, 19940⟩) l.swaps.pool
          "the first round's debts are set aside"
        let _ ← accepts "all settled" l (settled ++ [(6, 7, .settle 2 1 8 2480)])
    }
  , { name := "an order outside the rules is refused"
    , body := do
        refuses "the last round" pool ordered (4, 7, .order 1 0 1000 1)
        refuses "the next round" pool ordered (3, 7, .order 2 0 1000 1)
        refuses "a third resource" pool [] (2, 7, .order 1 2 1000 1)
        refuses "the reserve itself" pool [] (2, ammReserveActor, .order 1 0 1000 1)
        refuses "past the band" pool [] (2, 7, .order 1 0 11000 1)
        refuses "past the band the other way" pool [] (2, 7, .order 1 1 21000 1)
        refuses "a minimum the band does not promise" pool [] (2, 7, .order 1 0 4000 7900)
        refuses "too little to be paid anything" pool [] (2, 7, .order 1 1 2 0)
        refuses "more than it has" (funded (10 ^ 9) (10 ^ 9)) [] (2, 7, .order 1 0 500001 1)
        refuses "a pool under the floor" (funded 999 2000000) [] (2, 7, .order 1 0 5 1)
        refuses "a pool too large to compute with" (funded (2 ^ 112) (2 ^ 112)) []
          (2, 7, .order 1 0 5 1)
        let _ ← accepts "the largest pool" (funded (2 ^ 112 - 11) (2 ^ 112 - 1))
          [(2, 7, .order 1 0 5 1)]
    }
  , { name := "a settlement outside the rules is refused"
    , body := do
        refuses "while the round runs" pool ordered (3, 9, .settle 1 0 7 19940)
        refuses "one unit more" pool ordered (4, 9, .settle 1 0 7 19941)
        refuses "one unit less" pool ordered (4, 9, .settle 1 0 7 19939)
        refuses "twice" pool (ordered ++ settled) (9, 9, .settle 1 0 7 19940)
        refuses "the other way" pool ordered (4, 9, .settle 1 1 7 19940)
        refuses "no such order" pool ordered (4, 9, .settle 1 0 9 0)
    }
  , { name := "every record, and the whole component, reads back"
    , body := do
        let l ← accepts "two rounds" pool (ordered ++ [(4, 8, .order 2 1 5000 1)])
        match Encodable.decode (T := SwapState) (Encodable.encode l.swaps) with
        | .ok (s, []) =>
          assertEq l.swaps.pool s.pool "the pool"
          assertEq l.swaps.rounds.toList s.rounds.toList "the rounds"
          assertEq l.swaps.orders.toList s.orders.toList "the orders"
        | _ => throw <| IO.userError "the component does not read back"
        let es := { ExtendedState.empty with swaps := l.swaps }
        let root := commitExtendedState es
        let cells := es.records.keys.map CellTag.record
        assertEq 6 cells.length "the pool, two rounds and three orders"
        for t in cells do
          assertThat (commitExtendedState (setCell es t (canonicalAbsentValue t)) != root)
            s!"{repr t} is not in the root"
        let copy := cells.foldl
          (fun to t => setCell to t (getCellValue es t)) ExtendedState.empty
        assertThat (commitExtendedState copy == root) "cells written one by one rebuild the state"
    }
  ]

end LegalKernel.Test.Swaps.Rounds
