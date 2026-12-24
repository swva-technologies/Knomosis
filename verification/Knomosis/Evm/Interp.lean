-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Blanc.Lift.Sound

/-!
Knomosis.Evm.Interp: a gas-free interpreter for lifted code (MV.1a,
`docs/planning/evm_verification_design.md` §6).

`blanc` turns a contract's bytes into a program of `SFunc`s.  Our code works on
the stack, the memory and the call data, so an interpreter of those three says
all there is to say about it.  `Knomosis.Evm.Sound` proves that whatever `run`
computes is what every completed run of the bytes did.
-/

namespace Knomosis.Evm

open Jaune Blanc.Lift

/-- What pure code changes. -/
@[ext] structure St where
  /-- The stack, top first. -/
  stack : List U256
  /-- The memory. -/
  mem : Memory

/-- The interpreter's view of a frame state. -/
def St.of (s : Frame.State) : St := ⟨s.machine.stack, s.machine.memory⟩

/-- Pop a row's operands. -/
def popArgs : (a : Fin 4) → List U256 → Option (Words a × List U256)
  | 0, s => some ((), s)
  | 1, x :: s => some (x, s)
  | 2, x :: y :: s => some ((x, y), s)
  | 3, x :: y :: z :: s => some ((x, y, z), s)
  | _, _ => none

/-- Popping takes back the operands that were pushed. -/
theorem popArgs_append (a : Fin 4) (args : Words a) (rest : List U256) :
    popArgs a (Words.toList a args ++ rest) = some (args, rest) := by
  match a, args with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, (_, _) => rfl
  | 3, (_, _, _) => rfl

/-- The operations whose word depends on more than operands and call context. -/
def impure : PlainOp → Bool
  | .gas | .pc | .msize | .returndatasize | .returndatacopy => true
  | _ => false

/-- The view that a pure operation is read at: only the call context counts. -/
def view0 (ctx : CallContext) : Word.View := ⟨⟨0, ctx⟩, 0, [], 0⟩

/-- One instruction. -/
def exec (ctx : CallContext) : NextOp → St → Option St
  | .push xs _, s => some ⟨xs.toU256 :: s.stack, s.mem⟩
  | .plain op, s =>
    if impure op then none else
    match PlainOp.family op with
    | .word row =>
      match popArgs row.arity s.stack with
      | none => none
      | some (args, rest) =>
        match row.result with
        | none => some ⟨rest, s.mem⟩
        | some f => some ⟨f args (view0 ctx) :: rest, s.mem⟩
    | .shuffle row =>
      match row.shuffle with
      | none => none
      | some sh => (sh.apply s.stack).map (⟨·, s.mem⟩)
    | .memory row =>
      match popArgs row.arity s.stack with
      | none => none
      | some (args, rest) =>
        (row.effect.apply ctx.calldata ctx.code [] args s.mem).map
          fun r => ⟨MemoryEffect.stackAfter r.2 rest, r.1⟩
    | _ => none
  | _, _ => none

/-- How lifted code ends. -/
inductive Res
  /-- `STOP` or `RETURN`, with the output. -/
  | finished (out : Bytes)
  /-- `REVERT`, with the output. -/
  | reverted (out : Bytes)
  /-- A function's return to its caller, with the state it leaves. -/
  | returned (s : St)

/-- The interpreter, by fuel.  `none` is no answer: the fuel ran out, the stack
is too short, or the code reached an instruction the interpreter does not have. -/
def run (fs : List SFunc) (ctx : CallContext) : Nat → SFunc → St → Option Res
  | 0, _, _ => none
  | n + 1, .branch f g, ⟨_ :: w :: s, m⟩ =>
    if w = 0 then run fs ctx n f ⟨s, m⟩ else run fs ctx n g ⟨s, m⟩
  | n + 1, .branchTo f k, ⟨_ :: w :: s, m⟩ =>
    if w = 0 then run fs ctx n f ⟨s, m⟩ else (fs[k]?).bind (run fs ctx n · ⟨s, m⟩)
  | _ + 1, .last .stop, _ => some (.finished [])
  | _ + 1, .last .return_, ⟨a :: k :: _, m⟩ => some (.finished (m.read a.toNat k.toNat).1)
  | _ + 1, .last .revert, ⟨a :: k :: _, m⟩ => some (.reverted (m.read a.toNat k.toNat).1)
  | n + 1, .next op f, s => (exec ctx op s).bind (run fs ctx n f)
  | n + 1, .dest f, s => run fs ctx n f s
  | n + 1, .jump k, ⟨_ :: s, m⟩ => (fs[k]?).bind (run fs ctx n · ⟨s, m⟩)
  | _ + 1, .ret, ⟨_ :: s, m⟩ => some (.returned ⟨s, m⟩)
  | n + 1, .callNext k f, ⟨_ :: s, m⟩ =>
    (fs[k]?).bind fun g => (run fs ctx n g ⟨s, m⟩).bind fun
      | .returned s' => run fs ctx n f s'
      | r => some r
  | _ + 1, _, _ => none

/-- The interpreter's view of an outcome. -/
def Res.Of : Res → Outcome → Prop
  | .finished out, .halted (.finished out' _) => out = out'
  | .reverted out, .halted (.reverted out' _) => out = out'
  | .returned s, .returned s' => s = .of s'
  | _, _ => False

end Knomosis.Evm
