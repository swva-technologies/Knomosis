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
the stack, the memory and the call data, and reads one word of storage, so an
interpreter of those says all there is to say about it.  `Knomosis.Evm.Sound` proves that whatever `run`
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

/-- What a run reads besides its stack and memory: the call context, and what is known of the storage. -/
structure Env extends CallContext where
  /-- The word in a slot of the contract's storage, where it is known. -/
  slots : U256 → Option U256

instance : CoeOut Env CallContext := ⟨Env.toCallContext⟩

/-- A call context, with nothing known of the storage. -/
def bare (ctx : CallContext) : Env := ⟨ctx, fun _ => none⟩

/-- What is known of the storage holds in the world `w`. -/
def Env.Holds (ctx : Env) (w : World) : Prop :=
  ∀ k v, ctx.slots k = some v → (Jaune.State.get w.state ctx.recipient).storage.get k = v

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

/-- The operations whose word depends on more than operands, call context and return data. -/
def impure : PlainOp → Bool
  | .gas | .pc | .msize => true
  | _ => false

/-- The operations that read the return data. -/
def readsAnswer : PlainOp → Bool
  | .returndatasize | .returndatacopy => true
  | _ => false

/-- The view that a pure operation is read at: only the call context and the return data count. -/
def view0 (ctx : CallContext) (rd : Bytes) : Word.View := ⟨⟨0, ctx⟩, 0, rd, 0⟩

/-- One instruction.  `rd` is the return data, where it is known. -/
def exec (ctx : Env) (rd : Option Bytes) : NextOp → St → Option St
  | .push xs _, s => some ⟨xs.toU256 :: s.stack, s.mem⟩
  | .plain op, s =>
    if impure op || (readsAnswer op && rd.isNone) then none else
    match PlainOp.family op with
    | .word row =>
      match popArgs row.arity s.stack with
      | none => none
      | some (args, rest) =>
        match row.result with
        | none => some ⟨rest, s.mem⟩
        | some f => some ⟨f args (view0 ctx (rd.getD [])) :: rest, s.mem⟩
    | .shuffle row =>
      match row.shuffle with
      | none => none
      | some sh => (sh.apply s.stack).map (⟨·, s.mem⟩)
    | .memory row =>
      match popArgs row.arity s.stack with
      | none => none
      | some (args, rest) =>
        (row.effect.apply ctx.calldata ctx.code (rd.getD []) args s.mem).map
          fun r => ⟨MemoryEffect.stackAfter r.2 rest, r.1⟩
    | .read _ =>
      match op, s.stack with
      | .sload, k :: rest => (ctx.slots k).map (⟨· :: rest, s.mem⟩)
      | _, _ => none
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
  /-- A `STATICCALL` with all the gas there is, with the rest of its operands on the stack of `s`:
  `f` goes on with the answer, and then the callers `ks`, the innermost first. -/
  | asks (f : SFunc) (s : St) (ks : List SFunc)

/-- What follows a `STATICCALL` with all the gas there is, and the state with its operands.  The compiler
reads the gas at once, or puts two operands in place after it. -/
def asked : NextOp → SFunc → St → Option (SFunc × St)
  | .plain .gas, .next (.message .staticcall) f, s => some (f, s)
  | .plain .gas, .next (.plain (.swap 3)) (.next (.push [] _) (.next (.plain (.swap 4)) (.next (.message .staticcall) f))),
      ⟨ii :: size :: oi :: target :: s, m⟩ => some (f, ⟨target :: ii :: size :: oi :: 0 :: s, m⟩)
  | _, _, _ => none

/-- The interpreter, by fuel.  `none` is no answer: the fuel ran out, the stack
is too short, or the code reached an instruction the interpreter does not have.
`rd` is the return data, where it is known; a call of a function forgets it. -/
def run (fs : List SFunc) (ctx : Env) (rd : Option Bytes) : Nat → SFunc → St → Option Res
  | 0, _, _ => none
  | n + 1, .branch f g, ⟨_ :: w :: s, m⟩ =>
    if w = 0 then run fs ctx rd n f ⟨s, m⟩ else run fs ctx rd n g ⟨s, m⟩
  | n + 1, .branchTo f k, ⟨_ :: w :: s, m⟩ =>
    if w = 0 then run fs ctx rd n f ⟨s, m⟩ else (fs[k]?).bind (run fs ctx rd n · ⟨s, m⟩)
  | _ + 1, .last .stop, _ => some (.finished [])
  | _ + 1, .last .return_, ⟨a :: k :: _, m⟩ => some (.finished (m.read a.toNat k.toNat).1)
  | _ + 1, .last .revert, ⟨a :: k :: _, m⟩ => some (.reverted (m.read a.toNat k.toNat).1)
  | n + 1, .next op f, s =>
    match asked op f s with
    | some (g, q) => some (.asks g q [])
    | none => (exec ctx rd op s).bind (run fs ctx rd n f)
  | n + 1, .dest f, s => run fs ctx rd n f s
  | n + 1, .jump k, ⟨_ :: s, m⟩ => (fs[k]?).bind (run fs ctx rd n · ⟨s, m⟩)
  | _ + 1, .ret, ⟨_ :: s, m⟩ => some (.returned ⟨s, m⟩)
  | n + 1, .callNext k f, ⟨_ :: s, m⟩ =>
    (fs[k]?).bind fun g => (run fs ctx none n g ⟨s, m⟩).bind fun
      | .returned s' => run fs ctx none n f s'
      | .asks g s' ks => some (.asks g s' (ks ++ [f]))
      | r => some r
  | _ + 1, _, _ => none

/-- How a run goes on: `f` from `s`, and then the callers `ks`, the innermost first. -/
def Goes (P : CallContext → Frame.State → NextOp → Frame.State → Prop) (fs : List SFunc)
    (ctx : CallContext) (s : Frame.State) (f : SFunc) : List SFunc → Outcome → Prop
  | [], o => SFunc.RunP P fs ctx s f o
  | k :: ks, o => (∃ e, o = .halted e ∧ SFunc.RunP P fs ctx s f (.halted e)) ∨
      ∃ s', SFunc.RunP P fs ctx s f (.returned s') ∧ Goes P fs ctx s' k ks o

/-- The interpreter's view of an outcome.  Where the code made a call, the machine made it from
that state, and went on from where the call left it. -/
def Res.Of (P : CallContext → Frame.State → NextOp → Frame.State → Prop) (fs : List SFunc)
    (ctx : CallContext) : Res → Outcome → Prop
  | .finished out, .halted (.finished out' _) => out = out'
  | .reverted out, .halted (.reverted out' _) => out = out'
  | .returned s, .returned s' => s = .of s'
  | .asks f s ks, o => ∃ gas s₀ s₁, ⟨gas :: s.stack, s.mem⟩ = St.of s₀ ∧ P ctx s₀ (.message .staticcall) s₁ ∧
      Goes P fs ctx s₁ f ks o
  | _, _ => False

end Knomosis.Evm
