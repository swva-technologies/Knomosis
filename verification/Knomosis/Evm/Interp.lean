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
the stack, the memory and the call data, and reads words of storage and the
code of other contracts where they are known, so an interpreter of those says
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

/-- What a run reads besides its stack and memory: the call context, and what is known of the world and
of the last call's answer. -/
structure Env extends CallContext where
  /-- The word in a slot of the contract's storage, where it is known. -/
  slots : U256 → Option U256 := fun _ => none
  /-- The code at an address, where it is known. -/
  codes : U256 → Option ByteArray := fun _ => none
  /-- The return data of the last call, where it is known. -/
  answer : Option Bytes := none

instance : CoeOut Env CallContext := ⟨Env.toCallContext⟩

/-- A call context, with nothing known of the world. -/
def bare (ctx : CallContext) : Env := { ctx with }

/-- The same, after a call that returned `rd`. -/
def Env.after (ctx : Env) (rd : Bytes) : Env := { ctx with answer := some rd }

/-- What the operation reads of the world `w` is what is known of it. -/
def Env.Holds (ctx : Env) (w : World) : PlainOp → Prop
  | .sload => ∀ k v, ctx.slots k = some v → (Jaune.State.get w.state ctx.recipient).storage.get k = v
  | .extcodecopy => ∀ a c, ctx.codes a = some c → (Jaune.State.get w.state a.toAddress).code = c
  | _ => True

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

/-- One instruction. -/
def exec (ctx : Env) : NextOp → St → Option St
  | .push xs _, s => some ⟨xs.toU256 :: s.stack, s.mem⟩
  | .plain op, s =>
    if impure op || (readsAnswer op && ctx.answer.isNone) then none else
    match PlainOp.family op with
    | .word row =>
      match popArgs row.arity s.stack with
      | none => none
      | some (args, rest) =>
        match row.result with
        | none => some ⟨rest, s.mem⟩
        | some f => some ⟨f args (view0 ctx (ctx.answer.getD [])) :: rest, s.mem⟩
    | .shuffle row =>
      match row.shuffle with
      | none => none
      | some sh => (sh.apply s.stack).map (⟨·, s.mem⟩)
    | .memory row =>
      match popArgs row.arity s.stack with
      | none => none
      | some (args, rest) =>
        (row.effect.apply ctx.calldata ctx.code (ctx.answer.getD []) args s.mem).map
          fun r => ⟨MemoryEffect.stackAfter r.2 rest, r.1⟩
    | .read _ =>
      match op, s.stack with
      | .sload, k :: rest => (ctx.slots k).map (⟨· :: rest, s.mem⟩)
      | .extcodecopy, a :: d :: o :: n :: rest =>
        (ctx.codes a).map fun c => ⟨rest, s.mem.write d.toNat (c.sliceD o.toNat n.toNat 0)⟩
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

/-- What follows a `STATICCALL` with all the gas there is. -/
def asked : NextOp → SFunc → Option SFunc
  | .plain .gas, .next (.message .staticcall) f => some f
  | _, _ => none

/-- The interpreter, by fuel.  `none` is no answer: the fuel ran out, the stack
is too short, or the code reached an instruction the interpreter does not have. -/
def run (fs : List SFunc) (ctx : Env) : Nat → SFunc → St → Option Res
  | 0, _, _ => none
  | n + 1, .branch f g, ⟨_ :: w :: s, m⟩ =>
    if w = 0 then run fs ctx n f ⟨s, m⟩ else run fs ctx n g ⟨s, m⟩
  | n + 1, .branchTo f k, ⟨_ :: w :: s, m⟩ =>
    if w = 0 then run fs ctx n f ⟨s, m⟩ else (fs[k]?).bind (run fs ctx n · ⟨s, m⟩)
  | _ + 1, .last .stop, _ => some (.finished [])
  | _ + 1, .last .return_, ⟨a :: k :: _, m⟩ => some (.finished (m.read a.toNat k.toNat).1)
  | _ + 1, .last .revert, ⟨a :: k :: _, m⟩ => some (.reverted (m.read a.toNat k.toNat).1)
  | n + 1, .next op f, s =>
    match asked op f with
    | some g => some (.asks g s [])
    | none => (exec ctx op s).bind (run fs ctx n f)
  | n + 1, .dest f, s => run fs ctx n f s
  | n + 1, .jump k, ⟨_ :: s, m⟩ => (fs[k]?).bind (run fs ctx n · ⟨s, m⟩)
  | _ + 1, .ret, ⟨_ :: s, m⟩ => some (.returned ⟨s, m⟩)
  | n + 1, .callNext k f, ⟨_ :: s, m⟩ =>
    (fs[k]?).bind fun g => (run fs ctx n g ⟨s, m⟩).bind fun
      | .returned s' => run fs ctx n f s'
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
