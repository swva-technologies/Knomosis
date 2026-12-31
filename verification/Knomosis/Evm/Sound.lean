-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.Evm.Interp

/-!
Knomosis.Evm.Sound: the interpreter agrees with the EVM (MV.1a).

`run_sound`: if `run` computes a result for a program, then every run of the
program that does not halt exceptionally ended with it.  A run that does halt
exceptionally, out of gas or stack, is a revert to its caller; that an honest
input never causes one is MV.2's gas bound.
-/

namespace Knomosis.Evm

open Jaune Blanc.Lift

/-- A step on the machine alone changes the machine alone. -/
theorem liftMachine_ok {core : Machine → Except (ExceptionalHalt × Machine) Machine}
    {s t : Frame.State} (hc : s.liftMachine core = .ok t) :
    ∃ m, core s.machine = .ok m ∧ t = s.withMachine m := by
  unfold Frame.State.liftMachine at hc
  cases hm : core s.machine with
  | error e => rw [hm] at hc; cases hc
  | ok m => rw [hm] at hc; cases hc; exact ⟨m, rfl, rfl⟩

/-- A step that goes on did not halt. -/
theorem ofHalt_next {pc pc' : Nat} {x : Except (ExceptionalHalt × Frame.State) Frame.State}
    {t : Frame.State} (h : Step.ofHalt pc x = .next pc' t) : x = .ok t := by
  unfold Step.ofHalt at h; split at h <;> cases h; rfl

/-- A step on the machine starts no call. -/
theorem ofHalt_spawn {pc pc' : Nat} {x : Except (ExceptionalHalt × Frame.State) Frame.State}
    {c p} (h : Step.ofHalt pc x = .spawn c p pc') : False := by
  unfold Step.ofHalt at h; split at h <;> cases h

/-- A step that reads the world changes the machine, and what it touched. -/
theorem liftRead_ok {rules : ForkRules}
    {core : Machine → Except (ExceptionalHalt × Machine × ReadTouch) (Machine × ReadTouch)}
    {s t : Frame.State} (hc : s.liftRead rules core = .ok t) :
    ∃ m r, core s.machine = .ok (m, r) ∧ t = (s.withMachine m).applyReadTouch rules r := by
  unfold Frame.State.liftRead at hc
  split at hc <;> cases hc
  exact ⟨_, _, ‹_›, rfl⟩

/-- What is known of the return data holds of it. -/
def Knows (rd : Option Bytes) (s : Frame.State) : Prop := ∀ x ∈ rd, s.machine.returnData = x

/-- Nothing is known. -/
theorem Knows.none {s : Frame.State} : Knows .none s := fun _ h => by cases h

/-- It still holds. -/
theorem Knows.keep {rd : Option Bytes} {s t : Frame.State} (h : Knows rd s)
    (e : s.machine.returnData = t.machine.returnData) : Knows rd t := fun x hx => e.symm.trans (h x hx)

/-- An operation that the interpreter has reads return data that is known, or none. -/
theorem known {op : PlainOp} {rd : Option Bytes} {s : Frame.State} (hk : Knows rd s)
    (h : (impure op || (readsAnswer op && rd.isNone)) = false) :
    impure op = false ∧ (readsAnswer op = true → rd.getD [] = s.machine.returnData) := by
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
  refine ⟨h.1, fun hr => ?_⟩
  cases rd with
  | none => rcases h.2 with h | h <;> simp_all
  | some x => exact (hk x rfl).symm

/-- A pure row's word is the one at the canonical view. -/
theorem word_view {op : PlainOp} (hop : impure op = false) {row : WordRow}
    (hrow : PlainOp.family op = .word row) {f} (hf : row.result = some f) (args : Words row.arity)
    (v : Word.View) (ctx : CallContext) (rd : Bytes) (hv : v.context = ctx)
    (hr : readsAnswer op = true → rd = v.returnData) :
    f args v = f args (view0 ctx rd) := by
  subst hv
  cases op <;> first
    | (cases hop; done)
    | (cases hrow; done)
    | (cases hr rfl; cases hrow; cases hf; rfl)
    | (cases hrow; cases hf; rfl)
    | (cases hrow; cases hf)

/-- A row on the memory reads the return data only where it says so. -/
theorem returnData_free {op : PlainOp} {row : MemoryRow} (hrow : PlainOp.family op = .memory row)
    (cd code rd rd') (hr : readsAnswer op = true → rd' = rd) (args : Words row.arity) (m : Memory) :
    row.effect.apply cd code rd args m = row.effect.apply cd code rd' args m := by
  cases op <;> first | (cases hr rfl; rfl) | (cases hrow; done) | (cases hrow; rfl)

/-- An operation steps as its family says. -/
theorem stepCore_eq (pc : Nat) (ctx : CallContext) (s : Frame.State) (op : PlainOp) :
    PlainOp.stepCore pc ctx s op = (PlainOp.family op).step ⟨pc, ctx, s⟩ := rfl

/-- One instruction: what `exec` computes is what the machine did. -/
theorem exec_sound {ctx : Env} {s t : Frame.State} {n : NextOp}
    (hk : Knows ctx.answer s) (hw : ∀ op, n = .plain op → ctx.Holds s.world op) (hr : NextOp.Run ctx s n t) {r : St}
    (he : exec ctx n (.of s) = some r) : r = .of t ∧ Knows ctx.answer t := by
  obtain ⟨pc, pc', h | ⟨c, p, _, h, -⟩⟩ := hr
  · cases n with
    | push xs hx =>
      obtain ⟨m, hm, rfl⟩ := liftMachine_ok (ofHalt_next h)
      obtain ⟨-, args, rest, hs, -, ho, hmem, -, hrd⟩ := WordRow.step_ok hm
      cases he
      refine ⟨?_, fun x hx => hrd.trans (hk x hx)⟩
      simp only [NextOp.pushRow, Words.toList, List.nil_append] at hs ho
      ext1
      · exact Eq.trans (congrArg (xs.toU256 :: ·) hs) (Eq.symm ho)
      · exact hmem.symm
    | plain op =>
      have h' := ofHalt_next h
      simp only [exec] at he
      split at he
      · cases he
      · rename_i himp
        obtain ⟨himp, hread⟩ := known hk (Bool.eq_false_iff.2 himp)
        simp only [PlainOp.step] at h'
        split at he
        · rename_i row hrow
          rw [stepCore_eq, hrow] at h'
          obtain ⟨m, hm, rfl⟩ := liftMachine_ok h'
          obtain ⟨-, args, rest, hs, -, ho, hmem, -, hrd⟩ := WordRow.step_ok hm
          refine ⟨?_, fun x hx => hrd.trans (hk x hx)⟩
          change s.machine.stack = _ at hs
          simp only [St.of, hs, popArgs_append] at he
          split at he
          · rename_i hn
            cases he
            simp only [hn] at ho
            exact St.ext ho.symm hmem.symm
          · rename_i f hf
            cases he
            simp only [hf] at ho
            refine St.ext ?_ hmem.symm
            exact Eq.trans (congrArg (· :: rest) (word_view himp hrow hf args
              ⟨⟨pc, ctx⟩, s.machine.memory.size, s.machine.returnData, m.gasLeft⟩ ctx _ rfl hread).symm)
              ho.symm
        · rename_i row hrow
          rw [stepCore_eq, hrow] at h'
          obtain ⟨m, hm, rfl⟩ := liftMachine_ok h'
          obtain ⟨-, -, sh, st, hsh, hap, -, rfl⟩ := ShuffleRow.step_ok hm
          simp only [St.of, hsh, hap, Option.map_some] at he
          cases he; exact ⟨rfl, hk⟩
        · rename_i row hrow
          rw [stepCore_eq, hrow] at h'
          obtain ⟨m, hm, rfl⟩ := liftMachine_ok h'
          obtain ⟨-, args, rest, pushed, hs, -, hap, ho, -, hrd⟩ := MemoryRow.step_ok hm
          refine ⟨?_, fun x hx => hrd.trans (hk x hx)⟩
          change s.machine.stack = _ at hs
          simp only [St.of, hs, popArgs_append] at he
          rw [← returnData_free hrow ctx.calldata ctx.code s.machine.returnData _ hread args
            s.machine.memory, hap] at he
          cases he
          exact St.ext ho.symm rfl
        · split at he
          · rename_i k rest hs _ hrow
            cases hrow
            obtain ⟨m, tch, hm, rfl⟩ := liftRead_ok h'
            obtain ⟨-, key, m₁, hp, -, -, hrd, -, -, hm₁⟩ := ReadRow.step_ok hm
            obtain ⟨rest', hs', rfl⟩ := MemoryReadFacts.pop_ok_inversion hp
            obtain ⟨rfl, rfl⟩ := List.cons.inj ((show s.machine.stack = _ from hs).symm.trans hs')
            obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 he
            have e := (Frame.State.applyReadTouch_keeps ctx.block.rules tch (s.withMachine m)).1
            refine ⟨?_, fun x hx => (congrArg Machine.returnData e).trans (hrd.trans (hk x hx))⟩
            have hmem : m.memory = s.machine.memory := by rw [hm₁]
            refine St.ext ?_ (.symm ((congrArg Machine.memory e).trans hmem))
            refine .symm ((congrArg Machine.stack e).trans ((show m.stack = _ by rw [hm₁]).trans ?_))
            exact congrArg (· :: rest) (hw _ rfl k v hv)
          · rename_i a d o k rest hs _ hrow
            cases hrow
            obtain ⟨m, tch, hm, rfl⟩ := liftRead_ok h'
            obtain ⟨-, key, m₁, hp, -, -, hrd, d', o', k', rest', hs', -, hm₁⟩ := ReadRow.step_ok hm
            simp only [ReadTarget.pop, Machine.popToAddress] at hp
            split at hp
            · cases hp
            · rename_i x mp hpop
              cases hp
              obtain ⟨r1, hs1, rfl⟩ := MemoryReadFacts.pop_ok_inversion hpop
              obtain ⟨rfl, rfl⟩ := List.cons.inj ((show s.machine.stack = _ from hs).symm.trans hs1)
              cases hs'
              obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 he
              have e := (Frame.State.applyReadTouch_keeps ctx.block.rules tch (s.withMachine m)).1
              refine ⟨?_, fun x hx => (congrArg Machine.returnData e).trans (hrd.trans (hk x hx))⟩
              refine St.ext (.symm ((congrArg Machine.stack e).trans (congrArg Machine.stack hm₁))) ?_
              refine .symm ((congrArg Machine.memory e).trans ((congrArg Machine.memory hm₁).trans ?_))
              rw [← hw _ rfl _ _ hv]
              rfl
          · cases he
        · cases he
    | message _ => cases he
    | dupn _ => cases he
    | swapn _ => cases he
    | exchange _ => cases he
  · cases n with
    | message _ => cases he
    | push _ _ => exact (ofHalt_spawn h).elim
    | plain _ => exact (ofHalt_spawn h).elim
    | dupn _ => cases he
    | swapn _ => cases he
    | exchange _ => cases he

/-- `GAS` pushes some word. -/
theorem gas_step {ctx : CallContext} {s t : Frame.State} (hr : NextOp.Run ctx s (.plain .gas) t) :
    ∃ g, ⟨g :: (St.of s).stack, (St.of s).mem⟩ = St.of t := by
  obtain ⟨pc, pc', h | ⟨c, p, _, h, -⟩⟩ := hr
  · obtain ⟨m, hm, rfl⟩ := liftMachine_ok (ofHalt_next h)
    obtain ⟨-, args, rest, hs, -, ho, hmem, -⟩ := WordRow.step_ok hm
    exact ⟨_, St.ext ((congrArg _ hs).trans ho.symm) hmem.symm⟩
  · exact (ofHalt_spawn h).elim

/-- The instruction that ends a run ends it as `run` says. -/
theorem last_sound {P : CallContext → Frame.State → NextOp → Frame.State → Prop} {ctx : Env} {s : Frame.State} {fs n l e} (hstop : Stops e)
    (h : HaltOp.step ctx s l = .ok e) {r : Res}
    (he : run fs ctx (n + 1) (.last l) (.of s) = some r) : r.Of P fs ctx (.halted e) := by
  cases l with
  | stop => cases he; cases h; rfl
  | selfdestruct => simp [run] at he
  | return_ =>
    rcases hs : s.machine.stack with _ | ⟨a, _ | ⟨k, rest⟩⟩ <;>
      simp only [St.of, hs, run, reduceCtorEq, Option.some.injEq] at he
    subst he
    simp only [HaltOp.step] at h
    unfold Frame.Exit.catchHalt at h
    split at h
    · cases h; exact hstop.elim
    · rename_i heq
      subst h
      simp only [bind, Except.bind, Frame.State.popToNat, Frame.State.liftMachineValue,
        Machine.popToNat, Machine.pop, hs, Frame.State.withMachine_machine, Frame.State.chargeGas,
        Frame.State.liftMachine, Machine.chargeGas] at heq
      split at heq
      · cases heq
      · rename_i hh
        split at hh <;> rename_i hh2
        · cases hh
        · cases hh
          split at hh2 <;> cases hh2
          cases heq; rfl
  | revert =>
    rcases hs : s.machine.stack with _ | ⟨a, _ | ⟨k, rest⟩⟩ <;>
      simp only [St.of, hs, run, reduceCtorEq, Option.some.injEq] at he
    subst he
    simp only [HaltOp.step] at h
    unfold Frame.Exit.catchHalt at h
    split at h
    · cases h; exact hstop.elim
    · rename_i heq
      subst h
      simp only [bind, Except.bind, Frame.State.popToNat, Frame.State.liftMachineValue,
        Machine.popToNat, Machine.pop, hs, Frame.State.withMachine_machine, Frame.State.chargeGas,
        Frame.State.liftMachine, Machine.chargeGas] at heq
      split at heq
      · cases heq
      · rename_i hh
        split at hh <;> rename_i hh2
        · cases hh
        · cases hh
          split at hh2 <;> cases hh2
          cases heq; rfl

/-- Outcomes other than an exceptional halt. -/
def Good : Outcome → Prop
  | .halted e => Stops e
  | .returned _ => True

/-- A step that pops and pays gas, in the interpreter's view. -/
theorem of_pop {xs : List U256} {s s' : Frame.State} (h : PopBurn xs s s') :
    St.of s = ⟨xs ++ (St.of s').stack, (St.of s').mem⟩ :=
  St.ext h.machine.stack h.machine.memory

/-- A step that pays gas changes nothing in the interpreter's view. -/
theorem of_burn {s s' : Frame.State} (h : Burn s s') : St.of s = .of s' :=
  St.ext h.machine.stack h.machine.memory

section Goes

variable {P : CallContext → Frame.State → NextOp → Frame.State → Prop} {fs : List SFunc}
  {ctx : CallContext} {s : Frame.State} {f g : SFunc} {ks : List SFunc}

/-- A halt ends every caller. -/
theorem Goes.halts {e} (h : Goes P fs ctx s f ks (.halted e)) (g : SFunc) :
    Goes P fs ctx s f (ks ++ [g]) (.halted e) := by
  induction ks generalizing s f with
  | nil => exact .inl ⟨e, rfl, h⟩
  | cons k ks ih =>
    rcases h with h | ⟨s', h, h'⟩
    · exact .inl h
    · exact .inr ⟨s', h, ih h'⟩

/-- A return goes on with the callers. -/
theorem Goes.returns {s'} {o : Outcome} {l : List SFunc} (h : Goes P fs ctx s f ks (.returned s'))
    (h' : Goes P fs ctx s' g l o) : Goes P fs ctx s f (ks ++ g :: l) o := by
  induction ks generalizing s f with
  | nil => exact .inr ⟨s', h, h'⟩
  | cons k ks ih =>
    rcases h with ⟨e, h, -⟩ | ⟨s₁, h, h₁⟩
    · cases h
    · exact .inr ⟨s₁, h, ih h₁⟩

end Goes

/-- Where a function returned, what was known of the return data still holds. -/
def Kept (ctx : Env) : Res → Outcome → Prop
  | .returned _, .returned s => Knows ctx.answer s
  | _, _ => True

/-- **What the interpreter computes is what happened.** -/
theorem run_sound {P : CallContext → Frame.State → NextOp → Frame.State → Prop}
    (hP : ∀ {ctx s n t}, P ctx s n t → NextOp.Run ctx s n t) {fs : List SFunc} {ctx : Env}
    (hw : ∀ op s t, P ctx s (.plain op) t → ctx.Holds s.world op)
    {s : Frame.State} {f : SFunc} {o : Outcome} (h : SFunc.RunP P fs ctx s f o) (hg : Good o) :
    ∀ (_ : Knows ctx.answer s) {n : Nat} {r : Res}, run fs ctx n f (.of s) = some r → r.Of P fs ctx o ∧ Kept ctx r o := by
  induction h with
  | zero d hp _ ih =>
    intro hk n r he
    cases n with
    | zero => cases he
    | succ n => rw [of_pop hp] at he; exact ih hg (hk.keep hp.machine.returnData) (by simpa [run] using he)
  | succ d w hw hp _ ih =>
    intro hk n r he
    cases n with
    | zero => cases he
    | succ n => rw [of_pop hp] at he; exact ih hg (hk.keep hp.machine.returnData) (by simpa [run, hw] using he)
  | toZero d hp _ ih =>
    intro hk n r he
    cases n with
    | zero => cases he
    | succ n => rw [of_pop hp] at he; exact ih hg (hk.keep hp.machine.returnData) (by simpa [run] using he)
  | toSucc d w hw hf hp _ ih =>
    intro hk n r he
    cases n with
    | zero => cases he
    | succ n => rw [of_pop hp] at he; exact ih hg (hk.keep hp.machine.returnData) (by simpa [run, hw, hf] using he)
  | last hs =>
    intro hk n r he
    cases n with
    | zero => cases he
    | succ n => exact ⟨last_sound hg hs he, by cases r <;> trivial⟩
  | @next _ _ op _ _ hn hf ih =>
    intro hk n r he
    cases n with
    | zero => cases he
    | succ n =>
      simp only [run] at he
      split at he
      · rename_i hq
        unfold asked at hq
        split at hq <;> cases hq
        cases he
        cases hf with
        | next hcall hf => exact let ⟨g, hs⟩ := gas_step (hP hn); ⟨⟨g, _, _, hs, hcall, hf⟩, trivial⟩
      · obtain ⟨u, hu, he⟩ := Option.bind_eq_some_iff.1 he
        obtain ⟨rfl, hk'⟩ := exec_sound hk (fun _ e => hw _ _ _ (e ▸ hn)) (hP hn) hu
        exact ih hg hk' he
  | dest hb _ ih =>
    intro hk n r he
    cases n with
    | zero => cases he
    | succ n => rw [of_burn hb] at he; exact ih hg (hk.keep hb.machine.returnData) (by simpa [run] using he)
  | jump d hf hp _ ih =>
    intro hk n r he
    cases n with
    | zero => cases he
    | succ n => rw [of_pop hp] at he; exact ih hg (hk.keep hp.machine.returnData) (by simpa [run, hf] using he)
  | ret d hp =>
    intro hk n r he
    cases n with
    | zero => cases he
    | succ n =>
      rw [of_pop hp] at he
      simp only [run, List.cons_append, List.nil_append] at he
      cases he
      exact ⟨rfl, hk.keep hp.machine.returnData⟩
  | callHalt d hf hp _ ih =>
    intro hk n r he
    cases n with
    | zero => cases he
    | succ n =>
      rw [of_pop hp] at he
      simp only [run, hf, List.cons_append, List.nil_append, Option.bind_some] at he
      obtain ⟨u, hu, he⟩ := Option.bind_eq_some_iff.1 he
      have := (ih hg (hk.keep hp.machine.returnData) hu).1
      cases u with
      | returned _ => exact this.elim
      | finished _ => cases he; exact ⟨this, trivial⟩
      | reverted _ => cases he; exact ⟨this, trivial⟩
      | asks _ _ ks =>
        cases he
        obtain ⟨g₀, s₀, s₁, hs, hp, h⟩ := this
        exact ⟨⟨g₀, s₀, s₁, hs, hp, h.halts _⟩, trivial⟩
  | callRet d hf hp _ hrest ih₁ ih₂ =>
    intro hk n r he
    cases n with
    | zero => cases he
    | succ n =>
      rw [of_pop hp] at he
      simp only [run, hf, List.cons_append, List.nil_append, Option.bind_some] at he
      obtain ⟨u, hu, he⟩ := Option.bind_eq_some_iff.1 he
      obtain ⟨this, hk'⟩ := ih₁ trivial (hk.keep hp.machine.returnData) hu
      cases u with
      | returned _ => cases this; exact ih₂ hg hk' he
      | finished _ => exact this.elim
      | reverted _ => exact this.elim
      | asks _ _ ks =>
        cases he
        obtain ⟨g₀, s₀, s₁, hs, hp, h⟩ := this
        exact ⟨⟨g₀, s₀, s₁, hs, hp, h.returns (l := []) hrest⟩, trivial⟩
  | pcAt _ _ _ _ =>
    intro hk n r he
    cases n <;> simp [run] at he

end Knomosis.Evm
