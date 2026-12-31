-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Blanc.Lift.CallBoundary

/-!
Knomosis.Evm.Calls: what a `STATICCALL` leaves, under any of the EVM's gas
rules (MV.1c).

Blanc proves this for the rules before EIP-8037, which meters the growth of
the state apart from the rest.  Under the rules since then the call sends
its child what is left of that gas, and takes it back.  Neither touches what
the code sees: the stack, the memory and the return data.
-/

namespace Knomosis.Evm

open Jaune Blanc.Lift

variable {ctx : CallContext} {s s' : Frame.State} {gas target ii size oi os : U256} {rest : List U256}

/-- Taking gas leaves the stack and the memory. -/
theorem charge_keeps {s t : Frame.State} {cost : Nat} (h : s.chargeGas cost = .ok t) : t.stack = s.stack ∧ t.memory = s.memory := by
  unfold Frame.State.chargeGas Frame.State.liftMachine Machine.chargeGas at h
  split at h
  · cases h
  · next hc =>
    cases h
    split at hc <;> cases hc
    exact ⟨rfl, rfl⟩

/-- So does looking up whose code a call runs. -/
theorem access_keeps {s : Frame.State} {b : Bool} {a : Address} :
    (completeDelegationAccess s b a).2.stack = s.stack ∧ (completeDelegationAccess s b a).2.memory = s.memory := by
  cases b <;> exact ⟨rfl, rfl⟩

/-- And under the older rules. -/
theorem access_keeps' (rules : ForkRules) (s : Frame.State) (a : Address) :
    (ForkRules.accessDelegation rules s a).2.2.2.2.memory = s.memory := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · dsimp only
    split <;> rfl
  · rfl

/-- A push. -/
theorem push_leaves {s t : Frame.State} {v : U256} (h : s.push v = .ok t) : t.stack = v :: s.stack ∧ t.memory = s.memory := by
  unfold Frame.State.push Frame.State.liftMachine Machine.push at h
  by_cases hroom : s.machine.stack.length < 1024
  · simp only [hroom, ↓reduceIte, Except.ok.injEq] at h
    subst h; exact ⟨rfl, rfl⟩
  · simp only [hroom, ↓reduceIte, reduceCtorEq] at h

/-- Under the newer rules, a `STATICCALL` that ends at once had no depth left, and pushes a zero. -/
theorem done_metered {state : StateGasRules}
    (hs : s.stack = gas :: target :: ii :: size :: oi :: os :: rest) (hn : ctx.block.rules.stateGas = some state)
    (hd : MessageOp.step ctx s .staticcall = .done (.ok s')) :
    ctx.depthLeft = 0 ∧ s'.stack = 0 :: rest ∧ ∀ j, s'.memory.byteAt j = s.memory.byteAt j := by
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at hs
  subst operands
  simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine, Except.assert] at hd
  split at hd
  · cases hd
  split at hd
  · cases hd
  split at hd
  · cases hd
  next v charge =>
  have hc := (charge_keeps charge).1.trans access_keeps.1
  have hm : v.memory = memory := (charge_keeps charge).2.trans access_keeps.2
  simp only [prepareCallAmsterdam.step, Bool.false_eq_true, or_false, ite_false] at hd
  split at hd
  · next h0 =>
    refine ⟨h0, ?_⟩
    simp only [MessageOp.Outcome.ofExcept, bind, Except.bind, pure, Except.pure] at hd
    split at hd
    · cases hd
    · next hp =>
      split at hp
      · cases hp
      · next hpush =>
        cases hp; cases hd
        exact ⟨(push_leaves hpush).1.trans (congrArg _ hc), fun j => by
          rw [(push_leaves hpush).2]; exact congrArg (fun m : Memory => (m.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).byteAt j) hm⟩
  · cases hd

/-- Under the newer rules, the message that a `STATICCALL` sends, and what waits for its answer. -/
theorem spawn_metered {state : StateGasRules} {child : Frame} {pending : Pending}
    (hs : s.stack = gas :: target :: ii :: size :: oi :: os :: rest) (hn : ctx.block.rules.stateGas = some state)
    (hsp : MessageOp.step ctx s .staticcall = .spawn child pending) :
    child.message.kind = .call ∧ child.message.context.value = 0 ∧ child.message.context.recipient = target.toAddress ∧
      child.message.context.calldata = (s.memory.read ii.toNat size.toNat).1 ∧ child.checkpoint.stack = rest ∧
      child.checkpoint.memory = s.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)] ∧
      pending.target = .call oi.toNat os.toNat := by
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at hs
  subst operands
  simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine, Except.assert] at hsp
  split at hsp
  · cases hsp
  split at hsp
  · cases hsp
  split at hsp
  · cases hsp
  next v charge =>
  have h1 : v.stack = rest := (charge_keeps charge).1.trans access_keeps.1
  have h2 : v.memory = memory := (charge_keeps charge).2.trans access_keeps.2
  simp only [prepareCallAmsterdam.step, Bool.false_eq_true, or_false, ite_false] at hsp
  split at hsp
  · simp only [MessageOp.Outcome.ofExcept, bind, Except.bind, pure, Except.pure] at hsp
    split at hsp
    · cases hsp
    · next hp =>
      split at hp <;> cases hp
      cases hsp
  · cases hsp
    refine ⟨rfl, rfl, rfl, ?_, h1, ?_, rfl⟩
    · change v.memory.data.sliceD ii.toNat size.toNat 0 = memory.data.sliceD ii.toNat size.toNat 0
      rw [h2]
    · exact congrArg (fun m : Memory => m.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]) h2

/-- So does it under the older ones. -/
theorem done_depth {s s' : Frame.State} {gas target ii size oi os : U256} {rest : List U256}
    (hs : s.stack = gas :: target :: ii :: size :: oi :: os :: rest) (hn : ctx.block.rules.stateGas = none)
    (hd : MessageOp.step ctx s .staticcall = .done (.ok s')) :
    ctx.depthLeft = 0 ∧ ∀ j, s'.memory.byteAt j = s.memory.byteAt j := by
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at hs
  subst operands
  simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine] at hd
  split at hd
  · cases hd
  · next v charge =>
    simp only [prepareCall.step] at hd
    split at hd
    · refine ⟨by assumption, fun j => ?_⟩
      have hm : v.memory = memory := by
        refine (charge_keeps charge).2.trans ((access_keeps' ..).trans ?_)
        cases ctx.block.rules.access <;> rfl
      simp only [MessageOp.Outcome.ofExcept, bind, Except.bind, pure, Except.pure] at hd
      split at hd
      · cases hd
      · next hp =>
        split at hp
        · cases hp
        · next hpush =>
          cases hp; cases hd
          rw [(push_leaves hpush).2]; exact congrArg (fun m : Memory => (m.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).byteAt j) hm
    · cases hd

/-- **A `STATICCALL` that ends at once** had no depth left, and pushes a zero. -/
theorem staticcall_done (hs : s.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hd : MessageOp.step ctx s .staticcall = .done (.ok s')) :
    ctx.depthLeft = 0 ∧ s'.stack = 0 :: rest ∧ ∀ j, s'.memory.byteAt j = s.memory.byteAt j := by
  cases hn : ctx.block.rules.stateGas with
  | none => exact ⟨(done_depth hs hn hd).1, (message_step_done_eq_of_staticcall hs hn hd).2, (done_depth hs hn hd).2⟩
  | some => exact done_metered hs hn hd

/-- **The message that a `STATICCALL` sends**, and what waits for its answer. -/
theorem staticcall_spawn {child : Frame} {pending : Pending} (hs : s.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hsp : MessageOp.step ctx s .staticcall = .spawn child pending) :
    child.message.kind = .call ∧ child.message.context.value = 0 ∧ child.message.context.recipient = target.toAddress ∧
      child.message.context.calldata = (s.memory.read ii.toNat size.toNat).1 ∧ child.checkpoint.stack = rest ∧
      child.checkpoint.memory = s.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)] ∧
      pending.target = .call oi.toNat os.toNat := by
  cases hn : ctx.block.rules.stateGas with
  | none =>
    obtain ⟨h1, -, h2, h3, h4, -, -, h5, h6, h7⟩ := message_step_spawn_eq_of_staticcall hs hn hsp
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  | some => exact spawn_metered hs hn hsp

/-- **What the caller goes on with**: a zero, if the call failed; a one, and what the call returned, if not. -/
theorem resume_leaves {rules : ForkRules} {pending : Pending} {cp s' : Frame.State} {r : Frame.Result} {oi os : Nat}
    (htgt : pending.target = .call oi os) (hr : resume rules pending cp r = .ok (.ok s')) :
    (r.failed = true ∧ s'.stack = 0 :: cp.stack ∧ (os = 0 → ∀ j, s'.memory.byteAt j = cp.memory.byteAt j)) ∨ ∃ out gasLeft sg w sub trail, r = .success out gasLeft sg w sub trail ∧
      s'.stack = 1 :: cp.stack ∧ s'.machine.returnData = out ∧ s'.memory = cp.memory.write oi (out.take os) := by
  have hm : s'.machine = finishTarget pending.target r (absorbMeters rules pending cp.machine r) := by
    unfold resume at hr
    simp only [bind, Except.bind, pure, Except.pure] at hr
    repeat' split at hr
    all_goals first | (cases hr; rfl) | cases hr
  have hd : ∀ out g sg w sub tr, r = .success out g sg w sub tr → (absorbMeters rules pending cp.machine r).returnData = out := by
    rintro out g sg w sub tr rfl
    unfold absorbMeters
    rw [htgt]
    cases rules.stateGas <;> rfl
  have hme : (absorbMeters rules pending cp.machine r).memory = cp.memory := by
    unfold absorbMeters
    cases rules.stateGas with
    | none => rfl
    | some => dsimp only; repeat' split
              all_goals rfl
  have hst : (absorbMeters rules pending cp.machine r).stack = cp.stack := absorbMeters_stack ..
  rw [htgt] at hm
  unfold Frame.State.stack Frame.State.memory at *
  rw [hm]
  cases r with
  | success out g sg w sub tr => exact .inr ⟨out, g, sg, w, sub, tr, rfl, congrArg _ hst, hd _ _ _ _ _ _ rfl, congrArg (Memory.write · oi _) hme⟩
  | revert | halt =>
    refine .inl ⟨rfl, congrArg _ hst, ?_⟩
    rintro rfl j
    exact congrArg (fun m : Memory => m.byteAt j) hme

end Knomosis.Evm
