-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Blanc.Lift.CallBoundary
import Knomosis.Evm.Ends

/-!
Knomosis.Evm.Answer: what code does with the answer of a call (MV.1c).

The interpreter stops at a `STATICCALL` with `Res.asks`: the rest of the
code, the state, and the callers.  Here is how it goes on.  `EndsWith rd` is
`Ends` for code that has `rd` as its return data, which it can read until it
calls a function, and `Answered` runs the callers after it.  `answer_sound`
carries a question back to the bytes: the call was made, and the code went on
with what it returned.
-/

namespace Knomosis.Evm

open Jaune Blanc.Lift

variable {fs : List SFunc} {ctx : Env} {rd : Bytes} {f g : SFunc} {q q' : St} {Q : Res → Prop}

/-- `f` from `q`, with `rd` as its return data, ends in a way `Q` accepts. -/
def EndsWith (fs : List SFunc) (ctx : Env) (rd : Bytes) (f : SFunc) (q : St) (Q : Res → Prop) : Prop :=
  ∃ n r, run fs ctx (some rd) n f q = some r ∧ Q r

/-- What is computed without the return data is computed with it. -/
theorem exec_some {op : NextOp} (h : exec ctx none op q = some q') : exec ctx (some rd) op q = some q' := by
  cases op with
  | push _ _ => exact h
  | plain op =>
    simp only [exec, Option.isNone_none, Bool.and_true] at h
    split at h
    · cases h
    · rename_i hop
      have hi : impure op = false := by
        cases hh : impure op with
        | false => rfl
        | true => exact absurd (by rw [hh]; rfl) hop
      have hr : readsAnswer op = false := by
        cases hh : readsAnswer op with
        | false => rfl
        | true => exact absurd (by rw [hh, Bool.or_true]) hop
      simp only [exec, hi, hr, Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false]
      split at h
      · rename_i row hrow
        split at h
        · cases h
        · split at h
          · exact h
          · rename_i hf
            rw [← word_view hi hrow hf _ (view0 ctx (some rd |>.getD [])) ctx _ rfl (by rw [hr]; intro h; cases h)] at h
            exact h
      · exact h
      · rename_i row hrow
        split at h
        · cases h
        · rw [returnData_free hrow _ _ _ ((some rd).getD []) (by rw [hr]; intro h; cases h)] at h
          exact h
      · exact h
      · cases h
  | _ => cases h

/-- Code that does not read it goes on as before. -/
theorem run_some : ∀ {n f q r}, run fs ctx none n f q = some r → run fs ctx (some rd) n f q = some r := by
  intro n
  induction n with
  | zero => intro f q r h; simp [run] at h
  | succ n ih =>
    intro f q r h
    unfold run at h
    split at h
    all_goals try (simp at h; done)
    all_goals (have he := Nat.succ.inj ‹n + 1 = _›; subst he)
    all_goals rw [run]
    · split at h <;> rename_i hw
      · simp only [hw, ite_true]; exact ih h
      · simp only [hw, ite_false]; exact ih h
    · split at h <;> rename_i hw
      · simp only [hw, ite_true]; exact ih h
      · simp only [hw, ite_false]
        obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.1 h
        exact Option.bind_eq_some_iff.2 ⟨g, hg, ih h⟩
    · exact h
    · exact h
    · exact h
    · split at h
      · exact h
      · obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.1 h
        exact Option.bind_eq_some_iff.2 ⟨g, exec_some hg, ih h⟩
    · exact ih h
    · obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.1 h
      exact Option.bind_eq_some_iff.2 ⟨g, hg, ih h⟩
    · exact h
    · exact h

/-- Code that has read all it needs goes on as before. -/
theorem EndsWith.of (h : Ends fs ctx f q Q) : EndsWith fs ctx rd f q Q :=
  let ⟨n, r, h, hq⟩ := h; ⟨n, r, run_some h, hq⟩

/-- One instruction. -/
theorem EndsWith.next {op : NextOp} (hop : op ≠ .plain .gas) (he : exec ctx (some rd) op q = some q')
    (h : EndsWith fs ctx rd f q' Q) : EndsWith fs ctx rd (.next op f) q Q := by
  obtain ⟨n, r, h, hq⟩ := h
  refine ⟨n + 1, r, ?_, hq⟩
  have ha : asked op f = none := by
    unfold asked
    split
    · exact absurd rfl hop
    · rfl
  simp only [run, ha]
  exact Option.bind_eq_some_iff.2 ⟨q', he, h⟩

/-- An answer, copied to memory: some memory. -/
theorem EndsWith.copySome {d l : U256} {s m} (hl : l.toNat ≤ rd.length)
    (h : ∀ m', EndsWith fs ctx rd f ⟨s, m'⟩ Q) :
    EndsWith fs ctx rd (.next (.plain .returndatacopy) f) ⟨d :: 0 :: l :: s, m⟩ Q := by
  refine .next nofun ?_ (h (m.write d.toNat (rd.sliceD 0 l.toNat 0)))
  change ((if rd.length < (0 : U256).toNat + l.toNat then none
    else some (m.write d.toNat (rd.sliceD (0 : U256).toNat l.toNat 0), none)) : Option (Memory × Option U256)).map
      _ = _
  rw [show (0 : U256).toNat = 0 from rfl, ite_eq_right (by omega)]
  rfl

/-- The whole answer, copied to memory. -/
theorem EndsWith.copy {d l : U256} {s m} (hl : l.toNat = rd.length)
    (h : EndsWith fs ctx rd f ⟨s, m.write d.toNat rd⟩ Q) :
    EndsWith fs ctx rd (.next (.plain .returndatacopy) f) ⟨d :: 0 :: l :: s, m⟩ Q := by
  refine .next nofun ?_ h
  change ((if rd.length < (0 : U256).toNat + l.toNat then none
    else some (m.write d.toNat (rd.sliceD (0 : U256).toNat l.toNat 0), none)) : Option (Memory × Option U256)).map
      _ = _
  rw [show (0 : U256).toNat = 0 from rfl, hl, ite_eq_right (by omega), List.sliceD, List.drop_zero,
    List.takeD_eq_take _ (Nat.le_refl _), List.take_length]
  rfl

/-- `JUMPDEST`. -/
theorem EndsWith.dest (h : EndsWith fs ctx rd f q Q) : EndsWith fs ctx rd (.dest f) q Q :=
  let ⟨n, r, h, hq⟩ := h; ⟨n + 1, r, h, hq⟩

/-- `JUMPI`, not taken. -/
theorem EndsWith.zero {d w : U256} {s m} (hw : w = 0) (h : EndsWith fs ctx rd f ⟨s, m⟩ Q) :
    EndsWith fs ctx rd (.branch f g) ⟨d :: w :: s, m⟩ Q :=
  let ⟨n, r, h, hq⟩ := h; ⟨n + 1, r, by rw [run, ite_eq_left hw]; exact h, hq⟩

/-- `JUMPI`, taken. -/
theorem EndsWith.succ {d w : U256} {s m} (hw : w ≠ 0) (h : EndsWith fs ctx rd g ⟨s, m⟩ Q) :
    EndsWith fs ctx rd (.branch f g) ⟨d :: w :: s, m⟩ Q :=
  let ⟨n, r, h, hq⟩ := h; ⟨n + 1, r, by rw [run, ite_eq_right hw]; exact h, hq⟩

/-- `REVERT`. -/
theorem EndsWith.revert {x y : U256} {s m} (h : ∀ o, Q (.reverted o)) :
    EndsWith fs ctx rd (.last .revert) ⟨x :: y :: s, m⟩ Q := ⟨1, _, rfl, h _⟩

/-- What the callers `ks` make of a result, the innermost first. -/
def After (fs : List SFunc) (ctx : Env) : List SFunc → (Res → Prop) → Res → Prop
  | [], Q => Q
  | k :: ks, Q => Then fs ctx k (After fs ctx ks Q)

/-- A result that ends every caller, once it has. -/
def Res.under : Res → List SFunc → Res
  | .asks g q ks, ks' => .asks g q (ks ++ ks')
  | r, _ => r

/-- A result that is not a return ends every caller. -/
theorem After.under {r : Res} (hr : ∀ q, r ≠ .returned q) :
    ∀ {ks : List SFunc}, After fs ctx ks Q r → Q (r.under ks)
  | [], h => by cases r <;> first | exact h | (simpa only [Res.under, List.append_nil, After] using h)
  | k :: ks, h => by
    cases r with
    | returned q => exact absurd rfl (hr q)
    | asks g q ks' =>
      have := After.under (r := .asks g q (ks' ++ [k])) (fun _ h => by cases h) (ks := ks) h
      simpa only [Res.under, List.append_assoc, List.singleton_append] using this
    | _ => exact After.under hr (ks := ks) h

variable {P : CallContext → Frame.State → NextOp → Frame.State → Prop}

/-- **What the callers make of a result is what happened.** -/
theorem goes_sound (hP : ∀ {ctx s n t}, P ctx s n t → NextOp.Run ctx s n t)
    (hw : ∀ s t, P ctx s (.plain .sload) t → ctx.Holds s.world) {o : Outcome} (hg : Good o) :
    ∀ {ks : List SFunc} {f : SFunc} {s : Frame.State} {rd : Option Bytes} {n : Nat} {r : Res},
      Goes P fs ctx s f ks o → Knows rd s → run fs ctx rd n f (.of s) = some r → After fs ctx ks Q r →
      ∃ r : Res, r.Of P fs ctx o ∧ Q r
  | [], _, _, _, _, r, h, hk, hr, hq => ⟨r, run_sound hP hw h hg hk hr, hq⟩
  | k :: ks, f, s, rd, n, r, h, hk, hr, hq => by
    have add {g s ks' o} (h : Goes P fs ctx s g ks' o) (hg : ∃ e, o = .halted e) :
        ∀ l, Goes P fs ctx s g (ks' ++ l) o := by
      obtain ⟨e, rfl⟩ := hg
      intro l
      induction l generalizing ks' with
      | nil => rwa [List.append_nil]
      | cons x l ih => simpa only [List.append_assoc, List.singleton_append] using ih (h.halts x)
    rcases h with ⟨e, rfl, h⟩ | ⟨s', h, hrest⟩
    · have hOf := run_sound hP hw h hg hk hr
      cases r with
      | returned q => exact hOf.elim
      | finished out => exact ⟨_, hOf, After.under (fun _ h => by cases h) (ks := k :: ks) hq⟩
      | reverted out => exact ⟨_, hOf, After.under (fun _ h => by cases h) (ks := k :: ks) hq⟩
      | asks g q ks' =>
        obtain ⟨g₀, s₀, s₁, h1, h2, h3⟩ := hOf
        exact ⟨(Res.asks g q ks').under (k :: ks), ⟨g₀, s₀, s₁, h1, h2, add h3 ⟨_, rfl⟩ _⟩,
          After.under (fun _ h => by cases h) (ks := k :: ks) hq⟩
    · have hOf := run_sound hP hw h trivial hk hr
      cases r with
      | returned q =>
        cases hOf
        obtain ⟨n, r, hr, hq⟩ := hq
        exact goes_sound hP hw hg hrest .none hr hq
      | finished out => exact hOf.elim
      | reverted out => exact hOf.elim
      | asks g q ks' =>
        obtain ⟨g₀, s₀, s₁, h1, h2, h3⟩ := hOf
        exact ⟨(Res.asks g q ks').under (k :: ks), ⟨g₀, s₀, s₁, h1, h2, h3.returns hrest⟩, After.under (fun _ h => by cases h) (ks := k :: ks) hq⟩

/-- `c` is a call that the code in `ctx` made with a `STATICCALL`, of `target` with the call data `input`. -/
structure Called (T : Frame.Run.Node) (ctx : CallContext) (target : U256) (input : Bytes) (c : Frame.Run.Call) : Prop where
  /-- One of the run's calls. -/
  mem : c ∈ Frame.Run.calls T.run
  /-- The code made it. -/
  caller : c.site.node.start.context = ctx
  /-- It creates nothing. -/
  kind : c.child.message.kind = .call
  /-- It pays nothing. -/
  value : c.child.message.context.value = 0
  /-- Whom it calls. -/
  recipient : c.child.message.context.recipient = target.toAddress
  /-- With what. -/
  calldata : c.child.message.context.calldata = input

/-- In the run `T` a call of `target` with call data `input` returned `out`. -/
def Asked (T : Frame.Run.Node) (ctx : CallContext) (target : U256) (input out : Bytes) : Prop :=
  ∃ c, Called T ctx target input c ∧ ∃ gasLeft sg w sub trail, c.result = .ok (.success out gasLeft sg w sub trail)

/-- In the run `T` a call of `target` with call data `input` failed, or there was no depth left for it. -/
def Unanswered (T : Frame.Run.Node) (ctx : CallContext) (target : U256) (input : Bytes) : Prop :=
  ctx.depthLeft = 0 ∨ ∃ c, Called T ctx target input c ∧ ∃ r, c.result = .ok r ∧ r.failed = true

/-- A `STATICCALL` that ends at once had no depth left. -/
theorem done_depth {s s' : Frame.State} {gas target ii size oi os : U256} {rest : List U256}
    (hs : s.stack = gas :: target :: ii :: size :: oi :: os :: rest) (hn : ctx.block.rules.stateGas = none)
    (hd : MessageOp.step ctx s .staticcall = .done (.ok s')) : ctx.depthLeft = 0 := by
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at hs
  subst operands
  simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine] at hd
  split at hd
  · cases hd
  · simp only [prepareCall.step] at hd
    split at hd
    · assumption
    · cases hd

/-- **What a `STATICCALL` leaves**: a zero, if the call failed; a one, and what the call returned, if not. -/
theorem staticcall_leaves {T : Frame.Run.Node} {s s' : Frame.State} {gas target ii size oi os : U256} {rest : List U256}
    (hs : s.stack = gas :: target :: ii :: size :: oi :: os :: rest) (hn : ctx.block.rules.stateGas = none)
    (h : StepIn T ctx s (.message .staticcall) s') :
    s'.stack = 0 :: rest ∧ Unanswered T ctx target (s.memory.read ii.toNat size.toNat).1 ∨
      ∃ out, Asked T ctx target (s.memory.read ii.toNat size.toNat).1 out ∧ s'.stack = 1 :: rest ∧ s'.machine.returnData = out ∧
        s'.memory = (s.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write oi.toNat (out.take os.toNat) := by
  rcases h.next_or_call with ⟨pc, pc', hnext⟩ | ⟨c, hc, hctx, hst, pending, pc', hspawn, hres⟩
  · simp only [NextOp.step] at hnext
    rcases ho : MessageOp.step ctx s .staticcall with ex | ⟨child, p⟩ <;> rw [ho] at hnext
    · cases ex with
      | error e => simp only [MessageOp.Outcome.toStep, Step.ofHalt, reduceCtorEq] at hnext
      | ok st =>
        simp only [MessageOp.Outcome.toStep, Step.ofHalt, Step.next.injEq] at hnext
        rw [hnext.2] at ho
        exact .inl ⟨(message_step_done_eq_of_staticcall hs hn ho).2, .inl (done_depth hs hn ho)⟩
    · cases hnext
  · have hm : MessageOp.step ctx s .staticcall = .spawn c.child pending := by
      rw [← hctx, ← hst]
      simp only [NextOp.step] at hspawn
      cases ho : MessageOp.step c.site.node.start.context c.site.node.start.state .staticcall with
      | done ex => rw [ho] at hspawn; cases ex <;> cases hspawn
      | spawn ch p =>
        rw [ho] at hspawn
        injection hspawn with hch hp
        rw [hch, hp]
    obtain ⟨hk, -, hv, hrec, hcd, -, -, hcps, hcpm, htgt⟩ := message_step_spawn_eq_of_staticcall hs hn hm
    have C : Called T ctx target (s.memory.read ii.toNat size.toNat).1 c := ⟨hc, hctx, hk, hv, hrec, hcd⟩
    cases hr : c.result with
    | error f => rw [hr] at hres; cases hres
    | ok r =>
      rw [hr] at hres
      dsimp only [resumeCaller] at hres
      cases hr' : resume ctx.block.rules pending c.child.checkpoint r with
      | error f => rw [hr'] at hres; cases hres
      | ok x =>
        rw [hr'] at hres
        cases x with
        | error e => cases e; cases hres
        | ok st =>
          rw [Except.ok.inj hres] at hr'
          rcases resume_call_result hn htgt hr' with ⟨hf, hstk, -⟩ | ⟨out, g, sg, w', sub, tr, rfl, hstk, -, hrd, hmem⟩
          · exact .inl ⟨by rw [hstk, hcps], .inr ⟨c, C, r, hr, hf⟩⟩
          · exact .inr ⟨out, ⟨c, C, g, sg, w', sub, tr, hr⟩, by rw [hstk, hcps], hrd, by rw [hmem, hcpm]⟩

/-- **A question, answered.**  Where a run asked, the call was made, and the code went on with a zero
if it failed and with what it returned if it did not. -/
theorem answer_sound {T : Frame.Run.Node} {target ii size oi os : U256} {rest : List U256} {m : Memory}
    {ks : List SFunc} {ex : Frame.Exit} (hg : Stops ex) (hn : ctx.block.rules.stateGas = none)
    (hw : ∀ s s', StepIn T ctx s (.plain .sload) s' → ctx.Holds s.world)
    (h : (Res.asks f ⟨target :: ii :: size :: oi :: os :: rest, m⟩ ks).Of (StepIn T) fs ctx (.halted ex))
    (h0 : Unanswered T ctx target (m.read ii.toNat size.toNat).1 →
      ∀ rd m', EndsWith fs ctx rd f ⟨0 :: rest, m'⟩ (After fs ctx ks Q))
    (h1 : ∀ out, Asked T ctx target (m.read ii.toNat size.toNat).1 out →
      EndsWith fs ctx out f ⟨1 :: rest, (m.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write oi.toNat
        (out.take os.toNat)⟩ (After fs ctx ks Q)) :
    ∃ r : Res, r.Of (StepIn T) fs ctx (.halted ex) ∧ Q r := by
  obtain ⟨gas, s₀, s₁, hs, hstep, hgo⟩ := h
  have hstack : s₀.stack = gas :: target :: ii :: size :: oi :: os :: rest := (congrArg St.stack hs).symm
  have hmem : s₀.memory = m := (congrArg St.mem hs).symm
  have go {rd q} (hq : St.of s₁ = q) (hrd : s₁.machine.returnData = rd)
      (h : EndsWith fs ctx rd f q (After fs ctx ks Q)) : ∃ r : Res, r.Of (StepIn T) fs ctx (.halted ex) ∧ Q r := by
    obtain ⟨n, r, hr, hq'⟩ := h
    subst hq
    exact goes_sound StepIn.run hw hg hgo (fun x hx => by cases hx; exact hrd) hr hq'
  rcases staticcall_leaves hstack hn hstep with ⟨h, hu⟩ | ⟨out, ho, e1, e2, e3⟩
  · exact go (q := ⟨_, _⟩) (St.ext h rfl) rfl (h0 (hmem ▸ hu) _ s₁.machine.memory)
  · exact go (q := ⟨_, _⟩) (St.ext e1 (e3.trans (by rw [hmem]))) e2 (h1 out (hmem ▸ ho))

/-! ### Questions with known answers -/

/-- The callers `ks` and then `k`. -/
theorem after_append {k : SFunc} : ∀ {ks : List SFunc} {r : Res},
    After fs ctx (ks ++ [k]) Q r ↔ After fs ctx ks (Then fs ctx k Q) r
  | [], _ => Iff.rfl
  | j :: ks, r => by
    have h : After fs ctx (ks ++ [k]) Q = After fs ctx ks (Then fs ctx k Q) :=
      funext fun r => propext (after_append (ks := ks) (r := r))
    simp only [List.cons_append, After, h]

/-- Where a run may ask for `Q'`, it goes on for `Q`, with a zero if `answers` allows a failure, or with
one of the answers that it allows to a call of that target with those call data. -/
def Asking (fs : List SFunc) (ctx : Env) (answers : U256 → Bytes → Option Bytes → Prop) (Q' Q : Res → Prop) : Prop :=
  ∀ (f : SFunc) (target ii size oi os : U256) (rest : List U256) (m : Memory) (ks : List SFunc),
    (answers target (m.read ii.toNat size.toNat).1 none →
      ∀ rd m', EndsWith fs ctx rd f ⟨0 :: rest, m'⟩ (After fs ctx ks Q)) →
    (∀ out, answers target (m.read ii.toNat size.toNat).1 (some out) →
      EndsWith fs ctx out f ⟨1 :: rest, (m.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write oi.toNat
        (out.take os.toNat)⟩ (After fs ctx ks Q)) →
    Q' (.asks f ⟨target :: ii :: size :: oi :: os :: rest, m⟩ ks)

variable {answers : U256 → Bytes → Option Bytes → Prop} {Q' : Res → Prop}

/-- So may a function that the run calls. -/
theorem Asking.call {k : SFunc} (h : Asking fs ctx answers Q' Q) :
    Asking fs ctx answers (Then fs ctx k Q') (Then fs ctx k Q) := by
  intro f target ii size oi os rest m ks h0 h1
  have e : After fs ctx (ks ++ [k]) Q = After fs ctx ks (Then fs ctx k Q) :=
    funext fun r => propext after_append
  exact h f target ii size oi os rest m (ks ++ [k]) (e ▸ h0) (e ▸ h1)

/-- The result `Q`, at once or after one question. -/
def Settled (fs : List SFunc) (ctx : Env) (answers : U256 → Bytes → Option Bytes → Prop) (Q : Res → Prop)
    (r : Res) : Prop :=
  Q r ∨ ∃ f target ii size oi os rest m ks, r = .asks f ⟨target :: ii :: size :: oi :: os :: rest, m⟩ ks ∧
    (answers target (m.read ii.toNat size.toNat).1 none →
      ∀ rd m', EndsWith fs ctx rd f ⟨0 :: rest, m'⟩ (After fs ctx ks Q)) ∧
    ∀ out, answers target (m.read ii.toNat size.toNat).1 (some out) →
      EndsWith fs ctx out f ⟨1 :: rest, (m.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write oi.toNat
        (out.take os.toNat)⟩ (After fs ctx ks Q)

theorem settled_asking : Asking fs ctx answers (Settled fs ctx answers Q) Q :=
  fun f target ii size oi os rest m ks h0 h1 => .inr ⟨f, target, ii, size, oi, os, rest, m, ks, rfl, h0, h1⟩

/-- **A settled run ends as `Q` says.** -/
theorem settled_sound {T : Frame.Run.Node} {r : Res} {ex : Frame.Exit} (hg : Stops ex)
    (hn : ctx.block.rules.stateGas = none) (hw : ∀ s s', StepIn T ctx s (.plain .sload) s' → ctx.Holds s.world)
    (h : r.Of (StepIn T) fs ctx (.halted ex))
    (ha : ∀ target input out, Asked T ctx target input out → answers target input (some out))
    (hz : ∀ target input, Unanswered T ctx target input → answers target input none)
    (hs : Settled fs ctx answers Q r) : ∃ r : Res, r.Of (StepIn T) fs ctx (.halted ex) ∧ Q r := by
  rcases hs with hq | ⟨f, target, ii, size, oi, os, rest, m, ks, rfl, h0, h1⟩
  · exact ⟨r, h, hq⟩
  · exact answer_sound hg hn hw h (fun hu => h0 (hz _ _ hu)) fun out ho => h1 out (ha _ _ _ ho)

end Knomosis.Evm
