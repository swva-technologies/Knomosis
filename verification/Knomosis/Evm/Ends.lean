-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Blanc.Lift.MemFacts
import Jaune.MessageCall.KeccakFacts
import Jaune.WordFacts
import Knomosis.Evm.Attr
import Knomosis.Evm.Sound

/-!
Knomosis.Evm.Ends: what lifted code computes, as rewriting rules (MV.1a).

`Ends fs ctx f s Q` says that `f`, run from `s`, ends in a way `Q` accepts.
There is one rule for each instruction, tagged `evm_step`, and `steps` rewrites
with them, so a goal about a function becomes a goal about the words it
returns.  `bytes_sound` carries what was shown back to the bytes.
-/

namespace Knomosis.Evm

open Jaune Blanc.Lift

/-- `f` from `s` ends, in a way `Q` accepts. -/
def Ends (fs : List SFunc) (ctx : Env) (f : SFunc) (s : St) (Q : Res → Prop) : Prop :=
  ∃ n r, run fs ctx n f s = some r ∧ Q r

variable {fs : List SFunc} {ctx : Env} {n : Nat} {f g : SFunc} {s : List U256} {m : Memory}
  {x y z d w : U256} {r : Res} {Q : Res → Prop}

/-- More fuel changes no answer. -/
theorem run_succ : ∀ {n f s r},
    run fs ctx n f s = some r → run fs ctx (n + 1) f s = some r := by
  intro n
  induction n with
  | zero => intro f s r h; simp [run] at h
  | succ n ih =>
    intro f s r h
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
        exact Option.bind_eq_some_iff.2 ⟨g, hg, ih h⟩
    · exact ih h
    · obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.1 h
      exact Option.bind_eq_some_iff.2 ⟨g, hg, ih h⟩
    · exact h
    · obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
      refine Option.bind_eq_some_iff.2 ⟨g, hg, Option.bind_eq_some_iff.2 ⟨q, ih hq, ?_⟩⟩
      cases q <;> first | exact h | exact ih h

/-- More fuel changes no answer. -/
theorem run_le {n k f s r} (h : run fs ctx n f s = some r) (hk : n ≤ k) :
    run fs ctx k f s = some r := by
  induction hk with
  | refl => exact h
  | step _ ih => exact run_succ ih

/-- A weaker claim follows. -/
theorem Ends.mono {Q' : Res → Prop} {s : St} (h : Ends fs ctx f s Q) (hq : ∀ r, Q r → Q' r) :
    Ends fs ctx f s Q' := let ⟨n, r, h, hr⟩ := h; ⟨n, r, h, hq r hr⟩

/-- One step of `run` is one step of `Ends`. -/
theorem Ends.step {s s' : St} (h : ∀ n, run fs ctx (n + 1) f s = run fs ctx n g s') :
    Ends fs ctx f s Q ↔ Ends fs ctx g s' Q := by
  constructor
  · rintro ⟨n, r, hn, hr⟩
    cases n with
    | zero => simp [run] at hn
    | succ n => exact ⟨n, r, (h n).symm.trans hn, hr⟩
  · rintro ⟨n, r, hn, hr⟩; exact ⟨n + 1, r, (h n).trans hn, hr⟩

/-- An instruction that ends the run ends it with its result. -/
theorem Ends.fin {s : St} {q} (h : ∀ n, run fs ctx (n + 1) f s = some q) :
    Ends fs ctx f s Q ↔ Q q := by
  constructor
  · rintro ⟨n, r, hn, hr⟩
    cases n with
    | zero => simp [run] at hn
    | succ n => exact Option.some.inj ((h n).symm.trans hn) ▸ hr
  · exact fun hr => ⟨1, q, h 0, hr⟩

/-- `JUMPI` inside a function. -/
@[evm_step] theorem ends_branch : Ends fs ctx (.branch f g) ⟨d :: w :: s, m⟩ Q ↔
    if w = 0 then Ends fs ctx f ⟨s, m⟩ Q else Ends fs ctx g ⟨s, m⟩ Q := by
  by_cases h : w = 0
  · simp only [h, ite_true]; exact Ends.step fun n => by simp only [run, ite_true]
  · simp only [h, ite_false]; exact Ends.step fun n => by simp only [run, h, ite_false]

/-- The function at `k`, entered. -/
def Enter (fs : List SFunc) (ctx : Env) (k : Nat) (s : St) (Q : Res → Prop) : Prop :=
  ∃ g, fs[k]? = some g ∧ Ends fs ctx g s Q

/-- Entering a known function runs it. -/
theorem Enter.of {k} {s : St} (hg : fs[k]? = some g) : Enter fs ctx k s Q ↔ Ends fs ctx g s Q :=
  ⟨fun ⟨_, h, e⟩ => Option.some.inj (h.symm.trans hg) ▸ e, fun e => ⟨g, hg, e⟩⟩

/-- `JUMP` to another function. -/
@[evm_step] theorem ends_jump {k} : Ends fs ctx (.jump k) ⟨d :: s, m⟩ Q ↔
    Enter fs ctx k ⟨s, m⟩ Q := by
  constructor
  · rintro ⟨n, r, hn, hr⟩
    cases n with
    | zero => simp [run] at hn
    | succ n =>
      obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.1 hn
      exact ⟨g, hg, n, r, h, hr⟩
  · rintro ⟨g, hg, n, r, h, hr⟩
    exact ⟨n + 1, r, Option.bind_eq_some_iff.2 ⟨g, hg, h⟩, hr⟩

/-- `JUMPI` to another function. -/
@[evm_step] theorem ends_branchTo {k} : Ends fs ctx (.branchTo f k) ⟨d :: w :: s, m⟩ Q ↔
    if w = 0 then Ends fs ctx f ⟨s, m⟩ Q else Enter fs ctx k ⟨s, m⟩ Q := by
  by_cases h : w = 0
  · simp only [h, ite_true]; exact Ends.step fun n => by rw [run, ite_eq_left rfl]
  · simp only [h, ite_false]
    constructor
    · rintro ⟨n, r, hn, hr⟩
      cases n with
      | zero => simp [run] at hn
      | succ n =>
        rw [run, ite_eq_right h] at hn
        obtain ⟨g, hg, e⟩ := Option.bind_eq_some_iff.1 hn; exact ⟨g, hg, n, r, e, hr⟩
    · rintro ⟨g, hg, n, r, e, hr⟩
      refine ⟨n + 1, r, ?_, hr⟩
      rw [run, ite_eq_right h]
      exact Option.bind_eq_some_iff.2 ⟨g, hg, e⟩

/-- What the caller needs of a call: its own continuation from the return, or an abort. -/
def Then (fs : List SFunc) (ctx : Env) (f : SFunc) (Q : Res → Prop) : Res → Prop
  | .returned q => Ends fs ctx f q Q
  | .asks g q ks => Q (.asks g q (ks ++ [f]))
  | r => Q r

/-- A call of an internal function: its return goes on with the caller's code. -/
@[evm_step] theorem ends_call {k} : Ends fs ctx (.callNext k f) ⟨d :: s, m⟩ Q ↔
    Enter fs ctx k ⟨s, m⟩ (Then fs ctx f Q) := by
  constructor
  · rintro ⟨n, r, hn, hr⟩
    cases n with
    | zero => simp [run] at hn
    | succ n =>
      obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.1 hn
      obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
      refine ⟨g, hg, n, q, hq, ?_⟩
      cases q with
      | returned q => exact ⟨n, r, h, hr⟩
      | _ => cases Option.some.inj h; exact hr
  · rintro ⟨g, hg, a, r, ha, hr⟩
    cases r with
    | returned q =>
      obtain ⟨n, r, hn, hr⟩ := hr
      exact ⟨max n a + 1, r, Option.bind_eq_some_iff.2 ⟨g, hg, Option.bind_eq_some_iff.2
        ⟨_, run_le ha (Nat.le_max_right n a), run_le hn (Nat.le_max_left n a)⟩⟩, hr⟩
    | _ =>
      exact ⟨a + 1, _, Option.bind_eq_some_iff.2 ⟨g, hg,
        Option.bind_eq_some_iff.2 ⟨_, ha, rfl⟩⟩, hr⟩

/-- A returned call goes on with the caller. -/
@[evm_step] theorem then_returned {q} : Then fs ctx f Q (.returned q) ↔ Ends fs ctx f q Q :=
  Iff.rfl

/-- A reverted call ends the caller too. -/
@[evm_step] theorem then_reverted {o} : Then fs ctx f Q (.reverted o) ↔ Q (.reverted o) := Iff.rfl

/-- A function's return. -/
@[evm_step] theorem ends_ret : Ends fs ctx .ret ⟨d :: s, m⟩ Q ↔
    Q (.returned ⟨s, m⟩) := Ends.fin fun _ => rfl

/-- `RETURN`. -/
@[evm_step] theorem ends_return : Ends fs ctx (.last .return_) ⟨x :: y :: s, m⟩ Q ↔
    Q (.finished (m.read x.toNat y.toNat).1) := Ends.fin fun _ => rfl

/-- `REVERT`. -/
@[evm_step] theorem ends_revert : Ends fs ctx (.last .revert) ⟨x :: y :: s, m⟩ Q ↔
    Q (.reverted (m.read x.toNat y.toNat).1) := Ends.fin fun _ => rfl

/-- A finished call ends the caller too. -/
@[evm_step] theorem then_finished {o} : Then fs ctx f Q (.finished o) ↔ Q (.finished o) := Iff.rfl

/-- A `STATICCALL` stops the run at its question. -/
@[evm_step] theorem ends_staticcall {q : St} :
    Ends fs ctx (.next (.plain .gas) (.next (.message .staticcall) f)) q Q ↔ Q (.asks f q []) := Ends.fin fun _ => rfl

/-- A question asked in a function is asked by its caller. -/
@[evm_step] theorem then_asks {q ks} : Then fs ctx f Q (.asks g q ks) ↔ Q (.asks g q (ks ++ [f])) :=
  Iff.rfl

/-! ### The instructions -/

/-- `evm_rule name op: [x, y] => r` is the rule `name` of the instruction `op` that takes `x` and
`y` off the stack and leaves `r`. -/
local macro "evm_rule" n:ident op:ident ":" "[" xs:ident,* "]" "=>" r:term : command => do
  let args ← xs.getElems.foldrM (fun x t => `($x :: $t)) (← `($(Lean.mkIdent `s)))
  `(/-- One instruction: its operands go, its result is there. -/
    @[evm_step] theorem $n : Ends $(Lean.mkIdent `fs) $(Lean.mkIdent `ctx)
        (.next (.plain $(Lean.mkIdent (`Jaune.PlainOp ++ op.getId))) $(Lean.mkIdent `f))
        ⟨$args, $(Lean.mkIdent `m)⟩ $(Lean.mkIdent `Q) ↔
      Ends $(Lean.mkIdent `fs) $(Lean.mkIdent `ctx) $(Lean.mkIdent `f)
        ⟨$r :: $(Lean.mkIdent `s), $(Lean.mkIdent `m)⟩ $(Lean.mkIdent `Q) :=
      Ends.step fun _ => rfl)

evm_rule ends_add add: [x, y] => x + y
evm_rule ends_mul mul: [x, y] => x * y
evm_rule ends_addmod addmod: [x, y, z] => U256.addmod x y z
evm_rule ends_mulmod mulmod: [x, y, z] => U256.mulmod x y z
evm_rule ends_sub sub: [x, y] => x - y
evm_rule ends_div div: [x, y] => x / y
evm_rule ends_lt lt: [x, y] => U256.ltCheck x y
evm_rule ends_gt gt: [x, y] => U256.gtCheck x y
evm_rule ends_slt slt: [x, y] => U256.sltCheck x y
evm_rule ends_sgt sgt: [x, y] => U256.sgtCheck x y
evm_rule ends_eq eq: [x, y] => U256.eqCheck x y
evm_rule ends_iszero iszero: [x] => U256.eqCheck x 0
evm_rule ends_and and: [x, y] => U256.and x y
evm_rule ends_or or: [x, y] => U256.or x y
evm_rule ends_xor xor: [x, y] => U256.xor x y
evm_rule ends_not not: [x] => ~~~ x
evm_rule ends_shl shl: [x, y] => y <<< x.toNat
evm_rule ends_shr shr: [x, y] => y >>> x.toNat
evm_rule ends_byte byte: [x, y] => (List.getD y.toBytes x.toNat 0).toU256
evm_rule ends_callvalue callvalue: [] => ctx.value
evm_rule ends_calldatasize calldatasize: [] => ctx.calldata.length.toU256
evm_rule ends_calldataload calldataload: [x] => Bytes.toU256 (ctx.calldata.sliceD x.toNat 32 0)

/-- `PUSH`. -/
@[evm_step] theorem ends_push {xs h} : Ends fs ctx (.next (.push xs h) f) ⟨s, m⟩ Q ↔
    Ends fs ctx f ⟨xs.toU256 :: s, m⟩ Q := Ends.step fun _ => rfl

/-- `POP`. -/
@[evm_step] theorem ends_pop : Ends fs ctx (.next (.plain .pop) f) ⟨x :: s, m⟩ Q ↔
    Ends fs ctx f ⟨s, m⟩ Q := Ends.step fun _ => rfl

/-- `JUMPDEST`. -/
@[evm_step] theorem ends_dest : Ends fs ctx (.dest f) ⟨s, m⟩ Q ↔ Ends fs ctx f ⟨s, m⟩ Q :=
  Ends.step fun _ => rfl

/-- `MLOAD`. -/
@[evm_step] theorem ends_mload : Ends fs ctx (.next (.plain .mload) f) ⟨x :: s, m⟩ Q ↔
    Ends fs ctx f ⟨m.wordAt x.toNat :: s, m.extend x.toNat 32⟩ Q := Ends.step fun _ => rfl

/-- `MSTORE`. -/
@[evm_step] theorem ends_mstore : Ends fs ctx (.next (.plain .mstore) f) ⟨x :: y :: s, m⟩ Q ↔
    Ends fs ctx f ⟨s, m.write x.toNat y.toBytes⟩ Q := Ends.step fun _ => rfl

/-- `MCOPY`. -/
@[evm_step] theorem ends_mcopy : Ends fs ctx (.next (.plain .mcopy) f) ⟨x :: y :: z :: s, m⟩ Q ↔
    Ends fs ctx f ⟨s, (m.extend y.toNat z.toNat).write x.toNat (m.read y.toNat z.toNat).1⟩ Q :=
  Ends.step fun _ => rfl

/-- `CALLDATACOPY`. -/
@[evm_step] theorem ends_calldatacopy :
    Ends fs ctx (.next (.plain .calldatacopy) f) ⟨x :: y :: z :: s, m⟩ Q ↔
      Ends fs ctx f ⟨s, m.write x.toNat (ctx.calldata.sliceD y.toNat z.toNat 0)⟩ Q :=
  Ends.step fun _ => rfl

/-- The byte that `MSTORE8` stores. -/
def lowByte (w : U256) : UInt8 := w.2.2.toUInt8

/-- `MSTORE8`. -/
@[evm_step] theorem ends_mstore8 : Ends fs ctx (.next (.plain .mstore8) f) ⟨x :: y :: s, m⟩ Q ↔
    Ends fs ctx f ⟨s, m.write x.toNat [lowByte y]⟩ Q := Ends.step fun _ => rfl

/-- `CODECOPY`. -/
@[evm_step] theorem ends_codecopy :
    Ends fs ctx (.next (.plain .codecopy) f) ⟨x :: y :: z :: s, m⟩ Q ↔
      Ends fs ctx f ⟨s, m.write x.toNat (ctx.code.sliceD y.toNat z.toNat 0)⟩ Q :=
  Ends.step fun _ => rfl

/-- `EXTCODECOPY` of a contract that is known. -/
theorem ends_extcodecopy {c : ByteArray} (h : ctx.codes w = some c) :
    Ends fs ctx (.next (.plain .extcodecopy) f) ⟨w :: x :: y :: z :: s, m⟩ Q ↔
      Ends fs ctx f ⟨s, m.write x.toNat (c.sliceD y.toNat z.toNat 0)⟩ Q := Ends.step fun n => by
  have : exec ctx (.plain .extcodecopy) ⟨w :: x :: y :: z :: s, m⟩ =
    some ⟨s, m.write x.toNat (c.sliceD y.toNat z.toNat 0)⟩ := congrArg (Option.map _) h
  simp only [run, asked, this, Option.bind_some]

/-- `RETURNDATASIZE` after a call. -/
@[evm_step] theorem ends_returndatasize {rd : Bytes} :
    Ends fs (ctx.after rd) (.next (.plain .returndatasize) f) ⟨s, m⟩ Q ↔
      Ends fs (ctx.after rd) f ⟨rd.length.toU256 :: s, m⟩ Q := Ends.step fun _ => rfl

/-- `RETURNDATACOPY` of what there is. -/
theorem ends_returndatacopy {rd : Bytes} (h : y.toNat + z.toNat ≤ rd.length) :
    Ends fs (ctx.after rd) (.next (.plain .returndatacopy) f) ⟨x :: y :: z :: s, m⟩ Q ↔
      Ends fs (ctx.after rd) f ⟨s, m.write x.toNat (rd.sliceD y.toNat z.toNat 0)⟩ Q := Ends.step fun n => by
  have : exec (ctx.after rd) (.plain .returndatacopy) ⟨x :: y :: z :: s, m⟩ =
      some ⟨s, m.write x.toNat (rd.sliceD y.toNat z.toNat 0)⟩ := by
    change ((if rd.length < y.toNat + z.toNat then none
      else some (m.write x.toNat (rd.sliceD y.toNat z.toNat 0), none)) : Option (Memory × Option U256)).map _ = _
    rw [ite_eq_right (by omega)]; rfl
  simp only [run, asked, this, Option.bind_some]

/-- `SLOAD` of a slot that is known. -/
theorem ends_sload (h : ctx.slots x = some y) : Ends fs ctx (.next (.plain .sload) f) ⟨x :: s, m⟩ Q ↔
    Ends fs ctx f ⟨y :: s, m⟩ Q := Ends.step fun n => by
  have : exec ctx (.plain .sload) ⟨x :: s, m⟩ = some ⟨y :: s, m⟩ := congrArg (Option.map _) h
  simp only [run, asked, this, Option.bind_some]

/-- `KECCAK256`. -/
@[evm_step] theorem ends_keccak : Ends fs ctx (.next (.plain .keccak256) f) ⟨x :: y :: s, m⟩ Q ↔
    Ends fs ctx f ⟨keccakBytes (m.read x.toNat y.toNat).1 :: s, m.extend x.toNat y.toNat⟩ Q := by
  apply Ends.step; intro n
  rw [keccakBytes, ← Memory.keccakReadRun_eq_keccak_read]; rfl

/-- `stack_rules n` is the rules of `DUP1` to `DUPn` and of `SWAP1` to `SWAPn`, each on a stack
that is as deep as it needs. -/
local macro "stack_rules" n:num : command => do
  let id := Lean.mkIdent
  let rule (name : String) (op : Lean.Term) (i : Nat) (xs ys : List Lean.Ident) := do
    let tail := id `s
    let before ← xs.foldrM (fun x t => `($x :: $t)) (← `($tail))
    let after ← ys.foldrM (fun x t => `($x :: $t)) (← `($tail))
    `(/-- One instruction on the stack. -/
      @[evm_step] theorem $(id (.mkSimple s!"ends_{name}{i + 1}")) {$(xs.toArray)* : U256} :
          Ends $(id `fs) $(id `ctx) (.next (.plain ($op $(Lean.quote i))) $(id `f))
            ⟨$before, $(id `m)⟩ $(id `Q) ↔
          Ends $(id `fs) $(id `ctx) $(id `f) ⟨$after, $(id `m)⟩ $(id `Q) :=
        Ends.step fun _ => rfl)
  let mut rules := #[]
  for i in [0:n.getNat] do
    let x (j : Nat) := id (.mkSimple s!"a{j}")
    let xs := (List.range (i + 1)).map x
    rules := rules.push (← rule "dup" (← `(Jaune.PlainOp.dup)) i xs (x i :: xs))
    rules := rules.push (← rule "swap" (← `(Jaune.PlainOp.swap)) i (xs ++ [x (i + 1)])
      (x (i + 1) :: xs.tail ++ [x 0]))
  return ⟨Lean.mkNullNode rules⟩

stack_rules 16

/-! ### Constants -/

/-- A pushed constant, as the word of a numeral. -/
simproc ↓ [evm_step] pushedWord (Bytes.toU256 _) := fun e => do
  let .app _ list := e | return .continue
  let some xs := (← Lean.Meta.getListLit? list) | return .continue
  let mut n := 0
  for x in xs do
    let some b ← Lean.Meta.getUInt8Value? x | return .continue
    n := n * 256 + b.toNat
  let word := Lean.mkApp (Lean.mkConst ``Nat.toU256) (Lean.mkNatLit n)
  return .done { expr := word, proof? := ← Lean.Meta.mkDecideProof (← Lean.Meta.mkEq e word) }

/-- A numeral's word is that numeral, below 2²⁵⁶. -/
theorem toNat_word {n : Nat} (h : n < 2 ^ 256) : (Nat.toU256 n).toNat = n :=
  U256.toNat_toU256_of_lt h

/-- The value of a constant. -/
simproc ↓ [evm_step] toNatWord (U256.toNat (Nat.toU256 _)) := fun e => do
  let .app _ (.app _ arg) := e | return .continue
  let some n ← Lean.Meta.getNatValue? arg | return .continue
  unless n < 2 ^ 256 do return .continue
  let bound ← Lean.Meta.mkDecideProof (← Lean.Meta.mkAppM ``LT.lt
    #[Lean.mkNatLit n, ← Lean.Meta.mkAppM ``HPow.hPow #[Lean.mkNatLit 2, Lean.mkNatLit 256]])
  return .done { expr := Lean.mkNatLit n, proof? := ← Lean.Meta.mkAppM ``toNat_word #[bound] }

/-- The code that a name of the lifted program, or a place in it, stands for. -/
simproc ↓ [evm_step] endsUnfold (Ends _ _ _ _ _) := fun e => do
  unless e.getAppNumArgs == 5 do return .continue
  let code := e.getArg! 2
  if code.getAppFn.constName?.any (`Blanc.Lift.SFunc).isPrefixOf then return .continue
  let code' ← Lean.Meta.whnfD code
  unless code'.getAppFn.constName?.any (`Blanc.Lift.SFunc).isPrefixOf do return .continue
  return .visit { expr := Lean.mkAppN e.getAppFn (e.getAppArgs.set! 2 code') }

/-- Entering the function at `k` runs the code there. -/
theorem enter {k} {s : St} (h : k < fs.length := by decide +kernel) :
    Enter fs ctx k s Q ↔ Ends fs ctx fs[k] s Q := Enter.of (List.getElem?_eq_getElem h)

/-- Step through code, rewriting with the rules given as well. -/
macro "steps" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [evm_step, $ls,*])

/-- **From the bytes.**  Every run of certified bytes from their start that does not halt
exceptionally ends in a way that `Q` accepts, if the program does. -/
theorem bytes_sound {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {x : Frame.Running} {ex : Frame.Exit} (hcode : x.context.code = code) (hpc : x.pc = 0)
    (hstops : Stops ex) (t : Frame.Run x (.exit (.ok ex))) (hx : x.context = ctx)
    (hw : ∀ op s s', StepIn ⟨x, .ok ex, t⟩ ctx s (.plain op) s' → ctx.Holds s.world op)
    (hn : ctx.answer = none)
    (h : Enter c.prog ctx 0 (.of x.state) Q) :
    ∃ r : Res, r.Of (StepIn ⟨x, .ok ex, t⟩) c.prog ctx (.halted ex) ∧ Q r := by
  obtain ⟨f, hf, n, r, hr, hq⟩ := h
  obtain ⟨g, hg, hrun⟩ := lift_sound_located_checked hc hcode hpc hstops t
  cases hf.symm.trans hg
  rw [hx] at hrun
  exact ⟨r, (run_sound StepIn.run hw hrun hstops (hn ▸ .none) hr).1, hq⟩

end Knomosis.Evm
