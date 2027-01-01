-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.Evm.Ends

/-!
Knomosis.Evm.Shared: a function that two contracts share, proved once
(MV.1e).

A library compiled into two contracts is the same code at other places, so
the two programs push other return addresses and call other numbers.
`Same.enter` says that such functions end alike.  Whether they are such is
computed: `agree` walks both trees at once and keeps, for each word of the
stack, whether the two runs hold the same one.  A return address may differ
as long as nothing but a jump reads it.
-/

namespace Knomosis.Evm.Shared

open Jaune Blanc.Lift

variable {A B : List SFunc} {ctx : Env} {Q : Res → Prop} {m : Memory} {t t' s s' : List U256} {l : List Bool}

/-! ### Stacks that are alike -/

/-- Two stacks alike where `l` says so; `t` and `t'` are what lies below. -/
inductive Alike (t t' : List U256) : List Bool → List U256 → List U256 → Prop
  /-- Nothing above them. -/
  | nil : Alike t t' [] t t'
  /-- One word above. -/
  | cons {b : Bool} {x y : U256} {l s s'} : (b = true → x = y) → Alike t t' l s s' → Alike t t' (b :: l) (x :: s) (y :: s')

/-- Alike at a place. -/
theorem Alike.get (h : Alike t t' l s s') {i : Nat} {b : Bool} (hb : l[i]? = some b) :
    ∃ x y, s[i]? = some x ∧ s'[i]? = some y ∧ (b = true → x = y) := by
  induction h generalizing i with
  | nil => cases hb
  | cons h1 _ ih =>
    cases i with
    | zero => cases hb; exact ⟨_, _, rfl, rfl, h1⟩
    | succ i => exact ih hb

/-- Alike with one place changed. -/
theorem Alike.set (h : Alike t t' l s s') {i : Nat} {b : Bool} {x y : U256} (hi : i < l.length) (hxy : b = true → x = y) :
    Alike t t' (l.set i b) (s.set i x) (s'.set i y) := by
  induction h generalizing i with
  | nil => cases hi
  | cons h1 h2 ih =>
    cases i with
    | zero => exact .cons hxy h2
    | succ i => exact .cons h1 (ih (Nat.lt_of_succ_lt_succ hi))

/-- Words that are the same, above. -/
theorem Alike.append (h : Alike t t' l s s') : ∀ w : List U256, Alike t t' (List.replicate w.length true ++ l) (w ++ s) (w ++ s')
  | [] => h
  | _ :: w => .cons (fun _ => rfl) (h.append w)

/-- A stack is like itself. -/
theorem Alike.refl : ∀ (l : List Bool) (s : List U256), l.length ≤ s.length → Alike (s.drop l.length) (s.drop l.length) l s s
  | [], _, _ => .nil
  | _ :: l, _ :: s, h => .cons (fun _ => rfl) (refl l s (Nat.le_of_succ_le_succ h))

/-- `k` may be read where `l` may: it asks for no more words to be the same. -/
def within : List Bool → List Bool → Bool
  | [], _ => true
  | b :: k, c :: l => (!b || c) && within k l
  | _, _ => false

/-- The upper part alone. -/
theorem Alike.split : ∀ {k l : List Bool} {s s' : List U256}, within k l = true → Alike t t' l s s' →
    ∃ u u', Alike u u' k s s' ∧ Alike t t' (l.drop k.length) u u'
  | [], _, _, _, _, h => ⟨_, _, .nil, h⟩
  | b :: k, _ :: l, _, _, hb, .cons h1 h2 => by
    simp only [within, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
    obtain ⟨u, u', h3, h4⟩ := split hb.2 h2
    exact ⟨u, u', .cons (fun h => h1 (hb.1.resolve_left (by rw [h]; decide))) h3, h4⟩

/-- All the same words. -/
theorem Alike.all : ∀ {l : List Bool} {s s' : List U256}, l.all id = true → Alike t t' l s s' → ∃ w, w.length = l.length ∧ s = w ++ t ∧ s' = w ++ t'
  | _, _, _, _, .nil => ⟨[], rfl, rfl, rfl⟩
  | _, _, _, h, .cons h1 h2 => by
    simp only [List.all_cons, Bool.and_eq_true, id] at h
    obtain ⟨w, e, rfl, rfl⟩ := all h.2 h2
    obtain rfl := h1 h.1
    exact ⟨_ :: w, by simp [e], rfl, rfl⟩

/-! ### Trees that are alike -/

/-- How many words an instruction takes and leaves, where a shared function has it: those that read neither
the code nor what a run does not know. -/
def words : PlainOp → Option (Nat × Nat)
  | .add | .mul | .sub | .div | .sdiv | .mod | .smod | .exp | .signextend | .lt | .gt | .slt | .sgt | .eq | .and | .or | .xor | .byte
  | .shl | .shr | .sar | .keccak256 => some (2, 1)
  | .addmod | .mulmod => some (3, 1)
  | .iszero | .not | .calldataload | .mload => some (1, 1)
  | .address | .caller | .callvalue | .calldatasize | .timestamp | .number | .chainid => some (0, 1)
  | .mstore | .mstore8 => some (2, 0)
  | .calldatacopy | .mcopy => some (3, 0)
  | _ => none

/-- What is alike after an instruction. -/
def next : NextOp → NextOp → List Bool → Option (List Bool)
  | .push xs _, .push ys _, l => some (decide (xs = ys) :: l)
  | .plain (.dup i), .plain (.dup j), l => if i = j then l[i.val]?.map (· :: l) else none
  | .plain (.swap i), .plain (.swap j), l => if i = j then Jaune.List.swap l i.val else none
  | .plain .pop, .plain .pop, _ :: l => some l
  | .plain a, .plain b, l =>
    if a = b then (words a).bind fun (k, r) => if within (List.replicate k true) l then some (List.replicate r true ++ l.drop k) else none
    else none
  | _, _, _ => none

/-- Two functions that are alike: their numbers, what has to be the same of their operands, and how many words they return. -/
abbrev Pair := Nat × Nat × List Bool × Nat

/-- **The trees do the same** on stacks alike as `l` says, if the functions of `T` do, and return `r` words. -/
def agree (T : List Pair) (r : Nat) : SFunc → SFunc → List Bool → Bool
  | .branch f g, .branch f' g', _ :: true :: l => agree T r f f' l && agree T r g g' l
  | .branchTo f k, .branchTo f' k', _ :: true :: l => agree T r f f' l && T.any fun p => p.1 == k && p.2.1 == k' && p.2.2.2 == r && p.2.2.1.length == l.length && within p.2.2.1 l
  | .last .return_, .last .return_, true :: true :: _ => true
  | .last .revert, .last .revert, true :: true :: _ => true
  | .next a f, .next b g, l => match next a b l with
    | some l => agree T r f g l
    | none => false
  | .dest f, .dest g, l => agree T r f g l
  | .jump k, .jump k', _ :: l => T.any fun p => p.1 == k && p.2.1 == k' && p.2.2.2 == r && p.2.2.1.length == l.length && within p.2.2.1 l
  | .ret, .ret, _ :: l => l.length == r && l.all id
  | .callNext k f, .callNext k' g, _ :: l => T.any fun p => p.1 == k && p.2.1 == k' && within p.2.2.1 l &&
      agree T r f g (List.replicate p.2.2.2 true ++ l.drop p.2.2.1.length)
  | _, _, _ => false

/-- **The pairs of `T` are alike** in the programs `A` and `B`. -/
def Valid (A B : List SFunc) (T : List Pair) : Prop :=
  ∀ p ∈ T, ∃ f g, A[p.1]? = some f ∧ B[p.2.1]? = some g ∧ agree T p.2.2.2 f g p.2.2.1 = true

/-- They are if the computation says so. -/
theorem valid_of {T : List Pair}
    (h : (T.all fun p => match A[p.1]?, B[p.2.1]? with
      | some f, some g => agree T p.2.2.2 f g p.2.2.1
      | _, _ => false) = true) : Valid A B T := by
  intro p hp
  have := List.all_eq_true.1 h p hp
  split at this
  · exact ⟨_, _, ‹_›, ‹_›, this⟩
  · cases this

/-! ### Runs that are alike -/

/-- Two ends that are alike: the same output, or the same `r` words returned. -/
def Ended (t t' : List U256) (r : Nat) : Res → Res → Prop
  | .finished o, .finished o' => o = o'
  | .reverted o, .reverted o' => o = o'
  | .returned q, .returned q' => ∃ (w : List U256) (M : Memory), w.length = r ∧ q = ⟨w ++ t, M⟩ ∧ q' = ⟨w ++ t', M⟩
  | _, _ => False

/-- An instruction of `words` minds no more than what it takes. -/
theorem exec_plain {op : PlainOp} {k r : Nat} (h : words op = some (k, r)) {w : List U256} (hw : w.length = k) {t : List U256} {M : Memory} {q : St}
    (he : exec ctx none (.plain op) ⟨w ++ t, M⟩ = some q) :
    ∃ v M', v.length = r ∧ q = ⟨v ++ t, M'⟩ ∧ ∀ t', exec ctx none (.plain op) ⟨w ++ t', M⟩ = some ⟨v ++ t', M'⟩ := by
  cases op <;> simp only [words, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  all_goals
    first
      | (obtain rfl := List.length_eq_zero_iff.1 hw)
      | (obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hw)
      | (obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hw)
      | (obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 hw)
    obtain rfl := Option.some.inj he
    first
      | exact ⟨[_], _, rfl, rfl, fun _ => rfl⟩
      | exact ⟨[], _, rfl, rfl, fun _ => rfl⟩

/-- One instruction keeps stacks alike. -/
theorem exec_alike {a b : NextOp} {l' : List Bool} (h : next a b l = some l') (hs : Alike t t' l s s') {q : St}
    (he : exec ctx none a ⟨s, m⟩ = some q) :
    ∃ q', exec ctx none b ⟨s', m⟩ = some q' ∧ q'.mem = q.mem ∧ Alike t t' l' q.stack q'.stack := by
  unfold next at h
  split at h
  · cases h; cases he
    exact ⟨_, rfl, rfl, .cons (fun h => by rw [of_decide_eq_true h]) hs⟩
  · split at h
    · next e =>
      subst e
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨x, y, h1, h2, h3⟩ := hs.get hb
      replace he : (s[_]?.map (· :: s)).map (⟨·, m⟩ : _ → St) = some q := he
      rw [h1] at he; cases he
      refine ⟨⟨y :: s', m⟩, ?_, rfl, .cons h3 hs⟩
      show (s'[_]?.map (· :: s')).map (⟨·, m⟩ : _ → St) = _
      rw [h2]; rfl
    · cases h
  · split at h
    · next e =>
      subst e
      cases hs with
      | nil => cases h
      | @cons b x y l s s' h1 h2 =>
        obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        obtain ⟨x', y', h3, h4, h5⟩ := h2.get hc
        replace he : ((s[_]?).bind fun z => some (z :: s.set _ x)).map (⟨·, m⟩ : _ → St) = some q := he
        rw [h3] at he; cases he
        refine ⟨⟨y' :: s'.set _ y, m⟩, ?_, rfl, .cons h5 (h2.set (List.getElem?_eq_some_iff.1 hc).1 h1)⟩
        show ((s'[_]?).bind fun z => some (z :: s'.set _ y)).map (⟨·, m⟩ : _ → St) = _
        rw [h4]; rfl
    · cases h
  · cases h
    cases hs with
    | cons h1 h2 => cases he; exact ⟨_, rfl, rfl, h2⟩
  · split at h
    · next e =>
      subst e
      obtain ⟨⟨k, r⟩, hw, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split at h
      · next hb =>
        cases h
        obtain ⟨u, u', h1, h2⟩ := hs.split hb
        obtain ⟨w, hl, rfl, rfl⟩ := h1.all (by rw [List.all_eq_true]; intro b hb; rw [List.eq_of_mem_replicate hb]; rfl)
        rw [List.length_replicate] at hl h2
        obtain ⟨v, M, hv, rfl, h3⟩ := exec_plain hw hl he
        exact ⟨_, h3 _, rfl, hv ▸ h2.append v⟩
      · cases h
    · cases h
  · cases h

/-- It is not a question. -/
theorem asked_none {a b : NextOp} {l' : List Bool} (h : next a b l = some l') (f : SFunc) (q : St) : asked a f q = none ∧ asked b f q = none := by
  have gas : a ≠ .plain .gas ∧ b ≠ .plain .gas := by
    constructor <;> rintro rfl
    · cases b with
      | plain op => cases op <;> simp [next, words] at h
      | _ => cases h
    · cases a with
      | plain op => cases op <;> simp [next, words] at h
      | _ => cases h
  constructor <;> (unfold asked; split <;> simp_all)

/-- **Functions that are alike end alike.** -/
theorem run_alike {T : List Pair} (V : Valid A B T) : ∀ (n : Nat) {f g : SFunc} {l : List Bool} {r : Nat} {t t' s s' : List U256} {M : Memory} {x : Res},
    agree T r f g l = true → Alike t t' l s s' → run A ctx none n f ⟨s, M⟩ = some x →
      ∃ y, run B ctx none n g ⟨s', M⟩ = some y ∧ Ended t t' r x y := by
  intro n
  induction n with
  | zero => intro f g l r t t' s s' M x _ _ h; simp [run] at h
  | succ n ih =>
    intro f g l r t t' s s' M x ha hs h
    have jump {k k' : Nat} {l : List Bool} {s s' : List U256} (hT : (T.any fun p => p.1 == k && p.2.1 == k' && p.2.2.2 == r && p.2.2.1.length == l.length && within p.2.2.1 l) = true)
        (hs : Alike t t' l s s') (h : (A[k]?).bind (run A ctx none n · ⟨s, M⟩) = some x) :
        ∃ y, (B[k']?).bind (run B ctx none n · ⟨s', M⟩) = some y ∧ Ended t t' r x y := by
      obtain ⟨⟨_, _, k1, _⟩, hp, hT⟩ := List.any_eq_true.1 hT
      simp only [Bool.and_eq_true, beq_iff_eq] at hT
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hl⟩, hb⟩ := hT
      obtain ⟨f, g, h1, h2, h3⟩ := V _ hp
      dsimp only at h1 h2
      obtain ⟨u, u', h4, h5⟩ := hs.split hb
      rw [hl, List.drop_length] at h5
      cases h5
      rw [h1] at h
      rw [h2]
      exact ih h3 h4 h
    unfold agree at ha
    split at ha
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ha
      cases hs with | cons _ hs => cases hs with | cons e hs =>
      obtain rfl := e rfl
      rw [run] at h ⊢
      split
      · rw [ite_eq_left ‹_›] at h; exact ih h1 hs h
      · rw [ite_eq_right ‹_›] at h; exact ih h2 hs h
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ha
      cases hs with | cons _ hs => cases hs with | cons e hs =>
      obtain rfl := e rfl
      rw [run] at h ⊢
      split
      · rw [ite_eq_left ‹_›] at h; exact ih h1 hs h
      · rw [ite_eq_right ‹_›] at h; exact jump h2 hs h
    · cases hs with | cons e1 hs => cases hs with | cons e hs =>
      obtain rfl := e1 rfl; obtain rfl := e rfl
      cases h; exact ⟨_, rfl, rfl⟩
    · cases hs with | cons e1 hs => cases hs with | cons e hs =>
      obtain rfl := e1 rfl; obtain rfl := e rfl
      cases h; exact ⟨_, rfl, rfl⟩
    · split at ha
      · next hn =>
        rw [run, (asked_none hn _ _).1] at h
        obtain ⟨⟨s1, M1⟩, he, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨s2, M2⟩, he', hm, hs'⟩ := exec_alike hn hs he
        cases hm
        rw [run, (asked_none hn _ _).2]
        show ∃ y, (exec ctx none _ _).bind _ = _ ∧ _
        rw [he']
        exact ih ha hs' h
      · cases ha
    · rw [run] at h ⊢; exact ih ha hs h
    · cases hs with | cons _ hs => exact jump ha hs h
    · cases hs with | cons _ hs =>
      simp only [Bool.and_eq_true, beq_iff_eq] at ha
      cases h
      obtain ⟨w, hl, rfl, rfl⟩ := hs.all ha.2
      exact ⟨_, rfl, w, M, hl.trans ha.1, rfl, rfl⟩
    · cases hs with | cons _ hs =>
      obtain ⟨⟨_, _, k1, r1⟩, hp, hT⟩ := List.any_eq_true.1 ha
      simp only [Bool.and_eq_true, beq_iff_eq] at hT
      obtain ⟨⟨⟨rfl, rfl⟩, hb⟩, hg⟩ := hT
      obtain ⟨f, g, h1, h2, h3⟩ := V _ hp
      dsimp only at h1 h2
      obtain ⟨u, u', h4, h5⟩ := hs.split hb
      rw [run, h1] at h
      rw [run, h2]
      replace h : (run A ctx none n f ⟨_, M⟩).bind _ = some x := h
      obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨q', hq', he⟩ := ih h3 h4 hq
      refine (?_ : ∃ y, (run B ctx none n g ⟨_, M⟩).bind _ = _ ∧ _)
      rw [hq']
      cases q <;> cases q' <;> first
        | exact he.elim
        | (cases he; cases h; exact ⟨_, rfl, rfl⟩)
        | skip
      obtain ⟨w, M', hw, rfl, rfl⟩ := he
      have h6 := h5.append w
      rw [show w.length = r1 from hw] at h6
      exact ih hg h6 h
    · cases ha

/-- **A function of one program ends as the other program's**: what is proved of it holds of both. -/
theorem enter {T : List Pair} (V : Valid A B T) {p : Pair} (hp : p ∈ T) (hl : p.2.2.1.length ≤ s.length)
    (h : Enter A ctx p.1 ⟨s, m⟩ Q) : Enter B ctx p.2.1 ⟨s, m⟩ Q := by
  obtain ⟨f, g, h1, h2, h3⟩ := V p hp
  obtain ⟨_, hf, n, x, hx, hq⟩ := h
  cases h1.symm.trans hf
  obtain ⟨y, hy, he⟩ := run_alike V n h3 (.refl _ _ hl) hx
  refine ⟨g, h2, n, y, hy, ?_⟩
  cases x <;> cases y <;> first
    | exact he.elim
    | (cases he; exact hq)
    | (obtain ⟨_, _, _, rfl, rfl⟩ := he; exact hq)

end Knomosis.Evm.Shared
