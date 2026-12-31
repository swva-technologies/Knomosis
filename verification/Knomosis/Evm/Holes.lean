-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Blanc.Lift.CheckFast

/-!
Knomosis.Evm.Holes: bytes with places that the constructor fills (MV.2a).

An immutable is the operand of a `PUSH32`, and a deployment writes its value
there.  So what the compiler gives is not the deployed bytes but bytes with
holes, and a certificate is wanted for every filling.  `checkHoles` checks one
with some words in the holes, and takes nothing from them: to it they are
unknown.  `checkNode_fill` then says that every filling has its certificate.
-/

namespace Knomosis.Evm

open Jaune Blanc.Lift

/-- A hole: where its 32 bytes start, and the number of the immutable. -/
abbrev Hole : Type := Nat × Nat

/-- The byte at `i` once the holes are filled. -/
def fillAt (holes : List Hole) (im : Nat → U256) (i : Nat) (b : UInt8) : UInt8 :=
  match holes.find? fun h => decide (h.1 ≤ i) && decide (i < h.1 + 32) with
  | some h => (im h.2).toBytes.getD (i - h.1) 0
  | none => b

/-- **The deployed bytes**: those of the compiler, with the immutables in their places. -/
def fill (code : ByteArray) (holes : List Hole) (im : Nat → U256) : ByteArray :=
  ⟨(code.data.toList.mapIdx (fillAt holes im)).toArray⟩

/-- `k` bytes from `pc` on have no hole. -/
def clear (holes : List Hole) (pc k : Nat) : Bool :=
  holes.all fun h => decide (pc + k ≤ h.1) || decide (h.1 + 32 ≤ pc)

/-- The holes are apart. -/
def apart : List Hole → Bool
  | [] => true
  | h :: hs => (hs.all fun h' => decide (h.1 + 32 ≤ h'.1)) && apart hs

variable {code : ByteArray} {holes : List Hole} {im : Nat → U256} {pc k i : Nat}

/-- Filling changes no length. -/
theorem fill_size : (fill code holes im).size = code.size := by
  show (List.toArray _).size = _
  rw [List.size_toArray, List.length_mapIdx, Array.length_toList]; rfl

/-- Outside of the holes nothing changes. -/
theorem fillAt_clear {b : UInt8} (h : clear holes pc k = true) (hi : pc ≤ i) (hi' : i < pc + k) :
    fillAt holes im i b = b := by
  have : (holes.find? fun h => decide (h.1 ≤ i) && decide (i < h.1 + 32)) = none := by
    rw [List.find?_eq_none]
    intro x hx
    have := List.all_eq_true.1 h x hx
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, not_and, Nat.not_lt] at this ⊢
    omega
  simp only [fillAt, this]

/-- A byte of the filled code. -/
theorem fill_byteD : (fill code holes im).byteD i = if i < code.size then fillAt holes im i (code.byteD i) else 0 := by
  unfold ByteArray.byteD
  by_cases h : i < code.size
  · rw [dite_eq_left (by rw [fill_size]; exact h), dite_eq_left h, ite_eq_left h]
    simp [fill, ByteArray.getElem_eq_getElem_data]
  · rw [dite_eq_right (by rw [fill_size]; exact h), ite_eq_right h]

/-- Outside of the holes nothing changes. -/
theorem fill_byteD_clear (h : clear holes pc k = true) (hi : pc ≤ i) (hi' : i < pc + k) :
    (fill code holes im).byteD i = code.byteD i := by
  rw [fill_byteD]
  split
  · exact fillAt_clear h hi hi'
  · rw [ByteArray.byteD, dite_eq_right (by assumption)]

/-- Outside of the holes nothing changes. -/
theorem fill_sliceD (h : clear holes pc k = true) (hi : pc ≤ i) {n : Nat} (hi' : i + n ≤ pc + k) :
    (fill code holes im).sliceD i n 0 = code.sliceD i n 0 := by
  rw [sliceD_eq_map_byteD, sliceD_eq_map_byteD]
  exact List.map_congr_left fun j hj => fill_byteD_clear h (by omega) (by have := List.mem_range.1 hj; omega)

/-- What stands in a hole. -/
theorem fill_hole (ha : apart holes = true) {h : Hole} (hh : h ∈ holes) (hs : h.1 + 32 ≤ code.size) :
    (fill code holes im).sliceD h.1 32 0 = (im h.2).toBytes := by
  have hl : (im h.2).toBytes.length = 32 := U256.length_toBytes _
  rw [sliceD_eq_map_byteD]
  refine List.ext_getElem (by simp [hl]) fun j hj hj' => ?_
  have hj3 : j < 32 := hl ▸ hj'
  rw [List.getElem_map, List.getElem_range, fill_byteD, ite_eq_left (by omega)]
  have hf : (holes.find? fun x => decide (x.1 ≤ h.1 + j) && decide (h.1 + j < x.1 + 32)) = some h := by
    clear hs hl hj hj'
    induction holes with
    | nil => cases hh
    | cons x xs ih =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ha
      rcases List.mem_cons.1 hh with rfl | hh
      · rw [List.find?_cons_of_pos]
        simp; omega
      · have := of_decide_eq_true (List.all_eq_true.1 h1 h hh)
        rw [List.find?_cons_of_neg, ih h2 hh]
        simp; omega
  simp only [fillAt, hf, Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]

/-- The bytes of an operation. -/
def opSize : Op → Nat
  | .next n => n.size
  | _ => 1

/-- **An operation outside of the holes stays the same.** -/
theorem fill_getOp {o : Op} (h : code.getOp pc = some o) (hc : clear holes pc (opSize o) = true) :
    (fill code holes im).getOp pc = some o := by
  have h1 : 1 ≤ opSize o := by
    unfold opSize; split
    · next n => cases n <;> simp [NextOp.size]
    · exact Nat.le_refl _
  by_cases hpc : pc < code.size
  · have hpc' : pc < (fill code holes im).size := by rwa [fill_size]
    have hb : (fill code holes im)[pc] = code[pc] := by
      have := fill_byteD_clear (code := code) (im := im) hc (Nat.le_refl _) (Nat.lt_add_of_pos_right h1)
      simpa only [ByteArray.byteD, hpc, hpc', ↓reduceDIte] using this
    rw [getOp_eq_decodeAt hpc] at h
    rw [getOp_eq_decodeAt hpc', hb, ← h]
    revert h
    generalize code[pc] = x
    intro h
    have imm (hs : opSize o = 2) : (fill code holes im).byteD (pc + 1) = code.byteD (pc + 1) :=
      fill_byteD_clear hc (Nat.le_succ _) (by omega)
    unfold decodeAt at h ⊢
    split at h
    · split at h
      · cases h; rw [imm rfl]
      · cases h; rw [imm rfl]
      · cases h; rw [imm rfl]
      · rfl
    · rfl
    · rfl
    · rfl
    · next hx =>
      cases h
      simp only [Option.some.injEq, Op.next.injEq, NextOp.push.injEq]
      have hx := le_of_toOpClass_eq_push _ hx
      have e (c : ByteArray) := sliceD_take c (pc + 1) (x.toNat - 95) (32 - (x.toNat - 95)) 0
      simp only [show x.toNat - 95 + (32 - (x.toNat - 95)) = 32 by omega] at e
      rw [e, e]
      refine fill_sliceD hc (Nat.le_succ _) ?_
      simp only [opSize, NextOp.size, List.length_take, ByteArray.length_sliceD]
      omega
  · rw [ByteArray.getOp, dite_eq_right hpc] at h
    rw [ByteArray.getOp, dite_eq_right (by rwa [fill_size]), h]

/-- A byte outside of the holes that is no operation stays none. -/
theorem fill_getOp_none (h : code.getOp pc = none) (hc : clear holes pc 1 = true) :
    (fill code holes im).getOp pc = none := by
  by_cases hpc : pc < code.size
  · have hpc' : pc < (fill code holes im).size := by rwa [fill_size]
    have hb : (fill code holes im)[pc] = code[pc] := by
      have := fill_byteD_clear (code := code) (im := im) hc (Nat.le_refl _) (Nat.lt_succ_self _)
      simpa only [ByteArray.byteD, hpc, hpc', ↓reduceDIte] using this
    rw [getOp_eq_decodeAt hpc] at h
    rw [getOp_eq_decodeAt hpc', hb]
    revert h
    generalize code[pc] = x
    unfold decodeAt
    intro h
    split at h
    · split at h <;> first | cases h | exact h
    · exact h
    · exact h
    · exact h
    · cases h
  · rw [ByteArray.getOp, dite_eq_right hpc] at h; cases h

/-- **A `PUSH32` whose operand is a hole pushes the immutable.** -/
theorem fill_getOp_hole (ha : apart holes = true) {h : Hole} (hh : h ∈ holes) (hp : h.1 = pc + 1) {xs : Bytes} {hx}
    (h32 : xs.length = 32) (hd : code.getOp pc = some (.next (.push xs hx))) (hs : pc + 33 ≤ code.size)
    (hc : clear holes pc 1 = true) :
    (fill code holes im).getOp pc = some (.next (.push (im h.2).toBytes (Nat.le_of_eq (U256.length_toBytes _)))) := by
  have hpc : pc < code.size := by omega
  have hpc' : pc < (fill code holes im).size := by rwa [fill_size]
  have hb : (fill code holes im)[pc] = code[pc] := by
    have := fill_byteD_clear (code := code) (im := im) hc (Nat.le_refl _) (Nat.lt_succ_self _)
    simpa only [ByteArray.byteD, hpc, hpc', ↓reduceDIte] using this
  rw [getOp_eq_decodeAt hpc] at hd
  rw [getOp_eq_decodeAt hpc', hb, ← hp, fill_hole ha hh (by omega)]
  revert hd
  generalize code[pc] = x
  unfold decodeAt
  intro hd
  split at hd
  · split at hd
    · cases hd
    · cases hd
    · cases hd
    · cases hq : x.toPlainOp <;> rw [hq] at hd <;> cases hd
  · cases hq : x.toMessageOp <;> rw [hq] at hd <;> cases hd
  · cases hq : x.toJumpOp <;> rw [hq] at hd <;> cases hd
  · cases hq : x.toHaltOp <;> rw [hq] at hd <;> cases hd
  · cases hd
    simp only [List.length_take, ByteArray.length_sliceD] at h32
    simp only [Option.some.injEq, Op.next.injEq, NextOp.push.injEq]
    exact List.take_of_length_le (by rw [U256.length_toBytes]; omega)

/-! ### The check -/

/-- An operation with the immutables `im` where it has the words `im₀`, which stand for them. -/
def plugOp (keys : List Nat) (im₀ im : Nat → U256) : NextOp → NextOp
  | .push xs h => match keys.find? fun k => xs == (im₀ k).toBytes with
    | some k => .push (im k).toBytes (Nat.le_of_eq (U256.length_toBytes _))
    | none => .push xs h
  | n => n

/-- A program with the immutables `im` where it has the words `im₀`. -/
def plug (keys : List Nat) (im₀ im : Nat → U256) : SFunc → SFunc
  | .branch f g => .branch (plug keys im₀ im f) (plug keys im₀ im g)
  | .branchTo f k => .branchTo (plug keys im₀ im f) k
  | .last l => .last l
  | .next n f => .next (plugOp keys im₀ im n) (plug keys im₀ im f)
  | .dest f => .dest (plug keys im₀ im f)
  | .jump k => .jump k
  | .callNext k f => .callNext k (plug keys im₀ im f)
  | .ret => .ret
  | .pcAt p f => .pcAt p (plug keys im₀ im f)
  | .undefined => .undefined

/-- The operation is a `PUSH32` of what stands for the immutable `k`, and no other immutable has that. -/
def isHole (keys : List Nat) (im₀ : Nat → U256) (k : Nat) : NextOp → Bool
  | .push xs _ => (keys.find? fun k => xs == (im₀ k).toBytes) == some k
  | _ => false

/-- The operation does not push what stands for an immutable. -/
def noHole (keys : List Nat) (im₀ : Nat → U256) : NextOp → Bool
  | .push xs _ => (keys.find? fun k => xs == (im₀ k).toBytes).isNone
  | _ => true

/-- `checkNodeD`, which takes what stands in a hole for unknown. -/
def checkHoles (holes : List Hole) (keys : List Nat) (im₀ : Nat → U256) (size : Nat) (dec : Nat → Option Op)
    (es : List Entry) (m : Nat) : Nat → List AVal → SFunc → Bool
  | pc, a, .next n f =>
    clear holes pc 1 && nextAtD dec pc n &&
      match holes.find? fun h => h.1 == pc + 1 with
      | some h => isHole keys im₀ h.2 n && decide (pc + 33 ≤ size) &&
          checkHoles holes keys im₀ size dec es m (pc + 33) (.unk :: a) f
      | none => noHole keys im₀ n && clear holes pc n.size && nextPcFree n &&
          match absNext n a with
          | some a' => (nextFrames n f a').all fun b => checkHoles holes keys im₀ size dec es m (pc + n.size) b f
          | none => false
  | pc, _, .last l => clear holes pc 1 && haltAtD dec pc l
  | pc, a, .dest f => clear holes pc 1 && jumpAtD dec pc .jumpdest && checkHoles holes keys im₀ size dec es m (pc + 1) a f
  | pc, a, .branch f g =>
    match a with
    | .const t :: v :: a' =>
      clear holes pc 1 && jumpAtD dec pc .jumpi &&
        (v.jumps? == some true || checkHoles holes keys im₀ size dec es m (pc + 1) a' f) &&
        (v.jumps? == some false || checkHoles holes keys im₀ size dec es m t.toNat a' g)
    | _ => false
  | pc, a, .branchTo f k =>
    match a, es[k]? with
    | .const t :: v :: a', some e =>
      clear holes pc 1 && jumpAtD dec pc .jumpi &&
        (v.jumps? == some false ||
          (e.pc == t.toNat && e.rets == m && gotoCompat a' e.frame)) &&
        (v.jumps? == some true || checkHoles holes keys im₀ size dec es m (pc + 1) a' f)
    | _, _ => false
  | pc, a, .jump k =>
    match a, es[k]? with
    | .const t :: a', some e =>
      clear holes pc 1 && jumpAtD dec pc .jump && e.pc == t.toNat && e.rets == m && gotoCompat a' e.frame
    | _, _ => false
  | pc, a, .callNext k f =>
    match a, f, es[k]? with
    | .const t :: a', .dest _, some e =>
      clear holes pc 1 && jumpAtD dec pc .jump && e.pc == t.toNat &&
        decide (e.frame.length ≤ a'.length) &&
        (match e.frame.findIdx? (· == .ret) with
         | some i =>
           match a'[i]? with
           | some (.const r) =>
             callCompat r a' e.frame &&
               checkHoles holes keys im₀ size dec es m r.toNat
                 (List.replicate e.rets .unk ++ a'.drop e.frame.length) f
           | _ => false
         | none => callCompat 0 a' e.frame)
    | _, _, _ => false
  | pc, a, .ret =>
    match a with
    | .ret :: a' => clear holes pc 1 && jumpAtD dec pc .jump && a'.length == m
    | _ => false
  | pc, a, .pcAt p f =>
    clear holes pc 1 && nextAtD dec pc (.plain .pc) && p == pc &&
      checkHoles holes keys im₀ size dec es m (pc + 1) (.const pc.toU256 :: a) f
  | pc, _, .undefined => clear holes pc 1 && (dec pc).isNone

/-! ### Knowing more passes too -/

/-- `b` says all that `a` does. -/
def Tells (b a : AVal) : Prop := b = a ∨ ∃ w, b = .const w ∧ (a = .unk ∨ a = .nonzero ∧ w ≠ 0)

/-- The words of one frame say all that those of the other do. -/
abbrev Tell (b a : List AVal) : Prop := List.Forall₂ Tells b a

/-- A frame says what it says. -/
theorem Tell.refl : ∀ a, Tell a a
  | [] => .nil
  | _ :: a => .cons (.inl rfl) (Tell.refl a)

/-- A word that is known stays known. -/
theorem Tells.const {b : AVal} {w : U256} (h : Tells b (.const w)) : b = .const w := by
  rcases h with h | ⟨_, _, h | ⟨h, -⟩⟩ <;> first | exact h | cases h

/-- A return address stays one. -/
theorem Tells.ret {b : AVal} (h : Tells b .ret) : b = .ret := by
  rcases h with h | ⟨_, _, h | ⟨h, -⟩⟩ <;> first | exact h | cases h

/-- What decides a jump goes on doing so. -/
theorem Tells.jumps {b a : AVal} (h : Tells b a) {t : Bool} (ha : a.jumps? = some t) : b.jumps? = some t := by
  rcases h with rfl | ⟨w, rfl, rfl | ⟨rfl, hw⟩⟩
  · exact ha
  · cases ha
  · cases ha; simp [AVal.jumps?, hw]

/-- The frame of a jump's target holds. -/
theorem Tell.goto : ∀ {b a e : List AVal}, Tell b a → gotoCompat a e = true → gotoCompat b e = true
  | [], [], _, _, h => h
  | b :: bs, a :: as, e, .cons h1 h2, h => by
    match a, e, h1, h with
    | a, .unk :: e, _, h =>
      have h' : gotoCompat as e = true := by cases a <;> exact h
      have := Tell.goto h2 h'
      cases b <;> exact this
    | .const c, .const c' :: e, h1, h =>
      obtain rfl := h1.const
      simp only [gotoCompat, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, Tell.goto h2 h.2⟩
    | .ret, .ret :: e, h1, h =>
      obtain rfl := h1.ret
      exact Tell.goto (e := e) h2 h

/-- The frame of a call's target holds. -/
theorem Tell.call {t : U256} : ∀ {b a e : List AVal}, Tell b a → callCompat t a e = true → callCompat t b e = true
  | [], [], _, _, h => h
  | b :: bs, a :: as, e, .cons h1 h2, h => by
    match a, e, h1, h with
    | _, [], _, _ => cases b <;> rfl
    | a, .unk :: e, _, h =>
      have h' : callCompat t as e = true := by cases a <;> exact h
      have := Tell.call h2 h'
      cases b <;> exact this
    | .const c, .const c' :: e, h1, h =>
      obtain rfl := h1.const
      simp only [callCompat, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, Tell.call h2 h.2⟩
    | .const c, .ret :: e, h1, h =>
      obtain rfl := h1.const
      simp only [callCompat, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, Tell.call h2 h.2⟩

/-- The frames are as long as each other. -/
theorem Tell.length {b a : List AVal} (h : Tell b a) : b.length = a.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The same place of both frames. -/
theorem Tell.get {b a : List AVal} (h : Tell b a) : ∀ {i : Nat} {x : AVal}, a[i]? = some x →
    ∃ y, b[i]? = some y ∧ Tells y x := by
  induction h with
  | nil => intro i x h; simp at h
  | cons h1 _ ih =>
    intro i x h
    cases i with
    | zero => simp at h; subst h; exact ⟨_, rfl, h1⟩
    | succ i => simp only [List.getElem?_cons_succ] at h ⊢; exact ih h

/-- What is left of both frames. -/
theorem Tell.drop {b a : List AVal} (h : Tell b a) (n : Nat) : Tell (b.drop n) (a.drop n) := by
  induction h generalizing n with
  | nil => simp
  | cons h1 h2 ih =>
    cases n with
    | zero => exact .cons h1 h2
    | succ n => exact ih n

/-- A word put into both frames. -/
theorem Tell.set {b a : List AVal} (h : Tell b a) {y x : AVal} (hx : Tells y x) (n : Nat) : Tell (b.set n y) (a.set n x) := by
  induction h generalizing n with
  | nil => simp
  | cons h1 h2 ih =>
    cases n with
    | zero => exact .cons hx h2
    | succ n => exact .cons h1 (ih n)

/-- Unknown words over both frames. -/
theorem Tell.unks {b a : List AVal} (h : Tell b a) : ∀ n, Tell (List.replicate n .unk ++ b) (List.replicate n .unk ++ a)
  | 0 => by simpa using h
  | n + 1 => by simpa only [List.replicate_succ, List.cons_append] using .cons (.inl rfl) (Tell.unks h n)

/-- An operation's shape moves both frames alike. -/
theorem Tell.shape {sh : Shape} {b a a' : List AVal} (h : Tell b a) (ha : absShape sh a = some a') :
    ∃ b', absShape sh b = some b' ∧ Tell b' a' := by
  cases sh with
  | pops n push =>
    simp only [absShape] at ha ⊢
    split at ha
    · next hn =>
      cases ha
      rw [ite_eq_left (h.length ▸ hn)]
      refine ⟨_, rfl, ?_⟩
      cases push
      · exact h.drop n
      · exact .cons (.inl rfl) (h.drop n)
    · cases ha
  | shuffle s =>
    cases s with
    | dup i =>
      simp only [absShape, Option.map_eq_some_iff] at ha ⊢
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, hyx⟩ := h.get hx
      exact ⟨_, ⟨y, hy, rfl⟩, .cons hyx h⟩
    | swap i =>
      simp only [absShape] at ha ⊢
      cases h with
      | nil => cases ha
      | cons h1 h2 =>
        simp only [Jaune.List.swap, Option.bind_eq_bind, Option.bind_eq_some_iff] at ha ⊢
        obtain ⟨x, hx, ha⟩ := ha
        cases ha
        obtain ⟨y, hy, hyx⟩ := Tell.get h2 hx
        exact ⟨_, ⟨y, hy, rfl⟩, .cons hyx (Tell.set h2 h1 i)⟩
    | exchange _ _ => cases ha

/-- A folded word folds alike. -/
theorem Tell.fold {n : NextOp} {b a : List AVal} (h : Tell b a) {c : U256} (ha : foldConst n a = some c) :
    foldConst n b = some c := by
  unfold foldConst at ha
  split at ha
  iterate 9
    · match h with
      | .cons h1 (.cons h2 _) => cases h1.const; cases h2.const; exact ha
  · match h with
    | .cons h1 _ => cases h1.const; exact ha
  · match h with
    | .cons h1 _ =>
      rcases h1 with rfl | ⟨w, rfl, h | ⟨-, hw⟩⟩
      · exact ha
      · cases h
      · cases ha; simp [foldConst, U256.eqCheck, hw]
  · cases ha

/-- What folds has an unknown word on top. -/
theorem fold_unk {n : NextOp} {b a a' : List AVal} {sh : Shape} {c : U256} (hb : foldConst n b = some c)
    (hs : nextShape n = some sh) (ha : absShape sh a = some a') : ∃ r, a' = .unk :: r := by
  have : ∃ k, nextShape n = some (.pops k true) := by
    unfold foldConst at hb
    split at hb <;> first | exact ⟨_, rfl⟩ | cases hb
  obtain ⟨k, hk⟩ := this
  cases hk.symm.trans hs
  simp only [absShape] at ha
  split at ha
  · cases ha; exact ⟨_, rfl⟩
  · cases ha

/-- An operation moves both frames alike. -/
theorem Tell.next {n : NextOp} {b a a' : List AVal} (h : Tell b a) (ha : absNext n a = some a') :
    ∃ b', absNext n b = some b' ∧ Tell b' a' := by
  have go (ha : (do let sh ← nextShape n; let a' ← absShape sh a; pure (foldTop (foldConst n a) a')) = some a') :
      ∃ b', (do let sh ← nextShape n; let a' ← absShape sh b; pure (foldTop (foldConst n b) a')) = some b' ∧ Tell b' a' := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ha ⊢
    obtain ⟨sh, hs, a1, h1, ha⟩ := ha
    cases ha
    obtain ⟨b1, hb, ht⟩ := h.shape h1
    refine ⟨_, ⟨sh, hs, b1, hb, rfl⟩, ?_⟩
    cases hc : foldConst n a with
    | some c =>
      rw [h.fold hc]
      cases ht with
      | nil => exact .nil
      | cons _ ht => exact .cons (.inl rfl) ht
    | none =>
      cases hc' : foldConst n b with
      | none => exact ht
      | some c =>
        obtain ⟨r, rfl⟩ := fold_unk hc' hs h1
        cases ht with
        | cons _ ht => exact .cons (.inr ⟨c, rfl, .inl rfl⟩) ht
  cases n with
  | push xs hx => cases ha; exact ⟨_, rfl, .cons (.inl rfl) h⟩
  | _ => exact go ha

/-- An unknown word comes from an unknown one. -/
theorem Tells.of_unk {a : AVal} (h : Tells .unk a) : a = .unk := by
  rcases h with h | ⟨_, h, -⟩
  · exact h.symm
  · cases h

/-- A node is checked with its one frame, or with two when it tests an unknown word for zero. -/
theorem nextFrames_cases (n : NextOp) (f : SFunc) (a : List AVal) :
    nextFrames n f a = [a] ∨ zeroTest n f = true ∧ ∃ r, a = .unk :: .unk :: r := by
  unfold nextFrames
  split
  · exact .inr ⟨by assumption, _, rfl⟩
  · exact .inl rfl

/-- The two frames of a zero test. -/
theorem nextFrames_unk {n : NextOp} {f : SFunc} (h : zeroTest n f = true) (r : List AVal) :
    nextFrames n f (.unk :: .unk :: r) = [.const 0 :: .const 0 :: r, .nonzero :: .nonzero :: r] := by
  simp only [nextFrames, h]

/-- A zero test is of a word's copy. -/
theorem copy_of_zeroTest {n : NextOp} {f : SFunc} {a b : List AVal} (h : zeroTest n f = true) (hn : absNext n a = some b) :
    ∃ y r, b = y :: y :: r := by
  have go {h0} (hn : absNext (.plain (.dup ⟨0, h0⟩)) a = some b) : ∃ y r, b = y :: y :: r := by
    cases a with
    | nil => cases hn
    | cons y r => cases hn; exact ⟨y, r, rfl⟩
  unfold zeroTest at h
  split at h
  · exact go hn
  · exact go hn
  · cases h

/-- Every frame that is looked at knows what one of the others does. -/
theorem Tell.frames {n : NextOp} {f : SFunc} {b₀ b a : List AVal} (hn : absNext n b₀ = some b) (h : Tell b a)
    {x : List AVal} (hx : x ∈ nextFrames n f b) : ∃ y ∈ nextFrames n f a, Tell x y := by
  rcases nextFrames_cases n f a with ha | ⟨hz, r, rfl⟩
  · refine ⟨a, ha ▸ List.mem_singleton_self a, ?_⟩
    rcases nextFrames_cases n f b with hb | ⟨hz, r, rfl⟩
    · cases List.mem_singleton.1 (hb ▸ hx); exact h
    · match a, h with
      | _ :: _ :: r', .cons h1 (.cons h2 _) =>
        cases h1.of_unk; cases h2.of_unk
        rw [nextFrames_unk hz] at ha
        cases ha
  · obtain ⟨y, r', rfl⟩ := copy_of_zeroTest hz hn
    match h with
    | .cons h1 (.cons _ h3) =>
      rw [nextFrames_unk hz]
      rcases h1 with rfl | ⟨w, rfl, -⟩
      · rw [nextFrames_unk hz] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨_, List.mem_cons_self, .cons (.inl rfl) (.cons (.inl rfl) h3)⟩
        · cases List.mem_singleton.1 hx
          exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .cons (.inl rfl) (.cons (.inl rfl) h3)⟩
      · rcases nextFrames_cases n f (.const w :: .const w :: r') with hb | ⟨-, _, hb⟩
        · cases List.mem_singleton.1 (hb ▸ hx)
          by_cases hw : w = 0
          · subst hw; exact ⟨_, List.mem_cons_self, .cons (.inl rfl) (.cons (.inl rfl) h3)⟩
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
              .cons (.inr ⟨w, rfl, .inr ⟨rfl, hw⟩⟩) (.cons (.inr ⟨w, rfl, .inr ⟨rfl, hw⟩⟩) h3)⟩
        · cases hb

/-! ### Every filling has its certificate -/

variable {keys : List Nat} {im₀ : Nat → U256}

/-- What is no hole stays. -/
theorem plugOp_eq {n : NextOp} (h : noHole keys im₀ n = true) : plugOp keys im₀ im n = n := by
  cases n with
  | push xs hx => simp only [noHole, Option.isNone_iff_eq_none] at h; simp only [plugOp, h]
  | _ => rfl

/-- A zero test stays one. -/
theorem zeroTest_plug (n : NextOp) (f : SFunc) : zeroTest n (plug keys im₀ im f) = zeroTest n f := by
  by_cases hn : ∃ h, n = .plain (.dup ⟨0, h⟩)
  · obtain ⟨h, rfl⟩ := hn
    cases f with
    | next n1 f1 =>
      cases n1 with
      | plain p =>
        cases p with
        | iszero =>
          cases f1 with
          | next n2 f2 =>
            cases n2 with
            | push _ _ => cases f2 <;> (simp only [plug, plugOp]; split <;> rfl)
            | _ => rfl
          | _ => rfl
        | _ => rfl
      | push _ _ => simp only [plug, plugOp]; split <;> rfl
      | _ => rfl
    | _ => rfl
  · have (g : SFunc) : zeroTest n g = false := by
      unfold zeroTest
      split <;> first | rfl | exact absurd ⟨_, rfl⟩ hn
    rw [this, this]

/-- The frames looked at do not turn on the immutables. -/
theorem nextFrames_plug (n : NextOp) (f : SFunc) (a : List AVal) :
    nextFrames n (plug keys im₀ im f) a = nextFrames n f a := by
  unfold nextFrames; rw [zeroTest_plug]

/-- An operation outside of the holes is decoded from the filled code too. -/
theorem fill_jumpAt {j : JumpOp} (hc : clear holes pc 1 = true) (h : jumpAt code pc j = true) :
    jumpAt (fill code holes im) pc j = true := by
  unfold jumpAt at h ⊢
  split at h
  · next hg => rw [fill_getOp hg hc]; exact h
  · cases h

/-- An operation outside of the holes is decoded from the filled code too. -/
theorem fill_haltAt {l : HaltOp} (hc : clear holes pc 1 = true) (h : haltAt code pc l = true) :
    haltAt (fill code holes im) pc l = true := by
  unfold haltAt at h ⊢
  split at h
  · next hg => rw [fill_getOp hg hc]; exact h
  · cases h

/-- What `nextAt` says. -/
theorem nextAt_iff {n : NextOp} : nextAt code pc n = true ↔ code.getOp pc = some (.next n) := by
  unfold nextAt
  constructor
  · intro h
    split at h
    · next hg => rw [hg, of_decide_eq_true h]
    · cases h
  · intro h; simp [h]

/-- **Every filling passes the check**, with the immutables in the program where they are in the code. -/
theorem checkNode_fill (ha : apart holes = true) {es : List Entry} {m : Nat} (f : SFunc) :
    ∀ {pc : Nat} {b a : List AVal}, checkHoles holes keys im₀ code.size code.getOp es m pc a f = true → Tell b a →
      checkNode (fill code holes im) es m pc b (plug keys im₀ im f) = true := by
  have hd : ∀ pc j, jumpAtD code.getOp pc j = jumpAt code pc j := fun _ _ => rfl
  have hl : ∀ pc j, haltAtD code.getOp pc j = haltAt code pc j := fun _ _ => rfl
  have hn : ∀ pc j, nextAtD code.getOp pc j = nextAt code pc j := fun _ _ => rfl
  induction f with
  | next n f ih =>
    intro pc b a h t
    simp only [checkHoles, Bool.and_eq_true, hn] at h
    obtain ⟨⟨hc, hat⟩, h⟩ := h
    rw [nextAt_iff] at hat
    simp only [plug, checkNode, Bool.and_eq_true]
    split at h
    · next x hf =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hi, hs⟩, h⟩ := h
      have hx := List.mem_of_find?_eq_some hf
      have hp : x.1 = pc + 1 := by simpa using List.find?_some hf
      cases n with
      | push xs hxs =>
        simp only [isHole, beq_iff_eq] at hi
        have hl : xs.length = 32 := by
          have := List.find?_some hi
          rw [beq_iff_eq.1 this, U256.length_toBytes]
        simp only [plugOp, hi]
        refine ⟨⟨nextAt_iff.2 (fill_getOp_hole ha hx hp hl hat hs hc), rfl⟩, ?_⟩
        simp only [absNext, nextFrames, zeroTest, List.all_cons, List.all_nil, Bool.and_true, NextOp.size,
          U256.length_toBytes]
        exact ih h (.cons (.inr ⟨_, rfl, .inl rfl⟩) t)
      | _ => cases hi
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hno, hc'⟩, hfree⟩, h⟩ := h
      rw [plugOp_eq hno]
      refine ⟨⟨nextAt_iff.2 (fill_getOp hat hc'), hfree⟩, ?_⟩
      split at h
      · next a' he =>
        obtain ⟨b', hb, t'⟩ := t.next he
        rw [hb]
        simp only [nextFrames_plug, List.all_eq_true] at h ⊢
        intro x hx
        obtain ⟨y, hy, hxy⟩ := t'.frames hb hx
        exact ih (h y hy) hxy
      · cases h
  | last l =>
    intro pc b a h t
    simp only [checkHoles, Bool.and_eq_true, hl] at h
    exact fill_haltAt h.1 h.2
  | dest f ih =>
    intro pc b a h t
    simp only [checkHoles, Bool.and_eq_true, hd] at h
    simp only [plug, checkNode, Bool.and_eq_true]
    exact ⟨fill_jumpAt h.1.1 h.1.2, ih h.2 t⟩
  | branch f g ihf ihg =>
    intro pc b a h t
    match a, b, t, h with
    | .const _ :: v :: _, _ :: v' :: _, .cons h1 (.cons h2 t), h =>
      cases h1.const
      simp only [checkHoles, Bool.and_eq_true, hd, Bool.or_eq_true, beq_iff_eq] at h
      simp only [plug, checkNode, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      exact ⟨⟨fill_jumpAt h.1.1.1 h.1.1.2, h.1.2.imp h2.jumps (ihf · t)⟩, h.2.imp h2.jumps (ihg · t)⟩
  | branchTo f k ih =>
    intro pc b a h t
    simp only [checkHoles] at h
    split at h
    · next e he =>
      match b, t with
      | _ :: v' :: _, .cons h1 (.cons h2 t) =>
        cases h1.const
        simp only [Bool.and_eq_true, hd, Bool.or_eq_true, beq_iff_eq] at h
        simp only [plug, checkNode, he, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        exact ⟨⟨fill_jumpAt h.1.1.1 h.1.1.2, h.1.2.imp h2.jumps fun h => ⟨h.1, Tell.goto t h.2⟩⟩, h.2.imp h2.jumps (ih · t)⟩
    · cases h
  | jump k =>
    intro pc b a h t
    simp only [checkHoles] at h
    split at h
    · next e he =>
      match b, t with
      | _ :: _, .cons h1 t =>
        cases h1.const
        simp only [Bool.and_eq_true, hd, beq_iff_eq] at h
        simp only [plug, checkNode, he, Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨⟨fill_jumpAt h.1.1.1.1 h.1.1.1.2, h.1.1.2⟩, h.1.2⟩, Tell.goto t h.2⟩
    · cases h
  | callNext k f ih =>
    intro pc b a h t
    simp only [checkHoles] at h
    split at h
    · next f' e he =>
      match b, t with
      | _ :: b, .cons h1 t =>
        cases h1.const
        simp only [Bool.and_eq_true, hd, beq_iff_eq, decide_eq_true_eq] at h
        simp only [plug, checkNode, he, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        refine ⟨⟨⟨fill_jumpAt h.1.1.1.1 h.1.1.1.2, h.1.1.2⟩, Tell.length t ▸ h.1.2⟩, ?_⟩
        have h := h.2
        split at h
        · next i hi =>
          split at h
          · next r hr =>
            obtain ⟨y, hy, hyr⟩ := Tell.get t hr
            cases hyr.const
            simp only [hi, hy, Bool.and_eq_true] at h ⊢
            have h2 := ih h.2 (Tell.unks (Tell.drop t _) _)
            simp only [plug, checkNode, Bool.and_eq_true] at h2
            exact ⟨Tell.call t h.1, h2⟩
          · cases h
        · next hi => simp only [hi]; exact Tell.call t h
    · cases h
  | ret =>
    intro pc b a h t
    match a, b, t, h with
    | .ret :: _, _ :: _, .cons h1 t, h =>
      cases h1.ret
      simp only [checkHoles, Bool.and_eq_true, hd] at h
      simp only [plug, checkNode, Bool.and_eq_true]
      exact ⟨fill_jumpAt h.1.1 h.1.2, Tell.length t ▸ h.2⟩
  | pcAt p f ih =>
    intro pc b a h t
    simp only [checkHoles, Bool.and_eq_true, hn, nextAt_iff] at h
    simp only [plug, checkNode, Bool.and_eq_true, nextAt_iff]
    exact ⟨⟨fill_getOp h.1.1.2 h.1.1.1, h.1.2⟩, ih h.2 (.cons (.inl rfl) t)⟩
  | undefined =>
    intro pc b a h t
    simp only [checkHoles, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    simp only [plug, checkNode, Option.isNone_iff_eq_none]
    exact fill_getOp_none h.2 h.1

/-- The program has none of the words that stand for the immutables. -/
def noHoles (keys : List Nat) (im₀ : Nat → U256) : SFunc → Bool
  | .branch f g => noHoles keys im₀ f && noHoles keys im₀ g
  | .branchTo f _ => noHoles keys im₀ f
  | .next n f => noHole keys im₀ n && noHoles keys im₀ f
  | .dest f => noHoles keys im₀ f
  | .callNext _ f => noHoles keys im₀ f
  | .pcAt _ f => noHoles keys im₀ f
  | _ => true

/-- Such a program is the same for all immutables. -/
theorem plug_eq : ∀ {f : SFunc}, noHoles keys im₀ f = true → plug keys im₀ im f = f
  | .branch f g, h => by
    simp only [noHoles, Bool.and_eq_true] at h; simp only [plug, plug_eq h.1, plug_eq h.2]
  | .branchTo f _, h => by simp only [plug, plug_eq (f := f) h]
  | .next n f, h => by
    simp only [noHoles, Bool.and_eq_true] at h; simp only [plug, plugOp_eq h.1, plug_eq h.2]
  | .dest f, h => by simp only [plug, plug_eq (f := f) h]
  | .callNext _ f, h => by simp only [plug, plug_eq (f := f) h]
  | .pcAt _ f, h => by simp only [plug, plug_eq (f := f) h]
  | .last _, _ => rfl
  | .jump _, _ => rfl
  | .ret, _ => rfl
  | .undefined, _ => rfl

/-- One entry of the certificate, with the decoder of the trie. -/
theorem checkNode_fill_fast (ha : apart holes = true) {d : Nat} (T : CodeTrie code d) {es : List Entry} {m : Nat}
    {f g : SFunc} {a : List AVal} (h : checkHoles holes keys im₀ code.size (getOpT d T.bytes) es m pc a f = true)
    (hg : plug keys im₀ im f = g) : checkNode (fill code holes im) es m pc a g = true := by
  rw [funext (getOpT_eq T)] at h
  exact hg ▸ checkNode_fill ha f h (Tell.refl a)

end Knomosis.Evm
