-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.Amounts
import Knomosis.StepLaws.DealWords

/-!
Knomosis.StepLaws.DealValues: the values that `DealSteps` writes for a jury
pool, a place, a round and a deal (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.Deals
open LegalKernel.Swaps (sizeLimit)
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {ret : U256} {f p : Nat}

/-- The head of an option. -/
def optionHead (b : Bool) : List UInt8 := cborHeadEncode 4 (flagWord b)

/-- Its length. -/
theorem optionHead_length (b : Bool) : (optionHead b).length = 9 := cborHeadEncode_length _ _

/-- The byte that `MSTORE8` stores. -/
def lowByte (w : U256) : UInt8 := w.2.2.toUInt8

/-- The tag that is stored. -/
theorem lowByte_four : lowByte (Nat.toU256 4) = 4 := rfl

/-- `MSTORE8`. -/
@[evm_step] theorem ends_mstore8 {fs : List SFunc} {g : SFunc} {x y : U256} :
    Ends fs ctx (.next (.plain .mstore8) g) ⟨x :: y :: s, m⟩ Q ↔ Ends fs ctx g ⟨s, m.write x.toNat [lowByte y]⟩ Q :=
  Ends.step fun _ => rfl

/-- A string whose first byte is written anew. -/
theorem _root_.Knomosis.StepVMRoot.Held.first {F : Nat} {y z : UInt8} {ys : List UInt8} (h : Held m F p (y :: ys)) : Held (m.write (p + 32) [z]) F p (z :: ys) := by
  refine ⟨⟨(wordAt_below (Nat.le_refl _)).trans h.str.1, fun i hi => ?_⟩, h.low, h.high⟩
  cases i with
  | zero => rw [Nat.add_zero, Memory.byteAt_write_in (Nat.le_refl _) (by simp), Nat.sub_self]; rfl
  | succ i =>
    rw [Memory.byteAt_write_of_ge (by simp)]
    exact h.str.2 (i + 1) hi

/-- **`_option`**, by a function for each answer. -/
theorem optionHead_enter {b : Bool} (hf : Free m f) (ht : f + 128 < 2 ^ 64)
    (hQ : ∀ M, Grown m M f (f + 64) → Held M (f + 64) f (optionHead b) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx (if b then 328 else 295) ⟨ret :: s, m⟩ Q := by
  have n9 (n : Nat) : (Nat.toU256 (num n).length).eqCheck 0 = 0 := by rw [num_length]; decide +kernel
  have hl := hf.low
  have done {M : Memory} (g : Grown m M f (f + 64)) (h : Held M (f + 64) f (num (flagWord b))) :
      Q (.returned ⟨f.toU256 :: s, (M.extend f 32).write (f + 32) [4]⟩) :=
    hQ _ (hf.grow (by omega) (by omega) ((wordAt_below (by omega)).trans g.free.ptr) (g.same.trans (.trans .extend (.write (.inl (by omega))))))
      (Held.first (z := 4) (h.grown g.free.extend))
  cases b
  · steps_mem [Bool.false_eq_true, ite_false, code 295]
    refine made_enter hf (by omega) (by decide) fun M g h => ?_
    steps_mem [h.str.1, n9, lowByte_four]
    exact done g h
  · steps_mem [ite_true, code 328]
    refine made_enter hf (by omega) (by decide) fun M g h => ?_
    steps_mem [h.str.1, n9, lowByte_four]
    exact done g h

/-- **`bytes.concat` of four strings.** -/
theorem four_text {a b c d : List UInt8} {A B C D : Nat} (hf : Free m f) (ht : f + (a.length + b.length + c.length + d.length) + 128 < 2 ^ 64)
    (ha : Held m f A a) (hb : Held m f B b) (hc : Held m f C c) (hd : Held m f D d)
    (hQ : ∀ M f', Grown m M f f' → f' ≤ f + (a.length + b.length + c.length + d.length) + 63 → Held M f' f (a ++ (b ++ (c ++ d))) →
      Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 244 ⟨A.toU256 :: B.toU256 :: C.toU256 :: D.toU256 :: ret :: s, m⟩ Q := by
  have h1 := ha.high; have h2 := hb.high; have h3 := hc.high; have h4 := hd.high
  have l0 := hf.low
  obtain ⟨e1, e2⟩ := joined_length (f := f) (n := a.length + b.length + c.length + d.length)
    (e := f + a.length + b.length + 32 + c.length + d.length) (by omega) (by omega)
  have r1 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := room_enter (ctx := ctx) (m := M)
    (n := 32 + (a.length + b.length + c.length + d.length)) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  steps_mem [code 244, hf.ptr, ha.str.1, hb.str.1, hc.str.1, hd.str.1, wordAt_below, read_below, read_extend, e1, e2, r1, ha.read, hb.read, hc.read, hd.read]
  refine string_made (n := a.length + b.length + c.length + d.length) (xs := a ++ (b ++ (c ++ d))) hf (by omega)
    (by simp only [List.length_append, Nat.add_assoc]) ?_ ?_ ?_ ?_ hQ
  · simp (disch := omega) only [wordAt_same]
  · unwritten
  · refine .append (b := f + a.length + 32) ?_ (.append (b := f + a.length + b.length + 32) ?_
      (.append (b := f + a.length + b.length + 32 + c.length) ?_ ?_ (by omega)) (by omega)) (by omega) <;> still_laid
  · simp (disch := omega) only [wordAt_other, wordAt_same, Nat.add_assoc]

/-- **`_poolValue`**. -/
theorem poolValue_enter {q : JuryPool} (hf : Free m f) (ht : f + 2 ^ 13 < 2 ^ 64) (h : Row m p (poolWords (some q))) (hp : 128 ≤ p) (hp' : p + 128 ≤ f)
    (hq : JuryPool.fieldsBounded q)
    (hQ : ∀ M f' v, Grown m M f f' → f' ≤ f + 2 ^ 11 → f ≤ v → Held M f' v (Encodable.encode q) → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter prog ctx 246 ⟨p.toU256 :: ret :: s, m⟩ Q := by
  have n1 := q.keeper.toNat_lt
  have n2 := q.places.toNat_lt
  have n3 := q.resource.toNat_lt
  have big {n : Nat} (h : n < 2 ^ 112) : n < 2 ^ 256 := by omega
  have w0 : m.wordAt p = q.keeper.toNat.toU256 := h 0 (by simp [poolWords])
  steps_mem [code 246, w0, low64 n1]
  refine (Pieces.start hf).number hf (by omega) n1 fun M1 P1 => ?_
  have w1 : M1.wordAt (p + 32) = q.places.toNat.toU256 := (h.same (P1.same (by omega) (by rw [poolWords_length]; omega))) 1 (by simp [poolWords])
  steps_mem [w1, low64 n2]
  refine P1.number hf (by omega) n2 fun M2 P2 => ?_
  have w2 : M2.wordAt (p + 64) = q.resource.toNat.toU256 := (h.same (P2.same (by omega) (by rw [poolWords_length]; omega))) 2 (by simp [poolWords])
  steps_mem [w2, low64 n3]
  refine P2.number hf (by omega) n3 fun M3 P3 => ?_
  have w3 : M3.wordAt (p + 96) = q.maxDeal.toU256 := (h.same (P3.same (by omega) (by rw [poolWords_length]; omega))) 3 (by simp [poolWords])
  steps_mem [w3]
  refine P3.amount hf (by omega) (big hq) fun M4 P4 => ?_
  have k := P4.held
  simp only [List.nil_append, List.cons_append, List.forall_mem_cons] at k
  obtain ⟨k1, k2, k3, k4, -⟩ := k
  have l1 := num_length q.keeper.toNat; have l2 := num_length q.places.toNat; have l3 := num_length q.resource.toNat; have l4 := amount_length q.maxDeal
  steps_mem []
  refine four_text P4.grown.free (by omega) k1 k2 k3 k4 fun M f' g h k => ?_
  steps_mem []
  exact hQ _ _ _ (P4.grown.trans hf g) (by omega) (by omega) k

/-- **`bytes.concat` of two strings.** -/
theorem two_text {a b : List UInt8} {A B : Nat} (hf : Free m f) (ht : f + (a.length + b.length) + 128 < 2 ^ 64)
    (ha : Held m f A a) (hb : Held m f B b)
    (hQ : ∀ M f', Grown m M f f' → f' ≤ f + (a.length + b.length) + 63 → Held M f' f (a ++ b) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 285 ⟨A.toU256 :: B.toU256 :: ret :: s, m⟩ Q := by
  have h1 := ha.high; have h2 := hb.high
  have l0 := hf.low
  obtain ⟨e1, e2⟩ := joined_length (f := f) (n := a.length + b.length) (e := f + a.length + b.length + 32) (by omega) (by omega)
  have r1 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := room_enter (ctx := ctx) (m := M)
    (n := 32 + (a.length + b.length)) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  steps_mem [code 285, hf.ptr, ha.str.1, hb.str.1, wordAt_below, read_below, read_extend, e1, e2, r1, ha.read, hb.read]
  refine string_made (n := a.length + b.length) (xs := a ++ b) hf (by omega) (by simp only [List.length_append]) ?_ ?_ ?_ ?_ hQ
  · simp (disch := omega) only [wordAt_same]
  · unwritten
  · refine .append (b := f + a.length + 32) ?_ ?_ (by omega) <;> still_laid
  · simp (disch := omega) only [wordAt_other, wordAt_same]

/-- **`_markValue`**: whether something was done, and when. -/
theorem markValue_enter {x : Option UInt64} {w : U256} (hf : Free m f) (ht : f + 512 < 2 ^ 64) (hw : ∀ t, x = some t → w = t.toNat.toU256)
    (hQ : ∀ M f', Grown m M f f' → f' ≤ f + 256 → ∀ v, f ≤ v → Held M f' v (Encodable.encode x) → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter prog ctx 243 ⟨(flagWord x.isSome).toU256 :: w :: ret :: s, m⟩ Q := by
  cases x with
  | none =>
    have z : (flagWord (Option.isSome (none : Option UInt64))).toU256.eqCheck 0 = Nat.toU256 1 := by decide +kernel
    steps_mem [code 243, z, code 187]
    refine optionHead_enter (b := false) hf (by omega) fun M g h => ?_
    steps_mem []
    exact hQ _ _ g (by omega) _ (Nat.le_refl _) h
  | some t =>
    have z : (flagWord (some t).isSome).toU256.eqCheck 0 = Nat.toU256 0 := by show (Nat.toU256 1).eqCheck 0 = _; decide +kernel
    have n1 := t.toNat_lt
    steps_mem [code 243, z, hw t rfl]
    refine optionHead_enter (b := true) hf (by omega) fun M g h => ?_
    have P1 := (Pieces.start hf).next hf g h
    steps_mem [low64 n1, low64' n1]
    refine made_enter P1.grown.free (by omega) n1 fun M2 g h => ?_
    have P2 := P1.next hf g h
    have k := P2.held
    simp only [List.nil_append, List.cons_append, List.forall_mem_cons] at k
    obtain ⟨k1, k2, -⟩ := k
    have l1 := optionHead_length true; have l2 := num_length t.toNat
    steps_mem []
    refine two_text P2.grown.free (by omega) k1 k2 fun M3 f3 g3 h3 k3 => ?_
    steps_mem []
    exact hQ _ _ (P2.grown.trans hf g3) (by omega) _ (by omega) k3

/-- The steps of `_placeValue`, which the compiler wrote out a second time in function 60. -/
macro "place_steps" l:ident hf:ident h:ident hQ:ident : tactic => `(tactic| (
  have n1 := ($l).actor.toNat_lt
  have n2 := ($l).since.toNat_lt
  have mark {x : Option UInt64} : (x.elim 0 (·.toNat)) < 2 ^ 64 := by
    cases x with
    | none => exact Nat.two_pow_pos _
    | some t => exact t.toNat_lt
  have W {M : Memory} {f' : Nat} {ps : List (Nat × List UInt8)} (P : Pieces m M f f' ps) : M.wordAt p = ($l).actor.toNat.toU256 ∧
      M.wordAt (p + 32) = ($l).since.toNat.toU256 ∧ M.wordAt (p + 64) = (flagWord ($l).left.isSome).toU256 ∧ M.wordAt (p + 96) = (($l).left.elim 0 (·.toNat)).toU256 ∧
      M.wordAt (p + 128) = (flagWord ($l).removed.isSome).toU256 ∧ M.wordAt (p + 160) = (($l).removed.elim 0 (·.toNat)).toU256 :=
    have h := ($h).same (P.same (by omega) (by rw [placeWords_length]; omega))
    ⟨h 0 (by simp [placeWords]), h 1 (by simp [placeWords]), h 2 (by simp [placeWords]), h 3 (by simp [placeWords]), h 4 (by simp [placeWords]),
      h 5 (by simp [placeWords])⟩
  have fl (b : Bool) : ((flagWord b).toU256.eqCheck 0).eqCheck 0 = (flagWord b).toU256 := by cases b <;> decide +kernel
  have P0 := Pieces.start $hf
  steps_mem [code 245, W P0, low64 n1]
  refine P0.number $hf (by omega) n1 fun M1 P1 => ?_
  steps_mem [W P1, low64 n2]
  refine P1.number $hf (by omega) n2 fun M2 P2 => ?_
  steps_mem [W P2, fl, low64 mark, low64' mark]
  refine markValue_enter ((P2.extend $hf).extend $hf).grown.free (by omega) (fun t ht => by rw [ht]; rfl) fun M3 f3 g3 h3 v3 l3 k3 => ?_
  have P3 := ((P2.extend $hf).extend $hf).next $hf g3 k3
  steps_mem [W P3, fl, low64 mark, low64' mark]
  refine markValue_enter ((P3.extend $hf).extend $hf).grown.free (by omega) (fun t ht => by rw [ht]; rfl) fun M4 f4 g4 h4 v4 l4 k4 => ?_
  have P4 := ((P3.extend $hf).extend $hf).next $hf g4 k4
  have k := P4.held
  simp only [List.nil_append, List.cons_append, List.forall_mem_cons] at k
  obtain ⟨k1, k2, k3, k4, -⟩ := k
  have l1 := num_length ($l).actor.toNat; have l2 := num_length ($l).since.toNat
  have le (x : Option UInt64) : (Encodable.encode x).length ≤ 18 := by
    have e : (Encodable.encode x).length = 9 + x.elim 0 fun _ => 9 := by cases x <;> rfl
    rw [e]; cases x <;> simp
  have l3 := le ($l).left; have l4 := le ($l).removed
  have g3 := g3.le; have g4 := g4.le
  steps_mem []
  refine four_text P4.grown.free (by omega) k1 k2 k3 k4 fun M f' g h k => ?_
  exact $hQ _ _ _ (P4.grown.trans $hf g) (by omega) (by omega) k))

/-- **`_placeValue`**. -/
theorem placeValue_enter {l : Place} (hf : Free m f) (ht : f + 2 ^ 13 < 2 ^ 64) (h : Row m p (placeWords (some l))) (hp : 128 ≤ p) (hp' : p + 192 ≤ f)
    (hQ : ∀ M f' v, Grown m M f f' → f' ≤ f + 2 ^ 11 → f ≤ v → Held M f' v (Encodable.encode l) → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter prog ctx 245 ⟨p.toU256 :: ret :: s, m⟩ Q := by
  place_steps l hf h hQ

/-- The same within function 60. -/
theorem placeValue_then {l : Place} (hf : Free m f) (ht : f + 2 ^ 13 < 2 ^ 64) (h : Row m p (placeWords (some l))) (hp : 128 ≤ p) (hp' : p + 192 ≤ f)
    (hQ : ∀ M f' v, Grown m M f f' → f' ≤ f + 2 ^ 11 → f ≤ v → Held M f' v (Encodable.encode l) → Then prog ctx t_1851_c60 Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Ends prog ctx t_22a8_c60 ⟨p.toU256 :: ret :: s, m⟩ Q := by
  place_steps l hf h hQ

/-- The head of an option, made in place of a number's record. -/
theorem Pieces.head {M : Memory} {f' f₂ a k : Nat} {b : Bool} {ps : List (Nat × List UInt8)} (P : Pieces m M f f₂ (ps ++ [(f', num (flagWord b))]))
    (hf : Free m f) (hl : f ≤ f') (hp : ∀ x ∈ ps, x.1 + 32 + x.2.length ≤ f') :
    Pieces m ((M.extend a k).write (f' + 32) [4]) f f₂ (ps ++ [(f', optionHead b)]) := by
  have g := P.grown
  have h := P.held (f', num (flagWord b)) (by simp)
  have h0 := hf.low
  refine ⟨hf.grow g.free.top g.le ((wordAt_below (by omega)).trans (g.free.extend.free.ptr)) (g.same.trans (Same.extend.trans (.write (.inl (by omega))))),
    fun x hx => ?_⟩
  obtain hx | hx := List.mem_append.1 hx
  · have hh := P.held x (List.mem_append_left _ hx)
    have := hp x hx
    exact ⟨hh.str.same (Same.extend.trans (.write (.inl (by omega)))), hh.low, hh.high⟩
  · obtain rfl := List.mem_singleton.1 hx
    exact Held.first (z := 4) (h.grown g.free.extend)

set_option maxRecDepth 8000 in
/-- What `_roundValue` writes first: five strings, joined, the last of them the head of an option. -/
theorem roundHead_then {a1 a2 a3 a4 : List UInt8} {A1 A2 A3 A4 A5 : Nat} {b : Bool} {x y z : U256} (hf : Free ((m.extend A5 32).write (A5 + 32) [4]) f)
    (ht : f + (a1.length + a2.length + a3.length + a4.length + 9) + 128 < 2 ^ 64) (h5 : m.wordAt A5 = Nat.toU256 9)
    (k1 : Held ((m.extend A5 32).write (A5 + 32) [4]) f A1 a1) (k2 : Held ((m.extend A5 32).write (A5 + 32) [4]) f A2 a2) (k3 : Held ((m.extend A5 32).write (A5 + 32) [4]) f A3 a3)
    (k4 : Held ((m.extend A5 32).write (A5 + 32) [4]) f A4 a4) (k5 : Held ((m.extend A5 32).write (A5 + 32) [4]) f A5 (optionHead b))
    (hQ : ∀ M f', Grown ((m.extend A5 32).write (A5 + 32) [4]) M f f' → f' ≤ f + (a1.length + a2.length + a3.length + a4.length + 9) + 63 →
      Held M f' f (a1 ++ (a2 ++ (a3 ++ (a4 ++ optionHead b)))) → Ends prog ctx t_515e_c291 ⟨x :: y :: z :: f.toU256 :: (f + 32).toU256 :: ret :: s, M⟩ Q) :
    Ends prog ctx t_50e9_c291 ⟨A5.toU256 :: A4.toU256 :: A2.toU256 :: x :: y :: z :: A3.toU256 :: A1.toU256 :: ret :: s, m⟩ Q := by
  have l5 := optionHead_length b
  have h1 := k1.high; have h2 := k2.high; have h3 := k3.high; have h4 := k4.high; have h5' := k5.high
  have l0 := hf.low
  obtain ⟨e1, e2⟩ := joined_length (f := f) (n := a1.length + a2.length + a3.length + a4.length + (optionHead b).length)
    (e := 32 + (f + a1.length + a2.length) + a3.length + a4.length + (optionHead b).length) (by omega) (by omega)
  have r1 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := room_enter (ctx := ctx) (m := M)
    (n := 32 + (a1.length + a2.length + a3.length + a4.length + (optionHead b).length)) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  have n9 : (Nat.toU256 9).eqCheck 0 = 0 := by decide +kernel
  steps_mem [h5, n9, lowByte_four, hf.ptr, k1.str.1, k2.str.1, k3.str.1, k4.str.1, k5.str.1, wordAt_below, read_below, read_extend, e1, e2, r1,
    k1.read, k2.read, k3.read, k4.read, k5.read]
  generalize hM : Memory.write _ 64 _ = M
  obtain ⟨f', g, l, k⟩ := string_there (M := M) (n := a1.length + a2.length + a3.length + a4.length + (optionHead b).length)
    (xs := a1 ++ (a2 ++ (a3 ++ (a4 ++ optionHead b)))) hf (by omega) (by simp only [List.length_append, Nat.add_assoc])
    (by rw [← hM]; simp (disch := omega) only [wordAt_same])
    (by rw [← hM]; unwritten)
    (by
      rw [← hM]
      refine .append (b := f + a1.length + 32) ?_ (.append (b := 32 + (f + a1.length + a2.length)) ?_ (.append (b := 32 + (f + a1.length + a2.length) + a3.length) ?_
        (.append (b := 32 + (f + a1.length + a2.length) + a3.length + a4.length) ?_ ?_ (by omega)) (by omega)) (by omega)) (by omega) <;> still_laid)
    (by rw [← hM]; simp (disch := omega) only [wordAt_other, wordAt_same, Nat.add_assoc])
  have go := hQ M f' g (by omega) k
  revert go
  steps_mem []
  exact id

/-- What it writes last: that, and when and how the round was decided. -/
theorem decided_then {a b c : List UInt8} {A B C : Nat} (hf : Free m f) (ht : f + (a.length + b.length + c.length) + 128 < 2 ^ 64)
    (ha : Held m f A a) (hb : Held m f B b) (hc : Held m f C c)
    (hQ : ∀ M f', Grown m M f f' → f' ≤ f + (a.length + b.length + c.length) + 63 → Held M f' f (a ++ (b ++ c)) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Ends prog ctx t_51a7_c291 ⟨C.toU256 :: Nat.toU256 32 :: Nat.toU256 32 :: B.toU256 :: Nat.toU256 32 :: A.toU256 :: Nat.toU256 2086 :: (A + 32).toU256 :: ret :: s, m⟩ Q := by
  have h1 := ha.high; have h2 := hb.high; have h3 := hc.high
  have l0 := hf.low
  obtain ⟨e1, e2⟩ := joined_length (f := f) (n := a.length + b.length + c.length) (e := f + a.length + b.length + 32 + c.length) (by omega) (by omega)
  have r1 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := room_enter (ctx := ctx) (m := M)
    (n := 32 + (a.length + b.length + c.length)) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  steps_mem [hf.ptr, ha.str.1, hb.str.1, hc.str.1, wordAt_below, read_below, read_extend, e1, e2, r1, ha.read, hb.read, hc.read]
  refine string_made (n := a.length + b.length + c.length) (xs := a ++ (b ++ c)) hf (by omega) (by simp only [List.length_append, Nat.add_assoc]) ?_ ?_ ?_ ?_ hQ
  · simp (disch := omega) only [wordAt_same]
  · unwritten
  · refine .append (b := f + a.length + 32) ?_ (.append (b := f + a.length + b.length + 32) ?_ ?_ (by omega)) (by omega) <;> still_laid
  · simp (disch := omega) only [wordAt_other, wordAt_same, Nat.add_assoc]

/-- **`_roundValue`**. -/
theorem roundValue_enter {r : Option JuryRound} (hf : Free m f) (ht : f + 2 ^ 13 < 2 ^ 64) {u : Nat} (h : Row m p (roundWords u r)) (hp : 128 ≤ p) (hp' : p + 192 ≤ f)
    (hQ : ∀ M f' v, Grown m M f f' → f' ≤ f + 2 ^ 11 → f ≤ v → Held M f' v (Encodable.encode r) → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter prog ctx 291 ⟨p.toU256 :: ret :: s, m⟩ Q := by
  have hl := hf.low
  cases r with
  | none =>
    have w0 : m.wordAt p = Nat.toU256 0 := h 0 (by rw [roundWords_length]; omega)
    steps_mem [code 291, w0, code 187]
    refine optionHead_enter (b := false) hf.extend.free (by omega) fun M g h => ?_
    steps_mem []
    exact hQ _ _ _ (hf.extend.trans hf g) (by omega) (Nat.le_refl _) h
  | some r =>
    obtain ⟨start, x, y, dec⟩ := r
    have n0 := start.toNat_lt; have n2 := x.toNat_lt; have n3 := y.toNat_lt
    have W {M : Memory} {f' : Nat} {ps : List (Nat × List UInt8)} (P : Pieces m M f f' ps) : M.wordAt p = Nat.toU256 1 ∧
        M.wordAt (p + 32) = start.toNat.toU256 ∧ M.wordAt (p + 64) = x.toNat.toU256 ∧
        M.wordAt (p + 96) = y.toNat.toU256 ∧ M.wordAt (p + 128) = (dec.elim u (·.1.toNat)).toU256 ∧ M.wordAt (p + 160) = (dec.elim 0 (sideWord ·.2)).toU256 :=
      have h := h.same (P.same (by omega) (by rw [roundWords_length]; omega))
      ⟨h 0 (by simp [roundWords]), h 1 (by simp [roundWords]), h 2 (by simp [roundWords]), h 3 (by simp [roundWords]), h 4 (by simp [roundWords]),
        h 5 (by simp [roundWords])⟩
    have P0 := Pieces.start hf
    have c261 {v : Nat} (hv : v < 3) {ret : U256} {s : List U256} {m : Memory} {Q : Res → Prop} : Enter prog ctx 261 ⟨v.toU256 :: ret :: s, m⟩ Q ↔
        Q (.returned ⟨s, m⟩) := by
      have hg : ((Nat.toU256 3).gtCheck v.toU256).eqCheck 0 = 0 := by
        match v, hv with
        | 0, _ | 1, _ | 2, _ => decide +kernel
      steps_mem [code 261, hg]
    have hc {a : Side} : sideWord a < 3 ∧ sideWord a ≠ 0 := by cases a <;> simp [sideWord]
    have hz {a : Side} : (sideWord a).toU256.eqCheck 0 = Nat.toU256 0 := by cases a <;> decide +kernel
    have cs {a : Side} {ret : U256} {s : List U256} {m : Memory} {Q : Res → Prop} : Enter prog ctx 261 ⟨(sideWord a).toU256 :: ret :: s, m⟩ Q ↔
        Q (.returned ⟨s, m⟩) := c261 hc.1
    have n9 (n : Nat) : (Nat.toU256 (num n).length).eqCheck 0 = 0 := by rw [num_length]; decide +kernel
    have l1 := optionHead_length true; have l2 := num_length start.toNat; have l3 := num_length x.toNat; have l4 := num_length y.toNat
    have head {M4 M5 : Memory} {b : Bool} (P4 : Pieces m M4 f (f + 64 + 64 + 64 + 64) ([] ++ [(f, optionHead true)] ++ [(f + 64, num start.toNat)] ++
        [(f + 64 + 64, num x.toNat)] ++ [(f + 64 + 64 + 64, num y.toNat)])) (g : Grown M4 M5 (f + 64 + 64 + 64 + 64) (f + 64 + 64 + 64 + 64 + 64))
        (h5 : Held M5 (f + 64 + 64 + 64 + 64 + 64) (f + 64 + 64 + 64 + 64) (num (flagWord b))) :=
      (P4.next hf g h5).head (a := f + 64 + 64 + 64 + 64) (k := 32) hf (by omega) (by
        simp only [List.nil_append, List.cons_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        omega)
    rcases dec with _ | ⟨t, side⟩ <;> simp only [Option.elim] at W <;> steps_mem [code 291, W P0, c261, cs, hz]
    all_goals
      refine optionHead_enter (b := true) ((P0.extend hf).extend hf).grown.free (by omega) fun M1 g h1 => ?_
      have P1 := ((P0.extend hf).extend hf).next hf g h1
      steps_mem [W P1, low64 n0]
      refine P1.number hf (by omega) n0 fun M2 P2 => ?_
      steps_mem [W P2, low64 n2]
      refine P2.number hf (by omega) n2 fun M3 P3 => ?_
      steps_mem [W P3, low64 n3]
      refine P3.number hf (by omega) n3 fun M4 P4 => ?_
      steps_mem [W P4, c261, cs, hz, code 268]
      refine made_enter P4.grown.free (by omega) (by decide) fun M5 g h5 => ?_
      have P5 := by first | exact head (b := true) P4 g h5 | exact head (b := false) P4 g h5
      have k := P5.held
      have G := P5.grown
      simp only [List.nil_append, List.cons_append, List.forall_mem_cons] at k
      obtain ⟨k1, k2, k3, k4, k5, -⟩ := k
      refine roundHead_then G.free (by omega) h5.str.1 k1 k2 k3 k4 k5 fun M7 f7 g7 h7 k7 => ?_
      have G7 := G.trans hf g7
    · steps_mem []
      exact hQ _ _ _ G7 (by omega) (by omega) k7
    · have P7 : Pieces m M7 f f7 [(_, _)] := ⟨G7, fun x hx => by obtain rfl := List.mem_singleton.1 hx; exact k7⟩
      have nt := t.toNat_lt
      steps_mem [W P7, low64 nt]
      refine P7.number hf (by omega) nt fun M8 P8 => ?_
      steps_mem [W P8, cs]
      have l5 := num_length t.toNat
      have l6 := num_length 0; have l7 := num_length 1
      have g7' := G7.le
      have P8' := P8.extend (a := p + 160) (k := 32) hf
      cases side <;> steps_mem [sideWord, code 268]
      all_goals
        refine made_enter P8'.grown.free (by omega) (by decide) fun M9 g9 h9 => ?_
        have P9 := P8'.next hf g9 h9
        have k := P9.held
        simp only [List.nil_append, List.cons_append, List.forall_mem_cons] at k
        obtain ⟨k1, k2, k3, -⟩ := k
        refine decided_then P9.grown.free (by simp only [List.length_append]; omega) k1 k2 k3 fun M f' g l k => ?_
        simp only [List.length_append] at l
        refine hQ _ _ _ (P9.grown.trans hf g) (by omega) (by omega) ?_
        simp only [List.append_assoc] at k
        exact k

/-- What `_dealValue` writes first: nine strings, joined. -/
theorem dealHead_then {a1 a2 a3 a4 a5 a6 a7 a8 a9 : List UInt8} {A1 A2 A3 A4 A5 A6 A7 A8 A9 : Nat} {w : U256} (hf : Free m f)
    (ht : f + (a1.length + a2.length + a3.length + a4.length + a5.length + a6.length + a7.length + a8.length + a9.length) + 128 < 2 ^ 64)
    (k1 : Held m f A1 a1) (k2 : Held m f A2 a2) (k3 : Held m f A3 a3) (k4 : Held m f A4 a4) (k5 : Held m f A5 a5) (k6 : Held m f A6 a6)
    (k7 : Held m f A7 a7) (k8 : Held m f A8 a8) (k9 : Held m f A9 a9)
    (hQ : ∀ M f', Grown m M f f' → f' ≤ f + (a1.length + a2.length + a3.length + a4.length + a5.length + a6.length + a7.length + a8.length + a9.length) + 63 →
      Held M f' f (a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ (a6 ++ (a7 ++ (a8 ++ a9)))))))) → Ends prog ctx t_41c0_c160 ⟨w :: p.toU256 :: f.toU256 :: ret :: s, M⟩ Q) :
    Ends prog ctx t_4125_c160 ⟨A9.toU256 :: A4.toU256 :: A5.toU256 :: A6.toU256 :: A7.toU256 :: A8.toU256 :: A3.toU256 :: A1.toU256 :: w ::
      p.toU256 :: A2.toU256 :: ret :: s, m⟩ Q := by
  have h1 := k1.high; have h2 := k2.high; have h3 := k3.high; have h4 := k4.high; have h5 := k5.high; have h6 := k6.high; have h7 := k7.high; have h8 := k8.high; have h9 := k9.high
  have l0 := hf.low
  obtain ⟨e1, e2⟩ := joined_length (f := f) (n := a1.length + a2.length + a3.length + a4.length + a5.length + a6.length + a7.length + a8.length + a9.length)
    (e := 32 + (f + a1.length + a2.length) + a3.length + a4.length + a5.length + a6.length + a7.length + a8.length + a9.length) (by omega) (by omega)
  have r1 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := room_enter (ctx := ctx) (m := M)
    (n := 32 + (a1.length + a2.length + a3.length + a4.length + a5.length + a6.length + a7.length + a8.length + a9.length)) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  steps_mem [hf.ptr, k1.str.1, k2.str.1, k3.str.1, k4.str.1, k5.str.1, k6.str.1, k7.str.1, k8.str.1, k9.str.1, wordAt_below, read_below, read_extend, e1, e2, r1,
    k1.read, k2.read, k3.read, k4.read, k5.read, k6.read, k7.read, k8.read, k9.read]
  generalize hM : Memory.write _ 64 _ = M
  obtain ⟨f', g, l, k⟩ := string_there (M := M) (n := a1.length + a2.length + a3.length + a4.length + a5.length + a6.length + a7.length + a8.length + a9.length)
    (xs := a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ (a6 ++ (a7 ++ (a8 ++ a9)))))))) hf (by omega) (by simp only [List.length_append, Nat.add_assoc])
    (by rw [← hM]; simp (disch := omega) only [wordAt_same])
    (by rw [← hM]; unwritten)
    (by
      rw [← hM]
      refine .append (b := f + a1.length + 32) ?_ (.append (b := 32 + (f + a1.length + a2.length)) ?_ (
        .append (b := 32 + (f + a1.length + a2.length) + a3.length) ?_ (
        .append (b := 32 + (f + a1.length + a2.length) + a3.length + a4.length) ?_ (
        .append (b := 32 + (f + a1.length + a2.length) + a3.length + a4.length + a5.length) ?_ (
        .append (b := 32 + (f + a1.length + a2.length) + a3.length + a4.length + a5.length + a6.length) ?_ (
        .append (b := 32 + (f + a1.length + a2.length) + a3.length + a4.length + a5.length + a6.length + a7.length) ?_ (
        .append (b := 32 + (f + a1.length + a2.length) + a3.length + a4.length + a5.length + a6.length + a7.length + a8.length) ?_ ?_ (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega) <;> still_laid)
    (by rw [← hM]; simp (disch := omega) only [wordAt_other, wordAt_same, Nat.add_assoc])
  have go := hQ M f' g l k
  revert go
  steps_mem []
  exact id

/-- **`_dealValue`**, after its flag, with the turn and the places written. -/
theorem dealParts_enter {d : Deal} {q₁ q₂ T f₀ A₂ A₃ : Nat} {m₀ : Memory} {b c : Nat} (hf : Free m₀ f₀) (ht : f₀ + 2 ^ 14 < 2 ^ 64)
    (P2 : Pieces m₀ m f₀ f [(T, Encodable.encode d.terms), (A₂, num d.opened.toNat), (A₃, num d.places.toNat)]) (hf₀ : f = f₀ + 128)
    (h : DealAt m₀ p q₁ q₂ (some d))
    (hp : 128 ≤ p) (hp' : p + 576 ≤ f₀) (h1 : 128 ≤ q₁) (h1' : q₁ + 192 ≤ f₀) (h2 : 128 ≤ q₂) (h2' : q₂ + 192 ≤ f₀) (hd : Deal.fieldsBounded d)
    (ht' : d.terms.text.size = 32) (hb : b.toU256.and c.toU256 = (flagWord d.accepted).toU256)
    (hQ : ∀ M f' v, Grown m₀ M f₀ f' → f' ≤ f₀ + 2 ^ 13 → f₀ ≤ v → Held M f' v (Encodable.encode d) → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter prog ctx 160 ⟨b.toU256 :: c.toU256 :: T.toU256 :: A₃.toU256 :: p.toU256 :: A₂.toU256 :: ret :: s, m⟩ Q := by
  subst hf₀
  have W {M : Memory} {f' : Nat} {ps : List (Nat × List UInt8)} (P : Pieces m₀ M f₀ f' ps) : M.wordAt (p + 384) = (offerWord d.byPayer).toU256 ∧
      M.wordAt (p + 416) = (offerWord d.byPayee).toU256 ∧ M.wordAt (p + 448) = d.offered.toNat.toU256 ∧ M.wordAt (p + 480) = q₁.toU256 ∧
      M.wordAt (p + 512) = q₂.toU256 ∧ M.wordAt (p + 544) = (d.appeal.elim 0 (·.2.toNat)).toU256 :=
    have h := h.own.same (P.same (by omega) (by rw [dealWords_length]; omega))
    ⟨h 12 (by simp [dealWords]), h 13 (by simp [dealWords]), h 14 (by simp [dealWords]), h 15 (by simp [dealWords]), h 16 (by simp [dealWords]),
      h 17 (by simp [dealWords])⟩
  obtain ⟨u1, hr1⟩ := h.first
  obtain ⟨u2, hr2⟩ := h.appeal
  have n1 := d.offered.toNat_lt
  have ob {o : Option LegalKernel.Amount} (ho : ∀ x ∈ o, x < sizeLimit) : offerWord o < 2 ^ 256 := by
    cases o with
    | none => exact Nat.two_pow_pos _
    | some x => exact Nat.lt_trans (Nat.succ_lt_succ (ho x rfl)) (by decide +kernel)
  have o1 := ob hd.2.1; have o2 := ob hd.2.2
  steps_mem [code 160, hb]
  refine made_enter P2.grown.free (by omega) (by cases d.accepted <;> decide) fun M3 g3 k3 => ?_
  have P3 := P2.next hf g3 k3
  steps_mem [W P3]
  refine P3.amount hf (by omega) o1 fun M4 P4 => ?_
  steps_mem [W P4]
  refine P4.amount hf (by omega) o2 fun M5 P5 => ?_
  steps_mem [W P5, low64' n1]
  refine P5.number hf (by omega) n1 fun M6 P6 => ?_
  steps_mem [W P6]
  have r1 : Row M6 q₁ (roundWords u1 d.first) := hr1.same (P6.same (by omega) (by rw [roundWords_length]; omega))
  refine roundValue_enter (f := f₀ + 128 + 64 + 96 + 96 + 64) P6.grown.free.extend.free (by omega) r1.extend h1 (by omega) fun M7 f7 v7 g7 l7 l7' k7 => ?_
  have P7 := (P6.extend hf).next hf g7 k7
  have g7 := g7.le
  steps_mem [W P7]
  have r2 : Row M7 q₂ (roundWords u2 (d.appeal.map (·.1))) := hr2.same (P7.same (by omega) (by rw [roundWords_length]; omega))
  refine roundValue_enter (f := f7) P7.grown.free.extend.free (by omega) r2.extend h2 (by omega) fun M8 f8 v8 g8 l8 l8' k8 => ?_
  have P8 := (P7.extend hf).next hf g8 k8
  have k := P8.held
  simp only [List.nil_append, List.cons_append, List.forall_mem_cons] at k
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, -⟩ := k
  have e0 := terms_length ht'
  have e1 := num_length (flagWord d.accepted); have e2 := amount_length (offerWord d.byPayer); have e3 := amount_length (offerWord d.byPayee)
  have e4 := num_length d.offered.toNat; have e5 := jury_length d.first; have e6 := jury_length (d.appeal.map (·.1))
  have e7 := num_length d.opened.toNat; have e8 := num_length d.places.toNat
  refine dealHead_then P8.grown.free (by omega) k1 k2 k3 k4 k5 k6 k7 k8 k9 fun M9 f9 g9 l9 k9 => ?_
  have G9 := P8.grown.trans hf g9
  have P9 : Pieces m₀ M9 f₀ f9 [(f8, _)] := ⟨G9, fun x hx => by obtain rfl := List.mem_singleton.1 hx; exact k9⟩
  have w9 : Row M9 q₂ (roundWords u2 (d.appeal.map (·.1))) := hr2.same (P9.same (by omega) (by rw [roundWords_length]; omega))
  have g8' := P8.grown.le
  have g9' := g9.le
  have Eq : Encodable.encode d = Encodable.encode d.terms ++ (num d.opened.toNat ++ (num d.places.toNat ++ (num (flagWord d.accepted) ++
      (encodeAmount (offerWord d.byPayer) ++ (encodeAmount (offerWord d.byPayee) ++ (num d.offered.toNat ++ (Encodable.encode d.first ++
        (Encodable.encode (d.appeal.map (·.1)) ++ d.appeal.elim [] fun x => Encodable.encode x.2)))))))) := by
    rw [← appeal_bytes]
    cases h : d.accepted <;> (show _ ++ (_ ++ (_ ++ (Encodable.encode d.accepted ++ _))) = _; rw [h]; rfl)
  rw [Eq] at hQ
  cases ha : d.appeal with
  | none =>
    rw [ha] at w9 hQ k9 W
    replace w9 : M9.wordAt q₂ = Nat.toU256 0 := w9 0 (by rw [roundWords_length]; omega)
    steps_mem [W P9, w9]
    have P8 := (P9.extend (a := p + 512) (k := 32) hf).extend (a := q₂) (k := 32) hf
    have k8 := P8.held (f8, _) (List.mem_singleton.2 rfl)
    refine hQ _ _ _ P8.grown (by omega) (by omega) ?_
    rw [ha] at k8
    simpa only [Option.elim, List.append_nil] using k8
  | some a =>
    rw [ha] at w9 hQ k9 W
    replace w9 : M9.wordAt q₂ = Nat.toU256 1 := w9 0 (by simp [roundWords])
    have na := a.2.toNat_lt
    have nl := num_length a.2.toNat
    simp only [Option.elim] at W
    steps_mem [W P9, w9, low64 na]
    refine ((P9.extend hf).extend hf).number hf (by omega) na fun M10 P10 => ?_
    have k := P10.held
    simp only [List.cons_append, List.nil_append, List.forall_mem_cons] at k
    obtain ⟨k1, k2, -⟩ := k
    steps_mem []
    refine two_text P10.grown.free (by simp only [List.length_append]; omega) k1 k2 fun M f' g l k => ?_
    simp only [List.length_append] at l
    steps_mem []
    refine hQ _ _ _ (P10.grown.trans hf g) (by omega) (by omega) ?_
    rw [ha] at k
    simp only [List.append_assoc] at k
    exact k

/-- **`_dealValue`**: the bytes at `T` begin with the terms, and are cut to them. -/
theorem dealValue_enter {d : Deal} {q₁ q₂ T : Nat} (hf : Free m f) (ht : f + 2 ^ 14 < 2 ^ 64) (h : DealAt m p q₁ q₂ (some d))
    (hp : 128 ≤ p) (hp' : p + 576 ≤ f) (h1 : 128 ≤ q₁) (h1' : q₁ + 192 ≤ f) (h2 : 128 ≤ q₂) (h2' : q₂ + 192 ≤ f) (hd : Deal.fieldsBounded d)
    (ht' : d.terms.text.size = 32) (hT : Held (m.write T (Nat.toU256 194).toBytes) f T (Encodable.encode d.terms)) (hT' : 128 ≤ T)
    (a1 : T + 32 ≤ p ∨ p + 576 ≤ T) (a2 : T + 32 ≤ q₁ ∨ q₁ + 192 ≤ T) (a3 : T + 32 ≤ q₂ ∨ q₂ + 192 ≤ T)
    (hQ : ∀ M f' v, Grown (m.write T (Nat.toU256 194).toBytes) M f f' → f' ≤ f + 2 ^ 13 → f ≤ v → Held M f' v (Encodable.encode d) →
      Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter prog ctx 249 ⟨p.toU256 :: T.toU256 :: ret :: s, m⟩ Q := by
  have hh := hT.high; have := hf.low
  have F : Free (m.write T (Nat.toU256 194).toBytes) f :=
    ⟨by rw [wordAt_other (by omega)]; exact hf.ptr, hf.low, hf.top, by rw [wordAt_other (by omega)]; exact hf.zero⟩
  have D : DealAt (m.write T (Nat.toU256 194).toBytes) p q₁ q₂ (some d) := h.same (.word a1.symm) (.word a2.symm) (.word a3.symm)
  have n1 := d.opened.toNat_lt; have n2 := d.places.toNat_lt
  have W {M : Memory} {f' : Nat} {ps : List (Nat × List UInt8)} (P : Pieces (m.write T (Nat.toU256 194).toBytes) M f f' ps) :
      M.wordAt (p + 288) = d.opened.toNat.toU256 ∧ M.wordAt (p + 320) = d.places.toNat.toU256 ∧ M.wordAt (p + 352) = (flagWord d.accepted).toU256 :=
    have h := D.own.same (P.same (by omega) (by rw [dealWords_length]; omega))
    ⟨h 9 (by simp [dealWords]), h 10 (by simp [dealWords]), h 11 (by simp [dealWords])⟩
  have P0 : Pieces (m.write T (Nat.toU256 194).toBytes) (m.write T (Nat.toU256 194).toBytes) f f [(T, Encodable.encode d.terms)] :=
    ⟨⟨F, Nat.le_refl _, .refl⟩, fun x hx => by obtain rfl := List.mem_singleton.1 hx; exact hT⟩
  steps_mem [code 249, W P0, low64 n1]
  refine P0.number F (by omega) n1 fun M1 P1 => ?_
  steps_mem [W P1, low64 n2]
  refine P1.number F (by omega) n2 fun M2 P2 => ?_
  have go {b c : Nat} (hb : b.toU256.and c.toU256 = (flagWord d.accepted).toU256) :=
    dealParts_enter (b := b) (c := c) (ctx := ctx) (Q := Q) (s := s) (ret := ret) F ht (P2.extend (a := p + 352) (k := 32) F) rfl D hp hp' h1 h1' h2 h2' hd ht' hb hQ
  have f0 : (Nat.toU256 (flagWord false)).eqCheck 0 = Nat.toU256 1 := by decide +kernel
  have f1 : (Nat.toU256 (flagWord true)).eqCheck 0 = Nat.toU256 0 := by decide +kernel
  have w := (W P2).2.2
  cases ha : d.accepted with
  | false =>
    rw [ha] at w go
    steps_mem [w, f0]
    exact go (b := 0) (c := 255) rfl
  | true =>
    rw [ha] at w go
    steps_mem [w, f1]
    replace go := go (b := 1) (c := 255) rfl
    rw [code 160] at go
    revert go
    steps_mem []
    exact id

end Knomosis.StepLaws
