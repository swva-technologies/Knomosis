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

/-- **`_poolValue`**. -/
theorem poolValue_enter {q : JuryPool} (hf : Free m f) (ht : f + 2 ^ 13 < 2 ^ 64) (h : Row m p (poolWords (some q))) (hp : 128 ≤ p) (hp' : p + 160 ≤ f)
    (hq : JuryPool.fieldsBounded q)
    (hQ : ∀ M f' v, Grown m M f f' → f' ≤ f + 2 ^ 11 → f ≤ v → Held M f' v (Encodable.encode q) → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter prog ctx 156 ⟨p.toU256 :: ret :: s, m⟩ Q := by
  have n1 := q.keeper.toNat_lt
  have n2 := q.places.toNat_lt
  have big {n : Nat} (h : n < 2 ^ 112) : n < 2 ^ 256 := by omega
  have w0 : m.wordAt p = q.keeper.toNat.toU256 := h 0 (by simp [poolWords])
  steps_mem [code 156, w0, low64 n1]
  refine (Pieces.start hf).number hf (by omega) n1 fun M1 P1 => ?_
  have w1 : M1.wordAt (p + 32) = q.places.toNat.toU256 := (h.same (P1.same (by omega) (by rw [poolWords_length]; omega))) 1 (by simp [poolWords])
  steps_mem [w1, low64 n2]
  refine P1.number hf (by omega) n2 fun M2 P2 => ?_
  have w2 : M2.wordAt (p + 64) = q.maxDeal.toU256 := (h.same (P2.same (by omega) (by rw [poolWords_length]; omega))) 2 (by simp [poolWords])
  steps_mem [w2]
  refine P2.amount hf (by omega) (big hq.1) fun M3 P3 => ?_
  have w3 : M3.wordAt (p + 96) = q.maxOpen.toU256 := (h.same (P3.same (by omega) (by rw [poolWords_length]; omega))) 3 (by simp [poolWords])
  steps_mem [w3]
  refine P3.amount hf (by omega) (big hq.2.1) fun M4 P4 => ?_
  have w4 : M4.wordAt (p + 128) = q.opened.toU256 := (h.same (P4.same (by omega) (by rw [poolWords_length]; omega))) 4 (by simp [poolWords])
  steps_mem [w4]
  refine P4.amount hf (by omega) (big hq.2.2) fun M5 P5 => ?_
  have k := P5.held
  simp only [List.nil_append, List.cons_append, List.forall_mem_cons] at k
  obtain ⟨k1, k2, k3, k4, k5, -⟩ := k
  have h1 := k1.high; have h2 := k2.high; have h3 := k3.high; have h4 := k4.high; have h5 := k5.high
  have lk := num_length q.keeper.toNat; have lp := num_length q.places.toNat
  have l1 := amount_length q.maxDeal; have l2 := amount_length q.maxOpen; have l3 := amount_length q.opened
  have F := P5.grown.free
  have l0 := F.low
  have E : Encodable.encode q = num q.keeper.toNat ++ (num q.places.toNat ++ (encodeAmount q.maxDeal ++ (encodeAmount q.maxOpen ++ encodeAmount q.opened))) := rfl
  rw [E] at hQ
  have G := P5.grown
  generalize hg : f + 64 + 64 + 96 + 96 + 96 = g at *
  generalize num q.keeper.toNat = a at *
  generalize num q.places.toNat = b at *
  generalize encodeAmount q.maxDeal = c at *
  generalize encodeAmount q.maxOpen = d at *
  generalize encodeAmount q.opened = e at *
  obtain ⟨e1, e2⟩ := joined_length (f := g) (n := a.length + b.length + c.length + d.length + e.length)
    (e := g + a.length + b.length + 32 + c.length + d.length + e.length) (by omega) (by omega)
  have r1 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := room_enter (ctx := ctx) (m := M)
    (n := 32 + (a.length + b.length + c.length + d.length + e.length)) (ret := r) (s := s') (Q := Q') (p := g) (by omega)
  steps_mem [F.ptr, k1.str.1, k2.str.1, k3.str.1, k4.str.1, k5.str.1, wordAt_below, read_below, read_extend, e1, e2, r1, k1.read, k2.read, k3.read, k4.read, k5.read]
  refine string_made (n := a.length + b.length + c.length + d.length + e.length) (xs := a ++ (b ++ (c ++ (d ++ e)))) F (by omega)
    (by simp only [List.length_append, Nat.add_assoc]) ?_ ?_ ?_ ?_ fun _ _ g' _ k => hQ _ _ _ (G.trans hf g') (by omega) (by omega) k
  · simp (disch := omega) only [wordAt_same]
  · unwritten
  · refine .append (b := g + a.length + 32) ?_ (.append (b := g + a.length + b.length + 32) ?_ (.append (b := g + a.length + b.length + 32 + c.length) ?_
      (.append (b := g + a.length + b.length + 32 + c.length + d.length) ?_ ?_ (by omega)) (by omega)) (by omega)) (by omega) <;> still_laid
  · simp (disch := omega) only [wordAt_other, wordAt_same, Nat.add_assoc]

/-- The head of an option. -/
def optionHead (b : Bool) : List UInt8 := cborHeadEncode 4 (flagWord b)

/-- Its length. -/
theorem optionHead_length (b : Bool) : (optionHead b).length = 9 := cborHeadEncode_length _ _

/-- An option is its head and what it holds. -/
theorem option_bytes {α : Type} [Encodable α] (x : Option α) : Encodable.encode x = optionHead x.isSome ++ x.elim [] Encodable.encode := by
  cases x with
  | none => exact (List.append_nil _).symm
  | some x => rfl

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

/-- **`_option`**. -/
theorem optionHead_enter {b : Bool} (hf : Free m f) (ht : f + 128 < 2 ^ 64)
    (hQ : ∀ M, Grown m M f (f + 64) → Held M (f + 64) f (optionHead b) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 242 ⟨(flagWord b).toU256 :: ret :: s, m⟩ Q := by
  have n9 (n : Nat) : (Nat.toU256 (num n).length).eqCheck 0 = 0 := by rw [num_length]; decide +kernel
  have hl := hf.low
  cases b
  · steps_mem [code 242, flagWord, code 261]
    refine made_enter hf (by omega) (by decide) fun M g h => ?_
    steps_mem [h.str.1, n9, lowByte_four]
    exact hQ _ (hf.grow (by omega) (by omega) ((wordAt_below (by omega)).trans g.free.ptr) (g.same.trans (.write (.inl (by omega))))) (Held.first (z := 4) (h.grown g.free.extend))
  · steps_mem [code 242, flagWord]
    refine made_enter hf (by omega) (by decide) fun M g h => ?_
    steps_mem [h.str.1, n9, lowByte_four]
    exact hQ _ (hf.grow (by omega) (by omega) ((wordAt_below (by omega)).trans g.free.ptr) (g.same.trans (.write (.inl (by omega))))) (Held.first (z := 4) (h.grown g.free.extend))

/-- **`bytes.concat` of three strings.** -/
theorem three_text {a b c : List UInt8} {A B C : Nat} (hf : Free m f) (ht : f + (a.length + b.length + c.length) + 128 < 2 ^ 64)
    (ha : Held m f A a) (hb : Held m f B b) (hc : Held m f C c)
    (hQ : ∀ M f', Grown m M f f' → f' ≤ f + (a.length + b.length + c.length) + 63 → Held M f' f (a ++ (b ++ c)) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 243 ⟨A.toU256 :: B.toU256 :: C.toU256 :: ret :: s, m⟩ Q := by
  have h1 := ha.high; have h2 := hb.high; have h3 := hc.high
  have l0 := hf.low
  obtain ⟨e1, e2⟩ := joined_length (f := f) (n := a.length + b.length + c.length) (e := f + a.length + b.length + 32 + c.length) (by omega) (by omega)
  have r1 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := room_enter (ctx := ctx) (m := M)
    (n := 32 + (a.length + b.length + c.length)) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  steps_mem [code 243, hf.ptr, ha.str.1, hb.str.1, hc.str.1, wordAt_below, read_below, read_extend, e1, e2, r1, ha.read, hb.read, hc.read]
  refine string_made (n := a.length + b.length + c.length) (xs := a ++ (b ++ c)) hf (by omega) (by simp only [List.length_append, Nat.add_assoc]) ?_ ?_ ?_ ?_ hQ
  · simp (disch := omega) only [wordAt_same]
  · unwritten
  · refine .append (b := f + a.length + 32) ?_ (.append (b := f + a.length + b.length + 32) ?_ ?_ (by omega)) (by omega) <;> still_laid
  · simp (disch := omega) only [wordAt_other, wordAt_same, Nat.add_assoc]

/-- **`bytes.concat` of two strings.** -/
theorem two_text {a b : List UInt8} {A B : Nat} (hf : Free m f) (ht : f + (a.length + b.length) + 128 < 2 ^ 64)
    (ha : Held m f A a) (hb : Held m f B b)
    (hQ : ∀ M f', Grown m M f f' → f' ≤ f + (a.length + b.length) + 63 → Held M f' f (a ++ b) → Q (.returned ⟨f.toU256 :: s, M⟩)) :
    Enter prog ctx 244 ⟨A.toU256 :: B.toU256 :: ret :: s, m⟩ Q := by
  have h1 := ha.high; have h2 := hb.high
  have l0 := hf.low
  obtain ⟨e1, e2⟩ := joined_length (f := f) (n := a.length + b.length) (e := f + a.length + b.length + 32) (by omega) (by omega)
  have r1 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := room_enter (ctx := ctx) (m := M)
    (n := 32 + (a.length + b.length)) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  steps_mem [code 244, hf.ptr, ha.str.1, hb.str.1, wordAt_below, read_below, read_extend, e1, e2, r1, ha.read, hb.read]
  refine string_made (n := a.length + b.length) (xs := a ++ b) hf (by omega) (by simp only [List.length_append]) ?_ ?_ ?_ ?_ hQ
  · simp (disch := omega) only [wordAt_same]
  · unwritten
  · refine .append (b := f + a.length + 32) ?_ ?_ (by omega) <;> still_laid
  · simp (disch := omega) only [wordAt_other, wordAt_same]

/-- One more head of an option. -/
theorem Pieces.option {M : Memory} {f' : Nat} {ps : List (Nat × List UInt8)} {b : Bool} (P : Pieces m M f f' ps) (hf : Free m f) (ht : f' + 128 < 2 ^ 64)
    (hQ : ∀ M', Pieces m M' f (f' + 64) (ps ++ [(f', optionHead b)]) → Q (.returned ⟨f'.toU256 :: s, M'⟩)) :
    Enter prog ctx 242 ⟨(flagWord b).toU256 :: ret :: s, M⟩ Q :=
  optionHead_enter P.grown.free ht fun _ g h => hQ _ (P.next hf g h)

/-- **`_placeValue`**, stored as the value of its cell. -/
theorem placeValue_enter {l : Place} {a : Nat} (hf : Free m f) (ht : f + 2 ^ 13 < 2 ^ 64) (h : Row m p (placeWords (some l))) (hp : 128 ≤ p) (hp' : p + 128 ≤ f)
    (ha : a + 32 < 2 ^ 64)
    (hQ : ∀ M f' v, Grown m M f f' → f' ≤ f + 2 ^ 11 → f ≤ v → Held M f' v (Encodable.encode l) →
      Q (.returned ⟨Nat.toU256 1 :: s, M.write a v.toU256.toBytes⟩)) :
    Enter prog ctx 62 ⟨p.toU256 :: a.toU256 :: ret :: s, m⟩ Q := by
  have n1 := l.actor.toNat_lt
  have n2 := l.since.toNat_lt
  have W {M : Memory} {f' : Nat} {ps : List (Nat × List UInt8)} (P : Pieces m M f f' ps) : M.wordAt p = l.actor.toNat.toU256 ∧
      M.wordAt (p + 32) = l.since.toNat.toU256 ∧ M.wordAt (p + 64) = (flagWord l.left.isSome).toU256 ∧ M.wordAt (p + 96) = (l.left.elim 0 (·.toNat)).toU256 :=
    have h := h.same (P.same (by omega) (by rw [placeWords_length]; omega))
    ⟨h 0 (by simp [placeWords]), h 1 (by simp [placeWords]), h 2 (by simp [placeWords]), h 3 (by simp [placeWords])⟩
  have fl : ((flagWord l.left.isSome).toU256.eqCheck 0).eqCheck 0 = (flagWord l.left.isSome).toU256 := by cases l.left.isSome <;> decide +kernel
  have P0 := Pieces.start hf
  steps_mem [code 62, W P0, low64 n1]
  refine P0.number hf (by omega) n1 fun M1 P1 => ?_
  steps_mem [W P1, low64 n2]
  refine P1.number hf (by omega) n2 fun M2 P2 => ?_
  steps_mem [W P2, fl]
  refine (P2.extend hf).option hf (by omega) fun M3 P3 => ?_
  have k := P3.held
  have G := P3.grown
  simp only [List.nil_append, List.cons_append, List.forall_mem_cons] at k
  obtain ⟨k1, k2, k3, -⟩ := k
  have l1 := num_length l.actor.toNat; have l2 := num_length l.since.toNat; have l3 := optionHead_length l.left.isSome
  steps_mem []
  refine three_text G.free (by omega) k1 k2 k3 fun M4 f4 g4 h4 k4 => ?_
  have G4 := G.trans hf g4
  have g4' := g4.le
  have P4 : Pieces m M4 f f4 [(_, _)] := ⟨G4, fun x hx => by obtain rfl := List.mem_singleton.1 hx; exact k4⟩
  have e : Encodable.encode l = num l.actor.toNat ++ (num l.since.toNat ++ Encodable.encode l.left) := rfl
  rw [e, option_bytes] at hQ
  cases hl : l.left with
  | none =>
    rw [hl] at hQ W k4
    have z : flagWord (Option.isSome (none : Option LegalKernel.Governance.Turn)) = 0 := rfl
    rw [z] at W
    steps_mem [W P4, code 245]
    have P5 := P4.extend (a := p + 64) (k := 32) hf
    have k5 := P5.held (_, _) (List.mem_singleton.2 rfl)
    exact hQ _ _ _ P5.grown (by omega) (by omega) (by rw [hl] at k5; simpa only [Option.elim, List.append_nil] using k5)
  | some t =>
    rw [hl] at hQ W k4
    have z : flagWord (Option.isSome (some t)) = 1 := rfl
    have n3 := t.toNat_lt
    rw [z] at W
    simp only [Option.elim] at W
    steps_mem [W P4, low64 n3]
    refine (P4.extend hf).number hf (by omega) n3 fun M5 P5 => ?_
    have k := P5.held
    have G5 := P5.grown
    simp only [List.nil_append, List.cons_append, List.forall_mem_cons] at k
    obtain ⟨k1, k2, -⟩ := k
    have l4 := num_length t.toNat
    steps_mem []
    refine two_text G5.free (by simp only [List.length_append]; omega) k1 k2 fun M6 f6 g6 h6 k6 => ?_
    simp only [List.length_append] at h6
    steps_mem []
    refine hQ _ _ _ (G5.trans hf g6) (by omega) (by omega) ?_
    rw [hl] at k6
    simp only [List.append_assoc] at k6
    exact k6

/-- The head of an option, made in place of a number's record. -/
theorem Pieces.head {M : Memory} {f' a k : Nat} {b : Bool} (P : Pieces m M f f' ([] ++ [(f, num (flagWord b))])) (hf : Free m f) :
    Pieces m ((M.extend a k).write (f + 32) [4]) f f' [(f, optionHead b)] := by
  have g := P.grown
  have h := P.held (f, num (flagWord b)) (by simp)
  have hl := hf.low
  refine ⟨hf.grow g.free.top g.le ((wordAt_below (by omega)).trans (g.free.extend.free.ptr)) (g.same.trans (Same.extend.trans (.write (.inl (by omega))))),
    fun x hx => ?_⟩
  obtain rfl := List.mem_singleton.1 hx
  exact Held.first (z := 4) (h.grown g.free.extend)

/-- What `_roundValue` writes first: six strings, joined. -/
theorem roundHead_then {a1 a2 a3 a4 a5 a6 : List UInt8} {A1 A2 A3 A4 A5 A6 : Nat} {x y w : U256} (hf : Free m f)
    (ht : f + (a1.length + a2.length + a3.length + a4.length + a5.length + a6.length) + 128 < 2 ^ 64)
    (k1 : Held m f A1 a1) (k2 : Held m f A2 a2) (k3 : Held m f A3 a3) (k4 : Held m f A4 a4) (k5 : Held m f A5 a5) (k6 : Held m f A6 a6)
    (hQ : ∀ M f', Grown m M f f' → f' ≤ f + (a1.length + a2.length + a3.length + a4.length + a5.length + a6.length) + 63 →
      Held M f' f (a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ a6))))) → Ends prog ctx t_50d0_c288 ⟨x :: y :: f.toU256 :: w :: ret :: s, M⟩ Q) :
    Ends prog ctx t_5060_c288 ⟨A6.toU256 :: A3.toU256 :: A4.toU256 :: A5.toU256 :: A2.toU256 :: A1.toU256 :: x :: y :: (A1 + 32).toU256 :: w :: ret :: s, m⟩ Q := by
  have h1 := k1.high; have h2 := k2.high; have h3 := k3.high; have h4 := k4.high; have h5 := k5.high; have h6 := k6.high
  have l0 := hf.low
  obtain ⟨e1, e2⟩ := joined_length (f := f) (n := a1.length + a2.length + a3.length + a4.length + a5.length + a6.length)
    (e := 32 + (f + a1.length + a2.length) + a3.length + a4.length + a5.length + a6.length) (by omega) (by omega)
  have r1 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := room_enter (ctx := ctx) (m := M)
    (n := 32 + (a1.length + a2.length + a3.length + a4.length + a5.length + a6.length)) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  steps_mem [hf.ptr, k1.str.1, k2.str.1, k3.str.1, k4.str.1, k5.str.1, k6.str.1, wordAt_below, read_below, read_extend, e1, e2, r1,
    k1.read, k2.read, k3.read, k4.read, k5.read, k6.read]
  generalize hM : Memory.write _ 64 _ = M
  obtain ⟨f', g, l, k⟩ := string_there (M := M) (n := a1.length + a2.length + a3.length + a4.length + a5.length + a6.length)
    (xs := a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ a6))))) hf (by omega) (by simp only [List.length_append, Nat.add_assoc])
    (by rw [← hM]; simp (disch := omega) only [wordAt_same])
    (by rw [← hM]; unwritten)
    (by
      rw [← hM]
      refine .append (b := f + a1.length + 32) ?_ (.append (b := 32 + (f + a1.length + a2.length)) ?_ (.append (b := 32 + (f + a1.length + a2.length) + a3.length) ?_
        (.append (b := 32 + (f + a1.length + a2.length) + a3.length + a4.length) ?_
          (.append (b := 32 + (f + a1.length + a2.length) + a3.length + a4.length + a5.length) ?_ ?_ (by omega)) (by omega)) (by omega)) (by omega)) (by omega) <;> still_laid)
    (by rw [← hM]; simp (disch := omega) only [wordAt_other, wordAt_same, Nat.add_assoc])
  have go := hQ M f' g l k
  revert go
  steps_mem []
  exact id

/-- **`_roundValue`**. -/
theorem roundValue_enter {r : Option JuryRound} (hf : Free m f) (ht : f + 2 ^ 13 < 2 ^ 64) {u : Nat} (h : Row m p (roundWords u r)) (hp : 128 ≤ p) (hp' : p + 224 ≤ f)
    (hQ : ∀ M f' v, Grown m M f f' → f' ≤ f + 2 ^ 11 → f ≤ v → Held M f' v (Encodable.encode r) → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter prog ctx 288 ⟨p.toU256 :: ret :: s, m⟩ Q := by
  cases r with
  | none =>
    have w0 : m.wordAt p = Nat.toU256 0 := h 0 (by rw [roundWords_length]; omega)
    have n9 : (Nat.toU256 (num 0).length).eqCheck 0 = 0 := by rw [num_length]; decide +kernel
    have hl := hf.low
    steps_mem [code 288, w0]
    refine (Pieces.start hf).number hf (by omega) (by decide) fun M1 P1 => ?_
    have k := (P1.held (f, num 0) (by simp))
    have g := P1.grown
    steps_mem [k.str.1, n9, lowByte_four]
    exact hQ _ (f + 64) _ (hf.grow (by omega) (by omega) ((wordAt_below (by omega)).trans g.free.ptr) (g.same.trans (.write (.inl (by omega)))))
      (by omega) (Nat.le_refl _) (Held.first (z := 4) (k.grown g.free.extend))
  | some r =>
    obtain ⟨start, places, x, y, dec⟩ := r
    have n0 := start.toNat_lt; have n1 := places.toNat_lt; have n2 := x.toNat_lt; have n3 := y.toNat_lt
    have W {M : Memory} {f' : Nat} {ps : List (Nat × List UInt8)} (P : Pieces m M f f' ps) : M.wordAt p = Nat.toU256 1 ∧
        M.wordAt (p + 32) = start.toNat.toU256 ∧ M.wordAt (p + 64) = places.toNat.toU256 ∧ M.wordAt (p + 96) = x.toNat.toU256 ∧
        M.wordAt (p + 128) = y.toNat.toU256 ∧ M.wordAt (p + 160) = (dec.elim u (·.1.toNat)).toU256 ∧ M.wordAt (p + 192) = (dec.elim 0 (sideWord ·.2)).toU256 :=
      have h := h.same (P.same (by omega) (by rw [roundWords_length]; omega))
      ⟨h 0 (by simp [roundWords]), h 1 (by simp [roundWords]), h 2 (by simp [roundWords]), h 3 (by simp [roundWords]), h 4 (by simp [roundWords]),
        h 5 (by simp [roundWords]), h 6 (by simp [roundWords])⟩
    have P0 := Pieces.start hf
    have c253 {v : Nat} (hv : v < 3) {ret : U256} {s : List U256} {m : Memory} {Q : Res → Prop} : Enter prog ctx 253 ⟨v.toU256 :: ret :: s, m⟩ Q ↔
        Q (.returned ⟨s, m⟩) := by
      have hg : ((Nat.toU256 3).gtCheck v.toU256).eqCheck 0 = 0 := by
        match v, hv with
        | 0, _ | 1, _ | 2, _ => decide +kernel
      steps_mem [code 253, hg]
    have n9 : (Nat.toU256 (num 1).length).eqCheck 0 = 0 := by rw [num_length]; decide +kernel
    have hc {a : Side} : sideWord a < 3 ∧ sideWord a ≠ 0 := by cases a <;> simp [sideWord]
    have hz {a : Side} : (sideWord a).toU256.eqCheck 0 = Nat.toU256 0 := by cases a <;> decide +kernel
    have cs {a : Side} {ret : U256} {s : List U256} {m : Memory} {Q : Res → Prop} : Enter prog ctx 253 ⟨(sideWord a).toU256 :: ret :: s, m⟩ Q ↔
        Q (.returned ⟨s, m⟩) := c253 hc.1
    rcases dec with _ | ⟨t, side⟩ <;> simp only [Option.elim] at W <;> steps_mem [code 288, W P0, c253, cs, hz]
    all_goals
      refine (P0.extend hf).number (v := 1) hf (by omega) (by decide) fun M1 P1 => ?_
      steps_mem [(P1.held (f, num 1) (by simp)).str.1, n9, lowByte_four]
      replace P1 := P1.head (b := true) hf (a := f) (k := 32)
      steps_mem [W P1, low64' n0]
      refine P1.number hf (by omega) n0 fun M2 P2 => ?_
      steps_mem [W P2, low64' n1]
      refine P2.number hf (by omega) n1 fun M3 P3 => ?_
      steps_mem [W P3, low64' n2]
      refine P3.number hf (by omega) n2 fun M4 P4 => ?_
      steps_mem [W P4, low64' n3]
      refine P4.number hf (by omega) n3 fun M5 P5 => ?_
      steps_mem [W P5, c253, cs, hz]
    · refine P5.option (b := false) hf (by omega) fun M6 P6 => ?_
      have k := P6.held
      have G := P6.grown
      simp only [List.nil_append, List.cons_append, List.forall_mem_cons] at k
      obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := k
      have l1 := optionHead_length true; have l2 := num_length start.toNat; have l3 := num_length places.toNat; have l4 := num_length x.toNat
      have l5 := num_length y.toNat; have l6 := optionHead_length false
      refine roundHead_then G.free (by omega) k1 k2 k3 k4 k5 k6 fun M7 f7 g7 h7 k7 => ?_
      have G7 := G.trans hf g7
      steps_mem []
      exact hQ _ _ _ G7 (by omega) (by omega) k7
    · refine P5.option (b := true) hf (by omega) fun M6 P6 => ?_
      have k := P6.held
      have G := P6.grown
      simp only [List.nil_append, List.cons_append, List.forall_mem_cons] at k
      obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := k
      have l1 := optionHead_length true; have l2 := num_length start.toNat; have l3 := num_length places.toNat; have l4 := num_length x.toNat
      have l5 := num_length y.toNat; have l6 := optionHead_length true
      refine roundHead_then G.free (by omega) k1 k2 k3 k4 k5 k6 fun M7 f7 g7 h7 k7 => ?_
      have G7 := G.trans hf g7
      have P7 : Pieces m M7 f f7 [(_, _)] := ⟨G7, fun x hx => by obtain rfl := List.mem_singleton.1 hx; exact k7⟩
      have nt := t.toNat_lt
      steps_mem [W P7, low64 nt]
      refine P7.number hf (by omega) nt fun M8 P8 => ?_
      steps_mem [W P8, cs]
      have fin {n : Nat} (hn : num n = Encodable.encode side) : ∀ M', Pieces m M' f (f7 + 64 + 64) ([(f + 64 + 64 + 64 + 64 + 64 + 64, optionHead true ++ (num start.toNat ++ (num places.toNat ++ (num x.toNat ++ (num y.toNat ++ optionHead true)))))] ++ [(f7, num t.toNat)] ++ [(f7 + 64, num n)]) →
          Enter prog ctx 243 ⟨(f + 64 + 64 + 64 + 64 + 64 + 64).toU256 :: f7.toU256 :: (f7 + 64).toU256 :: Nat.toU256 2056 :: ret :: s, M'⟩
            (Then prog ctx t_0808_c288 Q) := fun M9 P9 => by
        have k := P9.held
        simp only [List.cons_append, List.nil_append, List.forall_mem_cons] at k
        obtain ⟨k1, k2, k3, -⟩ := k
        have g0 := G7.le
        have l7 := num_length t.toNat; have l8 := num_length n
        refine three_text P9.grown.free (by simp only [List.length_append]; omega) k1 k2 k3 fun M f' g l k => ?_
        simp only [List.length_append] at l
        steps_mem []
        refine hQ _ _ _ (P9.grown.trans hf g) (by omega) (by omega) ?_
        rw [hn] at k
        simp only [List.append_assoc] at k
        exact k
      cases side
      · steps_mem [sideWord, code 261]
        refine P8.number hf (by omega) (by decide) fun M9 P9 => ?_
        steps_mem []
        exact fin rfl M9 P9
      · steps_mem [sideWord]
        refine P8.number (v := 1) hf (by omega) (by decide) fun M9 P9 => ?_
        steps_mem []
        exact fin rfl M9 P9

/-- What `_dealValue` writes first: seven strings, joined. -/
theorem dealHead_then {a1 a2 a3 a4 a5 a6 a7 : List UInt8} {A1 A2 A3 A4 A5 A6 A7 : Nat} {w : U256} (hf : Free m f)
    (ht : f + (a1.length + a2.length + a3.length + a4.length + a5.length + a6.length + a7.length) + 128 < 2 ^ 64)
    (k1 : Held m f A1 a1) (k2 : Held m f A2 a2) (k3 : Held m f A3 a3) (k4 : Held m f A4 a4) (k5 : Held m f A5 a5) (k6 : Held m f A6 a6)
    (k7 : Held m f A7 a7)
    (hQ : ∀ M f', Grown m M f f' → f' ≤ f + (a1.length + a2.length + a3.length + a4.length + a5.length + a6.length + a7.length) + 63 →
      Held M f' f (a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ (a6 ++ a7)))))) → Ends prog ctx t_4395_c163 ⟨w :: p.toU256 :: f.toU256 :: ret :: s, M⟩ Q) :
    Ends prog ctx t_4314_c163 ⟨A7.toU256 :: A4.toU256 :: A5.toU256 :: A6.toU256 :: A3.toU256 :: A1.toU256 :: w :: p.toU256 :: A2.toU256 :: ret :: s, m⟩ Q := by
  have h1 := k1.high; have h2 := k2.high; have h3 := k3.high; have h4 := k4.high; have h5 := k5.high; have h6 := k6.high; have h7 := k7.high
  have l0 := hf.low
  obtain ⟨e1, e2⟩ := joined_length (f := f) (n := a1.length + a2.length + a3.length + a4.length + a5.length + a6.length + a7.length)
    (e := 32 + (f + a1.length + a2.length) + a3.length + a4.length + a5.length + a6.length + a7.length) (by omega) (by omega)
  have r1 {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := room_enter (ctx := ctx) (m := M)
    (n := 32 + (a1.length + a2.length + a3.length + a4.length + a5.length + a6.length + a7.length)) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  steps_mem [hf.ptr, k1.str.1, k2.str.1, k3.str.1, k4.str.1, k5.str.1, k6.str.1, k7.str.1, wordAt_below, read_below, read_extend, e1, e2, r1,
    k1.read, k2.read, k3.read, k4.read, k5.read, k6.read, k7.read]
  generalize hM : Memory.write _ 64 _ = M
  obtain ⟨f', g, l, k⟩ := string_there (M := M) (n := a1.length + a2.length + a3.length + a4.length + a5.length + a6.length + a7.length)
    (xs := a1 ++ (a2 ++ (a3 ++ (a4 ++ (a5 ++ (a6 ++ a7)))))) hf (by omega) (by simp only [List.length_append, Nat.add_assoc])
    (by rw [← hM]; simp (disch := omega) only [wordAt_same])
    (by rw [← hM]; unwritten)
    (by
      rw [← hM]
      refine .append (b := f + a1.length + 32) ?_ (.append (b := 32 + (f + a1.length + a2.length)) ?_ (.append (b := 32 + (f + a1.length + a2.length) + a3.length) ?_
        (.append (b := 32 + (f + a1.length + a2.length) + a3.length + a4.length) ?_
          (.append (b := 32 + (f + a1.length + a2.length) + a3.length + a4.length + a5.length) ?_
            (.append (b := 32 + (f + a1.length + a2.length) + a3.length + a4.length + a5.length + a6.length) ?_ ?_ (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega) <;> still_laid)
    (by rw [← hM]; simp (disch := omega) only [wordAt_other, wordAt_same, Nat.add_assoc])
  have go := hQ M f' g l k
  revert go
  steps_mem []
  exact id

/-- **`_dealValue`**, after its flag. -/
theorem dealParts_enter {d : Deal} {q₁ q₂ T : Nat} {b c : Nat} (hf : Free m f) (ht : f + 2 ^ 14 < 2 ^ 64) (h : DealAt m p q₁ q₂ (some d))
    (hp : 128 ≤ p) (hp' : p + 512 ≤ f) (h1 : 128 ≤ q₁) (h1' : q₁ + 224 ≤ f) (h2 : 128 ≤ q₂) (h2' : q₂ + 224 ≤ f) (hd : Deal.fieldsBounded d)
    (ht' : d.terms.text.size = 32) (hT : Held m f T (Encodable.encode d.terms)) (hb : b.toU256.and c.toU256 = (flagWord d.accepted).toU256)
    (hQ : ∀ M f' v, Grown m M f f' → f' ≤ f + 2 ^ 13 → f ≤ v → Held M f' v (Encodable.encode d) → Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter prog ctx 163 ⟨b.toU256 :: c.toU256 :: p.toU256 :: T.toU256 :: ret :: s, m⟩ Q := by
  have W {M : Memory} {f' : Nat} {ps : List (Nat × List UInt8)} (P : Pieces m M f f' ps) : M.wordAt (p + 320) = (offerWord d.byPayer).toU256 ∧
      M.wordAt (p + 352) = (offerWord d.byPayee).toU256 ∧ M.wordAt (p + 384) = d.offered.toNat.toU256 ∧ M.wordAt (p + 416) = q₁.toU256 ∧
      M.wordAt (p + 448) = q₂.toU256 ∧ M.wordAt (p + 480) = (d.appeal.elim 0 (·.2.toNat)).toU256 :=
    have h := h.own.same (P.same (by omega) (by rw [dealWords_length]; omega))
    ⟨h 10 (by simp [dealWords]), h 11 (by simp [dealWords]), h 12 (by simp [dealWords]), h 13 (by simp [dealWords]), h 14 (by simp [dealWords]), h 15 (by simp [dealWords])⟩
  obtain ⟨u1, hr1⟩ := h.first
  obtain ⟨u2, hr2⟩ := h.appeal
  have P0 : Pieces m m f f [(T, _)] := ⟨⟨hf, Nat.le_refl _, .refl⟩, fun x hx => by obtain rfl := List.mem_singleton.1 hx; exact hT⟩
  have n1 := d.offered.toNat_lt
  have ob {o : Option LegalKernel.Amount} (ho : ∀ x ∈ o, x < sizeLimit) : offerWord o < 2 ^ 256 := by
    cases o with
    | none => exact Nat.two_pow_pos _
    | some x => exact Nat.lt_trans (Nat.succ_lt_succ (ho x rfl)) (by decide +kernel)
  have o1 := ob hd.2.1; have o2 := ob hd.2.2
  steps_mem [code 163, hb]
  refine made_enter hf (by omega) (by cases d.accepted <;> decide) fun M1 g1 k1 => ?_
  have P1 := P0.next hf g1 k1
  steps_mem [W P1]
  refine P1.amount hf (by omega) o1 fun M2 P2 => ?_
  steps_mem [W P2]
  refine P2.amount hf (by omega) o2 fun M3 P3 => ?_
  steps_mem [W P3, low64' n1]
  refine P3.number hf (by omega) n1 fun M4 P4 => ?_
  steps_mem [W P4]
  have r1 : Row M4 q₁ (roundWords u1 d.first) := hr1.same (P4.same (by omega) (by rw [roundWords_length]; omega))
  refine roundValue_enter (f := f + 64 + 96 + 96 + 64) P4.grown.free.extend.free (by omega) r1.extend h1 (by omega) fun M5 f5 v5 g5 l5 l5' k5 => ?_
  have P5 := (P4.extend hf).next hf g5 k5
  have g5 := g5.le
  steps_mem [W P5]
  have r2 : Row M5 q₂ (roundWords u2 (d.appeal.map (·.1))) := hr2.same (P5.same (by omega) (by rw [roundWords_length]; omega))
  refine roundValue_enter (f := f5) P5.grown.free.extend.free (by omega) r2.extend h2 (by omega) fun M6 f6 v6 g6 l6 l6' k6 => ?_
  have P6 := (P5.extend hf).next hf g6 k6
  have k := P6.held
  simp only [List.nil_append, List.cons_append, List.forall_mem_cons] at k
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, -⟩ := k
  have e0 := terms_length ht'
  have e1 := num_length (flagWord d.accepted); have e2 := amount_length (offerWord d.byPayer); have e3 := amount_length (offerWord d.byPayee)
  have e4 := num_length d.offered.toNat; have e5 := jury_length d.first; have e6 := jury_length (d.appeal.map (·.1))
  refine dealHead_then P6.grown.free (by omega) k1 k2 k3 k4 k5 k6 k7 fun M7 f7 g7 l7 k7 => ?_
  have G7 := P6.grown.trans hf g7
  have P7 : Pieces m M7 f f7 [(f6, _)] := ⟨G7, fun x hx => by obtain rfl := List.mem_singleton.1 hx; exact k7⟩
  have w7 : Row M7 q₂ (roundWords u2 (d.appeal.map (·.1))) := hr2.same (P7.same (by omega) (by rw [roundWords_length]; omega))
  have g6' := P6.grown.le
  have g7' := g7.le
  have Eq : Encodable.encode d = Encodable.encode d.terms ++ (num (flagWord d.accepted) ++ (encodeAmount (offerWord d.byPayer) ++
      (encodeAmount (offerWord d.byPayee) ++ (num d.offered.toNat ++ (Encodable.encode d.first ++ (Encodable.encode (d.appeal.map (·.1)) ++
        d.appeal.elim [] fun x => Encodable.encode x.2)))))) := by
    rw [← appeal_bytes]
    cases h : d.accepted <;> (show _ ++ (Encodable.encode d.accepted ++ _) = _; rw [h]; rfl)
  rw [Eq] at hQ
  cases ha : d.appeal with
  | none =>
    rw [ha] at w7 hQ k7 W
    replace w7 : M7.wordAt q₂ = Nat.toU256 0 := w7 0 (by rw [roundWords_length]; omega)
    steps_mem [W P7, w7]
    have P8 := (P7.extend (a := p + 448) (k := 32) hf).extend (a := q₂) (k := 32) hf
    have k8 := P8.held (f6, _) (List.mem_singleton.2 rfl)
    refine hQ _ _ _ P8.grown (by omega) (by omega) ?_
    rw [ha] at k8
    simpa only [Option.elim, List.append_nil] using k8
  | some a =>
    rw [ha] at w7 hQ k7 W
    replace w7 : M7.wordAt q₂ = Nat.toU256 1 := w7 0 (by simp [roundWords])
    have na := a.2.toNat_lt
    have nl := num_length a.2.toNat
    simp only [Option.elim] at W
    steps_mem [W P7, w7, low64 na]
    refine ((P7.extend hf).extend hf).number hf (by omega) na fun M8 P8 => ?_
    have k := P8.held
    simp only [List.cons_append, List.nil_append, List.forall_mem_cons] at k
    obtain ⟨k1, k2, -⟩ := k
    steps_mem []
    refine two_text P8.grown.free (by simp only [List.length_append]; omega) k1 k2 fun M f' g l k => ?_
    simp only [List.length_append] at l
    steps_mem []
    refine hQ _ _ _ (P8.grown.trans hf g) (by omega) (by omega) ?_
    rw [ha] at k
    simp only [List.append_assoc] at k
    exact k

/-- **`_dealValue`**: the bytes at `T` begin with the terms, and are cut to them. -/
theorem dealValue_enter {d : Deal} {q₁ q₂ T : Nat} (hf : Free m f) (ht : f + 2 ^ 14 < 2 ^ 64) (h : DealAt m p q₁ q₂ (some d))
    (hp : 128 ≤ p) (hp' : p + 512 ≤ f) (h1 : 128 ≤ q₁) (h1' : q₁ + 224 ≤ f) (h2 : 128 ≤ q₂) (h2' : q₂ + 224 ≤ f) (hd : Deal.fieldsBounded d)
    (ht' : d.terms.text.size = 32) (hT : Held (m.write T (Nat.toU256 194).toBytes) f T (Encodable.encode d.terms)) (hT' : 128 ≤ T)
    (a1 : T + 32 ≤ p ∨ p + 512 ≤ T) (a2 : T + 32 ≤ q₁ ∨ q₁ + 224 ≤ T) (a3 : T + 32 ≤ q₂ ∨ q₂ + 224 ≤ T)
    (hQ : ∀ M f' v, Grown (m.write T (Nat.toU256 194).toBytes) M f f' → f' ≤ f + 2 ^ 13 → f ≤ v → Held M f' v (Encodable.encode d) →
      Q (.returned ⟨v.toU256 :: s, M⟩)) :
    Enter prog ctx 260 ⟨p.toU256 :: T.toU256 :: ret :: s, m⟩ Q := by
  have hh := hT.high; have := hf.low
  have F : Free (m.write T (Nat.toU256 194).toBytes) f :=
    ⟨by rw [wordAt_other (by omega)]; exact hf.ptr, hf.low, hf.top, by rw [wordAt_other (by omega)]; exact hf.zero⟩
  have G := F.extend (a := p + 288) (n := 32)
  have go {b c : Nat} (hb : b.toU256.and c.toU256 = (flagWord d.accepted).toU256) :=
    dealParts_enter (b := b) (c := c) (ctx := ctx) (Q := Q) (s := s) (ret := ret) G.free ht
      ((h.same (.word a1.symm) (.word a2.symm) (.word a3.symm)).same .extend .extend .extend) hp hp' h1 h1' h2 h2' hd ht' (hT.grown G) hb
      fun M f' v g => hQ M f' v (G.trans F g)
  have w9 : m.wordAt (p + 288) = (flagWord d.accepted).toU256 := h.own 9 (by simp [dealWords])
  have w9' : (m.write T (Nat.toU256 194).toBytes).wordAt (p + 288) = (flagWord d.accepted).toU256 := by rw [wordAt_other (by omega), w9]
  have f0 : (Nat.toU256 (flagWord false)).eqCheck 0 = Nat.toU256 1 := by decide +kernel
  have f1 : (Nat.toU256 (flagWord true)).eqCheck 0 = Nat.toU256 0 := by decide +kernel
  cases ha : d.accepted with
  | false =>
    rw [ha] at w9' go
    steps_mem [code 260, w9', f0]
    exact go (b := 0) (c := 255) rfl
  | true =>
    rw [ha] at w9' go
    steps_mem [code 260, w9', f1]
    replace go := go (b := 1) (c := 255) rfl
    rw [code 163] at go
    revert go
    steps_mem []
    exact id

end Knomosis.StepLaws
