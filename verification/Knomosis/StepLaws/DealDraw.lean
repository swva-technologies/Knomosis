-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealBallot

/-!
Knomosis.StepLaws.DealDraw: whether a seat was drawn, and for whom (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.Deals LegalKernel.Governance LegalKernel.Authority
open LegalKernel.Swaps (sizeLimit)
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret D : U256} {xs : List UInt8} {C O : Nat} {now : Turn} {on : Bool} {p u : Nat} {j : JuryRound}

set_option quotPrecheck false in
/-- What the stages keep below what they look at. -/
local notation "rest" => (xs.length.toU256 :: D :: now.toNat.toU256 :: p.toU256 :: (O + 128).toU256 :: (jurySize on).toU256 :: C.toU256 :: ret :: s)

gather_on 8 254 gather254
gather_of 8 321 gather321
gather_of 8 322 gather322

/-- **Once something is refused**, nothing else is looked at. -/
theorem refused_draw {a b e x y z w t : U256} : ∀ k ∈ [84, 85, 86],
    (Enter prog ctx k ⟨a :: Nat.toU256 1 :: b :: e :: x :: y :: z :: w :: t :: ret :: s, m⟩ Q ↔ Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  obtain rfl | rfl | rfl := hk
  all_goals steps_mem [code 84, code 85, code 86, code 87, code 88, code 14]

/-- **One more thing that must hold.** -/
theorem draw_holds {q : Prop} [Decidable q] {a b e x y z w t : U256} (k : Nat) (hk : k ∈ [84, 85, 86])
    (yes : q → Enter prog ctx k ⟨a :: Nat.toU256 0 :: b :: e :: x :: y :: z :: w :: t :: ret :: s, m⟩ Q)
    (no : ¬ q → Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) :
    Enter prog ctx k ⟨a :: StepVMRoot.yes (¬ q) :: b :: e :: x :: y :: z :: w :: t :: ret :: s, m⟩ Q := by
  by_cases h : q
  · simpa only [StepVMRoot.yes, h, not_true_eq_false, ite_false] using yes h
  · simpa only [StepVMRoot.yes, h, not_false_eq_true, ite_true] using (refused_draw k hk).2 (no h)

/-- A product that the compiler checks. -/
theorem times_ok {x : Nat} (h0 : 0 < x) (h : x < 2 ^ 128) :
    ((x.toU256.eqCheck 0).or ((Nat.toU256 60).eqCheck (x.toU256 * Nat.toU256 60 / x.toU256))).eqCheck 0 = 0 := by
  rw [Nat.toU256_mul_toU256, word_div (by omega) (by omega) (by omega), Nat.mul_div_cancel_left _ h0, zero_test (by omega),
    yes_iff (iff_false_intro (Nat.ne_of_gt h0))]
  decide +kernel

/-- **The period** is the one that draws this round. -/
theorem period_stage {period : Nat} (hp : p + 224 < 2 ^ 64) (R : Row m p (roundWords u (some j))) (hx : BytesIn ctx D xs) (hn : Tagged xs 54 0 8 period)
    (yes : period = j.drawPeriod → ∀ M, Looked m M → Enter prog ctx 84 ⟨(j.drawPeriod * 60).toU256 :: StepVMRoot.yes (¬ j.drawPeriod * 60 ≤ now.toNat) :: rest, M⟩ Q)
    (no : ¬ period = j.drawPeriod → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 83 ⟨(jurySize on).toU256 :: Nat.toU256 255 :: D :: now.toNat.toU256 :: p.toU256 :: (O + 128).toU256 :: xs.length.toU256 :: C.toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_272e_c83 q Q ↔ Enter prog ctx 254 q Q := (code 254).symm
  have R := round_words R
  have l1 := j.start.toNat_lt; have l2 := now.toNat_lt
  have hs := hx.short; have hh := hx.high
  obtain ⟨p1, p2, p3, g1, g2, g3⟩ := field_at hx hn (by decide)
  have hg := hn.gather hx (by decide)
  have g4 : (Nat.toU256 8).ltCheck (Nat.toU256 8) = 0 := by decide +kernel
  have g5 : (UInt8.toNat 0).toU256 = 0 := rfl
  have l3 : period < 2 ^ 64 := hn.1
  rw [g5] at g1
  have e : j.drawPeriod = j.start.toNat / 60 + 2 := rfl
  have w1 : j.start.toNat.toU256 / Nat.toU256 60 = (j.start.toNat / 60).toU256 := word_div (by omega) (by decide) (by decide)
  have e1 : (jurySize on).toU256.and (Nat.toU256 255) = (jurySize on).toU256 := by cases on <;> decide +kernel
  have n1 : (j.start.toNat / 60 + 2 < j.start.toNat / 60) = False := eq_false (by omega)
  have n2 := times_ok (x := j.start.toNat / 60 + 2) (by omega) (by omega)
  have n3 : (j.start.toNat / 60 + 2).toU256 * Nat.toU256 60 = ((j.start.toNat / 60 + 2) * 60).toU256 := Nat.toU256_mul_toU256 ..
  steps_mem [code 83, at_loop, R, w1, low64 l1, p1, p2, p3, g1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, g2, g3, n1, n2, e1, not_false_eq_true]
  refine (gather254 7 1 rfl).2 ?_
  rw [hg, n3, ← e]
  rw [← e] at n1
  have l4 : j.drawPeriod * 60 < 2 ^ 256 := by omega
  by_cases h : period = j.drawPeriod
  · steps_mem [code 254, g4, low64 l3, low64 l2, yes_eq, yes_gt, eq_true h, yes_eq_zero, not_true_eq_false]
    rw [yes_congr Nat.not_le.symm]
    exact yes h _ (by only_read)
  · steps_mem [code 254, g4, low64 l3, low64 l2, yes_eq, yes_gt, yes_not, h, yes_eq_zero, not_false_eq_true, not_true_eq_false, code 14]
    exact no h _ (by only_read)

/-- **Its turn** has come. -/
theorem place_word (hp : p + 224 < 2 ^ 64) (R : Row m p (roundWords u (some j))) {a : U256} 
    (yes : j.places ≠ 0 → ∀ M, Looked m M → Enter prog ctx 85 ⟨a :: Nat.toU256 0 :: rest, M⟩ Q)
    (no : ¬ j.places ≠ 0 → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 84 ⟨a :: Nat.toU256 0 :: rest, m⟩ Q := by
  have R := round_words R
  have l1 := j.places.toNat_lt
  steps_mem [code 84, R, low64' l1, zero_test]
  rw [yes_congr (q := ¬ j.places ≠ 0) ((show j.places.toNat = 0 ↔ j.places = 0 from UInt64.toNat_inj (b := 0)).trans not_not.symm)]
  exact draw_holds _ (by decide) (fun h => yes h _ (by only_read)) fun h => no h _ (by only_read)

/-- **`_num` at 36**. -/
theorem num36_enter {n : Nat} (hx : BytesIn ctx D xs) (hn : Tagged xs 36 0 8 n) (hQ : Q (.returned ⟨Nat.toU256 45 :: n.toU256 :: s, m⟩)) :
    Enter prog ctx 255 ⟨D :: xs.length.toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_4778_c255 q Q ↔ Enter prog ctx 321 q Q := (code 321).symm
  have hs := hx.short; have hh := hx.high
  obtain ⟨p1, p2, p3, g1, g2, g3⟩ := field_at hx hn (by decide)
  have hg := hn.gather hx (by decide)
  have g4 : (Nat.toU256 8).ltCheck (Nat.toU256 8) = 0 := by decide +kernel
  have g5 : (UInt8.toNat 0).toU256 = 0 := rfl
  have l3 : n < 2 ^ 64 := hn.1
  rw [g5] at g1
  steps_mem [code 255, at_loop, p1, p2, p3, g1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, g2, g3, not_false_eq_true]
  refine (gather321 7 1 rfl).2 ?_
  rw [hg]
  steps_mem [code 321, g4, low64 l3]
  exact hQ

/-- **`_num` at 45**. -/
theorem num45_enter {n : Nat} (hx : BytesIn ctx D xs) (hn : Tagged xs 45 0 8 n) (hQ : Q (.returned ⟨Nat.toU256 54 :: n.toU256 :: s, m⟩)) :
    Enter prog ctx 258 ⟨D :: xs.length.toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_47d8_c258 q Q ↔ Enter prog ctx 322 q Q := (code 322).symm
  have hs := hx.short; have hh := hx.high
  obtain ⟨p1, p2, p3, g1, g2, g3⟩ := field_at hx hn (by decide)
  have hg := hn.gather hx (by decide)
  have g4 : (Nat.toU256 8).ltCheck (Nat.toU256 8) = 0 := by decide +kernel
  have g5 : (UInt8.toNat 0).toU256 = 0 := rfl
  have l3 : n < 2 ^ 64 := hn.1
  rw [g5] at g1
  steps_mem [code 258, at_loop, p1, p2, p3, g1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, g2, g3, not_false_eq_true]
  refine (gather322 7 1 rfl).2 ?_
  rw [hg]
  steps_mem [code 322, g4, low64 l3]
  exact hQ

/-- **The seat** is open. -/
theorem seat_stage {seat : Nat} (hx : BytesIn ctx D xs) (hn : Tagged xs 36 0 8 seat) (ht : j.drawPeriod * 60 ≤ now.toNat)
    (yes : seat < j.seats on now → Enter prog ctx 86 ⟨Nat.toU256 0 :: Nat.toU256 0 :: rest, m⟩ Q)
    (no : ¬ seat < j.seats on now → Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) :
    Enter prog ctx 85 ⟨(j.drawPeriod * 60).toU256 :: Nat.toU256 0 :: rest, m⟩ Q := by
  have l2 := now.toNat_lt
  have l3 := hn.1
  have sz : jurySize on < 8 := by cases on <;> decide
  have e : j.seats on now = jurySize on * (1 + (now.toNat - j.drawPeriod * 60) / 240) := rfl
  have l4 : (now.toNat - j.drawPeriod * 60) / 240 < 2 ^ 64 := by omega
  have l5 : jurySize on * (1 + (now.toNat - j.drawPeriod * 60) / 240) < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le sz (Nat.le_refl _) (by omega)) (by omega)
  have w1 : (now.toNat - j.drawPeriod * 60).toU256 / Nat.toU256 240 = ((now.toNat - j.drawPeriod * 60) / 240).toU256 := word_div (by omega) (by decide) (by decide)
  have n1 : (1 + (now.toNat - j.drawPeriod * 60) / 240 < 1) = False := eq_false (by omega)
  rw [e] at yes no
  steps_mem [code 85]
  refine num36_enter hx hn ?_
  steps_mem [low64 l2, minus_enter (Nat.lt_trans l2 (by decide)) ht, w1, yes_gt, yes_eq_zero, n1, not_false_eq_true]
  refine (mul_enter l5 (by omega)).2 ?_
  steps_mem [low64 l3, yes_lt, yes_not]
  exact draw_holds _ (by decide) yes no

/-- **`_cast`**. -/
theorem cast_enter (hp : p + 224 < 2 ^ 64) (R : Row m p (roundWords u (some j))) (hQ : ∀ M, Looked m M → Q (.returned ⟨j.cast.toU256 :: s, M⟩)) :
    Enter prog ctx 257 ⟨p.toU256 :: ret :: s, m⟩ Q := by
  have R := round_words R
  have l1 := j.forPayer.toNat_lt; have l2 := j.forPayee.toNat_lt
  steps_mem [code 257, R, low64 l1, low64 l2, low64' l1, low64' l2]
  refine (sum_enter (x := j.forPayer.toNat) (y := j.forPayee.toNat) (by omega)).2 ?_
  steps_mem []
  exact hQ _ (by only_read)

/-- **The round** still takes votes. -/
theorem cast_stage {a : U256} (hp : p + 224 < 2 ^ 64) (R : Row m p (roundWords u (some j)))
    (yes : j.cast < jurySize on → ∀ M, Looked m M → Enter prog ctx 87 ⟨Nat.toU256 0 :: rest, M⟩ Q)
    (no : ¬ j.cast < jurySize on → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 86 ⟨a :: Nat.toU256 0 :: rest, m⟩ Q := by
  have l1 := j.forPayer.toNat_lt; have l2 := j.forPayee.toNat_lt
  have l3 : j.cast < 2 ^ 256 := by show _ + _ < _; omega
  have sz : jurySize on < 8 := by cases on <;> decide
  steps_mem [code 86]
  refine cast_enter hp R fun M l => ?_
  steps_mem [yes_lt, yes_not]
  by_cases h : j.cast < jurySize on
  · steps_mem [StepVMRoot.yes, h, not_true_eq_false]
    exact yes h _ l
  · steps_mem [StepVMRoot.yes, h, not_false_eq_true, code 87, code 88, code 14]
    exact no h _ l

/-- `MOD`. -/
theorem ends_mod {x y : U256} {t : SFunc} : Ends prog ctx (.next (.plain .mod) t) ⟨x :: y :: s, m⟩ Q ↔ Ends prog ctx t ⟨x % y :: s, m⟩ Q :=
  Ends.step fun _ => rfl

/-- What is hashed for a seat, in memory. -/
theorem drawn_bytes {f : Nat} {xa xb xc : List UInt8} (hf : Free m f) (ht : f + 256 < 2 ^ 64) (la : xa.length = 9) (lb : xb.length = 18) (lc : xc.length = 18) :
    ∀ M, M = ((((((((m.extend 64 32).write (f + 32) xa).write (f + 41) (Nat.toU256 0).toBytes).write (f + 41) xb).write (f + 59) (Nat.toU256 0).toBytes).write
      (f + 59) xc).write (f + 77) (Nat.toU256 0).toBytes).write f (Nat.toU256 45).toBytes).write 64 (Nat.toU256 (f + 96)).toBytes →
    Grown m M f (f + 96) ∧ Held M (f + 96) f (xa ++ (xb ++ xc)) := by
  rintro _ rfl
  have := hf.low
  refine ⟨hf.grow (by omega) (by omega) ?_ ?_, Laid.held (.append ?_ (.append (b := f + 59) (a := f + 41) ?_ ?_ (by omega)) (by omega)) ?_ (by omega)
    (by rw [List.length_append, List.length_append]; omega)⟩
  · exact wordAt_same rfl
  · unwritten
  · still_laid
  · still_laid
  · still_laid
  · rw [List.length_append, List.length_append, la, lb, lc]
    simp (disch := omega) only [wordAt_other, wordAt_same]

/-- **The place** is the one that was drawn. -/
theorem pick_stage {f pl : Nat} {xa xb xc : List UInt8} (hf : Free m f) (ht : f + 256 < 2 ^ 64) (hp : 96 ≤ p) (hp' : p + 224 ≤ f) (R : Row m p (roundWords u (some j)))
    (h0 : j.places ≠ 0) (hx : BytesIn ctx D xs) (hn : Tagged xs 45 0 8 pl) (hl : 72 ≤ xs.length)
    (ha : ctx.calldata.sliceD (D.toNat + 63) 9 0 = xa) (hb : ctx.calldata.sliceD D.toNat 18 0 = xb) (hc : ctx.calldata.sliceD (D.toNat + 27) 18 0 = xc)
    (yes : (keccakBytes (xa ++ (xb ++ xc))).toNat % j.places.toNat = pl → ∀ M, Grown m M f (f + 96) → Enter prog ctx 88 ⟨Nat.toU256 0 :: rest, M⟩ Q)
    (no : ¬ (keccakBytes (xa ++ (xb ++ xc))).toNat % j.places.toNat = pl → ∀ M, Grown m M f (f + 96) → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 87 ⟨Nat.toU256 0 :: rest, m⟩ Q := by
  have R := round_words R
  have l1 := j.places.toNat_lt
  have l2 : pl < 2 ^ 64 := hn.1
  have hs := hx.short; have hh := hx.high
  have := hf.low
  have n1 : (xs.length < 72) = False := eq_false (by omega)
  have n2 : (xs.length < 18) = False := eq_false (by omega)
  have n3 : (xs.length < 45) = False := eq_false (by omega)
  have p1 := (place_at hx (o := 63) (by omega)).1
  have p2 := (place_at hx (o := 27) (by omega)).1
  have la : xa.length = 9 := by rw [← ha, sliceD_eq_map, List.length_map, List.length_range]
  have lb : xb.length = 18 := by rw [← hb, sliceD_eq_map, List.length_map, List.length_range]
  have lc : xc.length = 18 := by rw [← hc, sliceD_eq_map, List.length_map, List.length_range]
  steps_mem [code 87, hf.ptr, yes_gt, yes_eq_zero, n1, n2, n3, not_false_eq_true, p1, p2, ha, hb, hc, room_enter, wordAt_below, R, low64 l1, zero_test]
  rw [ite_eq_left (show ¬ j.places.toNat = 0 from fun e => h0 (UInt64.toNat_inj.1 e))]
  obtain ⟨G, h⟩ := drawn_bytes hf ht la lb lc _ rfl
  have h := (h.grown (G.free.extend (a := f) (n := 32))).read
  rw [List.length_append, List.length_append, la, lb, lc] at h
  rw [h]
  refine num45_enter hx hn ?_
  have g := G.look (a := f) (k := 32) |>.look (a := f + 32) (k := 45)
  revert g
  generalize Memory.extend (Memory.extend _ f 32) (f + 32) 45 = M
  intro g
  have e : keccakBytes (xa ++ (xb ++ xc)) % j.places.toNat.toU256 = ((keccakBytes (xa ++ (xb ++ xc))).toNat % j.places.toNat).toU256 := by
    refine eq_word ?_
    rw [U256.toNat_mod (fun e => h0 (UInt64.toNat_inj.1 (by have := congrArg U256.toNat e; rwa [toNat_word (by omega)] at this))), toNat_word (by omega)]
  have l3 : (keccakBytes (xa ++ (xb ++ xc))).toNat % j.places.toNat < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) (U256.toNat_lt _)
  steps_mem [low64 l2, ends_mod, e, yes_eq, yes_not]
  have g := g.look (a := p + 64) (k := 32)
  by_cases h : (keccakBytes (xa ++ (xb ++ xc))).toNat % j.places.toNat = pl
  · simpa only [StepVMRoot.yes, h, not_true_eq_false, ite_false] using yes h _ g
  · steps_mem [StepVMRoot.yes, h, not_false_eq_true, code 88, code 14]
    exact no h _ g

end Knomosis.StepLaws
