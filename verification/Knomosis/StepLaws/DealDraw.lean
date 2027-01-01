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

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret D : U256} {xs : List UInt8} {C O : Nat} {now : Turn} {on : Bool} {p u f : Nat} {j : JuryRound} {P : Nat → Nat}
  {v : Nat → List UInt8} {c : DealCells} {d : Deal}

set_option quotPrecheck false in
/-- What the stages keep below what they look at. -/
local notation "rest" => (xs.length.toU256 :: D :: now.toNat.toU256 :: p.toU256 :: (O + 128).toU256 :: (jurySize on).toU256 :: C.toU256 :: ret :: s)

gather_on 8 280 gather280
gather_of 8 340 gather340
gather_of 8 341 gather341
gather_on 8 283 gather283

/-- **Once something is refused**, nothing else is looked at. -/
theorem refused_draw {a b x y z w t g h : U256} : ∀ n ∈ [116, 117, 118],
    (Enter prog ctx n ⟨a :: b :: Nat.toU256 1 :: x :: y :: z :: w :: t :: g :: h :: ret :: s, m⟩ Q ↔ Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  obtain rfl | rfl | rfl := hk
  all_goals steps_mem [code 116, code 117, code 118, code 119, code 120, code 21]

/-- **One more thing that must hold.** -/
theorem draw_holds {q : Prop} [Decidable q] {a b x y z w t g h : U256} (k : Nat) (hk : k ∈ [116, 117, 118])
    (yes : q → Enter prog ctx k ⟨a :: b :: Nat.toU256 0 :: x :: y :: z :: w :: t :: g :: h :: ret :: s, m⟩ Q)
    (no : ¬ q → Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) :
    Enter prog ctx k ⟨a :: b :: StepVMRoot.yes (¬ q) :: x :: y :: z :: w :: t :: g :: h :: ret :: s, m⟩ Q := by
  by_cases h : q
  · simpa only [StepVMRoot.yes, h, not_true_eq_false, ite_false] using yes h
  · simpa only [StepVMRoot.yes, h, not_false_eq_true, ite_true] using (refused_draw k hk).2 (no h)

/-- A product that the compiler checks. -/
theorem times_ok {x : Nat} (h0 : 0 < x) (h : x < 2 ^ 128) :
    ((x.toU256.eqCheck 0).or ((Nat.toU256 60).eqCheck (x.toU256 * Nat.toU256 60 / x.toU256))).eqCheck 0 = 0 := by
  rw [Nat.toU256_mul_toU256, word_div (by omega) (by omega) (by omega), Nat.mul_div_cancel_left _ h0, zero_test (by omega),
    yes_iff (iff_false_intro (Nat.ne_of_gt h0))]
  decide +kernel

/-- **The period** is the one that draws this round, and it is over. -/
theorem period_stage {period : Nat} (hp : p + 192 < 2 ^ 64) (R : Row m p (roundWords u (some j))) (hx : BytesIn ctx D xs) (hn : Tagged xs 54 0 8 period)
    (yes : period = j.drawPeriod → j.drawPeriod * 60 ≤ now.toNat → ∀ M, Looked m M → Enter prog ctx 116 ⟨(flagWord on).toU256 :: (j.drawPeriod * 60).toU256 :: Nat.toU256 0
      :: rest, M⟩ Q)
    (no : ¬ (period = j.drawPeriod ∧ j.drawPeriod * 60 ≤ now.toNat) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 115 ⟨(flagWord on).toU256 :: rest, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_2feb_c115 q Q ↔ Enter prog ctx 280 q Q := (code 280).symm
  have at94 {q : St} : Ends prog ctx t_3009_c116 q Q ↔ Enter prog ctx 116 q Q := (code 116).symm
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
  have n1 : (j.start.toNat / 60 + 2 < j.start.toNat / 60) = False := eq_false (by omega)
  have n2 := times_ok (x := j.start.toNat / 60 + 2) (by omega) (by omega)
  have n3 : (j.start.toNat / 60 + 2).toU256 * Nat.toU256 60 = ((j.start.toNat / 60 + 2) * 60).toU256 := Nat.toU256_mul_toU256 ..
  steps_mem [code 115, ↓at_loop, R, w1, low64 l1, p1, p2, p3, g1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, g2, g3, n1, n2, not_false_eq_true]
  refine (gather280 8 0 rfl).2 ?_
  rw [hg, n3, ← e]
  have l4 : j.drawPeriod * 60 < 2 ^ 256 := by omega
  by_cases h : period = j.drawPeriod
  · steps_mem [code 280, ↓at94, g4, low64 l3, low64 l2, yes_eq, yes_gt, yes_not, eq_true h, yes_eq_zero, not_true_eq_false]
    rw [yes_congr Nat.not_le.symm]
    exact draw_holds _ (by decide) (fun h' => yes h h' _ (by only_read)) fun h' => no (fun e => h' e.2) _ (by only_read)
  · steps_mem [code 280, ↓at94, g4, low64 l3, low64 l2, yes_eq, yes_gt, yes_not, h, yes_eq_zero, not_false_eq_true, not_true_eq_false]
    exact (refused_draw 116 (by decide)).2 (no (fun e => h e.1) _ (by only_read))

/-- **There are places.** -/
theorem place_word {a b : U256} (w : Desk m f C P v O c) (hd : c.deal = some d) (hf : f < 2 ^ 64)
    (yes : d.places ≠ 0 → ∀ M, Looked m M → Enter prog ctx 117 ⟨a :: b :: Nat.toU256 0 :: rest, M⟩ Q)
    (no : ¬ d.places ≠ 0 → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 116 ⟨a :: b :: Nat.toU256 0 :: rest, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have W := w.dealWords hd
  have l1 := d.places.toNat_lt
  steps_mem [code 116, W, low64 l1, low64' l1, zero_test]
  rw [yes_congr (q := ¬ d.places ≠ 0) ((show d.places.toNat = 0 ↔ d.places = 0 from UInt64.toNat_inj (b := 0)).trans not_not.symm)]
  exact draw_holds _ (by decide) (fun h => yes h _ (by only_read)) fun h => no h _ (by only_read)

/-- **The seats** that are open after `n` turns of spare ones. -/
theorem spare_enter {n seat : Nat} (hn : n < 2 ^ 65) (hs : seat < 2 ^ 64)
    (yes : seat < jurySize on + spareSeats on * (n / 120) → ∀ b e, Enter prog ctx 118 ⟨b :: e :: Nat.toU256 0 :: rest, m⟩ Q)
    (no : ¬ seat < jurySize on + spareSeats on * (n / 120) → Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) :
    Enter prog ctx 125 ⟨n.toU256 :: (flagWord on).toU256 :: seat.toU256 :: rest, m⟩ Q := by
  have w1 : n.toU256 / Nat.toU256 120 = (n / 120).toU256 := word_div (by omega) (by decide) (by decide)
  obtain ⟨m1, m2⟩ := lit_mul (c := 3) (a := n / 120) (by decide) (by omega)
  have k1 : n / 120 < 2 ^ 65 := by omega
  cases on with
  | false =>
    have e1 : (flagWord false).toU256 = Nat.toU256 0 := rfl
    have e2 : jurySize false + spareSeats false * (n / 120) = 3 + n / 120 := by show 3 + 1 * _ = _; omega
    rw [e2] at yes no
    generalize n / 120 = k at *
    steps_mem [code 125, code 126, low64 hs, w1, e1, gt_zero, yes_lt, yes_not]
    rw [ite_eq_left (by omega)]
    exact draw_holds _ (by decide) (fun h => yes h _ _) no
  | true =>
    have e1 : (flagWord true).toU256 = Nat.toU256 1 := rfl
    have e2 : jurySize true + spareSeats true * (n / 120) = 15 + 3 * (n / 120) := rfl
    rw [e2] at yes no
    generalize n / 120 = k at *
    steps_mem [code 125, code 126, low64 hs, w1, e1, m1, m2, sub_zero, gt_zero, yes_lt, yes_not]
    rw [ite_eq_left (by omega)]
    exact draw_holds _ (by decide) (fun h => yes h _ _) no

/-- A reader whose place the compiler knows. -/
local macro "number_at" name:ident fn:num loop:num tree:ident gath:ident o:num next:num : command => `(
  /-- **The number there.** -/
  theorem $name {n : Nat} (hx : BytesIn ctx D xs) (hn : Tagged xs $o 0 8 n) (hQ : Q (.returned ⟨Nat.toU256 $next :: n.toU256 :: s, m⟩)) :
      Enter prog ctx $fn ⟨D :: xs.length.toU256 :: ret :: s, m⟩ Q := by
    have at_loop {q : St} : Ends prog ctx $tree q Q ↔ Enter prog ctx $loop q Q := (code $loop).symm
    have hs := hx.short; have hh := hx.high
    obtain ⟨p1, p2, p3, g1, g2, g3⟩ := field_at hx hn (by decide)
    have hg := hn.gather hx (by decide)
    have g4 : (Nat.toU256 8).ltCheck (Nat.toU256 8) = 0 := by decide +kernel
    have g5 : (UInt8.toNat 0).toU256 = 0 := rfl
    rw [g5] at g1
    steps_mem [code $fn, ↓at_loop, p1, p2, p3, g1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, g2, g3, not_false_eq_true]
    refine ($gath 8 0 rfl).2 ?_
    rw [hg]
    steps_mem [code $loop, g4, low64 hn.1]
    exact hQ)

number_at readUint27_enter 289 341 t_3f5c_c289 gather341 27 36
number_at readUint36_enter 281 340 t_3fbc_c281 gather340 36 45

/-- **The seat** is open. -/
theorem seat_stage {seat : Nat} (hx : BytesIn ctx D xs) (hn : Tagged xs 36 0 8 seat) (ht : j.drawPeriod * 60 ≤ now.toNat)
    (yes : seat < j.seats on now → ∀ b e, Enter prog ctx 118 ⟨b :: e :: Nat.toU256 0 :: rest, m⟩ Q)
    (no : ¬ seat < j.seats on now → Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) :
    Enter prog ctx 117 ⟨(flagWord on).toU256 :: (j.drawPeriod * 60).toU256 :: Nat.toU256 0 :: rest, m⟩ Q := by
  have l2 := now.toNat_lt
  have l3 : seat < 2 ^ 64 := hn.1
  have at125 {q : St} : Ends prog ctx t_3296_c125 q Q ↔ Enter prog ctx 125 q Q := (code 125).symm
  steps_mem [code 117]
  refine readUint36_enter hx hn ?_
  steps_mem [low64 l2, low64' l2]
  refine (minus_enter (Nat.lt_trans l2 (by decide)) ht).2 ?_
  have e {n : Nat} (hn : n = now.toNat + 120 - (j.drawPeriod * 60 + 1680)) : j.seats on now = jurySize on + spareSeats on * (n / 120) := by rw [hn]; rfl
  have k0 : now.toNat + 120 - (j.drawPeriod * 60 + 1680) = now.toNat - j.drawPeriod * 60 + 120 - 1680 := by omega
  rw [k0] at e
  have k1 : now.toNat - j.drawPeriod * 60 < 2 ^ 64 := by omega
  generalize now.toNat - j.drawPeriod * 60 = k at *
  have n1 : (k + 120 < k) = False := eq_false (by omega)
  have go {n : Nat} (hn : n = k + 120 - 1680) : Enter prog ctx 125 ⟨n.toU256 :: (flagWord on).toU256 :: seat.toU256 :: rest, m⟩ Q :=
    spare_enter (by omega) l3 (fun h => yes (by rw [e hn]; exact h)) fun h => no (by rw [e hn]; exact h)
  by_cases h : 1680 < k + 120
  · have n2 : (k + 120 < k + 120 - (1679 + 1)) = False := eq_false (by omega)
    steps_mem [↓at125, yes_gt, yes_not, n1, n2, sub_lit (n := k + 120) (k := 1679) (by omega) (by omega), h, yes_eq_zero, not_true_eq_false, not_false_eq_true]
    exact go rfl
  · steps_mem [↓at125, yes_gt, yes_not, n1, h, yes_eq_zero, not_true_eq_false, not_false_eq_true]
    exact go (by omega)

/-- **Once something is refused**, nothing else is looked at. -/
theorem refused_pick {x y z w t g h : U256} : ∀ n ∈ [119, 120],
    (Enter prog ctx n ⟨Nat.toU256 1 :: x :: y :: z :: w :: t :: g :: h :: ret :: s, m⟩ Q ↔ Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  obtain rfl | rfl := hk
  all_goals steps_mem [code 119, code 120, code 21]

/-- **One more thing that must hold.** -/
theorem pick_holds {q : Prop} [Decidable q] {x y z w t g h : U256} (k : Nat) (hk : k ∈ [119, 120])
    (yes : q → Enter prog ctx k ⟨Nat.toU256 0 :: x :: y :: z :: w :: t :: g :: h :: ret :: s, m⟩ Q)
    (no : ¬ q → Q (.returned ⟨Nat.toU256 0 :: s, m⟩)) :
    Enter prog ctx k ⟨StepVMRoot.yes (¬ q) :: x :: y :: z :: w :: t :: g :: h :: ret :: s, m⟩ Q := by
  by_cases h : q
  · simpa only [StepVMRoot.yes, h, not_true_eq_false, ite_false] using yes h
  · simpa only [StepVMRoot.yes, h, not_false_eq_true, ite_true] using (refused_pick k hk).2 (no h)

/-- **The round** still takes votes. -/
theorem cast_stage {a b : U256} (hp : p + 192 < 2 ^ 64) (R : Row m p (roundWords u (some j)))
    (yes : j.cast < jurySize on → ∀ M, Looked m M → Enter prog ctx 119 ⟨Nat.toU256 0 :: rest, M⟩ Q)
    (no : ¬ j.cast < jurySize on → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 118 ⟨a :: b :: Nat.toU256 0 :: rest, m⟩ Q := by
  have l1 := j.forPayer.toNat_lt; have l2 := j.forPayee.toNat_lt
  have l3 : j.cast < 2 ^ 256 := by show _ + _ < _; omega
  have sz : jurySize on < 16 := by cases on <;> decide
  have at97 {q : St} : Ends prog ctx t_3020_c119 q Q ↔ Enter prog ctx 119 q Q := (code 119).symm
  steps_mem [code 118, ↓at97]
  refine cast_enter hp R fun M l => ?_
  steps_mem [↓at97, yes_lt, yes_not]
  exact pick_holds _ (by decide) (fun h => yes h _ l) fun h => no h _ l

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
theorem pick_stage {pl : Nat} {xa xb xc : List UInt8} (w : Desk m f C P v O c) (hd : c.deal = some d) (ht : f + 256 < 2 ^ 64)
    (h0 : d.places ≠ 0) (hx : BytesIn ctx D xs) (hn : Tagged xs 45 0 8 pl) (hl : 72 ≤ xs.length)
    (ha : ctx.calldata.sliceD (D.toNat + 63) 9 0 = xa) (hb : ctx.calldata.sliceD D.toNat 18 0 = xb) (hc : ctx.calldata.sliceD (D.toNat + 27) 18 0 = xc)
    (yes : (keccakBytes (xa ++ (xb ++ xc))).toNat % d.places.toNat = pl → ∀ M, Grown m M f (f + 96) → Enter prog ctx 120 ⟨Nat.toU256 0 :: rest, M⟩ Q)
    (no : ¬ (keccakBytes (xa ++ (xb ++ xc))).toNat % d.places.toNat = pl → ∀ M, Grown m M f (f + 96) → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 119 ⟨Nat.toU256 0 :: rest, m⟩ Q := by
  have hf := w.table.free
  have := w.low; have := w.high; have := w.table.low
  have W := w.dealWords hd
  have at98 {q : St} : Ends prog ctx t_3027_c120 q Q ↔ Enter prog ctx 120 q Q := (code 120).symm
  have l1 := d.places.toNat_lt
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
  obtain ⟨p3, p4, p5, g1, g2, g3⟩ := field_at hx hn (by decide)
  have hg := hn.gather hx (by decide)
  have g4 : (Nat.toU256 8).ltCheck (Nat.toU256 8) = 0 := by decide +kernel
  have g5 : (UInt8.toNat 0).toU256 = 0 := rfl
  rw [g5] at g1
  have at_loop {q : St} : Ends prog ctx t_320d_c119 q Q ↔ Enter prog ctx 283 q Q := (code 283).symm
  have z0 : ¬ d.places.toNat = 0 := fun e => h0 (UInt64.toNat_inj.1 e)
  steps_mem [code 119, ↓at98, ↓at_loop, hf.ptr, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, n1, n2, n3, not_false_eq_true, p1, p2, p3, p4, p5, g1, g2, g3, ha, hb, hc, room_enter, wordAt_below, W, low64 l1, low64' l1, zero_test, z0]
  refine (gather283 8 0 rfl).2 ?_
  rw [hg]
  obtain ⟨G, h⟩ := drawn_bytes hf ht la lb lc _ rfl
  have h := (h.grown (G.free.extend (a := f) (n := 32))).read
  rw [List.length_append, List.length_append, la, lb, lc] at h
  rw [h]
  have g := (G.look (a := f) (k := 32) |>.look (a := f + 32) (k := 45)).look (a := O + 128 + 320) (k := 32)
  revert g
  generalize Memory.extend (Memory.extend (Memory.extend _ f 32) (f + 32) 45) (O + 128 + 320) 32 = M
  intro g
  have e : keccakBytes (xa ++ (xb ++ xc)) % d.places.toNat.toU256 = ((keccakBytes (xa ++ (xb ++ xc))).toNat % d.places.toNat).toU256 := by
    refine eq_word ?_
    rw [U256.toNat_mod (fun e => h0 (UInt64.toNat_inj.1 (by have := congrArg U256.toNat e; rwa [toNat_word (by omega)] at this))), toNat_word (by omega)]
  have l3 : (keccakBytes (xa ++ (xb ++ xc))).toNat % d.places.toNat < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) (U256.toNat_lt _)
  steps_mem [code 283, ↓at98, g4, low64 l2, ends_mod, e, yes_eq, yes_not]
  exact pick_holds _ (by decide) (fun h => yes h _ g) fun h => no h _ g

end Knomosis.StepLaws
