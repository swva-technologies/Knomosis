-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Functions

/-!
Knomosis.StepLaws.Reads: `CBEDecode`'s readers, from the deployed bytes (MV.1e).

Unlike the fields of an action, a cell's value may be any bytes.  Each reader
returns the number there, or reverts where there is none.
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256}

/-! ### Numbers in byte strings -/

/-- A string stands where its bytes do. -/
theorem has_of {xs mid : List UInt8} {o : Nat} (hl : o + mid.length ≤ xs.length)
    (h : ∀ i < mid.length, xs.getD (o + i) 0 = mid.getD i 0) : Has xs o mid := by
  refine List.ext_getElem (by rw [List.length_take, List.length_drop]; omega) fun i h1 h2 => ?_
  have := h i h2
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h2] at this
  rw [List.getElem_take, List.getElem_drop, this]

/-- The first `k` bytes of a word are a number's, lowest first. -/
theorem word_number (w : U256) {k : Nat} (hk : k ≤ 32) :
    ∃ n < 2 ^ (8 * k), ∀ i < k, w.toBytes.getD i 0 = UInt8.ofNat (n >>> (8 * i)) := by
  refine ⟨_, Nat.mod_lt (reverse w).toNat (Nat.two_pow_pos _), fun i hi => ?_⟩
  rw [← getD_reverse w (by omega)]
  refine ofNat_congr fun j hj => ?_
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  simp only [show 8 * i + j < 8 * k by omega, decide_true, Bool.true_and]

/-- A number after the tag `t`, in `k` bytes. -/
def Tagged (xs : List UInt8) (o : Nat) (t : UInt8) (k n : Nat) : Prop :=
  n < 2 ^ (8 * k) ∧ Has xs o (t :: natToBytesLE n k)

/-- Such a number needs the tag and its bytes, and no more. -/
theorem tagged_iff {d : U256} {xs : List UInt8} {o k : Nat} {t : UInt8} (h : BytesIn ctx d xs) (hk : k ≤ 32) :
    (∃ n, Tagged xs o t k n) ↔ o + (k + 1) ≤ xs.length ∧ xs.getD o 0 = t := by
  constructor
  · rintro ⟨n, -, h1⟩
    have h2 := h1.length (by simp)
    rw [List.length_cons, natToBytesLE_length] at h2
    exact ⟨h2, h1.getD (i := 0) (by simp)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn, hw⟩ := word_number (wordOf ctx (d.toNat + o + 1)) hk
    refine ⟨n, hn, has_of (by rw [List.length_cons, natToBytesLE_length]; omega) fun i hi => ?_⟩
    rw [List.length_cons, natToBytesLE_length] at hi
    cases i with
    | zero => exact h2
    | succ i =>
      rw [List.getD_cons_succ, natToBytesLE_getD _ _ _ (by omega), ← hw i (by omega), wordOf_getD (by omega),
        show d.toNat + o + 1 + i = d.toNat + (o + (i + 1)) by omega, h.bytes _ (by omega)]

/-- There is one at most. -/
theorem Tagged.inj {xs : List UInt8} {o k n n' : Nat} {t : UInt8} (h : Tagged xs o t k n) (h' : Tagged xs o t k n') :
    n = n' := by
  have e : t :: natToBytesLE n k = t :: natToBytesLE n' k := by
    rw [← h.2, ← h'.2]; simp only [List.length_cons, natToBytesLE_length]
  have h1 := natFromBytesLE_natToBytesLE n k (by have := h.1; rwa [Nat.pow_mul] at this)
  have h2 := natFromBytesLE_natToBytesLE n' k (by have := h'.1; rwa [Nat.pow_mul] at this)
  rw [(List.cons.inj e).2, h2] at h1
  cases h1; rfl

/-- What the loops gather. -/
theorem Tagged.gather {d : U256} {xs : List UInt8} {o k n : Nat} {t : UInt8} (h : BytesIn ctx d xs) (hk : k ≤ 32)
    (hx : Tagged xs o t k n) : gather (wordOf ctx (d.toNat + o + 1)) k = n.toU256 := by
  have hl := hx.2.length (by simp)
  rw [List.length_cons, natToBytesLE_length] at hl
  have hg := gather_eq (w := wordOf ctx (d.toNat + o + 1)) (n := n) hk (fun i hi => by
    rw [wordOf_getD (by omega), show d.toNat + o + 1 + i = d.toNat + (o + (i + 1)) by omega,
      h.bytes _ (by omega), hx.2.getD (by rw [List.length_cons, natToBytesLE_length]; omega), List.getD_cons_succ,
      natToBytesLE_getD n k i hi]) k (Nat.le_refl _)
  rw [Nat.mod_eq_of_lt hx.1] at hg
  exact eq_word hg

/-- The tag that a reader looks at. -/
theorem tag_word {d : U256} {xs : List UInt8} {o : Nat} (h : BytesIn ctx d xs) (ho : o < xs.length) :
    wordOf ctx (d.toNat + o) >>> 248 = (xs.getD o 0).toNat.toU256 := by
  refine eq_word ?_
  rw [U256.toNat_shiftRight, word_top, wordOf_getD (by omega), Nat.add_zero, h.bytes _ ho]

/-! ### The compiler's loops -/

/-- The compiler's loop over the bytes of a number, one for each place that inlines it. The names are
what stands before the result on the stack. -/
macro "gather_of" n:num fn:num name:ident xs:ident* : command => do
  let a ← xs.foldrM (fun x t => `($x :: $t)) (← `(gather w i :: s))
  let b ← xs.foldrM (fun x t => `($x :: $t)) (← `(gather w $n :: s))
  `(
  /-- The loop over the bytes of a number. -/
  theorem $name {ctx : Env} {Q : Res → Prop} {m : Memory} {w $xs* : U256} {s : List U256} (k : Nat) : ∀ i, i + k = $n →
      (Enter prog ctx $fn ⟨w :: i.toU256 :: $a, m⟩ Q ↔
        Enter prog ctx $fn ⟨w :: Nat.toU256 $n :: $b, m⟩ Q) := by
    induction k with
    | zero =>
      intro i hi
      have h8 : i = $n := by omega
      subst h8
      exact Iff.rfl
    | succ k ih =>
      intro i hi
      rw [← ih (i + 1) (by omega), gather, code $fn]
      generalize gather w i = g
      have hlt : ¬ i.toU256.ltCheck (Nat.toU256 $n) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
      have h8 : (i.toU256 <<< 3).toNat = 8 * i := by
        rw [U256.toNat_shiftLeft, toNat_word (by omega), Nat.shiftLeft_eq]; omega
      steps [hlt, ↓reduceIte, Nat.toU256_add_toU256, h8, toNat_word (show i < 2 ^ 256 by omega)])

gather_of 32 208 gather202 c
gather_of 8 302 gather297 c
gather_of 8 324 gather316 c
gather_of 32 304 gather299 c
gather_of 8 325 gather317
gather_of 8 326 gather318

/-- The loop that `_words` holds in place, for the length of an address. -/
theorem gather221 {w a b c e f g h r x y : U256} {s : List U256} (k : Nat) : ∀ i, i + k = 8 →
    (Enter prog ctx 222 ⟨w :: gather w i :: i.toU256 :: a :: b :: c :: e :: f :: g :: h :: r :: x :: y :: s, m⟩ Q ↔
      Enter prog ctx 222 ⟨w :: gather w 8 :: Nat.toU256 8 :: a :: b :: c :: e :: f :: g :: h :: r :: x :: y :: s, m⟩ Q) := by
  induction k with
  | zero =>
    intro i hi
    have h8 : i = 8 := by omega
    subst h8
    exact Iff.rfl
  | succ k ih =>
    intro i hi
    rw [← ih (i + 1) (by omega), gather, code 222]
    generalize gather w i = g
    have hlt : ¬ i.toU256.ltCheck (Nat.toU256 8) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
    have h8 : (i.toU256 <<< 3).toNat = 8 * i := by
      rw [U256.toNat_shiftLeft, toNat_word (by omega), Nat.shiftLeft_eq]; omega
    steps [hlt, ↓reduceIte, Nat.toU256_add_toU256, h8, toNat_word (show i < 2 ^ 256 by omega)]

/-! ### The readers -/

/-- The places that a reader computes. -/
theorem place {d : U256} {xs : List UInt8} (h : BytesIn ctx d xs) {o : Nat} (ho : o ≤ xs.length + 32) :
    (d + Nat.toU256 o).toNat = d.toNat + o ∧ (Nat.toU256 o + d).toNat = d.toNat + o ∧
      (Nat.toU256 1 + (Nat.toU256 o + d)).toNat = d.toNat + o + 1 := by
  have hh := h.high
  have hs := h.short
  refine ⟨?_, ?_, ?_⟩
  · rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega
  · rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega
  · rw [U256.toNat_add, U256.toNat_add, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq,
      Nat.lowBits_eq]; omega

/-- The compiler's test of a tag. -/
theorem tag_sub {b t : UInt8} : b.toNat.toU256 - t.toNat.toU256 = 0 ↔ b = t := by
  have := b.toNat_lt
  have := t.toNat_lt
  rw [sub_zero (by omega) (by omega), UInt8.toNat_inj]

/-- The other form of it. -/
theorem tag_add {b : UInt8} : b.toNat.toU256 + ~~~ Nat.toU256 5 = 0 ↔ b = 6 := by
  have := b.toNat_lt
  have e : (b.toNat.toU256 + ~~~ Nat.toU256 5).toNat = (b.toNat + (2 ^ 256 - 6)) % 2 ^ 256 := by
    rw [U256.toNat_add, toNat_word (by omega), show (~~~ Nat.toU256 5).toNat = 2 ^ 256 - 6 by decide +kernel, Nat.lowBits_eq]
  rw [← UInt8.toNat_inj, show (6 : UInt8).toNat = 6 from rfl]
  refine ⟨fun h => ?_, fun h => U256.toNat_inj _ _ ?_⟩
  · rw [h, show (0 : U256).toNat = 0 from rfl] at e; omega
  · rw [e, h]; rfl

/-- The compiler's test of the tag 0. -/
theorem tag_zero {b : UInt8} : b.toNat.toU256 = (0 : U256) ↔ b = 0 := by
  have := b.toNat_lt
  rw [← word_zero, word_inj (by omega) (by omega)]
  exact UInt8.toNat_inj (b := 0)

/-- A place inside the string. -/
theorem inside_check {o l : Nat} (ho : o < 2 ^ 256) (hl : l < 2 ^ 256) :
    (o.toU256.ltCheck l.toU256).eqCheck 0 = 0 ↔ o < l := by
  rw [U256.eqCheck_eq_zero_iff, ne_eq, lt_zero ho hl]; omega

/-- One reader: the checks, and the loop. -/
local macro "reader" name:ident fn:num loop:num tree:ident gath:ident t:num k:num next:num fin:term : command => `(
  /-- **A number after its tag**, or no answer. -/
  theorem $name {d ret : U256} {xs : List UInt8} {o : Nat} (h : BytesIn ctx d xs) (ho : o ≤ xs.length)
      (no : (¬ ∃ n, Tagged xs o $t $k n) → ∀ z, Q (.reverted z))
      (yes : ∀ n, Tagged xs o $t $k n → Q (.returned ⟨(o + $next).toU256 :: n.toU256 :: s, m⟩)) :
      Enter prog ctx $fn ⟨d :: xs.length.toU256 :: o.toU256 :: ret :: s, m⟩ Q := by
    have at_loop {q : St} : Ends prog ctx $tree q Q ↔ Enter prog ctx $loop q Q := (code $loop).symm
    have hs := h.short
    have hh := h.high
    have ht := (tagged_iff (o := o) (t := $t) (k := $k) h (by omega)).1.mt
    have ht' := (tagged_iff (o := o) (t := $t) (k := $k) h (by omega)).2
    obtain ⟨p1, p2, p3⟩ := place h (o := o) (by omega)
    steps [code $fn, code 221, ↓at_loop, Nat.toU256_add_toU256, p1, p2, p3]
    refine check (inside_check (by omega) (by omega)) (fun hc => no (ht (by omega)) _) fun h1 => ?_
    rw [ite_eq_left ((inside_check (by omega) (by omega)).2 h1), tag_word h h1]
    refine check $fin (fun hc => no (ht (fun hx => hc hx.2)) _) fun h2 => ?_
    rw [ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega)),
      ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega))]
    refine check (gt_zero (by omega) (by omega)) (fun hc => no (ht (by omega)) _) fun h3 => ?_
    obtain ⟨n, hn⟩ := ht' ⟨by omega, h2⟩
    have hlast : (Nat.toU256 $k).ltCheck (Nat.toU256 $k) = 0 := by decide +kernel
    refine ($gath $k 0 rfl).2 ?_
    have hg := hn.gather h (by omega)
    have hlow := hn.1
    simp only [Nat.reduceMul] at hlow
    rw [show wordOf ctx (d.toNat + o + 1) = _ from rfl] at hg
    steps [code $loop, hlast, ↓reduceIte, hg, low64 hlow]
    exact yes n hn)

reader readUint_enter 204 302 t_47d7_c204 gather297 0 8 9 tag_zero
reader readHead_enter 219 324 t_49c6_c219 gather316 2 8 9 (tag_sub (t := 2))

/-- A number that is there. -/
theorem readUint_at {d ret : U256} {xs : List UInt8} {o n : Nat} (h : BytesIn ctx d xs) (hn : Tagged xs o 0 8 n) :
    Enter prog ctx 204 ⟨d :: xs.length.toU256 :: o.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(o + 9).toU256 :: n.toU256 :: s, m⟩) :=
  known (readUint_enter h (by have := hn.2.length (by simp); omega) (fun hc => absurd ⟨n, hn⟩ hc) fun n' hn' => by rw [hn.inj hn'])

/-- **An amount after its tag**, or no answer. -/
theorem readAmount_enter {d ret : U256} {xs : List UInt8} {o : Nat} (h : BytesIn ctx d xs) (ho : o ≤ xs.length)
    (no : (¬ ∃ n, Tagged xs o 6 32 n) → ∀ z, Q (.reverted z))
    (yes : ∀ n, Tagged xs o 6 32 n → Q (.returned ⟨(o + 33).toU256 :: n.toU256 :: s, m⟩)) :
    Enter prog ctx 206 ⟨d :: xs.length.toU256 :: o.toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_3665_c206 q Q ↔ Enter prog ctx 304 q Q := (code 304).symm
  have hs := h.short
  have hh := h.high
  have ht := (tagged_iff (o := o) (t := 6) (k := 32) h (by omega)).1.mt
  have ht' := (tagged_iff (o := o) (t := 6) (k := 32) h (by omega)).2
  obtain ⟨p1, p2, p3⟩ := place h (o := o) (by omega)
  steps [code 206, code 221, ↓at_loop, Nat.toU256_add_toU256, p1, p2, p3]
  refine check (inside_check (by omega) (by omega)) (fun hc => no (ht (by omega)) _) fun h1 => ?_
  rw [ite_eq_left ((inside_check (by omega) (by omega)).2 h1), tag_word h h1]
  refine check (tag_sub (t := 6)) (fun hc => no (ht (fun hx => hc hx.2)) _) fun h2 => ?_
  rw [ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega)),
    ite_eq_left ((gt_zero (by omega) (by omega)).2 (by omega))]
  refine check (gt_zero (by omega) (by omega)) (fun hc => no (ht (by omega)) _) fun h3 => ?_
  obtain ⟨n, hn⟩ := ht' ⟨by omega, h2⟩
  have hlast : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  refine (gather299 32 0 rfl).2 ?_
  have hg := hn.gather h (by omega)
  rw [show wordOf ctx (d.toNat + o + 1) = _ from rfl] at hg
  steps [code 304, hlast, ↓reduceIte, hg]
  exact yes n hn

/-- A place that the compiler knows. -/
theorem place_at {d : U256} {xs : List UInt8} (h : BytesIn ctx d xs) {o : Nat} (ho : o ≤ xs.length + 32) :
    (d + Nat.toU256 o).toNat = d.toNat + o ∧ (Nat.toU256 (o + 1) + d).toNat = d.toNat + o + 1 := by
  have hh := h.high
  have hs := h.short
  refine ⟨(place h ho).1, ?_⟩
  rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega

/-- **The number at 18**, or no answer. -/
theorem readUint18_enter {d ret : U256} {xs : List UInt8} (h : BytesIn ctx d xs)
    (no : (¬ ∃ n, Tagged xs 18 0 8 n) → ∀ z, Q (.reverted z))
    (yes : ∀ n, Tagged xs 18 0 8 n → Q (.returned ⟨Nat.toU256 27 :: n.toU256 :: s, m⟩)) :
    Enter prog ctx 228 ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_4836_c228 q Q ↔ Enter prog ctx 325 q Q := (code 325).symm
  have hs := h.short
  have hh := h.high
  have ht := (tagged_iff (o := 18) (t := 0) (k := 8) h (by omega)).1.mt
  have ht' := (tagged_iff (o := 18) (t := 0) (k := 8) h (by omega)).2
  steps [code 228, ↓at_loop, Nat.toU256_add_toU256]
  refine check (inside_check (by omega) (by omega)) (fun hc => no (ht (by omega)) _) fun h1 => ?_
  obtain ⟨p1, p2⟩ := place_at h (o := 18) (by omega)
  simp only [Nat.reduceAdd] at p2
  rw [ite_eq_left ((inside_check (by omega) (by omega)).2 h1), p1, p2, tag_word h h1]
  refine check tag_zero (fun hc => no (ht (fun hx => hc hx.2)) _) fun h2 => ?_
  refine check (gt_zero (by omega) (by omega)) (fun hc => no (ht (by omega)) _) fun h3 => ?_
  obtain ⟨n, hn⟩ := ht' ⟨by omega, h2⟩
  refine (gather317 8 0 rfl).2 ?_
  have hg := hn.gather h (by omega)
  have hlow := hn.1
  simp only [Nat.reduceMul] at hlow
  steps [code 325, last_turn, ↓reduceIte, hg, low64 hlow]
  exact yes n hn

/-- The number that is there. -/
theorem readUint18_at {d ret : U256} {xs : List UInt8} {n : Nat} (h : BytesIn ctx d xs) (hn : Tagged xs 18 0 8 n) :
    Enter prog ctx 228 ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨Nat.toU256 27 :: n.toU256 :: s, m⟩) :=
  known (readUint18_enter h (fun hc => absurd ⟨n, hn⟩ hc) fun n' hn' => by rw [hn.inj hn'])

/-- **The number at the start**, or no answer. -/
theorem readUint0_enter {d ret : U256} {xs : List UInt8} (h : BytesIn ctx d xs)
    (no : (¬ ∃ n, Tagged xs 0 0 8 n) → ∀ z, Q (.reverted z))
    (yes : ∀ n, Tagged xs 0 0 8 n → Q (.returned ⟨Nat.toU256 9 :: n.toU256 :: s, m⟩)) :
    Enter prog ctx 234 ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_488d_c234 q Q ↔ Enter prog ctx 326 q Q := (code 326).symm
  have hs := h.short
  have hh := h.high
  have ht := (tagged_iff (o := 0) (t := 0) (k := 8) h (by omega)).1.mt
  have ht' := (tagged_iff (o := 0) (t := 0) (k := 8) h (by omega)).2
  have h0 : xs.length.toU256.eqCheck 0 = 0 ↔ 0 < xs.length := by
    rw [U256.eqCheck_eq_zero_iff, ← word_zero, ne_eq, word_inj (by omega) (by omega)]; omega
  steps [code 234, ↓at_loop, Nat.toU256_add_toU256]
  refine check h0 (fun hc => no (ht (by omega)) _) fun h1 => ?_
  obtain ⟨p1, p2⟩ := place_at h (o := 0) (by omega)
  have p3 := tag_word h h1
  rw [Nat.zero_add, Nat.add_zero] at p2
  rw [Nat.add_zero] at p3
  rw [ite_eq_left (h0.2 h1), p2, p3]
  refine check tag_zero (fun hc => no (ht (fun hx => hc hx.2)) _) fun h2 => ?_
  refine check (gt_zero (by omega) (by omega)) (fun hc => no (ht (by omega)) _) fun h3 => ?_
  obtain ⟨n, hn⟩ := ht' ⟨by omega, h2⟩
  refine (gather318 8 0 rfl).2 ?_
  have hg := hn.gather h (by omega)
  have hlow := hn.1
  rw [Nat.add_zero] at hg
  simp only [Nat.reduceMul] at hlow
  steps [code 326, last_turn, ↓reduceIte, hg, low64 hlow]
  exact yes n hn

/-- The number that is there. -/
theorem readUint0_at {d ret : U256} {xs : List UInt8} {n : Nat} (h : BytesIn ctx d xs) (hn : Tagged xs 0 0 8 n) :
    Enter prog ctx 234 ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨Nat.toU256 9 :: n.toU256 :: s, m⟩) :=
  known (readUint0_enter h (fun hc => absurd ⟨n, hn⟩ hc) fun n' hn' => by rw [hn.inj hn'])

/-- **Every byte has been read**, or no answer. -/
theorem consumed_enter {d ret : U256} {l o : Nat} (hl : l < 2 ^ 256) (ho : o < 2 ^ 256)
    (no : o ≠ l → ∀ z, Q (.reverted z)) (yes : o = l → Q (.returned ⟨s, m⟩)) :
    Enter prog ctx 129 ⟨d :: l.toU256 :: o.toU256 :: ret :: s, m⟩ Q := by
  steps [code 129]
  exact check (sub_zero hl ho) (fun hc => no (fun e => hc e.symm) _) fun h => yes h.symm

/-! ### Rounds -/

/-- An amount that a round may hold. -/
def Small (xs : List UInt8) (o n : Nat) : Prop := Tagged xs o 6 32 n ∧ n < 2 ^ 112

/-- **An amount of a round**, or no answer. -/
theorem readSmall_enter {d ret : U256} {xs : List UInt8} {o : Nat} (h : BytesIn ctx d xs) (ho : o ≤ xs.length)
    (no : (¬ ∃ n, Small xs o n) → ∀ z, Q (.reverted z))
    (yes : ∀ n, Small xs o n → Q (.returned ⟨(o + 33).toU256 :: n.toU256 :: s, m⟩)) :
    Enter prog ctx 303 ⟨d :: xs.length.toU256 :: o.toU256 :: ret :: s, m⟩ Q := by
  steps [code 303]
  refine readAmount_enter h ho (fun hc => ?_) fun n hn => ?_
  · steps []
    exact no fun ⟨n, hn⟩ => hc ⟨n, hn.1⟩
  have hlow := hn.1
  have hw : Nat.toU256 1 <<< 112 = Nat.toU256 (2 ^ 112) := by decide +kernel
  steps [hw]
  exact check (inside_check (by omega) (by omega)) (fun hc => no (fun ⟨n', hn'⟩ => hc (hn.inj hn'.1 ▸ hn'.2)) _)
    fun h1 => yes n ⟨hn, h1⟩

/-- An amount ends inside the string. -/
theorem Tagged.le {xs : List UInt8} {o k n : Nat} {t : UInt8} (h : Tagged xs o t k n) : o + (k + 1) ≤ xs.length := by
  have := h.2.length (by simp)
  rwa [List.length_cons, natToBytesLE_length] at this

/-- **A round's four amounts**, written over `r`, or no answer. -/
theorem readRound_enter {d ret : U256} {xs : List UInt8} {o r : Nat} (h : BytesIn ctx d xs) (ho : o ≤ xs.length)
    (hr : r < 2 ^ 64)
    (no : (¬ ∃ x y tx ty, Small xs o x ∧ Small xs (o + 33) y ∧ Small xs (o + 66) tx ∧ Small xs (o + 99) ty) →
      ∀ z, Q (.reverted z))
    (yes : ∀ x y tx ty, Small xs o x → Small xs (o + 33) y → Small xs (o + 66) tx → Small xs (o + 99) ty →
      Q (.returned ⟨(o + 132).toU256 :: s, (((m.write r x.toU256.toBytes).write (r + 32) y.toU256.toBytes).write
        (r + 64) tx.toU256.toBytes).write (r + 96) ty.toU256.toBytes⟩)) :
    Enter prog ctx 205 ⟨r.toU256 :: d :: xs.length.toU256 :: o.toU256 :: ret :: s, m⟩ Q := by
  steps [code 205]
  refine readSmall_enter h ho (fun hc => ?_) fun x hx => ?_
  · steps []
    exact no fun ⟨x, y, tx, ty, h1, _⟩ => hc ⟨x, h1⟩
  steps_mem []
  refine readSmall_enter h hx.1.le (fun hc => ?_) fun y hy => ?_
  · steps []
    exact no fun ⟨x, y, tx, ty, _, h1, _⟩ => hc ⟨y, h1⟩
  steps_mem []
  refine readSmall_enter h hy.1.le (fun hc => ?_) fun tx htx => ?_
  · steps []
    exact no fun ⟨x, y, tx, ty, _, _, h1, _⟩ => hc ⟨tx, h1⟩
  steps_mem []
  refine readSmall_enter h htx.1.le (fun hc => ?_) fun ty hty => ?_
  · steps []
    exact no fun ⟨x, y, tx, ty, _, _, _, h1⟩ => hc ⟨ty, h1⟩
  steps_mem []
  exact yes x y tx ty hx hy htx hty

end Knomosis.StepLaws
