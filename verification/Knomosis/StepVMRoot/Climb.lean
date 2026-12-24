-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Join
import Knomosis.StepVMRoot.Words

/-!
Knomosis.StepVMRoot.Climb: `SmtMultiVerifier._climb`, from the deployed bytes
(MV.1b).

The code skips runs of empty siblings, counted with bit tricks on the gap
mask; `climb` takes one level at a time.  `climb_loop` proves that they agree,
reverts included.
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot

/-! ### Memory -/

/-- Nothing moved outside the scratch space. -/
def Kept (m m' : Memory) : Prop := ∀ a, 64 ≤ a → m'.byteAt a = m.byteAt a

/-- One after the other. -/
theorem Kept.trans {a b c : Memory} (h : Kept a b) (h' : Kept b c) : Kept a c :=
  fun j hj => (h' j hj).trans (h j hj)

/-- `_join` writes the scratch space only. -/
theorem Kept.join (l r : U256) (m : Memory) : Kept m (joinMem l r m) := by
  intro a ha
  unfold joinMem
  repeat' split
  · rfl
  · rfl
  · rw [Memory.byteAt_extend, Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega),
      Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega)]

/-- A word outside the scratch space is still there. -/
theorem Kept.wordAt {m m' : Memory} (h : Kept m m') {i : Nat} (hi : 64 ≤ i) :
    m'.wordAt i = m.wordAt i :=
  Memory.wordAt_eq_of_agreeOn fun j hj _ => h j (by omega)

/-- Outside the scratch space and the cursor, nothing moved. -/
def Rest (cur : Nat) (m m' : Memory) : Prop :=
  ∀ a, 64 ≤ a → a < cur ∨ cur + 96 ≤ a → m'.byteAt a = m.byteAt a

/-! ### The specification -/

/-- Combine a hash with its sibling, on the side the path's bit names. -/
def side (path : U256) (lvl : Nat) (s h : U256) : U256 :=
  if path.toNat.testBit lvl then join s h else join h s

/-- The climb, one level at a time: a set gap bit takes the next sibling, a clear one the empty
subtree.  `W` is the gap mask's words and `sib` the siblings.  `none` is the lone leaf that the
strict walk refuses. -/
def climb (path : U256) (W sib : Nat → U256) :
    Nat → Nat → Nat → Nat → U256 → U256 → Option (Nat × U256 × U256)
  | 0, _, _, i, pre, post => some (i, pre, post)
  | k + 1, lvl, g, i, pre, post =>
    if (W (g / 256)).toNat.testBit (g % 256) then
      if pre = 0 ∧ sib i ≠ 0 ∧ Floats (sib i) then none
      else climb path W sib k (lvl + 1) (g + 1) (i + 1)
        (side path lvl (sib i) pre) (side path lvl (sib i) post)
    else climb path W sib k (lvl + 1) (g + 1) i (side path lvl 0 pre) (side path lvl 0 post)

/-- An empty sibling leaves a floating hash alone. -/
theorem side_zero {path : U256} {lvl : Nat} {h : U256} (hf : Floats h) :
    side path lvl 0 h = h := by
  have h0 : Floats 0 := by unfold Floats; decide +kernel
  unfold side join
  by_cases hh : h = 0 <;> simp [hf, hh, h0]

/-- So do a run of them. -/
theorem climb_skip {path : U256} {W sib : Nat → U256} :
    ∀ (r k lvl g i : Nat) (pre post : U256), Floats pre → Floats post →
      (∀ j < r, (W ((g + j) / 256)).toNat.testBit ((g + j) % 256) = false) →
      climb path W sib (r + k) lvl g i pre post =
        climb path W sib k (lvl + r) (g + r) i pre post := by
  intro r
  induction r with
  | zero => intros; simp
  | succ r ih =>
    intro k lvl g i pre post h1 h2 hb
    rw [show r + 1 + k = (r + k) + 1 by omega, climb,
      show (W (g / 256)).toNat.testBit (g % 256) = false from hb 0 (by omega),
      ite_eq_right (by simp), side_zero h1, side_zero h2,
      ih _ _ _ _ _ _ h1 h2 fun j hj => by
        have := hb (j + 1) (by omega)
        rwa [show g + 1 + j = g + (j + 1) by omega]]
    congr 1 <;> omega

/-! ### The code -/

/-- `SmtMultiVerifier._climb`. -/
abbrev climbFn : Nat := 169

/-- The head of its loop. -/
abbrev climbLoop : Nat := 211

/-- What the walk reads of its call data: the gap mask's words, and the siblings. -/
structure Reads (ctx : CallContext) (pf : U256) (W sib : Nat → U256) where
  /-- The proof's place, as the code reads it again and again: the head of the call's fifth
  argument, after the four bytes of the selector. -/
  place : Nat.toU256 4 + Bytes.toU256 (ctx.calldata.sliceD 132 32 0) = pf
  /-- Where the gap mask is. -/
  maskAt : U256
  /-- Where the siblings are. -/
  sibsAt : U256
  /-- The gap mask's length, in bytes. -/
  maskLen : U256
  /-- How many siblings there are. -/
  sibsLen : U256
  /-- A gap mask that is there is inside the call data. -/
  maskAt_lt : maskLen ≠ 0 → maskAt.toNat < 2 ^ 64
  /-- Whether the call data has room for the siblings.  The code asks only when it reads one. -/
  Fits : Prop
  /-- The compiled read of the gap mask's place. -/
  mask : ∀ {d s m Q}, Enter prog ctx 113 ⟨pf :: pf :: d :: s, m⟩ Q ↔
    Q (.returned ⟨maskLen :: maskAt :: s, m⟩)
  /-- The compiled read of the siblings' place. -/
  sibs : ∀ {d s m Q}, Fits → (Enter prog ctx 168 ⟨pf :: (pf + Nat.toU256 32) :: d :: s, m⟩ Q ↔
    Q (.returned ⟨sibsLen :: sibsAt :: s, m⟩))
  /-- It reverts when they do not fit. -/
  unfit : ∀ {d s m Q}, ¬ Fits → (∀ out, Q (.reverted out)) →
    Enter prog ctx 168 ⟨pf :: (pf + Nat.toU256 32) :: d :: s, m⟩ Q
  /-- The gap mask's words, lowest bit first. -/
  word : ∀ b, W b = reverse (Bytes.toU256 (ctx.calldata.sliceD ((32 * b).toU256 + maskAt).toNat 32 0))
  /-- The siblings. -/
  sib : ∀ i, sib i = Bytes.toU256 (ctx.calldata.sliceD ((32 * i).toU256 + sibsAt).toNat 32 0)

/-- Siblings that do not fit may revert. -/
def Reads.Unfit {ctx : CallContext} {pf : U256} {W sib : Nat → U256} (R : Reads ctx pf W sib)
    (Q : Res → Prop) : Prop := ¬ R.Fits → ∀ out, Q (.reverted out)

/-- The proof's place, with the sum the other way round. -/
theorem Reads.place' {ctx : CallContext} {pf : U256} {W sib : Nat → U256} (R : Reads ctx pf W sib) :
    Bytes.toU256 (ctx.calldata.sliceD 132 32 0) + Nat.toU256 4 = pf := by
  rw [← R.place]
  exact U256.toNat_inj _ _ (by rw [U256.toNat_add, U256.toNat_add, Nat.add_comm])

/-- The place of the siblings' head, as the code reads it. -/
theorem Reads.sibsPlace {ctx : CallContext} {pf : U256} {W sib : Nat → U256}
    (R : Reads ctx pf W sib) :
    Bytes.toU256 (ctx.calldata.sliceD 132 32 0) + Nat.toU256 36 = pf + Nat.toU256 32 := by
  rw [← R.place]
  refine U256.toNat_inj _ _ ?_
  simp (disch := omega) only [U256.toNat_add, toNat_word, Nat.lowBits_eq]
  omega

variable {ctx : CallContext} {pf : U256} {W sib : Nat → U256} {Q : Res → Prop} {m : Memory}
  {sb path t cur p64 pre ret post : U256} {s : List U256}

/-- The code's test of the last byte, with its operands the other way round. -/
theorem floats_check_left {h : U256} :
    ((Nat.toU256 2).eqCheck ((Nat.toU256 0xff).and h)).eqCheck 0 = 0 ↔ ¬ Floats h := by
  rw [U256.eqCheck_eq_zero_iff, U256.eqCheck_ne_zero_iff, word_and_comm, Floats, not_not, eq_comm]

/-- The part of the loop that joins, by its number. -/
theorem at_join {q : St} : Ends prog ctx t_3cb4_c80 q Q ↔ Enter prog ctx 80 q Q :=
  (Enter.of rfl).symm

/-- The loop's head, where `_climb` runs into it. -/
theorem at_loop {q : St} : Ends prog ctx t_3c4d_c169 q Q ↔ Enter prog ctx climbLoop q Q :=
  (Enter.of (show prog[climbLoop]? = some t_3c4d_c169 from rfl)).symm

/-- The part that goes on to the next level, by its number. -/
theorem at_advance {q : St} : Ends prog ctx t_3cbd_c81 q Q ↔ Enter prog ctx 81 q Q :=
  (Enter.of rfl).symm

/-- The part that skips empty siblings, by its number. -/
theorem at_skip {q : St} : Ends prog ctx t_3d84_c84 q Q ↔ Enter prog ctx 84 q Q :=
  (Enter.of rfl).symm

/-- **The end of a level**: `run` further, with the gap mask's word for the new place. -/
theorem advance (R : Reads ctx pf W sib) {lvl g run : Nat} (h2 : g < 2 ^ 64) (h3 : run ≤ 256) :
    Enter prog ctx 81 ⟨sb :: lvl.toU256 :: g.toU256 :: run.toU256 :: path :: pf :: cur :: t ::
      p64 :: W (g / 256) :: pre :: ret :: post :: s, m⟩ Q ↔
    Enter prog ctx climbLoop ⟨(lvl + run).toU256 :: path :: pf :: t :: cur ::
      (g + run).toU256 :: p64 :: W ((g + run) / 256) :: pre :: ret :: post :: s, m⟩ Q := by
  steps [code 81, code 82, R.mask, reverse_enter, Nat.toU256_add_toU256]
  have haddr : (Nat.toU256 1 <<< 253 - Nat.toU256 32).and (Nat.toU256 (g + run) >>> 3) =
      Nat.toU256 (32 * ((g + run) / 256)) := by
    refine U256.toNat_inj _ _ ?_
    rw [show Nat.toU256 1 <<< 253 - Nat.toU256 32 = Nat.toU256 (2 ^ 253 - 32) by decide +kernel,
      word_shr (by omega), U256.toNat_and, toNat_word (by omega),
      toNat_word (by omega), toNat_word (by omega), and_block (by omega) (by omega)]
    omega
  rw [haddr, ← R.word, Nat.add_comm run lvl, word_shr (by omega), word_shr (by omega)]
  simp only [word_sub_eq_zero (show (g + run) >>> 8 < 2 ^ 256 by omega)
    (show g >>> 8 < 2 ^ 256 by omega)]
  split
  · rename_i h; rw [show (g + run) / 256 = g / 256 by omega]
  · rfl

/-- **One level**: both hashes joined with `sb`. -/
theorem join_step (R : Reads ctx pf W sib) {lvl g : Nat} (h1 : lvl < 256) (h2 : g < 2 ^ 64) :
    ∃ m', Kept m m' ∧ (
      Enter prog ctx 80 ⟨sb :: lvl.toU256 :: g.toU256 :: (1 : Nat).toU256 :: path :: pf :: cur ::
        t :: p64 :: W (g / 256) :: pre :: ret :: post :: s, m⟩ Q ↔
      Enter prog ctx climbLoop ⟨(lvl + 1).toU256 :: path :: pf :: t :: cur :: (g + 1).toU256 ::
        p64 :: W ((g + 1) / 256) :: side path lvl sb pre :: ret :: side path lvl sb post :: s,
        m'⟩ Q) := by
  steps [code 80, code 83, join_enter, ↓at_advance, U256.eqCheck_eq_zero_iff,
    toNat_word (show lvl < 2 ^ 256 by omega), word_bit]
  by_cases h : path.toNat.testBit lvl
  · refine ⟨_, (Kept.join sb pre m).trans (Kept.join sb post _), ?_⟩
    rw [ite_eq_right (by simp), ite_eq_left (by rw [h]; decide +kernel), advance R h2 (by omega)]
    simp only [side, h, ite_true]
  · refine ⟨_, (Kept.join pre sb m).trans (Kept.join post sb _), ?_⟩
    rw [ite_eq_right (by simp), ite_eq_right (by rw [Bool.eq_false_iff.2 h]; decide +kernel),
      advance R h2 (by omega)]
    simp only [side, h, Bool.false_eq_true, ite_false]

/-- **Several levels at once** leave both hashes alone. -/
theorem pass_step (R : Reads ctx pf W sib) {lvl g run : Nat} (h1 : run ≠ 1) (h2 : g < 2 ^ 64)
    (h3 : run ≤ 256) :
    Enter prog ctx 80 ⟨sb :: lvl.toU256 :: g.toU256 :: run.toU256 :: path :: pf :: cur :: t ::
      p64 :: W (g / 256) :: pre :: ret :: post :: s, m⟩ Q ↔
    Enter prog ctx climbLoop ⟨(lvl + run).toU256 :: path :: pf :: t :: cur ::
      (g + run).toU256 :: p64 :: W ((g + run) / 256) :: pre :: ret :: post :: s, m⟩ Q := by
  have h : Nat.toU256 run ≠ Nat.toU256 1 := fun e => h1 (by
    have := congrArg U256.toNat e
    rwa [toNat_word (by omega), toNat_word (by omega)] at this)
  steps [code 80, ↓at_advance, U256.eqCheck_eq_zero_iff]
  rw [ite_eq_left h, advance R h2 h3]

/-- The code at a clear bit of the gap mask, when one of the hashes is an interior node's. -/
theorem one_step {x y z u : U256} {lvl g : Nat} :
    Enter prog ctx 84 ⟨x :: 0 :: y :: z :: lvl.toU256 :: g.toU256 :: u :: s, m⟩ Q ↔
    Enter prog ctx 80 ⟨u :: lvl.toU256 :: g.toU256 :: (1 : Nat).toU256 :: s, m⟩ Q := by
  steps [code 84, ↓at_join]
  rw [ite_eq_right (by decide +kernel)]

/-- **The skip** jumps over empty siblings only, and at least one. -/
theorem skip_step {lvl g t : Nat} {a f x w : U256} (h0 : t ≤ 256) (hl : lvl < t) (hf : f ≠ 0)
    (hb : w.toNat.testBit (g % 256) = false) :
    ∃ run, 1 ≤ run ∧ lvl + run ≤ t ∧ g % 256 + run ≤ 256 ∧
      (∀ j < run, w.toNat.testBit (g % 256 + j) = false) ∧
      (Enter prog ctx 84 ⟨a :: f :: w >>> (g % 256) :: Nat.toU256 (g % 256) :: lvl.toU256 ::
          g.toU256 :: x :: path :: pf :: cur :: t.toU256 :: p64 :: w :: pre :: ret :: post :: s,
          m⟩ Q ↔
        Enter prog ctx 80 ⟨x :: lvl.toU256 :: g.toU256 :: run.toU256 :: path :: pf :: cur ::
          t.toU256 :: p64 :: w :: pre :: ret :: post :: s, m⟩ Q) := by
  have hg : g % 256 < 256 := Nat.mod_lt _ (by omega)
  generalize g % 256 = o at hg hb ⊢
  -- the code takes the smaller of the run it found and the levels left
  have hmin (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 256) : ∃ run, run = min n (t - lvl) ∧ ∀ A B : Prop,
      (if (Nat.toU256 n).gtCheck (Nat.toU256 (t - lvl)) = 0 then A else B) ↔
        if run = n then A else B := by
    refine ⟨_, rfl, fun A B => ?_⟩
    have : (Nat.toU256 n).gtCheck (Nat.toU256 (t - lvl)) = 0 ↔ min n (t - lvl) = n := by
      rw [U256.gtCheck_eq_zero_iff, U256.lt_iff_toNat_lt_toNat, toNat_word (by omega),
        toNat_word (by omega)]
      omega
    simp only [this]
  have hf0 : f.eqCheck 0 = 0 := U256.eqCheck_eq_zero_iff.2 hf
  have hsub : Nat.toU256 t - Nat.toU256 lvl = Nat.toU256 (t - lvl) :=
    Nat.toU256_sub_toU256 (by omega) (by omega)
  have hsub' : Nat.toU256 256 - Nat.toU256 o = Nat.toU256 (256 - o) :=
    Nat.toU256_sub_toU256 (by omega) (by omega)
  by_cases hz : w >>> o = 0
  · -- nothing set in the rest of the word
    obtain ⟨run, hr, hc⟩ := hmin (256 - o) (by omega) (by omega)
    refine ⟨run, by omega, by omega, by omega, fun j _ => ?_, ?_⟩
    · have := congrArg U256.toNat hz
      rw [U256.toNat_shiftRight] at this
      rw [← Nat.testBit_shiftRight, this]
      exact Nat.zero_testBit j
    · steps [code 84, code 85, code 86, ↓at_join, hf0, hz, ite_true, hsub, hsub', hc]
      split
      · rename_i h; rw [h]
      · rw [show run = t - lvl by omega]
  · -- the lowest set bit ends the run
    have hn : (w >>> o).toNat ≠ 0 := fun h => hz (U256.toNat_inj _ _ h)
    obtain ⟨k, hk, hkb, hkl, hke⟩ := lowbit 256 _ hn (U256.toNat_lt _)
    have hx : ((Nat.toU256 0 - w >>> o).and (w >>> o)).toNat = 2 ^ k := by
      rw [U256.toNat_and, U256.toNat_sub, Nat.lowBits_eq, toNat_word (by omega), ← hke]
      congr 1
      have := U256.toNat_lt (w >>> o)
      omega
    have hne : (Nat.toU256 0 - w >>> o).and (w >>> o) ≠ 0 := fun h => by
      rw [h] at hx
      exact absurd hx.symm (Nat.ne_of_gt (Nat.two_pow_pos k))
    have h0k : k ≠ 0 := by
      rintro rfl
      rw [U256.toNat_shiftRight, Nat.testBit_shiftRight, Nat.add_zero, hb] at hkb
      cases hkb
    have hok : o + k < 256 := by
      by_contra h
      rw [U256.toNat_shiftRight, Nat.testBit_shiftRight, Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (U256.toNat_lt w) (Nat.pow_le_pow_right (by omega) (by omega)))] at hkb
      cases hkb
    obtain ⟨run, hr, hc⟩ := hmin k (by omega) (by omega)
    refine ⟨run, by omega, by omega, by omega, fun j hj => ?_, ?_⟩
    · rw [← Nat.testBit_shiftRight, ← U256.toNat_shiftRight]
      exact hkl j (by omega)
    · steps [code 84, code 85, code 86, ↓at_join, hf0, hz, ite_true, ite_false,
        msb_enter hne, hx, Nat.log2_two_pow, hsub, hc]
      split
      · rename_i h; rw [h]
      · rw [show run = t - lvl by omega]

/-- **The loop of `_climb` is the climb.**  From any state of its loop, the deployed code reverts
exactly where the climb refuses, and otherwise returns the climb's two hashes and leaves the cursor
where the climb left it. -/
theorem climb_loop (R : Reads ctx pf W sib) {t cur : Nat} (h0 : t ≤ 256) (h4 : cur < 2 ^ 64)
    (h5 : 64 ≤ cur) (hunfit : R.Unfit Q) :
    ∀ (k lvl g i : Nat) (pre post : U256) (m : Memory), t - lvl = k → lvl < 2 ^ 64 → g + k < 2 ^ 64 →
    i + k < 2 ^ 64 → m.wordAt (cur + 32) = i.toU256 →
    (climb path W sib k lvl g i pre post = none → ∀ out, Q (.reverted out)) →
    (∀ i' pre' post', climb path W sib k lvl g i pre post = some (i', pre', post') →
      ∀ m', Rest cur m m' → m'.wordAt cur = (g + k).toU256 → m'.wordAt (cur + 32) = i'.toU256 →
      m'.wordAt (cur + 64) = W ((g + k) / 256) → Q (.returned ⟨post' :: pre' :: s, m'⟩)) →
    Enter prog ctx climbLoop ⟨lvl.toU256 :: path :: pf :: t.toU256 :: cur.toU256 :: g.toU256 ::
      (cur + 64).toU256 :: W (g / 256) :: pre :: ret :: post :: s, m⟩ Q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro lvl g i pre post m ht hl hg hi hm hnone hsome
  cases k with
  | zero =>
    have hlt : (Nat.toU256 lvl).ltCheck (Nat.toU256 t) = 0 :=
      U256.ltCheck_eq_zero_of_toNat_le (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    steps [code climbLoop, hlt, ite_true]
    rw [toNat_word (by omega), toNat_word (by omega)]
    refine hsome i pre post rfl _ (fun a h1 h2 => ?_) ?_ ?_ ?_
    · rcases h2 with h2 | h2
      · rw [Memory.byteAt_write_of_lt (by omega), Memory.byteAt_write_of_lt (by omega)]
      · rw [Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega),
          Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega)]
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega),
        Memory.wordAt_write_self]; rfl
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega),
        Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega), hm]
    · rw [Memory.wordAt_write_self]; rfl
  | succ k =>
    have hlt : ¬ (Nat.toU256 lvl).ltCheck (Nat.toU256 t) = 0 :=
      U256.ltCheck_ne_zero_of_toNat_lt (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    have hgm : g % 256 < 256 := Nat.mod_lt _ (by omega)
    -- one level: join with `sb`, from memory `m1`, and go on
    have one : ∀ (sb : U256) (i1 : Nat) (m1 : Memory), i1 + k < 2 ^ 64 →
        m1.wordAt (cur + 32) = i1.toU256 → Rest cur m m1 →
        climb path W sib (k + 1) lvl g i pre post =
          climb path W sib k (lvl + 1) (g + 1) i1 (side path lvl sb pre) (side path lvl sb post) →
        Enter prog ctx 80 ⟨sb :: lvl.toU256 :: g.toU256 :: (1 : Nat).toU256 :: path :: pf ::
          cur.toU256 :: t.toU256 :: (cur + 64).toU256 :: W (g / 256) :: pre :: ret :: post :: s,
          m1⟩ Q := by
      intro sb i1 m1 hi1 hw hr he
      obtain ⟨m2, hk2, hiff⟩ := join_step R (Q := Q) (m := m1) (sb := sb) (path := path)
        (t := t.toU256) (cur := cur.toU256) (p64 := (cur + 64).toU256) (pre := pre) (ret := ret)
        (post := post) (s := s) (lvl := lvl) (g := g) (by omega) (by omega)
      refine hiff.2 (ih k (by omega) _ _ i1 _ _ m2 (by omega) (by omega) (by omega) hi1
        ((hk2.wordAt (by omega)).trans hw) ?_ ?_)
      · rw [← he]; exact hnone
      · rw [← he]
        intro i' p1 p2 h m' hr' w1 w2 w3
        refine hsome i' p1 p2 h m'
          (fun a h1 h2 => (hr' a h1 h2).trans ((hk2 a h1).trans (hr a h1 h2))) ?_ w2 ?_
        · rw [w1]; congr 1; omega
        · rw [w3]; congr 2; omega
    steps [code climbLoop, hlt, ite_false, word_and_255 (show g < 2 ^ 256 by omega),
      toNat_word (show g % 256 < 2 ^ 256 by omega), word_bit, Nat.toU256_add_toU256, ↓at_skip]
    by_cases hbit : (W (g / 256)).toNat.testBit (g % 256) = true
    · -- a set bit takes the next sibling
      have hs : Bytes.toU256 (ctx.calldata.sliceD
          (Nat.toU256 i <<< 5 + R.sibsAt).toNat 32 0) = sib i := by
        rw [R.sib, word_shl (by omega), show 2 ^ 5 * i = 32 * i from rfl]
      rw [ite_eq_left (by rw [hbit]; decide +kernel)]
      by_cases hfit : R.Fits
      case neg =>
        exact R.unfit hfit fun out => hunfit hfit out
      steps [R.sibs hfit, code 78, code 79, ↓at_join, Nat.toU256_add_toU256,
        toNat_word (show cur + 32 < 2 ^ 256 by omega), hm, hs, floats_check]
      have go (hn : ¬ (pre = 0 ∧ sib i ≠ 0 ∧ Floats (sib i))) :
          Enter prog ctx 80 ⟨sib i :: lvl.toU256 :: g.toU256 :: (1 : Nat).toU256 :: path :: pf ::
            cur.toU256 :: t.toU256 :: (cur + 64).toU256 :: W (g / 256) :: pre :: ret :: post :: s,
            (m.extend (cur + 32) 32).write (cur + 32) (Nat.toU256 (i + 1)).toBytes⟩ Q := by
        refine one (sib i) (i + 1) _ (by omega) (Memory.wordAt_write_self ..) (fun a _ h2 => ?_) ?_
        · rcases h2 with h2 | h2
          · rw [Memory.byteAt_write_of_lt (by omega), Memory.byteAt_extend]
          · rw [Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega),
              Memory.byteAt_extend]
        · rw [climb, ite_eq_left hbit, ite_eq_right hn]
      have stop (hy : pre = 0 ∧ sib i ≠ 0 ∧ Floats (sib i)) (out : Bytes) : Q (.reverted out) :=
        hnone (by rw [climb, ite_eq_left hbit, ite_eq_left hy]) out
      by_cases hp : pre = 0 <;> by_cases h0 : sib i = 0 <;> by_cases hf : Floats (sib i) <;>
        simp only [U256.eqCheck_eq_zero_iff, hp, h0, hf, evm_step, ne_eq, not_true_eq_false,
          not_false_eq_true, ite_true, ite_false, and_true, and_false, false_and,
          forall_const] at go stop ⊢ <;>
        first | exact go | exact stop _
    · -- a clear one takes the empty subtree, or many at once
      have hbit' := Bool.eq_false_iff.2 hbit
      have go : Enter prog ctx 80 ⟨Nat.toU256 0 :: lvl.toU256 :: g.toU256 :: (1 : Nat).toU256 ::
          path :: pf :: cur.toU256 :: t.toU256 :: (cur + 64).toU256 :: W (g / 256) :: pre :: ret ::
          post :: s, m⟩ Q := by
        refine one (Nat.toU256 0) i m (by omega) hm (fun _ _ _ => rfl) ?_
        rw [climb, ite_eq_right hbit, word_zero]
      rw [ite_eq_right (by rw [hbit']; decide +kernel)]
      simp only [floats_check_left]
      split
      · rename_i f1
        rw [floats_check_left.2 f1]
        exact one_step.2 go
      rename_i f1
      by_cases f2 : Floats post
      · obtain ⟨run, r1, r2, r3, r4, hiff⟩ := skip_step (ctx := ctx) (pf := pf) (Q := Q) (m := m)
          (a := post) (f := (((Nat.toU256 255).and post).eqCheck (Nat.toU256 2)).eqCheck 0)
          (x := Nat.toU256 0) (path := path) (cur := cur.toU256) (p64 := (cur + 64).toU256)
          (pre := pre) (ret := ret) (post := post) (s := s) h0 (show lvl < t by omega)
          (by rw [word_and_comm]; exact fun h => floats_check post |>.1 h f2) hbit'
        refine hiff.2 ?_
        by_cases h1 : run = 1
        · subst h1; exact go
        rw [pass_step R h1 (by omega) (by omega)]
        obtain ⟨k', hk'⟩ : ∃ k', k + 1 = run + k' := ⟨k + 1 - run, by omega⟩
        have he : climb path W sib (k + 1) lvl g i pre post =
            climb path W sib k' (lvl + run) (g + run) i pre post := by
          rw [hk']
          refine climb_skip run k' lvl g i pre post (not_not.1 f1) f2 fun j hj => ?_
          rw [show (g + j) / 256 = g / 256 by omega,
            show (g + j) % 256 = g % 256 + j by omega]
          exact r4 j hj
        refine ih k' (by omega) _ _ i _ _ m (by omega) (by omega) (by omega) (by omega) hm ?_ ?_
        · rw [← he]; exact hnone
        · rw [← he]
          intro i' p1 p2 h m' hr' w1 w2 w3
          refine hsome i' p1 p2 h m' hr' ?_ w2 ?_
          · rw [w1]; congr 1; omega
          · rw [w3]; congr 2; omega
      · rw [word_and_comm, (floats_check post).2 f2]
        exact one_step.2 go

/-- **`_climb` is the climb** from its level to its target.  The cursor in memory says how far the
gap mask is read, how many siblings are taken, and the gap mask's word. -/
theorem climb_enter (R : Reads ctx pf W sib) (hunfit : R.Unfit Q) {t cur k lvl g i : Nat} (h0 : t ≤ 256)
    (h4 : cur < 2 ^ 64) (h5 : 64 ≤ cur) (ht : t - lvl = k) (hl : lvl < 2 ^ 64)
    (hg : g + k < 2 ^ 64)
    (hi : i + k < 2 ^ 64) (hm0 : m.wordAt cur = g.toU256) (hm1 : m.wordAt (cur + 32) = i.toU256)
    (hm2 : m.wordAt (cur + 64) = W (g / 256))
    (hnone : climb path W sib k lvl g i pre post = none → ∀ out, Q (.reverted out))
    (hsome : ∀ i' pre' post', climb path W sib k lvl g i pre post = some (i', pre', post') →
      ∀ m', Rest cur m m' → m'.wordAt cur = (g + k).toU256 → m'.wordAt (cur + 32) = i'.toU256 →
      m'.wordAt (cur + 64) = W ((g + k) / 256) → Q (.returned ⟨post' :: pre' :: s, m'⟩)) :
    Enter prog ctx climbFn ⟨cur.toU256 :: path :: pre :: post :: lvl.toU256 :: t.toU256 :: pf ::
      ret :: s, m⟩ Q := by
  have hb (a : Nat) : ((m.extend cur 32).extend (cur + 64) 32).byteAt a = m.byteAt a := by
    rw [Memory.byteAt_extend, Memory.byteAt_extend]
  have hw (a : Nat) : ((m.extend cur 32).extend (cur + 64) 32).wordAt a = m.wordAt a :=
    Memory.wordAt_eq_of_agreeOn fun j _ _ => hb j
  have h := climb_loop R (Q := Q) (path := path) (ret := ret) (s := s) h0 h4 h5 hunfit k lvl g i pre post
    ((m.extend cur 32).extend (cur + 64) 32) ht hl hg hi ((hw _).trans hm1) hnone
    fun i' p1 p2 e m' hr => hsome i' p1 p2 e m' fun a h1 h2 => (hr a h1 h2).trans (hb a)
  steps [code climbFn, ↓at_loop, Nat.toU256_add_toU256, toNat_word (show cur < 2 ^ 256 by omega),
    toNat_word (show cur + 64 < 2 ^ 256 by omega), hm0]
  rw [show (m.extend cur 32).wordAt (cur + 64) = W (g / 256) from
    (Memory.wordAt_eq_of_agreeOn fun j _ _ => Memory.byteAt_extend ..).trans hm2]
  exact h

end Knomosis.StepVMRoot
