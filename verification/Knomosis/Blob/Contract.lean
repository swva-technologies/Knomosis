-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Blob.Opening

/-!
Knomosis.Blob.Contract: what `BlobActionSource.slots` returns (MV.2b).
-/

namespace Knomosis.Blob

open Jaune Blanc.Lift Knomosis.Evm Lift.BlobActionSource
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code room_enter size_enter sum_enter known

variable {im : Nat → U256} {ctx : Env} {s : List U256} {m : Memory} {content : U256} {first count at' len : ℕ} {code : ByteArray}
  {answers : U256 → Bytes → Option Bytes → Prop} {pre : Precompiles} {Q0 Q1 Q2 Q3 Q4 : Res → Prop}

/-- **A call of `slots`** for `count` slots from `first` on: an opening of `len` bytes, at `at'` in the call data. -/
structure Asks (ctx : Env) (content : U256) (first count at' len : ℕ) : Prop where
  /-- It names the function. -/
  selector : wordOf ctx 0 >>> 224 = Nat.toU256 0x9086386f
  /-- It pays nothing. -/
  value : ctx.value = 0
  /-- The blob's versioned hash. -/
  content : wordOf ctx 4 = content
  /-- The first slot. -/
  first : wordOf ctx 36 = first.toU256
  /-- The number of slots. -/
  count : wordOf ctx 68 = count.toU256
  /-- The opening's place. -/
  place : wordOf ctx 100 = (at' - 36).toU256
  /-- After the arguments. -/
  low : 132 ≤ at'
  /-- Its length. -/
  size : wordOf ctx (at' - 32) = len.toU256
  /-- It is there. -/
  high : at' + len ≤ ctx.calldata.length
  /-- The call data are no longer than any can be. -/
  short : ctx.calldata.length < 2 ^ 64

theorem slt_yes {a b : ℕ} (h : a < b) (hb : b < 2 ^ 255) : (Nat.toU256 a).sltCheck (Nat.toU256 b) = 1 := by
  have := (small_slt (a := a) (b := b) (by omega) hb).not.2 (by omega)
  unfold U256.sltCheck at *
  split at this
  · next h => rw [ite_eq_left h]
  · exact absurd rfl this

theorem enter1 {q : St} {Q : Res → Prop} : Enter (prog im) ctx 1 q Q ↔ Ends (prog im) ctx (t_009c_c1 im) q Q :=
  Enter.of (show (prog im)[1]? = some (t_009c_c1 im) from rfl)

theorem enter2 {q : St} {Q : Res → Prop} : Enter (prog im) ctx 2 q Q ↔ Ends (prog im) ctx (t_00a3_c2 im) q Q :=
  Enter.of (show (prog im)[2]? = some (t_00a3_c2 im) from rfl)

theorem enter3 {q : St} {Q : Res → Prop} : Enter (prog im) ctx 3 q Q ↔ Ends (prog im) ctx t_01d6_c3 q Q :=
  Enter.of (show (prog im)[3]? = some t_01d6_c3 from rfl)

/-- The cells that hold `count` slots from `first` on. -/
def cellsFor (first count : ℕ) : ℕ := (first + count - 1) / 16 - first / 16 + 1

/-- **The opening `o` shows the slots** `first` to `first + count - 1` of the blob with versioned hash `content`. -/
structure Shown (pre : Precompiles) (code : ByteArray) (content : U256) (first count : ℕ) (o : Bytes) : Prop where
  /-- There is one. -/
  some : 0 < count
  /-- The blob has them. -/
  inside : first + count ≤ 1024
  /-- The cells that hold them are the blob's. -/
  opens : Opens o (first / 16) (cellsFor first count) pre code content

theorem word_minus {k : ℕ} (h : 0 < k) : Nat.toU256 k + ~~~ Nat.toU256 0 = Nat.toU256 (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact word_pred' n

theorem refused {q : St} {Q : Res → Prop} (h : ∀ z, Q (.reverted z)) : Ends (prog im) ctx t_01d6_c3 q Q := by
  obtain ⟨s, m⟩ := q
  steps_in [t_01d6_c3]
  exact h _

/-- **The answer**: the slots' elements, as the ABI writes an array of words. -/
def written (o : Bytes) (first count : ℕ) : Bytes :=
  (Nat.toU256 32).toBytes ++ (Nat.toU256 (4 * count)).toBytes ++
    (List.range (4 * count)).flatMap fun i => (element o (cellsFor first count) (4 * (first % 16) + i)).toBytes

/-- Where a slot's elements begin in its cell. -/
theorem row_place {first : ℕ} : 1920 &&& 2 ^ 7 * first = 128 * (first % 16) := by
  rw [show 1920 = 15 <<< 7 by rfl, Nat.mul_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_and_distrib, Nat.and_comm, show 15 = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  omega

theorem part_of {cd : Bytes} {a len b n : ℕ} (h : b + n ≤ len) : (cd.sliceD a len 0).sliceD b n 0 = cd.sliceD (a + b) n 0 := by
  rw [sliceD_eq_map _ b, sliceD_eq_map _ (a + b)]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  rw [sliceD_eq_map, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; omega), List.getElem_map, List.getElem_range, Nat.add_assoc]

/-- The words of a stretch of call data are its bytes. -/
theorem words_eq {cd : Bytes} {a len b n : ℕ} (h : b + 32 * n ≤ len) :
    ((List.range n).flatMap fun i => (wordIn (cd.sliceD a len 0) (b + 32 * i)).toBytes) = cd.sliceD (a + b) (32 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih (by omega), List.flatMap_singleton, wordIn, part_of (by omega), Bytes.toBytes_toU256 _ (by rw [sliceD_eq_map, List.length_map, List.length_range]),
      sliceD_eq_map, sliceD_eq_map, sliceD_eq_map, show 32 * (n + 1) = 32 * n + 32 by omega, List.range_add, List.map_append, List.map_map]
    congr 2
    funext i
    rw [Function.comp_apply]; congr 1; omega

theorem at_loop {q : St} {Q : Res → Prop} : Ends (prog im) ctx t_019b_c2 q Q ↔ Enter (prog im) ctx 26 q Q :=
  (Enter.of (show (prog im)[26]? = some t_019b_c2 from rfl)).symm

theorem loop_enter {m : Memory} {Q : Res → Prop} {n f g i : ℕ} {xs : Bytes} (hi : i ≤ n) (hn : n ≤ 4096) (hx : xs.length = 32 * n) (hg : f + 32 * n + 32 ≤ g) (hb : g < 2 ^ 64)
    (h1 : Laid m (f + 32) xs) (h2 : Laid m g ((Nat.toU256 32).toBytes ++ n.toU256.toBytes ++ xs.take (32 * i)))
    (good : Q (.finished ((Nat.toU256 32).toBytes ++ n.toU256.toBytes ++ xs))) :
    Enter (prog im) ctx 26 ⟨i.toU256 :: n.toU256 :: (f + 32 + 32 * i).toU256 :: (g + 64 + 32 * i).toU256 :: g.toU256 :: g.toU256 :: s, m⟩ Q := by
  rw [fn 26 t_019b_c26]
  steps_in [t_019b_c26, lt_zero (a := i) (b := n) (by omega) (by omega)]
  by_cases h : i < n
  · steps_in [h, not_true_eq_false, ite_false, t_01a9_c26]
    rw [show 1 + i = i + 1 by omega, show f + 32 + 32 * i + 32 = f + 32 + 32 * (i + 1) by omega, show 32 + (g + 64 + 32 * i) = g + 64 + 32 * (i + 1) by omega]
    refine loop_enter (i := i + 1) (n := n) (f := f) (g := g) (xs := xs) (by omega) hn hx hg hb ?_ ?_ good
    · rw [laid_after (by rw [hx]; omega), laid_extend]; exact h1
    have e : (m.wordAt (f + 32 + 32 * i)).toBytes = (xs.drop (32 * i)).take 32 := by
      refine List.ext_getElem (by rw [U256.length_toBytes, List.length_take, List.length_drop]; omega) fun k k1 k2 => ?_
      rw [U256.length_toBytes] at k1
      rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, wordAt_getD _ _ k1, Nat.add_assoc, h1 _ (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt k1, List.getElem?_drop]
    rw [show 32 * (i + 1) = 32 * i + 32 by omega, List.take_add, ← List.append_assoc]
    have l : ((Nat.toU256 32).toBytes ++ n.toU256.toBytes ++ xs.take (32 * i)).length = 64 + 32 * i := by
      rw [List.length_append, List.length_append, U256.length_toBytes, U256.length_toBytes, List.length_take]; omega
    refine Laid.append (b := g + 64 + 32 * i) ?_ ?_ (by rw [l]; omega)
    · rw [laid_after (by rw [l]; omega), laid_extend]; exact h2
    · rw [e]; exact laid_write
  · steps_in [h, not_false_eq_true, ite_true, t_01a3_c26]
    obtain rfl : i = n := by omega
    rw [List.take_of_length_le (by omega)] at h2
    rw [StepVMRoot.word_sub (show g ≤ g + 64 + 32 * i by omega) (by omega), toNat_word (by omega)]
    have l : ((Nat.toU256 32).toBytes ++ i.toU256.toBytes ++ xs).length = g + 64 + 32 * i - g := by
      rw [List.length_append, List.length_append, U256.length_toBytes, U256.length_toBytes]; omega
    rw [← l, laid_read h2]
    exact good
termination_by n - i

/-- The elements go to memory, and from there into the answer. -/
theorem answer_ends {Q : Res → Prop} {f cells : ℕ} (hf : m.wordAt 64 = f.toU256) (h0 : 96 ≤ f) (h1 : f < 2 ^ 63) (h2 : first + count ≤ 1024) (h3 : cells ≤ 64)
    (hs : at' + len ≤ ctx.calldata.length) (hs' : ctx.calldata.length < 2 ^ 64) (hlen : len = 128 * (cells + 1) + 2048 * cells) (hc : first % 16 + count ≤ 16 * cells) (hat : 132 ≤ at')
    (good : Q (.finished ((Nat.toU256 32).toBytes ++ (Nat.toU256 (4 * count)).toBytes ++
      (List.range (4 * count)).flatMap fun i => (element (ctx.calldata.sliceD at' len 0) cells (4 * (first % 16) + i)).toBytes))) :
    Ends (prog im) ctx t_010c_c2 ⟨Nat.toU256 1 :: first.toU256 :: (at' - 36).toU256 :: cells.toU256 :: count.toU256 :: s, m⟩ Q := by
  steps_in [t_010c_c2, not_zero, t_0112_c2]
  rw [ite_eq_left (sub_eq_zero_iff.2 (sub_eq_zero_iff.1 (fits (x := count) (k := 254) (by omega) (by omega))).symm), show Nat.toU256 count <<< 2 = (4 * count).toU256 from (word_shl (a := count) (k := 2) (by omega)).trans (congrArg _ (by omega))]
  steps_in [ite_true, t_0127_c2, size_enter, t_0135_c2, hf, room_enter, t_0143_c2, t_014b_c2, start_enter, t_015d_c2,
    word_shl (a := first) (k := 7) (by omega), row_place]
  rw [sum_enter (by omega)]
  generalize hX : Memory.write _ (f + 32) _ = X
  have x1 : X.wordAt 64 = (f + (32 * (4 * count) + 32)).toU256 := by
    subst hX; simp (disch := omega) only [word_before, wordAt_same]
  have x2 : X.wordAt f = (4 * count).toU256 := by
    subst hX; simp (disch := omega) only [word_before, wordAt_same]
  steps_in [t_0176_c2, wordAt_extend, x2, at_loop, word_shl (a := 4 * count) (k := 5) (by omega), show 4 * count * 2 ^ 5 = 32 * (4 * count) by omega]
  generalize hE : List.sliceD ctx.calldata _ (32 * (4 * count)) 0 = E
  generalize hY : Memory.write _ (f + 32) E = Y
  have y1 : Y.wordAt 64 = (f + (32 * (4 * count) + 32)).toU256 := by
    subst hY; simp (disch := omega) only [word_before, wordAt_extend, x1]
  have y2 : Y.wordAt f = (4 * count).toU256 := by
    subst hY; simp (disch := omega) only [word_before, wordAt_extend, x2]
  steps_in [y1, y2]
  have e : E = (List.range (4 * count)).flatMap fun i => (element (ctx.calldata.sliceD at' len 0) cells (4 * (first % 16) + i)).toBytes := by
    subst hE
    rw [show at' - 36 + (128 * (cells + 1) + 128 * (first % 16)) + 36 = at' + (128 * (cells + 1) + 128 * (first % 16)) by omega, ← words_eq (len := len) (by omega)]
    refine List.flatMap_congr fun i _ => ?_
    rw [element]; congr 2; omega
  have l : E.length = 32 * (4 * count) := by subst hE; rw [sliceD_eq_map, List.length_map, List.length_range]
  have g1 : Laid Y (f + 32) E := by subst hY; exact laid_write
  refine loop_enter (i := 0) (by omega) (by omega) l (by omega) (by omega) ?_ ?_ (e ▸ good)
  · still_laid; exact g1
  · rw [Nat.mul_zero, List.take_zero, List.append_nil]
    refine Laid.append (b := f + (32 * (4 * count) + 32) + 32) ?_ laid_write (by rw [U256.length_toBytes])
    rw [laid_after (by rw [U256.length_toBytes]), laid_extend]; exact laid_write

theorem slots_enter (A : Asks ctx content first count at' len) (h1 : first < 2 ^ 256) (h2 : count < 2 ^ 256) (hn : ctx.answer = none) (P : Placed im ctx code) (hA : Precompiled answers pre)
    (a4 : Asking (prog im) ctx answers Q4 Q3) (a3 : Asking (prog im) ctx answers Q3 Q2) (a2 : Asking (prog im) ctx answers Q2 Q1)
    (a1 : Asking (prog im) ctx answers Q1 Q0) (n1 : ∀ r, Q0 r → Q1 r) (n2 : ∀ r, Q1 r → Q2 r) (n3 : ∀ r, Q2 r → Q3 r) (n4 : ∀ r, Q3 r → Q4 r)
    (hK : keccakBytes (commitmentX (ctx.calldata.sliceD at' len 0)) = keccakBytes (List.replicate 48 0) → commitmentX (ctx.calldata.sliceD at' len 0) = List.replicate 48 0)
    (good : Shown pre code content first count (ctx.calldata.sliceD at' len 0) → Q0 (.finished (written (ctx.calldata.sliceD at' len 0) first count)))
    (bad : ¬ Shown pre code content first count (ctx.calldata.sliceD at' len 0) ∨ (∃ t i, answers t i none) → ∀ z, Q0 (.reverted z)) :
    Enter (prog im) ctx 0 ⟨[], .empty⟩ Q4 := by
  have up : ∀ r, Q0 r → Q4 r := fun r h => n4 r (n3 r (n2 r (n1 r h)))
  rw [Enter.of (show (prog im)[0]? = some (t_0000_c0 im) from rfl)]
  have hs := A.short
  have hh := A.high
  have hlo := A.low
  have sel := A.selector
  unfold wordOf at sel
  have e4 : (Nat.toU256 ctx.calldata.length).ltCheck (Nat.toU256 4) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
  have d1 : wordOf ctx 4 = Bytes.toU256 (ctx.calldata.sliceD 4 32 0) := rfl
  steps_in [t_0000_c0, e4, is_zero, one, ite_false, t_0013_c0, sel]
  rw [ite_eq_left (by decide +kernel)]
  steps_in [t_0025_c0]
  rw [ite_eq_left (by decide +kernel)]
  steps_in [t_0031_c0]
  rw [ite_eq_right (by decide +kernel)]
  steps_in [t_003e_c0, A.value, t_0044_c0]
  have e1 : ~~~ Nat.toU256 3 + ctx.calldata.length.toU256 = (ctx.calldata.length - 4).toU256 := lit_sub' (by omega) (by omega)
  have p1 := A.place
  have p2 := A.content
  have p3 := A.first
  have p4 := A.count
  have p5 := A.size
  unfold wordOf at p1 p2 p3 p4 p5
  rw [e1, ite_eq_left ((small_slt (by omega) (by omega)).2 (by omega))]
  steps_in [t_0050_c0, p1, p2, p3, p4]
  rw [ite_eq_left (gt_zero (by omega) (by decide) |>.2 (by omega))]
  steps_in [t_0068_c0]
  rw [show at' - 36 + 35 = at' - 1 by omega, ite_eq_left (by rw [slt_yes (by omega) (by omega)]; decide +kernel)]
  steps_in [t_0073_c0, show 4 + (at' - 36) = at' - 32 by omega, p5]
  rw [ite_eq_left (gt_zero (by omega) (by decide) |>.2 (by omega))]
  steps_in [t_0088_c0, show at' - 36 + len + 36 = at' + len by omega]
  rw [ite_eq_left (gt_zero (by omega) (by omega) |>.2 (by omega))]
  steps_in [t_0094_c0, yes_zero h2, z1, yes_eq_zero, not_not]
  have hm : (Memory.empty.write 64 (Nat.toU256 384).toBytes).wordAt 64 = Nat.toU256 384 := wordAt_same rfl
  have hm' : (Memory.empty.write 64 (Nat.toU256 384).toBytes).wordAt 96 = 0 := by rw [wordAt_other (by decide)]; decide +kernel
  generalize Memory.empty.write 64 (Nat.toU256 384).toBytes = m0 at *
  by_cases c1 : count = 0
  · steps_in [c1, z1, yes_eq_zero, not_not, not_true_eq_false, ite_false, ite_true, t_009c_c1, enter2, enter3, t_00a3_c2]
    exact refused fun z => up _ (bad (.inl fun h => by have := h.some; omega) z)
  steps_in [c1, z1, yes_eq_zero, not_not, not_false_eq_true, ite_false, ite_true, t_01fb_c0, enter1, yes_lt h1 (show 1024 < 2 ^ 256 by decide)]
  by_cases c2 : first < 1024
  · steps_in [c2, z1, yes_eq_zero, not_not, not_false_eq_true, not_true_eq_false, ite_false, ite_true, t_009c_c1, enter2, enter3, t_00a3_c2, t_01e5_c1,
      StepVMRoot.word_sub (show first ≤ 1024 by omega) (by decide), gt_zero (a := 1024 - first) (b := 1024) (by omega) (by omega), show 1024 - first ≤ 1024 by omega, t_01f5_c1,
      yes_gt h2 (show 1024 - first < 2 ^ 256 by omega)]
    by_cases c3 : 1024 - first < count
    · steps_in [c3, not_true_eq_false, ite_false]
      exact refused fun z => up _ (bad (.inl fun h => by have := h.inside; omega) z)
    steps_in [c3, not_false_eq_true, not_true_eq_false, ite_false, ite_true, t_00a8_c2, sum_enter, word_shr (a := first) (k := 4) h1, t_00b5_c2, show Nat.toU256 (first + count) + ~~~ Nat.toU256 0 = (first + count - 1).toU256 from word_minus (by omega)]
    rw [ite_eq_left (gt_zero (by omega) (by omega) |>.2 (by omega))]
    steps_in [t_00c1_c2, word_shr (a := first + count - 1) (k := 4) (by omega), Nat.shiftRight_eq_div_pow, StepVMRoot.word_sub (show first / 2 ^ 4 ≤ (first + count - 1) / 2 ^ 4 by omega) (by omega)]
    rw [ite_eq_left (gt_zero (by omega) (by omega) |>.2 (by omega))]
    steps_in [t_00cf_c2]
    rw [ite_eq_left (gt_zero (by omega) (by omega) |>.2 (by omega))]
    steps_in [t_00da_c2, p2]
    rw [show at' - 36 + 36 = at' by omega, show Bytes.toU256 (im 0).toBytes = im 0 from U256.toU256_toBytes _]
    have hcell : (first + count - 1) / 2 ^ 4 - first / 2 ^ 4 + 1 = cellsFor first count := rfl
    rw [hcell]
    have hcell' : cellsFor first count = (first + count - 1) / 16 - first / 16 + 1 := rfl
    refine verify_enter hn P hA a4.call a3.call a2.call a1.call (then_imp n1) (then_imp n2) (then_imp n3) (then_imp n4) hm hm' (by omega) (by omega) rfl A.high A.short hK
      (fun O M f hf h0 h3 => ?_) fun h => ⟨fun M => ?_, fun z => bad (h.imp (fun h S => h S.opens) id) z⟩
    · have := O.length
      rw [sliceD_eq_map, List.length_map, List.length_range] at this
      refine answer_ends hf (by omega) h3 (by omega) (by omega) A.high A.short this (by omega) A.low (good ⟨by omega, by omega, O⟩)
    · steps_in [t_010c_c2]
      rw [enter3]
      exact refused (bad (h.imp (fun h S => h S.opens) id))
  · steps_in [c2, z1, yes_eq_zero, not_not, not_false_eq_true, not_true_eq_false, ite_false, ite_true, t_009c_c1, enter2, enter3, t_00a3_c2]
    exact refused fun z => up _ (bad (.inl fun h => by have := h.inside; omega) z)

end Knomosis.Blob
