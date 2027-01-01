-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Question

/-!
Knomosis.StepVMRoot.Reply: how `planStep` asks the contracts of the laws,
and takes in their answers (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof

variable {ctx : Env} {Q : Res → Prop} {m m' M : Memory} {s : List U256}

/-- **The answer of the laws**: whether everything fits, whether the law applies, and the sixteen records
after the step. -/
def reply (fits ok : Prop) [Decidable fits] [Decidable ok] (rs : Nat → Bytes) : Bytes :=
  (yes fits).toBytes ++ ((yes ok).toBytes ++ ((Nat.toU256 96).toBytes ++
    (itemHeads (fun j => bytesArg (rs j)) 16 16 ++ itemBytes (fun j => bytesArg (rs j)) 16)))

/-- A string among others. -/
theorem Wrote.right {p : Nat} {xs ys : Bytes} (h : Wrote m p (xs ++ ys)) : Wrote m (p + xs.length) ys :=
  fun i hi => by
    rw [Nat.add_assoc, h _ (by rw [List.length_append]; omega), List.getD_append_right _ _ _ _ (by omega),
      Nat.add_sub_cancel_left]

/-- A word, read back. -/
theorem Wrote.wordAt {p : Nat} {w : U256} (h : Wrote m p w.toBytes) : m.wordAt p = w := by
  rw [← Memory.wordAt_write_self m p w]
  refine Memory.wordAt_eq_of_agreeOn fun j h1 h2 => ?_
  have := h (j - p) (by rw [U256.length_toBytes]; omega)
  rw [show p + (j - p) = j by omega] at this
  rw [this, Memory.byteAt_write_in h1 (by rw [U256.length_toBytes]; exact h2)]

/-- A `bytes`, read back. -/
theorem Wrote.str {p : Nat} {xs : Bytes} (h : Wrote m p (StepVMRoot.bytesArg xs)) : Str m p xs := by
  refine ⟨h.left.wordAt, fun i hi => ?_⟩
  have := h.right.left i hi
  rwa [U256.length_toBytes] at this

/-- String `j` among the first `n`. -/
theorem itemBytes_split (arg : Nat → Bytes) {j n : Nat} (hj : j < n) :
    ∃ ys, itemBytes arg n = itemBytes arg j ++ (arg j ++ ys) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [itemBytes_succ]
    by_cases h : j = n
    · exact ⟨[], by rw [h, List.append_nil]⟩
    · obtain ⟨ys, h⟩ := ih (by omega)
      exact ⟨ys ++ arg n, by rw [h]; simp only [List.append_assoc]⟩

/-- Its place among the places. -/
theorem itemHeads_split (arg : Nat → Bytes) (k : Nat) {j n : Nat} (hj : j < n) :
    ∃ ys, itemHeads arg k n = itemHeads arg k j ++ ((32 * k + (itemBytes arg j).length).toU256.toBytes ++ ys) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [itemHeads_succ]
    by_cases h : j = n
    · exact ⟨[], by rw [h, List.append_nil]⟩
    · obtain ⟨ys, h⟩ := ih (by omega)
      exact ⟨ys ++ (32 * k + (itemBytes arg n).length).toU256.toBytes, by rw [h]; simp only [List.append_assoc]⟩

/-- How long the answer is. -/
theorem reply_length {E ok : Prop} [Decidable E] [Decidable ok] {rs : Nat → Bytes} :
    (reply E ok rs).length = 608 + (itemBytes (fun j => bytesArg (rs j)) 16).length := by
  simp only [reply, List.length_append, U256.length_toBytes, itemHeads_length]
  omega

/-- It is a whole number of words. -/
theorem itemBytes_words (rs : Nat → Bytes) (n : Nat) : (itemBytes (fun j => bytesArg (rs j)) n).length % 32 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [itemBytes_succ, List.length_append, bytesArg_length]; omega

/-- The signed comparison of small numbers. -/
theorem small_slt {a b : Nat} (ha : a < 2 ^ 255) (hb : b < 2 ^ 255) :
    a.toU256.sltCheck b.toU256 = 0 ↔ b ≤ a := by
  rw [U256.sltCheck_eq_zero_iff, toInt_small (by rwa [toNat_word (by omega)]),
    toInt_small (by rwa [toNat_word (by omega)]), toNat_word (by omega), toNat_word (by omega)]
  omega

theorem word_sub {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 256) : a.toU256 - b.toU256 = (a - b).toU256 := by
  refine eq_word ?_
  rw [U256.toNat_sub, toNat_word ha, toNat_word (by omega), Nat.lowBits_eq]
  omega

/-- The size of a `bytes` of `l` bytes. -/
theorem sizeOf_enter {l : Nat} {ret : U256} (hl : l < 2 ^ 63) :
    Enter prog ctx 236 ⟨l.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(32 + (l + 31) / 32 * 32).toU256 :: s, m⟩) := by
  have h1 : (Nat.toU256 l).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by
    rw [gt_mask64, toNat_word (by omega)]; omega
  have h2 : Nat.toU256 32 + (~~~ Nat.toU256 31).and (Nat.toU256 (31 + l)) =
      (32 + (l + 31) / 32 * 32).toU256 := by
    refine eq_word ?_
    rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel,
      U256.toNat_add, U256.toNat_and, toNat_word (by omega),
      toNat_word (by omega), toNat_word (by omega), and_block (by omega) (by omega),
      Nat.lowBits_eq]
    omega
  steps [code 236, h1, ite_true, Nat.toU256_add_toU256, h2]

/-- The first `i` records, taken in: their places at `e`, and they past those. -/
def TakenIn (M : Memory) (e g : Nat) (rs : Nat → Bytes) (i : Nat) : Prop :=
  ∀ j < i, ∃ t, M.wordAt (e + 32 * j) = Nat.toU256 t ∧ Held M g t (rs j) ∧ e + 512 ≤ t

/-- What taking in record `i` writes. -/
def tookIn (M : Memory) (g g' a q : Nat) (xs : Bytes) : Memory :=
  (((((M.write 64 g'.toU256.toBytes).write g xs.length.toU256.toBytes).extend q xs.length).write (g + 32) xs).write
    (g + xs.length + 32) (Nat.toU256 0).toBytes).write a g.toU256.toBytes

/-- They stay when memory grows. -/
theorem TakenIn.extend {e g i a k : Nat} {rs : Nat → Bytes} (h : TakenIn M e g rs i) :
    TakenIn (M.extend a k) e g rs i := fun j hj =>
  let ⟨t, a1, a2, a3⟩ := h j hj
  ⟨t, (Same.extend.wordAt (Nat.le_refl _) (Nat.le_refl _)).trans a1, ⟨a2.str.same .extend, a2.low, a2.high⟩, a3⟩

/-- One more. -/
theorem TakenIn.next {e g g' f i q : Nat} {rs : Nat → Bytes} (h : TakenIn M e g rs i) (hf : Free m f) (hi : i < 16)
    (hG : Grown m M f g) (he : f ≤ e) (hg : e + 512 ≤ g) (hg' : g + 32 + (rs i).length ≤ g') (ht : g' < 2 ^ 64) :
    Grown m (tookIn M g g' (e + 32 * i) q (rs i)) f g' ∧ Same M (tookIn M g g' (e + 32 * i) q (rs i)) 96 (e - 96) ∧
      TakenIn (tookIn M g g' (e + 32 * i) q (rs i)) e g' rs (i + 1) := by
  have h0 := hf.low
  have hfree := hG.free
  have h64 : Same (M.write 64 g'.toU256.toBytes) (tookIn M g g' (e + 32 * i) q (rs i)) 64 32 := by
    unfold tookIn; untouched
  have hlow : Same M (tookIn M g g' (e + 32 * i) q (rs i)) 96 (e - 96) := by
    unfold tookIn; untouched
  have hstr : Str (tookIn M g g' (e + 32 * i) q (rs i)) g (rs i) := by
    have hw : Wrote (tookIn M g g' (e + 32 * i) q (rs i)) g (rs i).length.toU256.toBytes := by
      unfold tookIn; wrote
    refine ⟨hw.wordAt, ?_⟩
    change Wrote _ (g + 32) (rs i)
    unfold tookIn; wrote
  have hword : (tookIn M g g' (e + 32 * i) q (rs i)).wordAt (e + 32 * i) = g.toU256 := Memory.wordAt_write_self ..
  have hold : Same M (tookIn M g g' (e + 32 * i) q (rs i)) (e + 512) (g - (e + 512)) := by
    unfold tookIn; untouched
  have harr (j) (hj : j < i) : Same M (tookIn M g g' (e + 32 * i) q (rs i)) (e + 32 * j) 32 := by
    unfold tookIn; untouched
  generalize tookIn M g g' (e + 32 * i) q (rs i) = N at *
  refine ⟨⟨⟨(h64.wordAt (Nat.le_refl _) (Nat.le_refl _)).trans (Memory.wordAt_write_self ..), by omega, ht,
    (hlow.wordAt (Nat.le_refl _) (by omega)).trans hfree.zero⟩, by omega,
    hG.same.trans (hlow.part (Nat.le_refl _) (by omega))⟩, hlow, fun j hj => ?_⟩
  by_cases hji : j = i
  · subst hji
    exact ⟨g, hword, ⟨hstr, by omega, hg'⟩, hg⟩
  · obtain ⟨t, a1, a2, a3⟩ := h j (by omega)
    have ah := a2.high
    exact ⟨t, ((harr j (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans a1,
      ⟨a2.str.same (hold.part a3 (by omega)), a2.low, by omega⟩, a3⟩

/-- One round of the loop: record `i`, whose bytes begin `512 + c` past the places. -/
theorem reply_round {z1 z2 z3 : U256} {e f g c i : Nat} {xs : Bytes} (hi : i < 16) (h0 : 128 ≤ f)
    (hg : e ≤ g) (hg' : g < 2 ^ 63) (hp : M.wordAt 64 = g.toU256)
    (w1 : M.wordAt (f + 96 + 32 * i) = (512 + c).toU256) (hstr : Str M (f + 96 + (512 + c)) xs)
    (hin : f + 96 + (512 + c) + 32 + xs.length ≤ e)
    (h : Enter prog ctx 266 ⟨(e + 32 * (i + 1)).toU256 :: (f + 96).toU256 :: (f + 96 + 32 * (i + 1)).toU256 ::
        (f + 96 + 512).toU256 :: e.toU256 :: e.toU256 :: z1 :: z2 :: z3 :: s,
        tookIn (((M.extend (f + 96 + 32 * i) 32).extend (f + 96 + (512 + c)) 32).extend 64 32) g
          (g + (32 + (xs.length + 31) / 32 * 32)) (e + 32 * i) (f + 96 + (512 + c) + 32) xs⟩ Q) :
    Enter prog ctx 266 ⟨(e + 32 * i).toU256 :: (f + 96).toU256 :: (f + 96 + 32 * i).toU256 ::
        (f + 96 + 512).toU256 :: e.toU256 :: e.toU256 :: z1 :: z2 :: z3 :: s, M⟩ Q := by
  have hlt : ¬ (f + 96 + 32 * i).toU256.ltCheck (f + 96 + 512).toU256 = 0 :=
    U256.ltCheck_ne_zero_of_toNat_lt (by
      rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  have c1 : (512 + c).toU256.gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by
    rw [gt_mask64, toNat_word (by omega)]; omega
  have c2 : ((f + 96 + (512 + c) + 31).toU256.sltCheck e.toU256).eqCheck 0 = 0 := by
    rw [U256.eqCheck_eq_zero_iff, ne_eq, small_slt (by omega) (by omega)]; omega
  have c3 : (f + 96 + (512 + c) + xs.length + 32).toU256.gtCheck e.toU256 = 0 := by
    refine U256.gtCheck_eq_zero_of_toNat_le ?_
    rw [toNat_word (by omega), toNat_word (by omega)]; omega
  have hroom {M' : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := 
    room_enter (ctx := ctx) (m := M') (p := g) (n := 32 + (xs.length + 31) / 32 * 32) (ret := r) (s := s')
      (Q := Q') (by omega)
  have hbytes : Wrote M (f + 96 + (512 + c) + 32) xs := hstr.2
  have hround : (32 + (xs.length + 31) / 32 * 32 + 31) / 32 * 32 = 32 + (xs.length + 31) / 32 * 32 := by
    omega
  rw [code 266]
  steps_mem [hlt, ite_false, w1, c1, c2, ite_true, hstr.1]
  steps_mem [c3, ite_true, sizeOf_enter (ctx := ctx) (show xs.length < 2 ^ 63 by omega),
    hp, hroom, hround]
  rw [Wrote.read (p := f + 96 + (512 + c) + 32) ?_]
  swap
  · exact hbytes.same (by untouched)
  exact h

/-- Where record `i` stands in the answer. -/
theorem reply_item {E ok : Prop} [Decidable E] [Decidable ok] {rs : Nat → Bytes} {f i : Nat} (hw : Wrote M f (reply E ok rs)) (hi : i < 16) :
    M.wordAt (f + 96 + 32 * i) = (512 + (itemBytes (fun j => bytesArg (rs j)) i).length).toU256 ∧
      Str M (f + 96 + (512 + (itemBytes (fun j => bytesArg (rs j)) i).length)) (rs i) ∧
      (itemBytes (fun j => bytesArg (rs j)) i).length + (32 + ((rs i).length + 31) / 32 * 32) ≤
        (itemBytes (fun j => bytesArg (rs j)) 16).length := by
  obtain ⟨ys, hys⟩ := itemBytes_split (fun j => bytesArg (rs j)) hi
  obtain ⟨zs, hzs⟩ := itemHeads_split (fun j => bytesArg (rs j)) 16 hi
  have hil := congrArg List.length hys
  simp only [List.length_append, bytesArg_length] at hil
  have hr := hw.right.right.right
  refine ⟨?_, ?_, by omega⟩
  · have := (hzs ▸ hr.left).right.left.wordAt
    rwa [U256.length_toBytes, U256.length_toBytes, U256.length_toBytes, itemHeads_length] at this
  · have := (hys ▸ hr.right).right.left.str
    rwa [U256.length_toBytes, U256.length_toBytes, U256.length_toBytes, itemHeads_length, Nat.add_assoc (f + 32 + 32 + 32)] at this

/-- **The records taken in**, from record `i` on.  The answer stands at `f`, and free memory began at its
end. -/
theorem reply_loop {ret : U256} {E ok : Prop} [Decidable E] [Decidable ok] {rs : Nat → Bytes} {f e : Nat} (hf : Free m e)
    (h0 : 128 ≤ f) (hf' : f < 2 ^ 62) (he : e = f + (reply E ok rs).length) (hl : (reply E ok rs).length < 2 ^ 40)
    (h : ∀ M f', Grown m M e f' → f' ≤ e + (reply E ok rs).length → TakenIn M e f' rs 16 → e + 512 ≤ f' →
      Q (.returned ⟨e.toU256 :: yes ok :: yes E :: s, M⟩)) :
    ∀ (d i : Nat) (M : Memory) (g : Nat), i + d = 16 → g = e + 512 + (itemBytes (fun j => bytesArg (rs j)) i).length →
      Grown m M e g → Wrote M f (reply E ok rs) → TakenIn M e g rs i →
      Enter prog ctx 266 ⟨(e + 32 * i).toU256 :: (f + 96).toU256 :: (f + 96 + 32 * i).toU256 ::
        (f + 96 + 512).toU256 :: e.toU256 :: e.toU256 :: ret :: yes ok :: yes E :: s, M⟩ Q := by
  have hlen := reply_length (E := E) (ok := ok) (rs := rs)
  intro d
  induction d with
  | zero =>
    intro i M g hi hg hG hw hrec
    obtain rfl : i = 16 := by omega
    have hlt : (f + 96 + 32 * 16).toU256.ltCheck (f + 96 + 512).toU256 = 0 := U256.ltCheck_eq_zero_of_toNat_le (Nat.le_refl _)
    rw [code 266]
    steps_mem [hlt, ite_true]
    exact h M g hG (by omega) hrec (by omega)
  | succ d ih =>
    intro i M g hi hg hG hw hrec
    have hfree := hG.free
    obtain ⟨w1, hstr, hil⟩ := reply_item hw (show i < 16 by omega)
    generalize hc : (itemBytes (fun j => bytesArg (rs j)) i).length = c at *
    have ge {M : Memory} {a k : Nat} (h : Grown m M e g) : Grown m (M.extend a k) e g :=
      h.trans hf (h.free.extend)
    obtain ⟨n1, n2, n3⟩ := (((hrec.extend (a := f + 96 + 32 * i) (k := 32)).extend
      (a := f + 96 + (512 + c)) (k := 32)).extend (a := 64) (k := 32)).next hf (by omega)
      (ge (ge (ge hG))) (g' := g + (32 + ((rs i).length + 31) / 32 * 32)) (q := f + 96 + (512 + c) + 32)
      (by omega) (by omega) (by omega) (by omega)
    have b1 : f + 96 + (512 + c) + 32 + (rs i).length ≤ e := by omega
    refine reply_round (by omega) h0 (by omega) (by omega) hfree.ptr w1 hstr b1 ?_
    have b2 : g + (32 + ((rs i).length + 31) / 32 * 32) =
        e + 512 + (itemBytes (fun j => bytesArg (rs j)) (i + 1)).length := by
      rw [itemBytes_succ, List.length_append, bytesArg_length, hc]; omega
    have b3 : i + 1 + d = 16 := by omega
    have b4 : f + (reply E ok rs).length ≤ 96 + (e - 96) := by omega
    have b5 : 96 ≤ f := by omega
    have n4 := n2.part b5 b4
    exact ih (i + 1) _ _ b3 b2 n1 (hw.same (Same.trans (Same.extend.trans (Same.extend.trans .extend)) n4)) n3

/-- **The answer of a contract of the laws, taken in**: it stands at `f` in front of free memory, and the
records are past it then. -/
theorem reply_enter {ret : U256} {E ok : Prop} [Decidable E] [Decidable ok] {rs : Nat → Bytes} {f e : Nat} (hf : Free m e)
    (h0 : 128 ≤ f) (hf' : f < 2 ^ 62) (he : e = f + (reply E ok rs).length) (hl : (reply E ok rs).length < 2 ^ 40)
    (hw : Wrote m f (reply E ok rs))
    (h : ∀ M f', Grown m M e f' → f' ≤ e + (reply E ok rs).length → TakenIn M e f' rs 16 → e + 512 ≤ f' →
      Q (.returned ⟨e.toU256 :: yes ok :: yes E :: s, M⟩)) :
    Enter prog ctx 195 ⟨f.toU256 :: e.toU256 :: ret :: s, m⟩ Q := by
  have hlen := reply_length (E := E) (ok := ok) (rs := rs)
  have w1 := hw.left.wordAt
  have w2 := hw.right.left.wordAt
  have w3 := hw.right.right.left.wordAt
  rw [U256.length_toBytes] at w2
  rw [U256.length_toBytes, U256.length_toBytes] at w3
  generalize hR : (reply E ok rs).length = R at *
  have c1 : (e.toU256 - f.toU256).sltCheck (Nat.toU256 96) = 0 := by
    rw [word_sub (by omega) (by omega), small_slt (by omega) (by omega)]; omega
  have c2 {B : Prop} [Decidable B] : yes B - yes B = 0 := (sub_eq_zero_iff ..).2 rfl
  have c3 : (Nat.toU256 96).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by decide +kernel
  have c4 : ((f + 96 + 31).toU256.sltCheck e.toU256).eqCheck 0 = 0 := by
    rw [U256.eqCheck_eq_zero_iff, ne_eq, small_slt (by omega) (by omega)]; omega
  have hroom {M' : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := 
    room_enter (ctx := ctx) (m := M') (p := e) (n := 512) (ret := r) (s := s') (Q := Q') (by omega)
  have c5 : (f + 96 + 512).toU256.gtCheck e.toU256 = 0 := by
    refine U256.gtCheck_eq_zero_of_toNat_le ?_
    rw [toNat_word (by omega), toNat_word (by omega)]; omega
  have at_x {q' : St} : Ends prog ctx t_1e1b_c195 q' Q ↔ Enter prog ctx 266 q' Q :=
    (Enter.of (show prog[266]? = some t_1e1b_c195 from rfl)).symm
  have wp := hf.ptr
  steps_mem [code 195, code 265, wp, w1, w2, w3, yes_not, not_not, c1, c2, c3, c4, c5, ite_true, hroom, ↓at_x]
  have past {M : Memory} {a k : Nat} (h1 : 96 ≤ a) (hN : ∀ j, 96 ≤ j → M.byteAt j = m.byteAt j) : Same m M a k :=
    fun j h2 _ => hN j (by omega)
  have key := fun N g h1 h2 h3 h4 => reply_loop (ctx := ctx) (Q := Q) (ret := ret) (s := s)
    (E := E) (ok := ok) hf h0 hf' (show e = f + (reply E ok rs).length by rw [hR, he]) (by omega) (by rwa [hR]) 16 0 N g rfl
    h1 h2 h3 h4
  refine key _ (e + 512) rfl ⟨⟨Memory.wordAt_write_self .., by omega, by omega, Eq.trans ?_ hf.zero⟩,
    by omega, past (Nat.le_refl _) fun j hj => ?_⟩ (hw.same (past (by omega) fun j hj => ?_))
    fun j hj => absurd hj (by omega)
  · refine Same.wordAt (a := 96) (n := 32) (past (Nat.le_refl _) fun j hj => ?_) (Nat.le_refl _) (Nat.le_refl _)
    simp (disch := (simp only [U256.length_toBytes]; omega)) only [Memory.byteAt_extend, Memory.byteAt_write_of_ge]
  all_goals
    simp (disch := (simp only [U256.length_toBytes]; omega)) only [Memory.byteAt_extend, Memory.byteAt_write_of_ge]

/-! ### A question, and what comes back -/

/-- **What one may say to a question**: a failure, and then `Z`, or an answer that `Law` allows. -/
def Replies (answers : Option Bytes → Prop) (Z : Prop) (Law : Prop → Prop → (Nat → Bytes) → Prop) : Prop :=
  (answers none → Z) ∧ ∀ out, answers (some out) → ∃ (E ok : Prop) (_ : Decidable E) (_ : Decidable ok) (rs : Nat → Bytes),
    out = reply E ok rs ∧ out.length < 2 ^ 40 ∧ Law E ok rs

/-- The selector of `run`. -/
theorem selector_wrote {f : Nat} :
    Wrote (m.write f (Nat.toU256 3300136417 <<< 224).toBytes) f [0xc4, 0xb4, 0x15, 0xe1] := by
  have e : (Nat.toU256 3300136417 <<< 224).toBytes = [0xc4, 0xb4, 0x15, 0xe1] ++ List.replicate 28 0 := by
    decide +kernel
  refine Wrote.left (ys := List.replicate 28 0) ?_
  rw [← e]
  exact .put

/-- The records taken in are records of the plan. -/
theorem TakenIn.records {lo e f' : Nat} {rs : Nat → Bytes} (h : TakenIn M e f' rs 16) (h1 : lo + 704 ≤ e) (h2 : e + 512 ≤ f') :
    RecordsAt M lo f' e rs :=
  ⟨.inr h1, h2, fun j hj => let ⟨t, a1, a2, a3⟩ := h j hj; ⟨t, a1, a2, .inr a3⟩⟩

/-- Memory where the selector of a question stands at `f`, and nothing else has changed. -/
structure Selected (m M : Memory) (f : Nat) : Prop where
  /-- The selector. -/
  selector : Wrote M f [0xc4, 0xb4, 0x15, 0xe1]
  /-- The plan and what was there before it. -/
  same : Same m M 160 (f - 160)
  /-- The compiler's own words. -/
  low : Same m M 64 64

set_option maxRecDepth 4000 in
/-- The older laws' contract's question, up to its arguments. -/
theorem laws_open {V : Prop} [Decidable V] {laws gate a pos o ret d e0 j t1 t2 t3 t4 t5 : U256} {f p : Nat}
    (hp : m.wordAt 64 = f.toU256) (c3 : m.wordAt (p + 96) = yes V) (he : e0 ≠ 0) (h1 : 160 ≤ f) (h2 : p + 128 ≤ f) (h3 : f < 2 ^ 61)
    (h : ∀ M, Selected m M f → M.wordAt 128 = f.toU256 →
      Enter prog ctx 194 ⟨(f + 4).toU256 :: a :: pos :: o :: t5 :: yes V :: Nat.toU256 0x252c :: f.toU256 :: laws ::
        f.toU256 :: Nat.toU256 0 :: pos :: gate :: p.toU256 :: d :: t1 :: t2 :: t3 :: t4 :: t5 :: o :: j :: a :: ret ::
        p.toU256 :: s, M⟩ (Then prog ctx t_252c_c49 Q)) :
    Enter prog ctx 49 ⟨e0 :: a :: laws :: j :: pos :: gate :: p.toU256 :: d :: t1 :: t2 :: t3 :: t4 :: t5 :: o ::
      Nat.toU256 1 :: a :: ret :: p.toU256 :: s, m⟩ Q := by
  steps_mem [code 49, he, ite_false, c3, hp, yes_not, not_not]
  refine h _ ⟨?_, ?_, ?_⟩ ?_
  · iterate 3 with_reducible refine Wrote.extend ?_
    exact selector_wrote
  · exact ((((((Same.extend.trans .extend).trans (.word (.inr (by omega)))).trans .extend).trans
      (.word (.inl (by omega)))).trans .extend).trans .extend).trans .extend
  · exact ((((((Same.extend.trans .extend).trans (.word (.inl (by omega)))).trans .extend).trans
      (.word (.inl (by omega)))).trans .extend).trans .extend).trans .extend
  · simp (disch := omega) only [wordAt_extend, wordAt_other, wordAt_same]

/-- **A call of the older laws' contract that failed** ends the step. -/
theorem laws_failed {rd : Bytes} {z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : U256} (h : ∀ z, Q (.reverted z)) :
    EndsWith prog ctx rd (.next (.plain (.swap 10)) (.next (.plain (.dup 11)) (.next (.plain .iszero)
          (.next (.push [0x24, 0xe8] (by decide)) (.branch t_2546_c49 t_24e8_c49)))))
      ⟨0 :: z1 :: z2 :: z3 :: z4 :: z5 :: z6 :: z7 :: z8 :: z9 :: z10 :: z11 :: s, m⟩ Q := by
  refine .next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.succ (show (1 : U256) ≠ 0 by decide) ?_))))
  unfold t_24e8_c49
  refine .dest (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl
    (.copySome ?_ fun m' => .next nofun rfl (.next nofun rfl (.revert h))))))))
  change rd.length.toU256.toNat ≤ rd.length
  exact U256.toNat_toU256 _ ▸ Nat.mod_le ..

set_option maxRecDepth 4000 in
/-- **Its answer, taken in**: the plan has the records of the answer, and what it says fits. -/
theorem laws_took {E ok : Prop} [Decidable E] [Decidable ok] {rs rs' : Nat → Bytes} {m0 : Memory}
    {f0 f p r q k len n fits recipient units signer charge poster pay : Nat} {a pos gate o d j ret : U256}
    (P : Planned m0 m f0 p f r (fun _ => 0) fits 0 recipient units signer charge poster pay rs')
    (hq : m.wordAt 128 = f.toU256) (hf' : f < 2 ^ 61) (hl : (reply E ok rs).length < 2 ^ 40)
    (h : ∀ M f' r', f' ≤ f + 2 ^ 41 →
      Planned m0 M f0 p f' r' (fun _ => 0) (if E then 1 else 0) 0 recipient units signer charge poster pay rs →
      Enter prog ctx 50 ⟨a :: Nat.toU256 0 :: j :: pos :: gate :: p.toU256 :: d :: q.toU256 :: k.toU256 :: len.toU256 ::
        Nat.toU256 128 :: n.toU256 :: o :: yes ok :: a :: ret :: p.toU256 :: s, M⟩ Q) :
    EndsWith prog ctx (reply E ok rs) (.next (.plain (.swap 10)) (.next (.plain (.dup 11)) (.next (.plain .iszero)
          (.next (.push [0x24, 0xe8] (by decide)) (.branch t_2546_c49 t_24e8_c49)))))
      ⟨1 :: pos :: gate :: p.toU256 :: d :: q.toU256 :: k.toU256 :: len.toU256 :: Nat.toU256 128 :: n.toU256 :: o :: j ::
        a :: ret :: p.toU256 :: s, m⟩ Q := by
  have hf := P.spilled.free
  have c0 := P.base
  have c1 := P.low
  have c2 := P.high
  refine .next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.zero (by rfl) ?_))))
  unfold t_2546_c49
  refine .next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl
    (.next nofun rfl (.next nofun rfl (.succ (show (1 : U256) ≠ 0 by decide) ?_)))))))
  unfold t_2564_c49
  refine .dest (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl
    (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl
      (.copy (toNat_word (Nat.lt_trans hl (by omega))) (.of ?_))))))))))))
  change Ends prog ctx _ ⟨(reply E ok rs).length.toU256 :: Nat.toU256 0x258a :: pos :: gate :: p.toU256 :: d :: q.toU256 ::
    k.toU256 :: len.toU256 :: Nat.toU256 128 :: n.toU256 :: o :: j :: a :: ret :: p.toU256 :: s,
    (m.extend 128 32).write (m.wordAt 128).toNat (reply E ok rs)⟩ Q
  rw [hq, toNat_word (show f < 2 ^ 256 by omega)]
  have hw : Wrote ((m.extend 128 32).write f (reply E ok rs)) f (reply E ok rs) := .put
  have hS : Same m ((m.extend 128 32).write f (reply E ok rs)) 0 f := Same.extend.trans (.write (.inl (by omega)))
  generalize (m.extend 128 32).write f (reply E ok rs) = M at *
  have hlen := reply_length (E := E) (ok := ok) (rs := rs)
  have hmod := itemBytes_words rs 16
  have w0 : M.wordAt 128 = f.toU256 := (hS.wordAt (by omega) (by omega)).trans hq
  generalize hR : (reply E ok rs).length = R at *
  have r1 : f.toU256 + R.toU256 = (f + R).toU256 := Nat.toU256_add_toU256 ..
  have r2 : (R + 31) / 32 * 32 = R := by omega
  steps_mem [room_enter (ctx := ctx) (show f + R + 31 < 2 ^ 64 by omega), r1, r2, w0]
  have hw1 : Wrote ((((M.extend 128 32).write 64 (f + R).toU256.toBytes).extend 128 32).extend 128 32) f (reply E ok rs) :=
    hw.same (((Same.extend.trans (.word (.inr (by omega)))).trans .extend).trans .extend)
  have hS1 : Same M ((((M.extend 128 32).write 64 (f + R).toU256.toBytes).extend 128 32).extend 128 32) 96 (f - 96) :=
    ((Same.extend.trans (.word (.inr (by omega)))).trans .extend).trans .extend
  have hp1 : ((((M.extend 128 32).write 64 (f + R).toU256.toBytes).extend 128 32).extend 128 32).wordAt 64 = (f + R).toU256 := by
    rw [wordAt_extend, wordAt_extend]; exact Memory.wordAt_write_self ..
  generalize (((M.extend 128 32).write 64 (f + R).toU256.toBytes).extend 128 32).extend 128 32 = M1 at *
  have hS2 := (hS.part (b := 96) (k := f - 96) (by omega) (by omega)).trans hS1
  have F1 : Free M1 (f + R) := ⟨hp1, by omega, by omega, (hS2.wordAt (by omega) (by omega)).trans hf.zero⟩
  have P1 := P.over F1 (by omega) (hS2.part (by omega) (by omega)) (hS2.part (by omega) (by omega))
  refine reply_enter F1 (by omega) (by omega) (show f + R = f + (reply E ok rs).length by rw [hR]) (by omega) hw1
    fun N f' g2 hf2 hrec hle => ?_
  have P2 := ((P1.grow g2).recorded (hrec.records (by omega) hle)).fitted (ok := if E then 1 else 0)
  rw [show (if E then 1 else 0 : Nat).toU256 = yes E by unfold yes; split <;> rfl] at P2
  steps_mem [code 54, yes_not, not_not]
  exact h _ _ _ (by omega) P2

set_option maxRecDepth 4000 in
/-- **The contract of the older laws, asked.**  The plan gets the records of the answer, and what it says
fits. -/
theorem laws_ask {answers : U256 → Bytes → Option Bytes → Prop} {Q' : Res → Prop} {V : Prop} [Decidable V]
    {rs' : Nat → Bytes} {m0 : Memory} {laws gate a pos o ret d e0 j : U256} {xs : List UInt8} {queued relayed : Bool}
    {f0 f p r q recipient units signer sum charge poster pay n k : Nat} {Law : Prop → Prop → (Nat → Bytes) → Prop}
    (hQ : Asking prog ctx answers Q' Q)
    (P : Planned m0 m f0 p f r (fun _ => 0) (if V then 1 else 0) 0 recipient units signer sum poster pay rs')
    (hf' : f < 2 ^ 61) (hn : n < 2 ^ 20) (hcd : ctx.calldata.length < 2 ^ 32)
    (hA : ActionIn ctx a k d xs signer charge poster pay) (hF : FlagsIn ctx a queued relayed)
    (hr' : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q' (.reverted z)) (he : e0 ≠ 0)
    (hL : (∀ i < n, (valueAt ctx o i).length ≤ ctx.calldata.length) →
      Replies (answers ((Nat.toU256 1 <<< 160 - Nat.toU256 1).and laws)
        (question (actionArg k xs signer queued charge poster pay relayed) pos (passed ctx o) n V)) (∀ z, Q (.reverted z)) Law)
    (h : ∀ (E ok : Prop) [Decidable E] [Decidable ok] rs M f' r', Law E ok rs → f' ≤ f + 2 ^ 41 →
      Planned m0 M f0 p f' r' (fun _ => 0) (if E then 1 else 0) 0 recipient units signer sum poster pay rs →
      Enter prog ctx 50 ⟨a :: Nat.toU256 0 :: j :: pos :: gate :: p.toU256 :: d :: q.toU256 :: k.toU256 :: xs.length.toU256 ::
        Nat.toU256 128 :: n.toU256 :: o :: yes ok :: a :: ret :: p.toU256 :: s, M⟩ Q) :
    Enter prog ctx 49 ⟨e0 :: a :: laws :: j :: pos :: gate :: p.toU256 :: d :: q.toU256 :: k.toU256 :: xs.length.toU256 ::
      Nat.toU256 128 :: n.toU256 :: o :: Nat.toU256 1 :: a :: ret :: p.toU256 :: s, m⟩ Q' := by
  have hf := P.spilled.free
  have c0 := P.base
  have c1 := P.low
  have c2 := P.high
  have c3 : m.wordAt (p + 96) = yes V := P.plan.fits.trans (by unfold yes; split <;> rfl)
  have hp := hf.ptr
  refine laws_open hf.ptr c3 he (by omega) (by omega) hf' fun M ⟨hsel, hS₁, hS₂⟩ hptr => ?_
  refine request_enter (by omega) hn hcd hA hF hr' fun m' q' hshort hq hw hs hlen => ?_
  have hq' : (question (actionArg k xs signer queued charge poster pay relayed) pos (passed ctx o) n V) =
      [0xc4, 0xb4, 0x15, 0xe1] ++ q' := by rw [hq]; rfl
  have hfull : Wrote m' f ([0xc4, 0xb4, 0x15, 0xe1] ++ q') := (hsel.same (hs.part (Nat.zero_le _) (by change f + 4 ≤ _; omega))).append hw
  have hptr' : m'.wordAt 128 = f.toU256 := (hs.wordAt (by omega) (by omega)).trans hptr
  have hsub : (f + 4 + q'.length).toU256 - f.toU256 = (4 + q'.length).toU256 := by
    rw [word_sub (by omega) (by omega)]; exact congrArg _ (by omega)
  steps_mem [hptr', hsub]
  have e1 : f.toU256.toNat = f := toNat_word (by omega)
  have e2 : (4 + q'.length).toU256.toNat = 4 + q'.length := toNat_word (by omega)
  have e3 : ((m'.extend 128 32).read f.toU256.toNat (4 + q'.length).toU256.toNat).1 =
      question (actionArg k xs signer queued charge poster pay relayed) pos (passed ctx o) n V := by
    rw [e1, e2, hq', show 4 + q'.length = ([0xc4, 0xb4, 0x15, 0xe1] ++ q').length by
      rw [List.length_append]; rfl]
    exact (Wrote.extend hfull).read
  obtain ⟨hz, ha⟩ := hL hshort
  refine hQ _ _ _ _ _ _ _ _ [] (fun hn rd M => ?_) fun out ho => ?_
  · rw [e3] at hn
    exact laws_failed (hz hn)
  rw [e3] at ho
  obtain ⟨E, ok, _, _, rs, rfl, hout, hlaw⟩ := ha out ho
  have hS3 : Same m (((m'.extend 128 32).extends [(f.toU256.toNat, (4 + q'.length).toU256.toNat),
      (f.toU256.toNat, (Nat.toU256 0).toNat)]).write f.toU256.toNat ((reply E ok rs).take (Nat.toU256 0).toNat)) 160 (f - 160) ∧
      Same m (((m'.extend 128 32).extends [(f.toU256.toNat, (4 + q'.length).toU256.toNat),
      (f.toU256.toNat, (Nat.toU256 0).toNat)]).write f.toU256.toNat ((reply E ok rs).take (Nat.toU256 0).toNat)) 64 64 ∧
      (((m'.extend 128 32).extends [(f.toU256.toNat, (4 + q'.length).toU256.toNat),
      (f.toU256.toNat, (Nat.toU256 0).toNat)]).write f.toU256.toNat ((reply E ok rs).take (Nat.toU256 0).toNat)).wordAt 128 =
        f.toU256 := by
    have hS : Same m' (((m'.extend 128 32).extends [(f.toU256.toNat, (4 + q'.length).toU256.toNat),
      (f.toU256.toNat, (Nat.toU256 0).toNat)]).write f.toU256.toNat ((reply E ok rs).take (Nat.toU256 0).toNat)) 0 f := by
      rw [e1]
      refine Same.trans ?_ (.write (.inl (by omega)))
      exact fun j _ _ => (Memory.byteAt_extends ..).trans (Memory.byteAt_extend ..)
    have hS' := (hs.part (Nat.zero_le _) (by omega)).trans hS
    exact ⟨hS₁.trans (hS'.part (by omega) (by omega)), hS₂.trans (hS'.part (by omega) (by omega)),
      (hS'.wordAt (by omega) (by omega)).trans hptr⟩
  obtain ⟨h1, h2, h3⟩ := hS3
  refine laws_took (P.over ⟨(h2.wordAt (by omega) (by omega)).trans hf.ptr, hf.low, hf.top,
    (h2.wordAt (by omega) (by omega)).trans hf.zero⟩ (Nat.le_refl _) (h2.part (by omega) (by omega)) h1) h3 hf' hout
    fun M f' r' hle P' => h E ok rs M f' r' hlaw hle P'

set_option maxRecDepth 4000 in
/-- The gate's question, up to its arguments. -/
theorem gate_open {V : Prop} [Decidable V] {gate a pos o ret d e0 e1 j x t1 t2 t3 t4 t5 : U256} {f p : Nat}
    (hf : Free m f) (c3 : m.wordAt (p + 96) = yes V) (he : j ≠ 0) (h1 : 160 ≤ f) (h2 : p + 128 ≤ f) (h3 : f < 2 ^ 61)
    (h : ∀ M, Free M (f + 512) → Wrote M (f + 512) [0xc4, 0xb4, 0x15, 0xe1] → Same m M 96 (f - 96) →
      Enter prog ctx 194 ⟨(f + 512 + 4).toU256 :: a :: pos :: o :: t5 :: yes V :: Nat.toU256 0x2449 :: (f + 512).toU256 ::
        (f + 512).toU256 :: gate :: x :: p.toU256 :: d :: t1 :: t2 :: t3 :: t4 :: t5 :: o :: (f + 512).toU256 :: a :: ret ::
        p.toU256 :: s, M⟩ (Then prog ctx t_2449_c50 Q)) :
    Enter prog ctx 50 ⟨e0 :: e1 :: j :: pos :: gate :: p.toU256 :: d :: t1 :: t2 :: t3 :: t4 :: t5 :: o ::
      x :: a :: ret :: p.toU256 :: s, m⟩ Q := by
  steps_mem [code 50, he, ite_false]
  refine sixteen_enter hf.ptr (by omega) (by omega) fun m1 w64 _ hS => ?_
  have c3' : m1.wordAt (p + 96) = yes V := ((hS _ _ (by omega) (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans c3
  steps_mem [c3', w64, yes_not, not_not]
  have hS' : Same m (((m1.extend (p + 96) 32).extend 64 32).write (f + 512) (Nat.toU256 3300136417 <<< 224).toBytes)
      96 (f - 96) :=
    (((hS _ _ (by omega) (by omega)).trans .extend).trans .extend).trans (.word (.inl (by omega)))
  refine h _ ⟨?_, by omega, by omega, (hS'.wordAt (by omega) (by omega)).trans hf.zero⟩ selector_wrote hS'
  rw [wordAt_other (by omega), wordAt_extend, wordAt_extend]
  exact w64

/-- **A call of the gate that failed** ends the step. -/
theorem gate_failed {rd : Bytes} {z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 : U256} (h : ∀ z, Q (.reverted z)) :
    EndsWith prog ctx rd (.next (.plain (.swap 9)) (.next (.plain (.dup 10)) (.next (.plain .iszero)
          (.next (.push [0x24, 0xe8] (by decide)) (.branch t_2464_c50 t_24e8_c50)))))
      ⟨0 :: z1 :: z2 :: z3 :: z4 :: z5 :: z6 :: z7 :: z8 :: z9 :: z10 :: s, m⟩ Q := by
  refine .next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.succ (show (1 : U256) ≠ 0 by decide) ?_))))
  unfold t_24e8_c50
  refine .dest (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl
    (.copySome ?_ fun m' => .next nofun rfl (.next nofun rfl (.revert h))))))))
  change rd.length.toU256.toNat ≤ rd.length
  exact U256.toNat_toU256 _ ▸ Nat.mod_le ..

/-- One record of the plan, replaced. -/
theorem Planned.pointed {m M : Memory} {f p f' r fits applies recipient units signer charge poster pay i t : Nat} {bal : Nat → Nat}
    {rs : Nat → Bytes} {xs : Bytes} (h : Planned m M f p f' r bal fits applies recipient units signer charge poster pay rs)
    (hi : i < 16) (ht : Held M f' t xs) (hlo : r + 512 ≤ t) :
    Planned m (M.write (r + 32 * i) t.toU256.toBytes) f p f' r bal fits applies recipient units signer charge poster pay
      (fun j => if j = i then xs else rs j) := by
  have c0 := h.base
  have c1 := h.low
  have c2 := h.high
  have c3 := h.spilled.free
  have r1 := h.records.low
  have r2 := h.records.high
  have w {a : Nat} {w : U256} (e : M.wordAt a = w) (ha : a + 32 ≤ r + 32 * i ∨ r + 32 * i + 32 ≤ a) :
      (M.write (r + 32 * i) t.toU256.toBytes).wordAt a = w := (wordAt_other (by omega)).trans e
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.plan
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h.moves
  have keep {b n : Nat} (hb : b + n ≤ r ∨ r + 512 ≤ b) : Same M (M.write (r + 32 * i) t.toU256.toBytes) b n :=
    .word (by omega)
  refine ⟨⟨⟨w c3.ptr ?_, c3.low, c3.top, w c3.zero ?_⟩, h.spilled.le, h.spilled.same.trans (keep ?_)⟩, c0, c1, c2,
    ⟨w a1 ?_, fun j hj => w (a2 j hj) ?_, w a3 ?_, w a4 ?_, w a5 ?_, w a6 ?_⟩,
    ⟨w b1 ?_, w b2 ?_, w b3 ?_, w b4 ?_, w b5 ?_, w b6 ?_⟩, ⟨r1, r2, fun j hj => ?_⟩⟩
  all_goals try omega
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left rfl]
    exact ⟨t, Memory.wordAt_write_self .., ⟨ht.str.same (keep (.inr hlo)), ht.low, ht.high⟩, .inr hlo⟩
  · rw [ite_eq_right hji]
    obtain ⟨t', e, ht', hl⟩ := h.records.item j hj
    refine ⟨t', w e (by omega), ?_, hl⟩
    rcases hl with ⟨rfl, e'⟩ | hl
    · have hh := ht'.high
      rw [e'] at hh ⊢
      exact ⟨⟨w c3.zero (by omega), by simp⟩, Nat.le_refl _, hh⟩
    · exact ⟨ht'.str.same (keep (.inr hl)), ht'.low, ht'.high⟩

/-- A place among sixteen. -/
theorem place16_enter {b i : Nat} {ret : U256} (hi : i < 16) (hb : b < 2 ^ 64) :
    Enter prog ctx 197 ⟨b.toU256 :: i.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(b + 32 * i).toU256 :: s, m⟩) := by
  have h1 : yes (i < 16) = Nat.toU256 1 := by rw [yes, ite_eq_left hi]
  have h2 : i.toU256 <<< 5 + b.toU256 = (b + 32 * i).toU256 := by
    refine eq_word ?_
    rw [U256.toNat_add, U256.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq]
    omega
  steps_lit [code 197, yes_lt (show i < 2 ^ 256 by omega) (show 16 < 2 ^ 256 by omega), h1, h2]

set_option maxRecDepth 4000 in
/-- **The newer records of the gate's answer**, put in the plan from record `i` on. -/
theorem merge_loop {m0 : Memory} {f0 f' p r e fits recipient units signer charge poster pay : Nat} {rs rs' : Nat → Bytes}
    {t0 t1 t2 t3 t4 t5 t6 : U256} (hr : r + 512 ≤ e) (ht : f' < 2 ^ 64)
    (h : ∀ M j1 j2 j3, Planned m0 M f0 p f' r (fun _ => 0) fits 0 recipient units signer charge poster pay
        (fun i => if 12 ≤ i then rs i else rs' i) →
      Enter prog ctx 42 ⟨j1 :: j2 :: j3 :: p.toU256 :: t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: s, M⟩ Q) :
    ∀ (d i : Nat) (M : Memory), i + d = 16 → 12 ≤ i →
      Planned m0 M f0 p f' r (fun _ => 0) fits 0 recipient units signer charge poster pay
        (fun j => if 12 ≤ j ∧ j < i then rs j else rs' j) →
      TakenIn M e f' rs 16 →
      Enter prog ctx 198 ⟨i.toU256 :: e.toU256 :: p.toU256 :: t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: s, M⟩ Q := by
  intro d
  induction d with
  | zero =>
    intro i M hi _ P _
    obtain rfl : i = 16 := by omega
    have hlt : yes (16 < 16) = Nat.toU256 0 := by decide +kernel
    rw [code 198]
    steps_lit [yes_lt (show 16 < 2 ^ 256 by omega) (show 16 < 2 ^ 256 by omega), hlt, code 51]
    refine h M _ _ _ ⟨P.spilled, P.base, P.low, P.high, P.plan, P.moves, P.records.low, P.records.high, fun j hj => ?_⟩
    have := P.records.item j hj
    simpa only [hj, and_true] using this
  | succ d ih =>
    intro i M hi h12 P hT
    have h1 : yes (¬ i < 16) = 0 := yes_eq_zero.2 (by omega)
    obtain ⟨t, a1, a2, a3⟩ := hT i (by omega)
    have a4 := P.plan.records
    have a5 := a2.high
    have a6 := P.records.high
    have a7 := P.high
    rw [code 198]
    steps_mem [yes_lt (show i < 2 ^ 256 by omega) (show 16 < 2 ^ 256 by omega), yes_not, h1, ite_true,
      place16_enter (ctx := ctx) (b := e) (i := i) (by omega) (by omega),
      place16_enter (ctx := ctx) (b := r) (i := i) (by omega) (by omega), a1, a4]
    have P1 := ((P.grow (P.spilled.free.extend (a := e + 32 * i) (n := 32))).grow
      (P.spilled.free.extend.free.extend (a := p + 64) (n := 32))).pointed (i := i) (xs := rs i) (by omega)
      ⟨(a2.str.same .extend).same .extend, a2.low, a2.high⟩ (by omega)
    refine ih (i + 1) _ (by omega) (by omega) ?_ fun j hj => ?_
    · refine cast (congrArg (Planned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (funext fun j => ?_)) P1
      by_cases hji : j = i
      · rw [ite_eq_left hji, ite_eq_left (by omega), hji]
      · rw [ite_eq_right hji]
        by_cases h2 : 12 ≤ j ∧ j < i
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
    · obtain ⟨t', b1, b2, b3⟩ := hT j hj
      have b4 := b2.high
      have keep {b n : Nat} (hb : r + 512 ≤ b) : Same M (((M.extend (e + 32 * i) 32).extend (p + 64) 32).write (r + 32 * i)
          t.toU256.toBytes) b n := (Same.extend.trans .extend).trans (.word (by omega))
      exact ⟨t', ((keep (by omega)).wordAt (Nat.le_refl _) (Nat.le_refl _)).trans b1,
        ⟨b2.str.same (keep (by omega)), b2.low, b2.high⟩, b3⟩

set_option maxRecDepth 4000 in
/-- **Its answer, taken in**: the plan has the newer records of the answer, and what it says fits. -/
theorem gate_took {E ok L : Prop} [Decidable E] [Decidable ok] [Decidable L] {rs rs' : Nat → Bytes} {m0 : Memory}
    {f0 g p r q k len n fits recipient units signer charge poster pay : Nat} {a o d ret : U256}
    (P : Planned m0 m f0 p g r (fun _ => 0) fits 0 recipient units signer charge poster pay rs')
    (hf' : g < 2 ^ 61 + 512) (hl : (reply E ok rs).length < 2 ^ 40)
    (h : ∀ M f' r' j1 j2 j3, f' ≤ g + 2 ^ 41 →
      Planned m0 M f0 p f' r' (fun _ => 0) (if E then 1 else 0) 0 recipient units signer charge poster pay
        (fun i => if 12 ≤ i then rs i else rs' i) →
      Enter prog ctx 42 ⟨j1 :: j2 :: j3 :: p.toU256 :: d :: q.toU256 :: k.toU256 :: len.toU256 ::
        Nat.toU256 128 :: n.toU256 :: o :: yes (L ∧ ok) :: a :: ret :: p.toU256 :: s, M⟩ Q) :
    EndsWith prog ctx (reply E ok rs) (.next (.plain (.swap 9)) (.next (.plain (.dup 10)) (.next (.plain .iszero)
          (.next (.push [0x24, 0xe8] (by decide)) (.branch t_2464_c50 t_24e8_c50)))))
      ⟨1 :: yes L :: p.toU256 :: d :: q.toU256 :: k.toU256 :: len.toU256 :: Nat.toU256 128 :: n.toU256 :: o :: g.toU256 ::
        a :: ret :: p.toU256 :: s, m⟩ Q := by
  have hf := P.spilled.free
  have c0 := P.base
  have c1 := P.low
  have c2 := P.high
  refine .next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.zero (by rfl) ?_))))
  unfold t_2464_c50
  refine .next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl
    (.next nofun rfl (.succ (show (1 : U256) ≠ 0 by decide) ?_))))))
  unfold t_24c0_c50
  refine .dest (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl
    (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl
      (.copy (toNat_word (Nat.lt_trans hl (by omega))) (.of ?_)))))))))))))
  change Ends prog ctx _ ⟨(reply E ok rs).length.toU256 :: g.toU256 :: Nat.toU256 0x24e0 :: p.toU256 :: d :: q.toU256 ::
    k.toU256 :: len.toU256 :: Nat.toU256 128 :: n.toU256 :: o :: yes L :: a :: ret :: p.toU256 :: s,
    m.write g.toU256.toNat (reply E ok rs)⟩ Q
  rw [toNat_word (show g < 2 ^ 256 by omega)]
  have hw : Wrote (m.write g (reply E ok rs)) g (reply E ok rs) := .put
  have hS : Same m (m.write g (reply E ok rs)) 0 g := .write (.inl (by omega))
  generalize m.write g (reply E ok rs) = M at *
  have hlen := reply_length (E := E) (ok := ok) (rs := rs)
  have hmod := itemBytes_words rs 16
  generalize hR : (reply E ok rs).length = R at *
  have r1 : g.toU256 + R.toU256 = (g + R).toU256 := Nat.toU256_add_toU256 ..
  have r2 : (R + 31) / 32 * 32 = R := by omega
  steps_mem [room_enter (ctx := ctx) (show g + R + 31 < 2 ^ 64 by omega), r1, r2]
  have hw1 : Wrote (M.write 64 (g + R).toU256.toBytes) g (reply E ok rs) := hw.same (.word (.inr (by omega)))
  have hS1 : Same M (M.write 64 (g + R).toU256.toBytes) 96 (g - 96) := .word (.inr (by omega))
  have hp1 : (M.write 64 (g + R).toU256.toBytes).wordAt 64 = (g + R).toU256 := Memory.wordAt_write_self ..
  generalize M.write 64 (g + R).toU256.toBytes = M1 at *
  have hS2 := (hS.part (b := 96) (k := g - 96) (by omega) (by omega)).trans hS1
  have F1 : Free M1 (g + R) := ⟨hp1, by omega, by omega, (hS2.wordAt (by omega) (by omega)).trans hf.zero⟩
  have P1 := P.over F1 (by omega) (hS2.part (by omega) (by omega)) (hS2.part (by omega) (by omega))
  refine reply_enter F1 (by omega) (by omega) (show g + R = g + (reply E ok rs).length by rw [hR]) (by omega) hw1
    fun N f' g2 hf2 hrec hle => ?_
  have P2 := (P1.grow g2).fitted (ok := if E then 1 else 0)
  rw [show (if E then 1 else 0 : Nat).toU256 = yes E by unfold yes; split <;> rfl] at P2
  have at_53 {q' : St} : Ends prog ctx t_247b_c53 q' Q ↔ Enter prog ctx 53 q' Q :=
    (Enter.of (show prog[53]? = some t_247b_c53 from rfl)).symm
  have at_198 {q' : St} : Ends prog ctx t_2480_c53 q' Q ↔ Enter prog ctx 198 q' Q :=
    (Enter.of (show prog[198]? = some t_2480_c53 from rfl)).symm
  -- The newer records, once the code knows whether both laws apply.
  have fin {e0 : U256} : Enter prog ctx 53 ⟨e0 :: yes (L ∧ ok) :: p.toU256 :: d :: q.toU256 :: k.toU256 :: len.toU256 ::
      Nat.toU256 128 :: n.toU256 :: o :: (g + R).toU256 :: a :: ret :: p.toU256 :: s, N.write (p + 96) (yes E).toBytes⟩ Q := by
    steps [code 53, ↓at_198]
    refine merge_loop (rs := rs) (rs' := rs') (by have := P.records.high; omega) P2.spilled.free.top (fun M j1 j2 j3 P' => h M f' r j1 j2 j3 (by omega) P')
      4 12 _ rfl (Nat.le_refl _) ?_ fun j hj => ?_
    · refine cast (congrArg (Planned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (funext fun j => ?_)) P2
      rw [ite_eq_right (by omega)]
    · obtain ⟨t, a1, a2, a3⟩ := hrec j hj
      have a4 := a2.high
      exact ⟨t, (wordAt_other (by omega)).trans a1, ⟨a2.str.same (.word (by omega)), a2.low, a2.high⟩, a3⟩
  by_cases hL : L
  · steps_mem [code 52, yes_eq_zero, hL, not_true, ite_false, yes_not, not_not]
    simpa only [hL, true_and] using fin
  · steps_mem [code 52, yes_eq_zero, hL, not_false_eq_true, ite_true, yes_not, not_not, ↓at_53]
    simpa only [hL, false_and] using fin

set_option maxRecDepth 4000 in
/-- **The gate, asked.**  The plan gets the newer records of the answer, and what it says fits. -/
theorem gate_ask {answers : U256 → Bytes → Option Bytes → Prop} {Q' : Res → Prop} {V L : Prop} [Decidable V] [Decidable L]
    {rs' : Nat → Bytes} {m0 : Memory} {gate a pos o ret d e0 e1 j : U256} {xs : List UInt8} {queued relayed : Bool}
    {f0 f p r q recipient units signer sum charge poster pay n k : Nat} {Law : Prop → Prop → (Nat → Bytes) → Prop}
    (hQ : Asking prog ctx answers Q' Q)
    (P : Planned m0 m f0 p f r (fun _ => 0) (if V then 1 else 0) 0 recipient units signer sum poster pay rs')
    (hf' : f < 2 ^ 61) (hn : n < 2 ^ 20) (hcd : ctx.calldata.length < 2 ^ 32)
    (hA : ActionIn ctx a k d xs signer charge poster pay) (hF : FlagsIn ctx a queued relayed)
    (hr' : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q' (.reverted z)) (he : j ≠ 0)
    (hL : (∀ i < n, (valueAt ctx o i).length ≤ ctx.calldata.length) →
      Replies (answers ((Nat.toU256 1 <<< 160 - Nat.toU256 1).and gate)
        (question (actionArg k xs signer queued charge poster pay relayed) pos (passed ctx o) n V)) (∀ z, Q (.reverted z)) Law)
    (h : ∀ (E ok : Prop) [Decidable E] [Decidable ok] rs M f' r' j1 j2 j3, Law E ok rs → f' ≤ f + 2 ^ 42 →
      Planned m0 M f0 p f' r' (fun _ => 0) (if E then 1 else 0) 0 recipient units signer sum poster pay
        (fun i => if 12 ≤ i then rs i else rs' i) →
      Enter prog ctx 42 ⟨j1 :: j2 :: j3 :: p.toU256 :: d :: q.toU256 :: k.toU256 :: xs.length.toU256 ::
        Nat.toU256 128 :: n.toU256 :: o :: yes (L ∧ ok) :: a :: ret :: p.toU256 :: s, M⟩ Q) :
    Enter prog ctx 50 ⟨e0 :: e1 :: j :: pos :: gate :: p.toU256 :: d :: q.toU256 :: k.toU256 :: xs.length.toU256 ::
      Nat.toU256 128 :: n.toU256 :: o :: yes L :: a :: ret :: p.toU256 :: s, m⟩ Q' := by
  have hf := P.spilled.free
  have c0 := P.base
  have c1 := P.low
  have c2 := P.high
  have c3 : m.wordAt (p + 96) = yes V := P.plan.fits.trans (by unfold yes; split <;> rfl)
  refine gate_open hf c3 he (by omega) (by omega) hf' fun M F hsel hS => ?_
  have P1 := P.over F (by omega) (hS.part (by omega) (by omega)) (hS.part (by omega) (by omega))
  generalize hg : f + 512 = g at *
  refine request_enter (by omega) hn hcd hA hF hr' fun m' q' hshort hq hw hs hlen => ?_
  have hq' : (question (actionArg k xs signer queued charge poster pay relayed) pos (passed ctx o) n V) =
      [0xc4, 0xb4, 0x15, 0xe1] ++ q' := by rw [hq]; rfl
  have hfull : Wrote m' g ([0xc4, 0xb4, 0x15, 0xe1] ++ q') :=
    (hsel.same (hs.part (Nat.zero_le _) (by change g + 4 ≤ _; omega))).append hw
  have hsub : (g + 4 + q'.length).toU256 - g.toU256 = (4 + q'.length).toU256 := by
    rw [word_sub (by omega) (by omega)]; exact congrArg _ (by omega)
  steps_mem [hsub]
  have e1 : g.toU256.toNat = g := toNat_word (by omega)
  have e2 : (4 + q'.length).toU256.toNat = 4 + q'.length := toNat_word (by omega)
  have e3 : (m'.read g.toU256.toNat (4 + q'.length).toU256.toNat).1 =
      question (actionArg k xs signer queued charge poster pay relayed) pos (passed ctx o) n V := by
    rw [e1, e2, hq', show 4 + q'.length = ([0xc4, 0xb4, 0x15, 0xe1] ++ q').length by
      rw [List.length_append]; rfl]
    exact hfull.read
  have hL' := hL hshort
  rw [word_and_comm] at hL'
  obtain ⟨hz, ha⟩ := hL'
  refine hQ _ _ _ _ _ _ _ _ [] (fun hn rd M => ?_) fun out ho => ?_
  · rw [e3] at hn
    exact gate_failed (hz hn)
  rw [e3] at ho
  obtain ⟨E, ok, _, _, rs, rfl, hout, hlaw⟩ := ha out ho
  have hS' : Same m' ((m'.extends [(g.toU256.toNat, (4 + q'.length).toU256.toNat),
      (g.toU256.toNat, (0 : U256).toNat)]).write g.toU256.toNat ((reply E ok rs).take (0 : U256).toNat)) 0 g := by
    rw [e1]
    refine Same.trans ?_ (.write (.inl (by omega)))
    exact fun j _ _ => Memory.byteAt_extends ..
  have hS₁ := (hs.part (Nat.zero_le _) (by omega)).trans hS'
  have F1 := P1.spilled.free
  refine gate_took (P1.over ⟨(hS₁.wordAt (by omega) (by omega)).trans F1.ptr, F1.low, F1.top,
    (hS₁.wordAt (by omega) (by omega)).trans F1.zero⟩ (Nat.le_refl _) (hS₁.part (by omega) (by omega)) (hS₁.part (by omega) (by omega)))
    (by omega) hout fun M f' r' j1 j2 j3 hle P' => h E ok rs M f' r' j1 j2 j3 hlaw (by omega) P'

end Knomosis.StepVMRoot
