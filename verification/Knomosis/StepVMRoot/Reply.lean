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
Knomosis.StepVMRoot.Reply: how `planStep` takes in the answer of the laws of
rooms and swaps (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof

variable {ctx : CallContext} {Q : Res → Prop} {m m' M : Memory} {s : List U256}

/-- **The answer of the laws**: whether the law applies, and the seven records after the step. -/
def reply (ok : Prop) [Decidable ok] (rs : Nat → Bytes) : Bytes :=
  (yes ok).toBytes ++ ((Nat.toU256 64).toBytes ++
    (itemHeads (fun j => bytesArg (rs j)) 7 7 ++ itemBytes (fun j => bytesArg (rs j)) 7))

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
theorem reply_length {ok : Prop} [Decidable ok] {rs : Nat → Bytes} :
    (reply ok rs).length = 288 + (itemBytes (fun j => bytesArg (rs j)) 7).length := by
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
    Enter prog ctx 188 ⟨l.toU256 :: ret :: s, m⟩ Q ↔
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
  steps [code 188, h1, ite_true, Nat.toU256_add_toU256, h2]

/-- The first `i` records, taken in: their places at `e`, and they past those. -/
def TakenIn (M : Memory) (e g : Nat) (rs : Nat → Bytes) (i : Nat) : Prop :=
  ∀ j < i, ∃ t, M.wordAt (e + 32 * j) = Nat.toU256 t ∧ Held M g t (rs j) ∧ e + 224 ≤ t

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
theorem TakenIn.next {e g g' f i q : Nat} {rs : Nat → Bytes} (h : TakenIn M e g rs i) (hf : Free m f) (hi : i < 7)
    (hG : Grown m M f g) (he : f ≤ e) (hg : e + 224 ≤ g) (hg' : g + 32 + (rs i).length ≤ g') (ht : g' < 2 ^ 64) :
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
  have hold : Same M (tookIn M g g' (e + 32 * i) q (rs i)) (e + 224) (g - (e + 224)) := by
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

/-- One round of the loop: record `i`, whose bytes begin `224 + c` past the places. -/
theorem reply_round {ok : Prop} [Decidable ok] {e f g c i : Nat} {xs : Bytes} (hi : i < 7) (h0 : 128 ≤ f)
    (hg : e ≤ g) (hg' : g < 2 ^ 63) (hp : M.wordAt 64 = g.toU256)
    (w1 : M.wordAt (f + 64 + 32 * i) = (224 + c).toU256) (hstr : Str M (f + 64 + (224 + c)) xs)
    (hin : f + 64 + (224 + c) + 32 + xs.length ≤ e)
    (h : Enter prog ctx 189 ⟨(e + 32 * (i + 1)).toU256 :: (f + 64).toU256 :: (f + 64 + 32 * (i + 1)).toU256 ::
        (f + 64 + 224).toU256 :: e.toU256 :: yes ok :: e.toU256 :: s,
        tookIn (((M.extend (f + 64 + 32 * i) 32).extend (f + 64 + (224 + c)) 32).extend 64 32) g
          (g + (32 + (xs.length + 31) / 32 * 32)) (e + 32 * i) (f + 64 + (224 + c) + 32) xs⟩ Q) :
    Enter prog ctx 189 ⟨(e + 32 * i).toU256 :: (f + 64).toU256 :: (f + 64 + 32 * i).toU256 ::
        (f + 64 + 224).toU256 :: e.toU256 :: yes ok :: e.toU256 :: s, M⟩ Q := by
  have hlt : ¬ (f + 64 + 32 * i).toU256.ltCheck (f + 64 + 224).toU256 = 0 :=
    U256.ltCheck_ne_zero_of_toNat_lt (by
      rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  have c1 : (224 + c).toU256.gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by
    rw [gt_mask64, toNat_word (by omega)]; omega
  have c2 : ((f + 64 + (224 + c) + 31).toU256.sltCheck e.toU256).eqCheck 0 = 0 := by
    rw [U256.eqCheck_eq_zero_iff, ne_eq, small_slt (by omega) (by omega)]; omega
  have c3 : (f + 64 + (224 + c) + xs.length + 32).toU256.gtCheck e.toU256 = 0 := by
    refine U256.gtCheck_eq_zero_of_toNat_le ?_
    rw [toNat_word (by omega), toNat_word (by omega)]; omega
  have hroom {M' : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := 
    room_enter (ctx := ctx) (m := M') (p := g) (n := 32 + (xs.length + 31) / 32 * 32) (ret := r) (s := s')
      (Q := Q') (by omega)
  have hbytes : Wrote M (f + 64 + (224 + c) + 32) xs := hstr.2
  have hround : (32 + (xs.length + 31) / 32 * 32 + 31) / 32 * 32 = 32 + (xs.length + 31) / 32 * 32 := by
    omega
  steps_mem [code 189, hlt, ite_false, w1, c1, c2, ite_true, hstr.1]
  steps_mem [c3, ite_true, sizeOf_enter (ctx := ctx) (show xs.length < 2 ^ 63 by omega),
    hp, hroom, hround]
  rw [Wrote.read (p := f + 64 + (224 + c) + 32) ?_]
  swap
  · exact hbytes.same (by untouched)
  exact h

/-- Where record `i` stands in the answer. -/
theorem reply_item {ok : Prop} [Decidable ok] {rs : Nat → Bytes} {f i : Nat} (hw : Wrote M f (reply ok rs)) (hi : i < 7) :
    M.wordAt (f + 64 + 32 * i) = (224 + (itemBytes (fun j => bytesArg (rs j)) i).length).toU256 ∧
      Str M (f + 64 + (224 + (itemBytes (fun j => bytesArg (rs j)) i).length)) (rs i) ∧
      (itemBytes (fun j => bytesArg (rs j)) i).length + (32 + ((rs i).length + 31) / 32 * 32) ≤
        (itemBytes (fun j => bytesArg (rs j)) 7).length := by
  obtain ⟨ys, hys⟩ := itemBytes_split (fun j => bytesArg (rs j)) hi
  obtain ⟨zs, hzs⟩ := itemHeads_split (fun j => bytesArg (rs j)) 7 hi
  have hil := congrArg List.length hys
  simp only [List.length_append, bytesArg_length] at hil
  have hr := hw.right.right
  refine ⟨?_, ?_, by omega⟩
  · have := (hzs ▸ hr.left).right.left.wordAt
    rwa [U256.length_toBytes, U256.length_toBytes, itemHeads_length] at this
  · have := (hys ▸ hr.right).right.left.str
    rwa [U256.length_toBytes, U256.length_toBytes, itemHeads_length, Nat.add_assoc (f + 32 + 32)] at this

/-- **The records taken in**, from record `i` on. -/
theorem reply_loop {ok : Prop} [Decidable ok] {rs : Nat → Bytes} {f e : Nat} (hf : Free m f)
    (hf' : f < 2 ^ 62) (he : e = f + (reply ok rs).length) (hl : (reply ok rs).length < 2 ^ 40)
    (h : ∀ M f', Grown m M f f' → f' ≤ e + (reply ok rs).length → RecordsAt M f f' e rs →
      Enter prog ctx 58 ⟨Nat.toU256 0 :: Nat.toU256 0 :: e.toU256 :: yes ok :: s, M⟩ Q) :
    ∀ (d i : Nat) (M : Memory) (g : Nat), i + d = 7 → g = e + 224 + (itemBytes (fun j => bytesArg (rs j)) i).length →
      Grown m M f g → Wrote M f (reply ok rs) → TakenIn M e g rs i →
      Enter prog ctx 189 ⟨(e + 32 * i).toU256 :: (f + 64).toU256 :: (f + 64 + 32 * i).toU256 ::
        (f + 64 + 224).toU256 :: e.toU256 :: yes ok :: e.toU256 :: s, M⟩ Q := by
  have h0 := hf.low
  have hlen := reply_length (ok := ok) (rs := rs)
  intro d
  induction d with
  | zero =>
    intro i M g hi hg hG hw hrec
    obtain rfl : i = 7 := by omega
    have hlt : (f + 64 + 32 * 7).toU256.ltCheck (f + 64 + 224).toU256 = 0 := U256.ltCheck_eq_zero_of_toNat_le (Nat.le_refl _)
    steps_mem [code 189, hlt, ite_true]
    refine h M g hG (by omega) ⟨by omega, by omega, fun j hj => ?_⟩
    obtain ⟨t, a1, a2, a3⟩ := hrec j hj
    exact ⟨t, a1, a2, .inr (by omega)⟩
  | succ d ih =>
    intro i M g hi hg hG hw hrec
    have hfree := hG.free
    obtain ⟨w1, hstr, hil⟩ := reply_item hw (show i < 7 by omega)
    generalize hc : (itemBytes (fun j => bytesArg (rs j)) i).length = c at *
    have ge {M : Memory} {a k : Nat} (h : Grown m M f g) : Grown m (M.extend a k) f g :=
      h.trans hf (h.free.extend)
    obtain ⟨n1, n2, n3⟩ := (((hrec.extend (a := f + 64 + 32 * i) (k := 32)).extend
      (a := f + 64 + (224 + c)) (k := 32)).extend (a := 64) (k := 32)).next hf (by omega)
      (ge (ge (ge hG))) (g' := g + (32 + ((rs i).length + 31) / 32 * 32)) (q := f + 64 + (224 + c) + 32)
      (by omega) (by omega) (by omega) (by omega)
    have b1 : f + 64 + (224 + c) + 32 + (rs i).length ≤ e := by omega
    refine reply_round (by omega) h0 (by omega) (by omega) hfree.ptr w1 hstr b1 ?_
    have b2 : g + (32 + ((rs i).length + 31) / 32 * 32) =
        e + 224 + (itemBytes (fun j => bytesArg (rs j)) (i + 1)).length := by
      rw [itemBytes_succ, List.length_append, bytesArg_length, hc]; omega
    have b3 : i + 1 + d = 7 := by omega
    have b4 : f + (reply ok rs).length ≤ 96 + (e - 96) := by omega
    have b5 : 96 ≤ f := by omega
    have n4 := n2.part b5 b4
    exact ih (i + 1) _ _ b3 b2 n1 (hw.same (Same.trans (Same.extend.trans (Same.extend.trans .extend)) n4)) n3

/-- Seven other records for a plan, not yet stored. -/
theorem Planned.recorded {m M : Memory} {f p f' r r' bal0 bal1 bal2 fits applies recipient units signer charge poster
    pay : Nat} {rs rs' : Nat → List UInt8} (hf : Free m f)
    (h : Planned m M f p f' r bal0 bal1 bal2 fits applies recipient units signer charge poster pay rs)
    (hr : RecordsAt M (p + 224) f' r' rs') :
    Planned m (M.write (p + 128) r'.toU256.toBytes) f p f' r' bal0 bal1 bal2 fits applies
      recipient units signer charge poster pay rs' := by
  have c0 := hf.low
  have c1 := h.low
  have c2 := h.high
  have hl (w : U256) : w.toBytes.length = 32 := U256.length_toBytes w
  have e {i : Nat} (hi : i + 32 ≤ p + 128 ∨ p + 160 ≤ i) :
      (M.write (p + 128) r'.toU256.toBytes).wordAt i = M.wordAt i := wordAt_other hi.symm
  obtain ⟨a1, a2, a3, a4, -, a6, a7⟩ := h.plan
  exact h.set hf (Same.write (.inl (by omega))) (Same.write (.inr (by rw [hl]; omega))) hr
    ⟨(e (by omega)).trans a1, (e (by omega)).trans a2, (e (by omega)).trans a3, (e (by omega)).trans a4,
      wordAt_same rfl, (e (by omega)).trans a6, (e (by omega)).trans a7⟩

/-- **The records and the verdict of the law, stored.** -/
theorem store_law {A ok : Prop} [Decidable A] [Decidable ok] {j1 j2 n o a ret : U256} {f p f' r r' bal0 bal1 bal2 fits
    recipient units signer charge poster pay : Nat} {rs rs' : Nat → List UInt8} (hf : Free m f)
    (P : Planned m M f p f' r bal0 bal1 bal2 fits (if A then 1 else 0) recipient units signer charge poster pay rs)
    (hr : RecordsAt M (p + 224) f' r' rs')
    (h : ∀ M', Planned m M' f p f' r' bal0 bal1 bal2 fits (if A ∧ ok then 1 else 0)
        recipient units signer charge poster pay rs' →
      Enter prog ctx 56 ⟨Nat.toU256 0 :: Nat.toU256 0 :: Nat.toU256 0 :: n :: o :: a :: ret :: p.toU256 :: s, M'⟩ Q) :
    Enter prog ctx 58 ⟨j1 :: j2 :: r'.toU256 :: yes ok :: n :: o :: a :: ret :: p.toU256 :: s, M⟩ Q := by
  have c1 := P.high
  have c2 := P.grown.free.top
  have hA := P.plan.applies
  have hyes {B : Prop} [Decidable B] : (if B then 1 else 0 : Nat).toU256 = yes B := by
    unfold yes; split <;> rfl
  rw [hyes] at hA
  steps_mem [code 58, code 59, hA, yes_not, not_not]
  have key {B : Prop} [Decidable B] := ((P.recorded hf hr).grow hf
    ((P.recorded hf hr).grown.free.extend (a := p + 192) (n := 32))).applied (ap := if B then 1 else 0) hf
  simp only [hyes] at key
  by_cases a : A
  · rw [ite_eq_right (by rw [yes_eq_zero]; exact not_not.2 a)]
    refine h _ ?_
    simpa only [a, true_and] using key (B := ok)
  · rw [ite_eq_left (yes_eq_zero.2 a)]
    refine h _ ?_
    simpa only [a, false_and] using key (B := A)

/-- **The answer of the laws, taken in**: the plan has the records of the answer, and the action applies
where it did before and the law applies too. -/
theorem reply_enter {A ok : Prop} [Decidable A] [Decidable ok] {rs rs' : Nat → Bytes} {m0 : Memory}
    {f0 f p r bal0 bal1 bal2 fits recipient units signer charge poster pay : Nat} {n o a ret : U256}
    (hf0 : Free m0 f0)
    (P : Planned m0 m f0 p f r bal0 bal1 bal2 fits (if A then 1 else 0) recipient units signer charge poster pay rs')
    (hf' : f < 2 ^ 62) (hl : (reply ok rs).length < 2 ^ 40)
    (h : ∀ M f' r', f' ≤ f + 2 ^ 41 → Planned m0 M f0 p f' r' bal0 bal1 bal2 fits (if A ∧ ok then 1 else 0)
        recipient units signer charge poster pay rs →
      Enter prog ctx 56 ⟨Nat.toU256 0 :: Nat.toU256 0 :: Nat.toU256 0 :: n :: o :: a :: ret :: p.toU256 :: s, M⟩ Q) :
    EndsWith prog ctx (reply ok rs) (.next (.plain (.swap 0)) (.next (.plain (.dup 1)) (.next (.plain .iszero)
          (.next (.push [13, 13] (by decide)) (.branch t_2a52_c190 t_0d0d_c190)))))
      ⟨1 :: Nat.toU256 224 :: f.toU256 :: n :: o :: a :: ret :: p.toU256 :: s, m⟩ Q := by
  have hf := P.grown.free
  have h0 := hf.low
  refine .next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.zero (by rfl) ?_))))
  unfold t_2a52_c190
  refine .next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl
    (.succ (by decide) ?_)))))
  unfold t_2a87_c190
  refine .dest (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl
    (.next nofun rfl (.next nofun rfl (.next nofun rfl (.copy (toNat_word (Nat.lt_trans hl (by omega))) (.of ?_))))))))))
  change Ends prog ctx _ ⟨(reply ok rs).length.toU256 :: f.toU256 :: Nat.toU256 224 :: n :: o :: a :: ret ::
    p.toU256 :: s, m.write f.toU256.toNat (reply ok rs)⟩ Q
  rw [toNat_word (show f < 2 ^ 256 by omega)]
  have hw : Wrote (m.write f (reply ok rs)) f (reply ok rs) := .put
  have hS : Same m (m.write f (reply ok rs)) 0 f := .write (.inl (by omega))
  generalize m.write f (reply ok rs) = M at *
  have hlen := reply_length (ok := ok) (rs := rs)
  have hmod := itemBytes_words rs 7
  have w1 := hw.left.wordAt
  have w2 := hw.right.left.wordAt
  rw [U256.length_toBytes] at w2
  generalize hR : (reply ok rs).length = R at *
  have r1 : f.toU256 + R.toU256 = (f + R).toU256 := Nat.toU256_add_toU256 ..
  have r2 : (R + 31) / 32 * 32 = R := by omega
  steps_mem [room_enter (ctx := ctx) (show f + R + 31 < 2 ^ 64 by omega), r1, r2, w1, w2, yes_not, not_not]
  have c1 : ((f + R).toU256 - f.toU256).sltCheck (Nat.toU256 64) = 0 := by
    rw [word_sub (by omega) (by omega), small_slt (by omega) (by omega)]; omega
  have c2 : yes ok - yes ok = 0 := (sub_eq_zero_iff ..).2 rfl
  have c3 : (Nat.toU256 64).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by decide +kernel
  have c4 : ((f + 64 + 31).toU256.sltCheck (f + R).toU256).eqCheck 0 = 0 := by
    rw [U256.eqCheck_eq_zero_iff, ne_eq, small_slt (by omega) (by omega)]; omega
  have hroom {M' : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := 
    room_enter (ctx := ctx) (m := M') (p := f + R) (n := 224) (ret := r) (s := s') (Q := Q') (by omega)
  have c5 : (f + 64 + 224).toU256.gtCheck (f + R).toU256 = 0 := by
    refine U256.gtCheck_eq_zero_of_toNat_le ?_
    rw [toNat_word (by omega), toNat_word (by omega)]; omega
  have at_x {q' : St} : Ends prog ctx t_2aef_c190 q' Q ↔ Enter prog ctx 189 q' Q :=
    (Enter.of (show prog[189]? = some t_2aef_c190 from rfl)).symm
  steps_mem [c1, c2, c3, c4, c5, ite_true, hroom, ↓at_x]
  have g1 : Grown m M f f := ⟨⟨(hS.wordAt (by omega) (by omega)).trans hf.ptr, hf.low, hf.top,
    (hS.wordAt (by omega) (by omega)).trans hf.zero⟩, Nat.le_refl _, hS.part (by omega) (by omega)⟩
  have key := fun N g h1 h2 h3 h4 => reply_loop (ctx := ctx) (Q := Q) (s := n :: o :: a :: ret :: p.toU256 :: s) hf
    (by omega) (show f + R = f + (reply ok rs).length by rw [hR]) (by omega) (fun N f' g2 hf2 hrec => ?_) 7 0 N g rfl
    h1 h2 h3 h4
  · refine key _ (f + R + 224) rfl ?_ ?_ fun j hj => absurd hj (by omega)
    · refine ⟨⟨Memory.wordAt_write_self .., by omega, by omega, Eq.trans ?_ g1.free.zero⟩, by omega,
        g1.same.trans ?_⟩
      · refine Same.wordAt (a := 96) (n := 32) ?_ (Nat.le_refl _) (Nat.le_refl _)
        untouched
      · untouched
    · refine hw.same ?_
      untouched
  refine store_law hf0 (P.grow hf0 g2) ⟨by have := P.high; have := hrec.low; omega, hrec.high, fun j hj => ?_⟩
    fun M' P' => h M' f' _ (by omega) P'
  obtain ⟨t, a1, a2, a3⟩ := hrec.item j hj
  exact ⟨t, a1, a2, a3.imp_right fun h => by have := P.high; omega⟩

/-- **A call that failed** ends the step. -/
theorem reply_fail {rd : Bytes} (h : ∀ z, Q (.reverted z)) :
    EndsWith prog ctx rd (.next (.plain (.swap 0)) (.next (.plain (.dup 1)) (.next (.plain .iszero)
          (.next (.push [13, 13] (by decide)) (.branch t_2a52_c190 t_0d0d_c190)))))
      ⟨0 :: Nat.toU256 224 :: s, m⟩ Q := by
  refine .next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.succ (show (1 : U256) ≠ 0 by decide) ?_))))
  unfold t_0d0d_c190
  refine .dest (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl (.next nofun rfl
    (.copySome ?_ fun m' => .next nofun rfl (.next nofun rfl (.revert h))))))))
  change rd.length.toU256.toNat ≤ rd.length
  exact U256.toNat_toU256 _ ▸ Nat.mod_le ..

/-- **The laws of rooms and swaps, asked.**  The plan gets the records of the answer, and the action
applies where it did before and the law applies too. -/
theorem law_enter {answers : U256 → Bytes → Option Bytes → Prop} {Q' : Res → Prop} {A : Prop} [Decidable A]
    {rs' : Nat → Bytes} {m0 : Memory} {laws a pos o ret d : U256} {xs : List UInt8} {queued relayed : Bool}
    {f0 f p r bal0 bal1 bal2 fits recipient units signer sum charge poster pay n k : Nat}
    {Law : Prop → (Nat → Bytes) → Prop} (hQ : Asking prog ctx answers Q' Q) (hf0 : Free m0 f0)
    (P : Planned m0 m f0 p f r bal0 bal1 bal2 fits (if A then 1 else 0) recipient units signer sum poster pay rs')
    (hf' : f < 2 ^ 61) (hn : n < 2 ^ 20) (hcd : ctx.calldata.length < 2 ^ 32)
    (hA : ActionIn ctx a k d xs signer charge poster pay) (hF : FlagsIn ctx a queued relayed)
    (hr' : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q' (.reverted z))
    (h0 : (∀ i < n, (valueAt ctx o i).length ≤ ctx.calldata.length) → answers ((Nat.toU256 1 <<< 160 - Nat.toU256 1).and laws)
        (question (actionArg k xs signer queued charge poster pay relayed) pos (passed ctx o) n) none →
      ∀ z, Q (.reverted z))
    (h1 : (∀ i < n, (valueAt ctx o i).length ≤ ctx.calldata.length) → ∀ out, answers ((Nat.toU256 1 <<< 160 - Nat.toU256 1).and laws)
        (question (actionArg k xs signer queued charge poster pay relayed) pos (passed ctx o) n) (some out) →
      ∃ (ok : Prop) (_ : Decidable ok) (rs : Nat → Bytes), out = reply ok rs ∧ out.length < 2 ^ 40 ∧ Law ok rs)
    (h : ∀ (ok : Prop) [Decidable ok] rs M f' r', Law ok rs → f' ≤ f + 2 ^ 41 →
      Planned m0 M f0 p f' r' bal0 bal1 bal2 fits (if A ∧ ok then 1 else 0) recipient units signer sum poster pay rs →
      Enter prog ctx 56 ⟨Nat.toU256 0 :: Nat.toU256 0 :: Nat.toU256 0 :: n.toU256 :: o :: a :: ret :: p.toU256 :: s, M⟩ Q) :
    Ends prog ctx t_293e_c55
      ⟨laws :: Nat.toU256 224 :: pos :: n.toU256 :: o :: a :: ret :: p.toU256 :: s, m⟩ Q' := by
  have hf := P.grown.free
  have c0 := hf.low
  have hl : xs.length < 2 ^ 32 := by have := hA.fields.high; omega
  refine question_enter hf (by omega) hn hcd hA hF hl hA.signer_lt hA.poster_lt hr' fun m' q hshort hq hw hs hlen => ?_
  have e1 : f.toU256.toNat = f := toNat_word (by omega)
  have e2 : q.length.toU256.toNat = q.length := toNat_word (by omega)
  have e3 : (m'.read f.toU256.toNat q.length.toU256.toNat).1 = q := by rw [e1, e2, hw.read]
  refine hQ _ _ _ _ _ _ _ _ [] (fun hz rd M => reply_fail (h0 hshort (by rwa [e3, hq] at hz))) fun out ho => ?_
  rw [e3, hq] at ho
  obtain ⟨ok, _, rs, rfl, hout, hlaw⟩ := h1 hshort out ho
  refine reply_enter hf0 (P.grow hf0 (?_ : Grown m _ f f)) (by omega) hout fun M f' r' hle P' => h ok rs M f' r' hlaw hle P'
  have hS : Same m ((m'.extends [(f.toU256.toNat, q.length.toU256.toNat), (f.toU256.toNat, (Nat.toU256 0).toNat)]).write
      f.toU256.toNat ((reply ok rs).take (Nat.toU256 0).toNat)) 0 f := by
    rw [e1]
    refine hs.trans (Same.trans ?_ (.write (.inl (by omega))))
    exact fun j _ _ => Memory.byteAt_extends ..
  exact ⟨⟨(hS.wordAt (by omega) (by omega)).trans hf.ptr, hf.low, hf.top,
    (hS.wordAt (by omega) (by omega)).trans hf.zero⟩, Nat.le_refl _, hS.part (by omega) (by omega)⟩

/-- What the laws say of an action: only rooms and swaps have one in a contract of its own, and every
other action applies as far as they go. -/
def LawSays (Law : Prop → (Nat → Bytes) → Prop) (k : Nat) (ok : Prop) (rs : Nat → Bytes) : Prop :=
  if HasLaw k then Law ok rs else ok ∧ rs = fun _ => []

/-- **`planStep`.**  It returns the plan at `f`, or reverts where a cell that it needs is not opened. -/
theorem plan_enter {answers : U256 → Bytes → Option Bytes → Prop} {Q' : Res → Prop} {f q n signer charge poster pay : Nat}
    {laws a pos o ret : U256} {k acc units sold : Nat} {d : U256} {xs : List UInt8} {queued relayed : Bool}
    {cells : List Raw} {W R : Prop} [Decidable W] {F : Nat → Nat → Nat → Nat × Nat × Nat × Nat}
    {Law : Prop → (Nat → Bytes) → Prop} (hQ : Asking prog ctx answers Q' Q) (hQ' : ∀ r, Q r → Q' r)
    (hl : ListAt m f q cells) (ht : f < 2 ^ 60) (hn : n < 2 ^ 20) (hcd : ctx.calldata.length < 2 ^ 32)
    (hA : ActionIn ctx a k d xs signer charge poster pay) (hFl : FlagsIn ctx a queued relayed)
    (hb : Buys ctx k d xs.length acc units) (hacc : acc < 2 ^ 64) (hun : units < 2 ^ 256)
    (hsold : Sells ctx k d xs.length sold) (hsum : charge + sold < 2 ^ 256)
    (hW : FitsAs ctx k d xs.length o n W R) (hF : BalancesAs ctx k d xs.length signer F)
    (hr : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z))
    (hR : R → ∀ z, Q (.reverted z))
    (hr1 : W → units ≠ 0 → (∀ i < n, ¬ Is ctx o (Nat.toU256 13) acc.toU256 0 i) → ∀ z, Q (.reverted z))
    (hr2 : W → pay ≠ 0 → (∀ i < n, ¬ Is ctx o (Nat.toU256 13) poster.toU256 0 i) → ∀ z, Q (.reverted z))
    (hz : ∀ v1 v2, Budgets ctx o n acc units poster pay W v1 v2 → AllFit W acc units poster pay v1 v2 →
      (∀ x y z, ¬ BalancesAre ctx o n cells x y z) → ∀ z, Q (.reverted z))
    (hs : ∀ v1 v2 x y z ok rs, Budgets ctx o n acc units poster pay W v1 v2 → AllFit W acc units poster pay v1 v2 →
      BalancesAre ctx o n cells x y z → (F x y z).1 = 1 → LawSays Law k ok rs → ok →
      (∀ c, ¬ BudgetHeld ctx o n signer c) → ∀ z, Q (.reverted z))
    (h0 : HasLaw k → ∀ v1 v2 x y z, Budgets ctx o n acc units poster pay W v1 v2 → AllFit W acc units poster pay v1 v2 →
      BalancesAre ctx o n cells x y z → (∀ i < n, (valueAt ctx o i).length ≤ ctx.calldata.length) →
      answers ((Nat.toU256 1 <<< 160 - Nat.toU256 1).and laws)
        (question (actionArg k xs signer queued charge poster pay relayed) pos (passed ctx o) n) none →
      ∀ z, Q (.reverted z))
    (h1 : HasLaw k → ∀ x y z, BalancesAre ctx o n cells x y z → (∀ i < n, (valueAt ctx o i).length ≤ ctx.calldata.length) → ∀ out,
      answers ((Nat.toU256 1 <<< 160 - Nat.toU256 1).and laws)
        (question (actionArg k xs signer queued charge poster pay relayed) pos (passed ctx o) n) (some out) →
      ∃ (ok : Prop) (_ : Decidable ok) (rs : Nat → Bytes), out = reply ok rs ∧ out.length < 2 ^ 40 ∧ Law ok rs)
    (hno : ¬ R → ∀ M' f' v1 v2, f' ≤ f + 2 ^ 34 → Budgets ctx o n acc units poster pay W v1 v2 →
      ¬ AllFit W acc units poster pay v1 v2 →
      Planned m M' f f f' (f + 416) 0 0 0 0 0 acc units signer (charge + sold) poster pay (fun _ => []) →
      Q (.returned ⟨f.toU256 :: s, M'⟩))
    (hyes : ¬ R → ∀ M' f' r v1 v2 x y z (ok : Prop) [Decidable ok] rs c, f' ≤ f + 2 ^ 42 →
      Budgets ctx o n acc units poster pay W v1 v2 → AllFit W acc units poster pay v1 v2 →
      BalancesAre ctx o n cells x y z → LawSays Law k ok rs →
      ((F x y z).1 = 1 ∧ ok → BudgetHeld ctx o n signer c) →
      Planned m M' f f f' r (F x y z).2.1 (F x y z).2.2.1 (F x y z).2.2.2 1
        (if ((F x y z).1 = 1 ∧ ok) ∧ charge + sold ≤ c + (if acc = signer then units else 0) then 1 else 0)
        acc units signer (charge + sold) poster pay rs →
      Q (.returned ⟨f.toU256 :: s, M'⟩)) :
    Enter prog ctx 158 ⟨laws :: a :: pos :: q.toU256 :: o :: n.toU256 :: ret :: s, m⟩ Q' := by
  have hf := hl.free
  have c0 := hf.low
  have hap {v : Nat} (h : v < 2) : v = if v = 1 then 1 else 0 := by split <;> omega
  have hu {v1 v2} (h : AllFit W acc units poster pay v1 v2) : units < 2 ^ 64 := by
    rcases h.2.1 with h | h
    · omega
    · exact h.1
  have hlaw (hk : ¬ HasLaw k) : LawSays Law k True fun _ => [] := by
    rw [LawSays, ite_eq_right hk]; exact ⟨trivial, rfl⟩
  refine plan_balances hl (by omega) (by omega) hcd hA hb hacc hun hsold hsum hW hF
    (fun hc z => hQ' _ (hr hc z)) (fun hc z => hQ' _ (hR hc z)) (fun h2 h3 h4 z => hQ' _ (hr1 h2 h3 h4 z))
    (fun h2 h3 h4 z => hQ' _ (hr2 h2 h3 h4 z)) (fun v1 v2 h2 h3 h4 z => hQ' _ (hz v1 v2 h2 h3 h4 z))
    (fun hnr M' f' v1 v2 h2 h3 h4 h5 => hQ' _ (hno hnr M' f' v1 v2 h2 h3 h4 h5))
    (fun hnr hk M' f' v1 v2 x y z hf' hB hfit hbal h2 P => ?_) (fun hnr hk M' f' v1 v2 x y z hf' hB hfit hbal h2 P => ?_)
  · rw [hap h2] at P
    refine finish_plan hf P (by omega) (by omega) hcd hA.signer_enter hacc (hu hfit) hA.signer_lt hsum
      (fun hc z => hQ' _ (hr hc z)) (fun h3 h4 u => hQ' _ (hs v1 v2 x y z True _ hB hfit hbal h3 (hlaw hk) trivial h4 u))
      fun M'' f'' c hf'' hc P' => hQ' _ (hyes hnr M'' f'' (f + 416) v1 v2 x y z True _ c (by omega) hB hfit hbal (hlaw hk)
        (fun h => hc h.1) ?_)
    simpa only [and_true] using P'
  · rw [hap h2] at P
    refine law_enter hQ hf P (by omega) hn hcd hA hFl (fun hc z => hQ' _ (hr hc z)) (h0 hk v1 v2 x y z hB hfit hbal) (h1 hk x y z hbal)
      fun ok _ rs M g r' hlaw' hg P' => ?_
    have hsay : LawSays Law k ok rs := by rw [LawSays, ite_eq_left hk]; exact hlaw'
    exact finish_plan hf P' (by omega) (by omega) hcd hA.signer_enter hacc (hu hfit) hA.signer_lt hsum hr
      (fun h3 h4 u => hs v1 v2 x y z ok rs hB hfit hbal h3.1 hsay h3.2 h4 u)
      fun M'' f'' c hf'' hc P' => hyes hnr M'' f'' r' v1 v2 x y z ok rs c (by omega) hB hfit hbal hsay hc P'

end Knomosis.StepVMRoot
