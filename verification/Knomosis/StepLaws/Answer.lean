-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Entry

/-!
Knomosis.StepLaws.Answer: how `KnomosisStepLaws` hands back whether the law
applies, and the seven values (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code

variable {ctx : CallContext} {Q : Res → Prop} {m m' : Memory} {s : List U256} {f C : Nat} {P : Nat → Nat} {v : Nat → List UInt8}
  {ok : Prop} [Decidable ok]

/-- **The answer so far**: the flag, the places of the first `i` values, and they. -/
structure Answered (m : Memory) (f : Nat) (ok : Prop) [Decidable ok] (v : Nat → Bytes) (i : Nat) : Prop where
  /-- The flag and the places. -/
  heads : Wrote m f ((yes ok).toBytes ++ ((Nat.toU256 64).toBytes ++ itemHeads (fun j => bytesArg (v j)) 7 i))
  /-- The values. -/
  items : Wrote m (f + 288) (itemBytes (fun j => bytesArg (v j)) i)

/-- Where a value is, as the answer says it. -/
theorem next_place {f l : Nat} (hf : f < 2 ^ 64) (hl : l < 2 ^ 64) :
    (f + 288 + l).toU256 - f.toU256 + ~~~ Nat.toU256 63 = (224 + l).toU256 := by
  refine eq_word ?_
  rw [U256.toNat_add, U256.toNat_sub, show (~~~ Nat.toU256 63).toNat = 2 ^ 256 - 64 by decide +kernel, toNat_word (by omega),
    toNat_word (by omega), Nat.lowBits_eq, Nat.lowBits_eq]
  omega

/-- A length, rounded up to words. -/
theorem rounded {l : Nat} (h : l < 2 ^ 63) :
    (Nat.toU256 (l + 31)).and (~~~ Nat.toU256 31) = ((l + 31) / 32 * 32).toU256 := by
  refine eq_word ?_
  rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, U256.toNat_and, toNat_word (by omega),
    toNat_word (by omega), Nat.and_comm, and_block (by omega) (by omega), Nat.mul_comm]

/-- What handing over a value writes: its place at `a`, and it at `p`. -/
def handed (M : Memory) (a p q b n : Nat) (w : U256) (xs : Bytes) : Memory :=
  ((((((M.write a w.toBytes).extend b 32).extend q 32).write p xs.length.toU256.toBytes).extend (q + 32) n).write
    (p + 32) xs).write (p + xs.length + 32) (Nat.toU256 0).toBytes

/-- What stands below both of them stays. -/
theorem handed_same {M : Memory} {a p q b n e k : Nat} {w : U256} {xs : Bytes} (h : e + k ≤ a ∨ a + 32 ≤ e) (hp : e + k ≤ p) :
    Same M (handed M a p q b n w xs) e k :=
  have h32 {w : U256} : w.toBytes.length = 32 := U256.length_toBytes w
  .trans (.trans (.trans (.trans (.trans (.trans (.write (by rw [h32]; exact h)) .extend) .extend) (.write (.inl hp))) .extend)
    (.write (.inl (by omega)))) (.write (.inl (by omega)))

/-- **One value more.** -/
theorem Answered.next {M : Memory} {i l b q n : Nat} (a : Answered M f ok v i) (hi : i < 7) (hf : 96 ≤ f)
    (hl : l = (itemBytes (fun j => bytesArg (v j)) i).length) :
    Same M (handed M (f + 64 + 32 * i) (f + 288 + l) q b n (224 + l).toU256 (v i)) 96 (f - 96) ∧
      Answered (handed M (f + 64 + 32 * i) (f + 288 + l) q b n (224 + l).toU256 (v i)) f ok v (i + 1) := by
  have h32 {w : U256} : w.toBytes.length = 32 := U256.length_toBytes w
  have h1 : ((yes ok).toBytes ++ (Nat.toU256 64).toBytes ++ itemHeads (fun j => bytesArg (v j)) 7 i).length = 64 + 32 * i := by
    simp only [List.length_append, h32, itemHeads_length]
  refine ⟨handed_same (.inl (by omega)) (by omega), ?_, ?_⟩
  · have a1 := a.heads
    rw [← List.append_assoc] at a1
    rw [itemHeads_succ, ← hl, ← List.append_assoc, ← List.append_assoc]
    refine .append (a1.same (by rw [h1]; exact handed_same (.inl (by omega)) (by omega))) ?_
    rw [h1, ← Nat.add_assoc]
    unfold handed
    wrote
  · rw [itemBytes_succ]
    refine .append (a.items.same (by rw [← hl]; exact handed_same (.inr (by omega)) (by omega))) ?_
    rw [← hl]
    unfold handed
    refine .append (by wrote) (.append ?_ ?_)
    · rw [h32]
      wrote
    · rw [h32, Nat.add_right_comm (f + 288 + l)]
      exact .zeros (by omega)

set_option maxRecDepth 8000 in
/-- **One value more.** -/
theorem hand_enter (hv : ∀ i < 7, (v i).length < 2 ^ 34) (hf : f < 2 ^ 40) (t : ∀ i < 7, m.wordAt (C + 32 * i) = (P i).toU256)
    (hC : 128 ≤ C) (hCf : C + 224 ≤ f) (h : ∀ i < 7, Held m f (P i) (v i))
    (hQ : Q (.finished (reply ok v))) {s : List U256} :
    ∀ (r i l : Nat) (M : Memory), r + i = 7 → l = (itemBytes (fun j => bytesArg (v j)) i).length → l ≤ 2 ^ 35 * i → Same m M 96 (f - 96) →
      Answered M f ok v i →
      Enter prog ctx 80 ⟨i.toU256 :: (f + 64 + 32 * i).toU256 :: (C + 32 * i).toU256 :: (f + 288 + l).toU256 :: f.toU256 :: f.toU256 :: s, M⟩ Q := by
  intro r
  induction r with
  | zero =>
    intro i l M hi hl hb hs a
    obtain rfl : i = 7 := by omega
    refine (code 80).2 ?_
    steps_mem []
    have e : ((f + 288 + l).toU256 - f.toU256).toNat = 288 + l := by
      rw [U256.toNat_sub, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq]; omega
    have hw : Wrote M f (reply ok v) := by
      have hx : Wrote M (f + 288) (itemBytes (fun j => bytesArg (v j)) 7) := a.items
      have hh := a.heads.append (ys := itemBytes (fun j => bytesArg (v j)) 7) (by
        simp only [List.length_append, U256.length_toBytes, itemHeads_length]
        exact hx)
      simpa only [reply, List.append_assoc] using hh
    have hr := hw.read
    rw [reply_length, ← hl] at hr
    simp only [e]
    rw [hr]
    exact hQ
  | succ r ih =>
    intro i l M hi hl hb hs a
    refine (code 80).2 ?_
    steps_mem []
    have hlt : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 7) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
    have i7 : i < 7 := by omega
    have hh := h i i7
    have h1 := hh.low
    have h2 := hh.high
    have hvi := hv i i7
    have hp : M.wordAt (C + 32 * i) = (P i).toU256 := (hs.wordAt (by omega) (by omega)).trans (t i i7)
    have hstr : Str M (P i) (v i) := hh.str.same (by
      intro x hx1 hx2; exact hs x (by omega) (by omega))
    have hlen {w : U256} : (M.write (f + 64 + 32 * i) w.toBytes).wordAt (P i) = (v i).length.toU256 :=
      (wordAt_other (by omega)).trans hstr.1
    have e1 := next_place (f := f) (l := l) (by omega) (by omega)
    have e2 := rounded (l := (v i).length) (by omega)
    simp only [hp, toNat_word (show P i < 2 ^ 256 by omega), e1, hlen, toNat_word (show (v i).length < 2 ^ 256 by omega),
      Nat.toU256_add_toU256, e2, toNat_word (show P i + 32 < 2 ^ 256 by omega),
      toNat_word (show f + 288 + l + (v i).length + 32 < 2 ^ 256 by omega)]
    rw [ite_eq_right (by rw [ite_eq_left i7]; decide)]
    have hr : (((((M.write (f + 64 + 32 * i) (224 + l).toU256.toBytes).extend (C + 32 * i) 32).extend (P i) 32).write
        (f + 288 + l) (v i).length.toU256.toBytes).read (P i + 32) (v i).length).1 = v i :=
      Wrote.read (Wrote.same hstr.2 (by untouched))
    rw [hr]
    have h32 {w : U256} : w.toBytes.length = 32 := U256.length_toBytes w
    rw [show ((v i).length + 31) / 32 * 32 + (f + 288 + l) + 32 = f + 288 + (l + (32 + ((v i).length + 31) / 32 * 32)) by omega,
      show f + 64 + 32 * i + 32 = f + 64 + 32 * (i + 1) by omega, show C + 32 * i + 32 = C + 32 * (i + 1) by omega]
    obtain ⟨n1, n2⟩ := a.next (b := C + 32 * i) (q := P i) (n := (v i).length) i7 (by omega) hl
    refine ih (i + 1) _ _ (by omega) ?_ (by omega) (hs.trans n1) n2
    rw [itemBytes_succ, List.length_append, bytesArg_length, ← hl]

/-- **The answer.** -/
theorem answer_enter (t : Table m f C P v) (hf : f < 2 ^ 40) (hv : ∀ i < 7, (v i).length < 2 ^ 34) (hQ : (reply ok v).length < 2 ^ 40 → Q (.finished (reply ok v))) :
    Enter prog ctx 82 ⟨yes ok :: C.toU256 :: s, m⟩ Q := by
  have hlen : (reply ok v).length < 2 ^ 40 := by
    have sum : ∀ i ≤ 7, (itemBytes (fun j => bytesArg (v j)) i).length ≤ 2 ^ 35 * i := by
      intro i hi
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have := hv i (by omega)
        have := ih (by omega)
        rw [itemBytes_succ, List.length_append, bytesArg_length]
        omega
    have := sum 7 (Nat.le_refl _)
    rw [reply_length]; omega
  replace hQ := hQ hlen
  have at80 {q : St} : Ends prog ctx t_01a4_c82 q Q ↔ Enter prog ctx 80 q Q := (code 80).symm
  steps_mem [code 82, t.free.ptr, ↓at80, yes_not, not_not]
  have hi : (itemBytes (fun j => bytesArg (v j)) 0).length = 0 := rfl
  refine hand_enter hv hf t.ptr t.low t.high t.held hQ 7 0 0 _ rfl rfl (Nat.zero_le _) ?_ ⟨?_, nofun⟩
  · have := t.low; have := t.high; untouched
  refine .append (by wrote) ?_
  rw [U256.length_toBytes]
  exact .append .put nofun

end Knomosis.StepLaws
