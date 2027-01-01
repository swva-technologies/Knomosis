-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Heads
import Knomosis.StepVMRoot.Leaves

/-!
Knomosis.StepVMRoot.Find: the opened cells in the call data, and the search
through them, `StepWrites.findOpened`, from the deployed bytes (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.Encoding
open LegalKernel.FaultProof


variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {a : U256}

/-! ### The opened cells -/

/-- The place of opened cell `i`, of the array whose items start at `a`. -/
def cellAt (ctx : CallContext) (a : U256) (i : Nat) : U256 :=
  a + wordOf ctx (a + (32 * i).toU256).toNat

/-- Its kind. -/
abbrev kindAt (ctx : CallContext) (a : U256) (i : Nat) : U256 := wordOf ctx (cellAt ctx a i).toNat

/-- The first word of its key. -/
abbrev keyAAt (ctx : CallContext) (a : U256) (i : Nat) : U256 :=
  wordOf ctx (cellAt ctx a i + Nat.toU256 32).toNat

/-- The second word of its key. -/
abbrev keyBAt (ctx : CallContext) (a : U256) (i : Nat) : U256 :=
  wordOf ctx (cellAt ctx a i + Nat.toU256 64).toNat

/-- **Opened cell `i` can be read**: the compiler's checks of its place, its kind and its value. -/
structure Fine (ctx : CallContext) (a : U256) (i : Nat) : Prop where
  /-- It starts in the call data. -/
  place : (wordOf ctx (a + (32 * i).toU256).toNat).toInt <
    (ctx.calldata.length.toU256 - a + ~~~ Nat.toU256 126).toInt
  /-- Its kind is a byte. -/
  kind : (kindAt ctx a i).toNat < 256
  /-- Its value passes the test of an array. -/
  value : InData ctx (cellAt ctx a i) (cellAt ctx a i + Nat.toU256 96) 0
  /-- It is in the call data, also when it is empty. -/
  inside : (dataOf ctx (cellAt ctx a i) (cellAt ctx a i + Nat.toU256 96)).toNat +
    (lenOf ctx (cellAt ctx a i) (cellAt ctx a i + Nat.toU256 96)).toNat ≤ ctx.calldata.length

/-- Opened cell `i` is the cell with this kind and this key. -/
def Is (ctx : CallContext) (a : U256) (k x y : U256) (i : Nat) : Prop :=
  kindAt ctx a i = k ∧ keyAAt ctx a i = x ∧ keyBAt ctx a i = y

/-- An index into the opened cells. -/
abbrev cellFn : Nat := 150

/-- `uint8`, read from call data. -/
abbrev kindFn : Nat := 119

/-- **The place of opened cell `i`**, which is in the call data. -/
theorem cell_enter_at {i n : Nat} {ret : U256} (hn : n < 2 ^ 64) (hi : i < n)
    (hr : ¬ Fine ctx a i → ∀ o, Q (.reverted o))
    (h : (wordOf ctx (a + (32 * i).toU256).toNat).toInt < (ctx.calldata.length.toU256 - a + ~~~ Nat.toU256 126).toInt →
      Q (.returned ⟨cellAt ctx a i :: s, m⟩)) :
    Enter prog ctx cellFn ⟨a :: n.toU256 :: i.toU256 :: ret :: s, m⟩ Q := by
  have hlt : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 n) = 0 :=
    U256.ltCheck_ne_zero_of_toNat_lt (by
      rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  steps [code cellFn, U256.eqCheck_eq_zero_iff, ne_eq, hlt, not_false_eq_true, ite_true,
    word_shl (show i * 2 ^ 5 < 2 ^ 256 by omega), show 2 ^ 5 * i = 32 * i by omega]
  split
  · next hc => exact h (U256.sltCheck_ne_zero_iff.1 hc)
  · next hc =>
    refine hr (fun hf => hc ?_) _
    exact U256.sltCheck_ne_zero_iff.2 hf.place

/-- The place of opened cell `i`. -/
theorem cell_enter {i n : Nat} {ret : U256} (hn : n < 2 ^ 64) (hi : i < n)
    (hr : ¬ Fine ctx a i → ∀ o, Q (.reverted o)) (h : Q (.returned ⟨cellAt ctx a i :: s, m⟩)) :
    Enter prog ctx cellFn ⟨a :: n.toU256 :: i.toU256 :: ret :: s, m⟩ Q :=
  cell_enter_at hn hi hr fun _ => h

/-- The compiler's test that a word is a byte. -/
theorem byte_check {w : U256} : w - w.and (Nat.toU256 255) = 0 ↔ w.toNat < 256 := by
  have hb : w.and (Nat.toU256 255) = Nat.toU256 (w.toNat % 256) :=
    eq_word (by
      rw [U256.toNat_and, toNat_word (by omega), show 255 = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod])
  rw [sub_eq_zero_iff, hb]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg U256.toNat h
    rw [toNat_word (by omega)] at this
    omega
  · rw [Nat.mod_eq_of_lt h]; exact eq_word rfl

/-- **Its kind.** -/
theorem kind_enter {i : Nat} {ret : U256}
    (hr : ¬ Fine ctx a i → ∀ o, Q (.reverted o))
    (h : (kindAt ctx a i).toNat < 256 → Q (.returned ⟨kindAt ctx a i :: s, m⟩)) :
    Enter prog ctx kindFn ⟨cellAt ctx a i :: ret :: s, m⟩ Q := by
  steps [code kindFn]
  split
  · next hc => exact h (byte_check.1 hc)
  · next hc => exact hr (fun hf => hc (byte_check.2 hf.kind)) _

/-- The low byte of a byte. -/
theorem low_byte {w : U256} (hw : w.toNat < 256) : w.and (Nat.toU256 255) = w :=
  U256.toNat_inj _ _ (by
    rw [U256.toNat_and, toNat_word (by omega), show 255 = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hw])

/-- The low byte of a byte, with the mask first. -/
theorem low_byte' {w : U256} (hw : w.toNat < 256) : (Nat.toU256 255).and w = w :=
  U256.toNat_inj _ _ (by
    rw [U256.toNat_and, toNat_word (by omega), show 255 = 2 ^ 8 - 1 from rfl, Nat.and_comm,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hw])

/-- `StepWrites.findOpened`. -/
abbrev findFn : Nat := 141

/-- Its loop. -/
abbrev findLoop : Nat := 199

/-- **The loop** goes on from cell `i`, where none before is the one wanted. -/
theorem find_loop {n : Nat} {k x y ret : U256} (hn : n < 2 ^ 64) (hk : k.toNat < 256)
    (hr : (¬ ∀ i < n, Fine ctx a i) → ∀ o, Q (.reverted o))
    (h1 : ∀ i < n, Is ctx a k x y i → (∀ j < i, ¬ Is ctx a k x y j) →
      Q (.returned ⟨i.toU256 :: s, m⟩))
    (h0 : (∀ i < n, ¬ Is ctx a k x y i) → Q (.returned ⟨(~~~ Nat.toU256 0) :: s, m⟩)) :
    ∀ (d i : Nat), i + d = n → (∀ j < i, ¬ Is ctx a k x y j) →
    Enter prog ctx findLoop
      ⟨i.toU256 :: k :: y :: x :: a :: n.toU256 :: ret :: s, m⟩ Q := by
  intro d
  induction d with
  | zero =>
    intro i hi hj
    obtain rfl : i = n := by omega
    have hlt : (Nat.toU256 i).ltCheck (Nat.toU256 i) = 0 :=
      U256.ltCheck_eq_zero_of_toNat_le (Nat.le_refl _)
    steps [code findLoop, hlt, ite_true]
    exact h0 hj
  | succ d ih =>
    intro i hi hj
    have hlt : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 n) = 0 :=
      U256.ltCheck_ne_zero_of_toNat_lt (by
        rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    have hbad : ¬ Fine ctx a i → ∀ o, Q (.reverted o) := fun h => hr fun hf => h (hf i (by omega))
    have hnext (hne : ¬ Is ctx a k x y i) := ih (i + 1) (by omega) fun j h => by
      by_cases hji : j = i
      · rw [hji]; exact hne
      · exact hj j (by omega)
    steps [code findLoop, hlt, ite_false]
    refine cell_enter hn (by omega) (fun h => hbad h) ?_
    steps []
    refine kind_enter (fun h => hbad h) fun hkb => ?_
    have hsucc : Nat.toU256 1 + Nat.toU256 i = (i + 1).toU256 := by
      rw [Nat.toU256_add_toU256, Nat.add_comm]
    steps [low_byte hk, low_byte hkb, U256.eqCheck_eq_zero_iff, hsucc]
    by_cases c1 : kindAt ctx a i = k
    · simp only [c1, ne_eq, not_true_eq_false, ite_false]
      refine cell_enter hn (by omega) (fun h => hbad h) ?_
      steps [code 56, U256.eqCheck_eq_zero_iff, hsucc]
      by_cases c2 : keyAAt ctx a i = x
      · simp only [c2, ne_eq, not_true_eq_false, ite_false]
        refine cell_enter hn (by omega) (fun h => hbad h) ?_
        steps [code 57, U256.eqCheck_eq_zero_iff, hsucc]
        by_cases c3 : keyBAt ctx a i = y
        · simp only [c3, ne_eq, not_true_eq_false, ite_false]
          exact h1 i (by omega) ⟨c1, c2, c3⟩ hj
        · simp only [c3, ne_eq, not_false_eq_true, ite_true]
          exact hnext fun h => c3 h.2.2
      · simp only [c2, ne_eq, not_false_eq_true, ite_true]
        exact hnext fun h => c2 h.2.1
    · simp only [c1, ne_eq, not_false_eq_true, ite_true]
      exact hnext fun h => c1 h.1

/-- **`findOpened`** returns the first cell with this kind and this key, or the largest word. -/
theorem find_enter {n : Nat} {k x y ret : U256} (hn : n < 2 ^ 64) (hk : k.toNat < 256)
    (hr : (¬ ∀ i < n, Fine ctx a i) → ∀ o, Q (.reverted o))
    (h1 : ∀ i < n, Is ctx a k x y i → (∀ j < i, ¬ Is ctx a k x y j) →
      Q (.returned ⟨i.toU256 :: s, m⟩))
    (h0 : (∀ i < n, ¬ Is ctx a k x y i) → Q (.returned ⟨(~~~ Nat.toU256 0) :: s, m⟩)) :
    Enter prog ctx findFn ⟨a :: n.toU256 :: k :: x :: y :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_267d_c141 q Q ↔ Enter prog ctx findLoop q Q :=
    (Enter.of (show prog[findLoop]? = some t_267d_c141 from rfl)).symm
  steps [code findFn, low_byte' hk, ↓at_loop]
  exact find_loop hn hk hr h1 h0 n 0 (by omega) fun j hj => absurd hj (by omega)

/-! ### Values -/

/-- The word that names cell `i`'s value. -/
abbrev valueHead (ctx : CallContext) (a : U256) (i : Nat) : U256 :=
  cellAt ctx a i + Nat.toU256 96

/-- Cell `i`'s value before the step. -/
def valueAt (ctx : CallContext) (a : U256) (i : Nat) : List UInt8 :=
  ctx.calldata.sliceD (dataOf ctx (cellAt ctx a i) (valueHead ctx a i)).toNat
    (lenOf ctx (cellAt ctx a i) (valueHead ctx a i)).toNat 0

/-- **The place of its value.** -/
theorem value_enter {i : Nat} {ret : U256} (hr : ¬ Fine ctx a i → ∀ o, Q (.reverted o))
    (h : InData ctx (cellAt ctx a i) (valueHead ctx a i) 0 →
      Q (.returned ⟨lenOf ctx (cellAt ctx a i) (valueHead ctx a i) ::
        dataOf ctx (cellAt ctx a i) (valueHead ctx a i) :: s, m⟩)) :
    Enter prog ctx 120 ⟨cellAt ctx a i :: valueHead ctx a i :: ret :: s, m⟩ Q := by
  rw [bytes_enter]
  split
  · next hc => exact h hc
  · next hc => exact hr (fun hf => hc hf.value) _

/-- Bytes from the call data to memory. -/
abbrev copyFn : Nat := 161

/-- **Bytes copied to memory** at `p`, where free memory began.  They are in the call data. -/
theorem copy_enter_in {p : Nat} {d l ret : U256} (hf : Free m p)
    (hcd : ctx.calldata.length < 2 ^ 32) (hp : p + 2 ^ 32 + 128 < 2 ^ 64)
    (hl : l ≠ 0 → d.toNat + l.toNat ≤ ctx.calldata.length) (hl' : l.toNat < 2 ^ 32)
    (hr : ¬ d.toNat + l.toNat ≤ ctx.calldata.length → ∀ o, Q (.reverted o))
    (h : d.toNat + l.toNat ≤ ctx.calldata.length → ∀ m' p', Grown m m' p p' → p' ≤ p + 2 ^ 32 + 64 →
      Held m' p' p (ctx.calldata.sliceD d.toNat l.toNat 0) → Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx copyFn ⟨d :: l :: ctx.calldata.length.toU256 :: ret :: s, m⟩ Q := by
  have h0 := hf.low
  obtain ⟨n, rfl, hn⟩ : ∃ n : Nat, l = n.toU256 ∧ n < 2 ^ 32 := ⟨l.toNat, eq_word rfl, hl'⟩
  have hn' : (Nat.toU256 n).toNat = n := toNat_word (by omega)
  rw [hn'] at hl hr h
  have hmask : (Nat.toU256 n).gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by
    rw [gt_mask64, hn']; omega
  have hsize : Nat.toU256 32 + (~~~ Nat.toU256 31).and (Nat.toU256 31 + Nat.toU256 n) =
      ((n + 31) / 32 * 32 + 32).toU256 := by
    refine eq_word ?_
    rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel,
      Nat.toU256_add_toU256, U256.toNat_add, U256.toNat_and, toNat_word (by omega),
      toNat_word (by omega), toNat_word (by omega), and_block (by omega) (by omega),
      Nat.lowBits_eq]
    omega
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := (n + 31) / 32 * 32 + 32) (ret := r) (s := s') (Q := Q')
      (p := p) (by omega)
  steps [code copyFn, code 236, hmask, ite_true, hf.ptr, hsize, hroom,
    toNat_word (show p < 2 ^ 256 by omega)]
  have hsum : (d + Nat.toU256 n).gtCheck ctx.calldata.length.toU256 = 0 ↔
      d.toNat + n ≤ ctx.calldata.length := by
    rw [U256.gtCheck_eq_zero_iff, U256.lt_iff_toNat_lt_toNat, toNat_word (by omega), U256.toNat_add,
      hn', Nat.lowBits_eq]
    have := d.toNat_lt
    by_cases h0 : n = 0
    · subst h0; omega
    · have := hl (fun h => h0 (by rw [← hn', h]; rfl))
      omega
  split
  · next hc =>
    have hlen : (ctx.calldata.sliceD d.toNat n 0).length = n := by
      rw [sliceD_eq_map, List.length_map, List.length_range]
    rw [Nat.toU256_add_toU256, Nat.toU256_add_toU256, Nat.toU256_add_toU256,
      toNat_word (show p + 32 < 2 ^ 256 by omega), toNat_word (show p + n + 32 < 2 ^ 256 by omega),
      hn']
    refine h (hsum.1 hc) _ (p + ((n + 31) / 32 * 32 + 32 + 31) / 32 * 32)
      (hf.grow (by omega) (by omega) ?_ ?_) (by omega) ⟨⟨?_, fun i hi => ?_⟩, by omega, by omega⟩
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega),
        Memory.wordAt_write_disjoint _ _ _ _ (by omega)]
      read_word
    · exact Same.extend.trans <| (Same.word (by omega)).trans <| (Same.word (by omega)).trans <|
        (Same.write (by omega)).trans (Same.word (by omega))
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega),
        Memory.wordAt_write_disjoint _ _ _ _ (by omega), Memory.wordAt_write_self, hlen]
    · rw [hlen] at hi
      rw [Memory.byteAt_write_of_lt (by omega), Memory.byteAt_write_in (by omega) (by omega)]
      congr 1; omega
  · next hc => exact hr (fun h => hc (hsum.2 h)) _

/-- Bytes copied to memory at `p`, where free memory began. -/
theorem copy_enter {p : Nat} {d l ret : U256} (hf : Free m p)
    (hcd : ctx.calldata.length < 2 ^ 32) (hp : p + 2 ^ 32 + 128 < 2 ^ 64)
    (hl : l ≠ 0 → d.toNat + l.toNat ≤ ctx.calldata.length) (hl' : l.toNat < 2 ^ 32)
    (hr : ¬ d.toNat + l.toNat ≤ ctx.calldata.length → ∀ o, Q (.reverted o))
    (h : ∀ m' p', Grown m m' p p' → p' ≤ p + 2 ^ 32 + 64 →
      Held m' p' p (ctx.calldata.sliceD d.toNat l.toNat 0) → Q (.returned ⟨p.toU256 :: s, m'⟩)) :
    Enter prog ctx copyFn ⟨d :: l :: ctx.calldata.length.toU256 :: ret :: s, m⟩ Q :=
  copy_enter_in hf hcd hp hl hl' hr fun _ => h

/-! ### `openedValue` -/

/-- A search that succeeds: the first cell with this kind and this key. -/
def First (ctx : CallContext) (a : U256) (n : Nat) (k x y : U256) (i : Nat) : Prop :=
  i < n ∧ Is ctx a k x y i ∧ ∀ j < i, ¬ Is ctx a k x y j

/-- `openedValue`, of a cell with one key. -/
abbrev valueFn : Nat := 189

/-- What it does with the index it found. -/
theorem opened_rest {n i : Nat} {k x y ret : U256} (hn : n < 2 ^ 63) (hi : First ctx a n k x y i)
    (hr : (¬ ∀ i < n, Fine ctx a i) → ∀ o, Q (.reverted o))
    (h : InData ctx (cellAt ctx a i) (valueHead ctx a i) 0 →
      Q (.returned ⟨lenOf ctx (cellAt ctx a i) (valueHead ctx a i) ::
        dataOf ctx (cellAt ctx a i) (valueHead ctx a i) :: s, m⟩)) :
    Ends prog ctx t_2ca3_c189 ⟨i.toU256 :: n.toU256 :: a :: ret :: s, m⟩ Q := by
  have hbad : ¬ Fine ctx a i → ∀ o, Q (.reverted o) := fun h => hr fun hf => h (hf i hi.1)
  have hne : ¬ Nat.toU256 i = ~~~ Nat.toU256 0 := fun h => by
    have := congrArg U256.toNat h
    rw [toNat_word (by have := hi.1; omega), show (~~~ Nat.toU256 0).toNat = 2 ^ 256 - 1 by
      decide +kernel] at this
    have := hi.1
    omega
  steps [U256.eqCheck_eq_zero_iff, ne_eq, hne, not_false_eq_true, ite_true]
  refine cell_enter (by omega) hi.1 (fun h => hbad h) ?_
  steps []
  refine value_enter (fun h => hbad h) fun hv => ?_
  steps []
  exact h hv

/-- **`openedValue`** of a cell with one key. -/
theorem opened_enter {n : Nat} {x ret : U256} (hn : n < 2 ^ 63)
    (hr : (¬ ∀ i < n, Fine ctx a i) → ∀ o, Q (.reverted o))
    (h0 : (∀ i < n, ¬ Is ctx a (Nat.toU256 13) x 0 i) → ∀ o, Q (.reverted o))
    (h : ∀ i, First ctx a n (Nat.toU256 13) x 0 i →
      InData ctx (cellAt ctx a i) (valueHead ctx a i) 0 →
      Q (.returned ⟨lenOf ctx (cellAt ctx a i) (valueHead ctx a i) ::
        dataOf ctx (cellAt ctx a i) (valueHead ctx a i) :: s, m⟩)) :
    Enter prog ctx valueFn ⟨a :: n.toU256 :: x :: ret :: s, m⟩ Q := by
  steps [code valueFn]
  refine find_enter (by omega) (by decide +kernel) (fun h => hr h) (fun i hi his hj => ?_) fun h => ?_
  · rw [then_returned]
    exact opened_rest hn ⟨hi, his, hj⟩ hr (h i ⟨hi, his, hj⟩)
  · steps [U256.eqCheck_eq_zero_iff, ne_eq, not_true_eq_false, ite_false]
    exact h0 h _

/-- A value's length, where its place passed the test. -/
theorem InData.value_le {i : Nat} (hcd : ctx.calldata.length < 2 ^ 32)
    (h : InData ctx (cellAt ctx a i) (valueHead ctx a i) 0) :
    (lenOf ctx (cellAt ctx a i) (valueHead ctx a i) ≠ 0 →
      (dataOf ctx (cellAt ctx a i) (valueHead ctx a i)).toNat +
        (lenOf ctx (cellAt ctx a i) (valueHead ctx a i)).toNat ≤ ctx.calldata.length) ∧
    (lenOf ctx (cellAt ctx a i) (valueHead ctx a i)).toNat < 2 ^ 32 := by
  have h1 := h.inside (by omega) (by omega)
  refine ⟨fun h0 => by have := (h1 h0).2; omega, ?_⟩
  by_cases h0 : lenOf ctx (cellAt ctx a i) (valueHead ctx a i) = 0
  · rw [h0]; decide +kernel
  · have := (h1 h0).2; omega

/-- `StepWrites.openedCounter`. -/
abbrev counterFn : Nat := 200

/-- Its loop. -/
abbrev counterLoop : Nat := 268

set_option hygiene false in
/-- The turns of the loop, which the compiler also wrote out for one kind. -/
local macro "count_cells" loop:term "," e:term : tactic => `(tactic| (
    have hkk : k.toU256.and (Nat.toU256 255) = k.toU256 := low_byte (by rwa [toNat_word (by omega)])
    have hkk' : (Nat.toU256 255).and k.toU256 = k.toU256 := by rw [word_and_comm]; exact hkk
    intro d
    induction d with
    | zero =>
      intro i hi hj
      obtain rfl : i = n := by omega
      have hlt : (Nat.toU256 i).ltCheck (Nat.toU256 i) = 0 :=
        U256.ltCheck_eq_zero_of_toNat_le (Nat.le_refl _)
      steps [code $loop, hlt, ite_true]
      exact h0 hj
    | succ d ih =>
      intro i hi hj
      have hlt : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 n) = 0 :=
        U256.ltCheck_ne_zero_of_toNat_lt (by
          rw [toNat_word (by omega), toNat_word (by omega)]; omega)
      have hbad : ¬ Fine ctx a i → ∀ o, Q (.reverted o) := fun h => hr fun hf => h (hf i (by omega))
      have hsucc : Nat.toU256 1 + Nat.toU256 i = (i + 1).toU256 := by
        rw [Nat.toU256_add_toU256, Nat.add_comm]
      steps [code $loop, hlt, ite_false]
      refine cell_enter (by omega) (by omega) (fun h => hbad h) ?_
      steps []
      refine kind_enter (fun h => hbad h) fun hkb => ?_
      steps [low_byte hkb, hkk, hkk', $e:term, U256.eqCheck_eq_zero_iff, hsucc]
      by_cases c : kindAt ctx a i = k.toU256
      · simp only [c, ne_eq, not_true_eq_false, ite_false]
        refine cell_enter (by omega) (by omega) (fun h => hbad h) ?_
        steps []
        refine value_enter (fun h => hbad h) fun hv => ?_
        steps []
        have hle := hv.value_le hcd
        refine copy_enter hf hcd hp hle.1 hle.2 (fun h => hbad fun hf => h hf.inside)
          fun m1 p1 g1 hle1 held => ?_
        steps []
        refine decode_enter g1.free held (fun hc => hz i (by omega) c hj (decodeNat_none hc))
          fun m2 v g2 hv2 hsome => ?_
        steps []
        exact h1 i (by omega) c hj m2 p1 v (g1.trans hf g2) hle1 hv2 hsome
      · simp only [c, ne_eq, not_false_eq_true, ite_true]
        refine ih (i + 1) (by omega) fun j h => ?_
        by_cases hji : j = i
        · rw [hji]; exact c
        · exact hj j (by omega)))

/-- **Its loop** goes on from cell `i`, where none before is the counter of kind `k`. -/
theorem counter_loop {n p k : Nat} {ret : U256} (hk : k < 256) (hn : n < 2 ^ 63) (hf : Free m p)
    (hcd : ctx.calldata.length < 2 ^ 32) (hp : p + 2 ^ 32 + 128 < 2 ^ 64)
    (hr : (¬ ∀ i < n, Fine ctx a i) → ∀ o, Q (.reverted o))
    (h0 : (∀ i < n, kindAt ctx a i ≠ k.toU256) → Q (.returned ⟨Nat.toU256 0 :: s, m⟩))
    (hz : ∀ i < n, kindAt ctx a i = k.toU256 → (∀ j < i, kindAt ctx a j ≠ k.toU256) →
      decodeNatCellValue ⟨(valueAt ctx a i).toArray⟩ = none → ∀ o, Q (.reverted o))
    (h1 : ∀ i < n, kindAt ctx a i = k.toU256 → (∀ j < i, kindAt ctx a j ≠ k.toU256) →
      ∀ m' p' v, Grown m m' p p' → p' ≤ p + 2 ^ 32 + 64 → v < 2 ^ 64 →
      decodeNatCellValue ⟨(valueAt ctx a i).toArray⟩ = some v →
      Q (.returned ⟨v.toU256 :: s, m'⟩)) :
    ∀ (d i : Nat), i + d = n → (∀ j < i, kindAt ctx a j ≠ k.toU256) →
    Enter prog ctx counterLoop ⟨i.toU256 :: a :: n.toU256 :: k.toU256 :: ret :: s, m⟩ Q := by
  count_cells counterLoop, hkk

/-- **`openedCounter`** reads the counter of kind `k`, or gives zero where none is opened. -/
theorem counter_enter {n p k : Nat} {ret : U256} (hk : k < 256) (hn : n < 2 ^ 63) (hf : Free m p)
    (hcd : ctx.calldata.length < 2 ^ 32) (hp : p + 2 ^ 32 + 128 < 2 ^ 64)
    (hr : (¬ ∀ i < n, Fine ctx a i) → ∀ o, Q (.reverted o))
    (h0 : (∀ i < n, kindAt ctx a i ≠ k.toU256) → Q (.returned ⟨Nat.toU256 0 :: s, m⟩))
    (hz : ∀ i < n, kindAt ctx a i = k.toU256 → (∀ j < i, kindAt ctx a j ≠ k.toU256) →
      decodeNatCellValue ⟨(valueAt ctx a i).toArray⟩ = none → ∀ o, Q (.reverted o))
    (h1 : ∀ i < n, kindAt ctx a i = k.toU256 → (∀ j < i, kindAt ctx a j ≠ k.toU256) →
      ∀ m' p' v, Grown m m' p p' → p' ≤ p + 2 ^ 32 + 64 → v < 2 ^ 64 →
      decodeNatCellValue ⟨(valueAt ctx a i).toArray⟩ = some v →
      Q (.returned ⟨v.toU256 :: s, m'⟩)) :
    Enter prog ctx counterFn ⟨a :: n.toU256 :: k.toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_1b10_c200 q Q ↔ Enter prog ctx counterLoop q Q :=
    (Enter.of (show prog[counterLoop]? = some t_1b10_c200 from rfl)).symm
  have hkb : k.toU256.and (Nat.toU256 255) = k.toU256 := low_byte (by rwa [toNat_word (by omega)])
  have hkb' : (Nat.toU256 255).and k.toU256 = k.toU256 := by rw [word_and_comm]; exact hkb
  steps [code counterFn, ↓at_loop, hkb, hkb']
  exact counter_loop hk hn hf hcd hp hr h0 hz h1 n 0 (by omega) fun j hj => absurd hj (by omega)

/-- Its loop, as the compiler wrote it out for the counter of withdrawals. -/
theorem nextId_loop {n p : Nat} {ret : U256} (hn : n < 2 ^ 63) (hf : Free m p)
    (hcd : ctx.calldata.length < 2 ^ 32) (hp : p + 2 ^ 32 + 128 < 2 ^ 64)
    (hr : (¬ ∀ i < n, Fine ctx a i) → ∀ o, Q (.reverted o))
    (h0 : (∀ i < n, kindAt ctx a i ≠ Nat.toU256 6) → Q (.returned ⟨Nat.toU256 0 :: s, m⟩))
    (hz : ∀ i < n, kindAt ctx a i = Nat.toU256 6 → (∀ j < i, kindAt ctx a j ≠ Nat.toU256 6) →
      decodeNatCellValue ⟨(valueAt ctx a i).toArray⟩ = none → ∀ o, Q (.reverted o))
    (h1 : ∀ i < n, kindAt ctx a i = Nat.toU256 6 → (∀ j < i, kindAt ctx a j ≠ Nat.toU256 6) →
      ∀ m' p' v, Grown m m' p p' → p' ≤ p + 2 ^ 32 + 64 → v < 2 ^ 64 →
      decodeNatCellValue ⟨(valueAt ctx a i).toArray⟩ = some v →
      Q (.returned ⟨v.toU256 :: s, m'⟩)) :
    ∀ (d i : Nat), i + d = n → (∀ j < i, kindAt ctx a j ≠ Nat.toU256 6) →
    Enter prog ctx 225 ⟨i.toU256 :: n.toU256 :: a :: ret :: s, m⟩ Q := by
  obtain ⟨k, hk, e⟩ : ∃ k, k < 256 ∧ Nat.toU256 6 = k.toU256 := ⟨6, by omega, rfl⟩
  rw [e] at h0 hz h1 ⊢
  count_cells 225, e

/-- **`openedCounter`**, as the compiler wrote it out for the counter of withdrawals. -/
theorem nextId_enter {n p : Nat} {ret : U256} (hn : n < 2 ^ 63) (hf : Free m p)
    (hcd : ctx.calldata.length < 2 ^ 32) (hp : p + 2 ^ 32 + 128 < 2 ^ 64)
    (hr : (¬ ∀ i < n, Fine ctx a i) → ∀ o, Q (.reverted o))
    (h0 : (∀ i < n, kindAt ctx a i ≠ Nat.toU256 6) → Q (.returned ⟨Nat.toU256 0 :: s, m⟩))
    (hz : ∀ i < n, kindAt ctx a i = Nat.toU256 6 → (∀ j < i, kindAt ctx a j ≠ Nat.toU256 6) →
      decodeNatCellValue ⟨(valueAt ctx a i).toArray⟩ = none → ∀ o, Q (.reverted o))
    (h1 : ∀ i < n, kindAt ctx a i = Nat.toU256 6 → (∀ j < i, kindAt ctx a j ≠ Nat.toU256 6) →
      ∀ m' p' v, Grown m m' p p' → p' ≤ p + 2 ^ 32 + 64 → v < 2 ^ 64 →
      decodeNatCellValue ⟨(valueAt ctx a i).toArray⟩ = some v →
      Q (.returned ⟨v.toU256 :: s, m'⟩)) :
    Enter prog ctx 118 ⟨a :: n.toU256 :: ret :: s, m⟩ Q := by
  have at_loop {q : St} : Ends prog ctx t_1abf_c118 q Q ↔ Enter prog ctx 225 q Q :=
    (Enter.of (show prog[225]? = some t_1abf_c118 from rfl)).symm
  steps [code 118, ↓at_loop]
  exact nextId_loop hn hf hcd hp hr h0 hz h1 n 0 (by omega) fun j hj => absurd hj (by omega)

end Knomosis.StepVMRoot
