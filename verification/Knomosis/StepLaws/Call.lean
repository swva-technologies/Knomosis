-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Copies
import Knomosis.StepLaws.Rules
import Knomosis.StepVMRoot.Reply
import Knomosis.StepVMRoot.Acts
import Blanc.Lift.CalldataSelectorWord

/-!
Knomosis.StepLaws.Call: where the call data of a question to
`KnomosisStepLaws` hold what it asks, and the functions that read it (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f : Nat}

/-! ### Pieces of the call data -/

/-- A word of a string. -/
theorem word_has {a : Nat} {w : U256} (h : Has ctx.calldata a w.toBytes) : wordOf ctx a = w := by
  have hl : (ctx.calldata.sliceD a 32 0) = w.toBytes := by
    rw [sliceD_eq_map]
    refine List.ext_getElem (by simp [U256.length_toBytes]) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    have := h.getD (i := i) h2
    rw [this, List.getD_eq_getElem _ _ h2]
  rw [wordOf, hl, U256.toU256_toBytes]

/-- Bytes of it. -/
theorem bytes_has {a : Nat} {xs : Bytes} (hl : ctx.calldata.length < 2 ^ 32) (ha : a + xs.length ≤ ctx.calldata.length)
    (h : Has ctx.calldata a xs) : BytesIn ctx a.toU256 xs := by
  refine ⟨?_, hl, fun i hi => ?_⟩ <;> rw [toNat_word (by omega)]
  · exact ha
  · exact h.getD hi

/-- The string that they are. -/
theorem slice_bytes {a : Nat} {xs : Bytes} (h : BytesIn ctx a.toU256 xs) (ha : a < 2 ^ 256) : ctx.calldata.sliceD a xs.length 0 = xs := by
  rw [sliceD_eq_map]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  have := h.bytes i h2
  rw [toNat_word ha] at this
  rw [this, List.getD_eq_getElem _ _ h2]

/-! ### The question -/

/-- Where the opened cells begin, after an action of `l` bytes of fields. -/
def cellsAt (l : Nat) : Nat := 452 + (l + 31) / 32 * 32

/-- Where the string of cell `i` begins. -/
def cellPlace (l : Nat) (cs : Nat → Raw × Bytes) (n i : Nat) : Nat := cellsAt l + 32 * n + (itemBytes (cellArg cs) i).length

/-- **What the call data ask**: whether an action of kind `k` and fields `xs` by `signer`, in place `pos` of the
log, applies to the `n` cells `cs`, and whether everything fits, where the budgets do if `room`. -/
structure Question (ctx : CallContext) (k : Nat) (xs : Bytes) (signer pos : Nat) (cs : Nat → Raw × Bytes) (n : Nat) (room : Prop) [Decidable room] : Prop where
  /-- The call data are short. -/
  short : ctx.calldata.length < 2 ^ 32
  /-- The function. -/
  selector : wordOf ctx 0 >>> 224 = Nat.toU256 0xc4b415e1
  /-- The place of the action. -/
  action : wordOf ctx 4 = Nat.toU256 128
  /-- The place in the log. -/
  index : wordOf ctx 36 = pos.toU256
  /-- The place of the cells. -/
  cells : wordOf ctx 68 = (cellsAt xs.length - 36).toU256
  /-- Whether the budgets have room. -/
  fits : wordOf ctx 100 = yes room
  /-- The action's kind. -/
  kind : wordOf ctx 132 = k.toU256
  /-- The place of its fields. -/
  fields : wordOf ctx 164 = Nat.toU256 256
  /-- Its signer. -/
  signer : wordOf ctx 196 = signer.toU256
  /-- How many fields. -/
  size : wordOf ctx 388 = xs.length.toU256
  /-- They end before the cells. -/
  inside : 420 + xs.length ≤ ctx.calldata.length
  /-- The fields. -/
  bytes : BytesIn ctx (Nat.toU256 420) xs
  /-- How many cells. -/
  count : wordOf ctx (cellsAt xs.length - 32) = n.toU256
  /-- Their places are inside. -/
  places : cellsAt xs.length + 32 * n ≤ ctx.calldata.length
  /-- The place of each. -/
  place : ∀ i < n, wordOf ctx (cellsAt xs.length + 32 * i) = (cellPlace xs.length cs n i - cellsAt xs.length).toU256
  /-- Its kind. -/
  cellKind : ∀ i < n, wordOf ctx (cellPlace xs.length cs n i) = (cs i).1.1
  /-- The first word of its key. -/
  keyA : ∀ i < n, wordOf ctx (cellPlace xs.length cs n i + 32) = (cs i).1.2.1
  /-- The second. -/
  keyB : ∀ i < n, wordOf ctx (cellPlace xs.length cs n i + 64) = (cs i).1.2.2
  /-- The place of its value. -/
  value : ∀ i < n, wordOf ctx (cellPlace xs.length cs n i + 96) = Nat.toU256 128
  /-- How long the value is. -/
  length : ∀ i < n, wordOf ctx (cellPlace xs.length cs n i + 128) = (cs i).2.length.toU256
  /-- It ends inside the call data. -/
  high : ∀ i < n, cellPlace xs.length cs n i + 160 + (cs i).2.length ≤ ctx.calldata.length
  /-- The value. -/
  held : ∀ i < n, BytesIn ctx (cellPlace xs.length cs n i + 160).toU256 (cs i).2

/-- **The step contract's question** is one. -/
theorem question_of {k : Nat} {xs : Bytes} {signer pos charge poster pay : Nat} {queued relayed : Bool} {cs : Nat → Raw × Bytes} {n : Nat}
    {room : Prop} [Decidable room] (hl : ctx.calldata.length < 2 ^ 32)
    (h : ctx.calldata = question (actionArg k xs signer queued charge poster pay relayed) pos.toU256 cs n room) :
    Question ctx k xs signer pos cs n room := by
  have W (w : U256) : w.toBytes.length = 32 := U256.length_toBytes w
  have hx : (bytesArg xs).length = 32 + (xs.length + 31) / 32 * 32 := bytesArg_length xs
  have hA : (actionArg k xs signer queued charge poster pay relayed).length = 288 + (xs.length + 31) / 32 * 32 := by
    simp only [actionArg, List.length_append, W, hx]; omega
  have h0 : Has ctx.calldata 0 (question (actionArg k xs signer queued charge poster pay relayed) pos.toU256 cs n room) := by
    rw [← h]; exact has_self _
  have step {a : Nat} {ys zs : Bytes} {b : Nat} (h : Has ctx.calldata a (ys ++ zs)) (hb : a + ys.length = b) : Has ctx.calldata b zs := hb ▸ h.right
  have endOf {a : Nat} {ys : Bytes} (h : Has ctx.calldata a ys) (h0 : ys ≠ []) := h.length h0
  unfold question request at h0
  have s0 := h0.left
  have h1 := step (b := 4) h0 rfl
  have w1 := word_has h1.left
  have h2 := step (b := 36) h1 (by rw [W])
  have w2 := word_has h2.left
  have h3 := step (b := 68) h2 (by rw [W])
  have w3 := word_has h3.left
  have h3' := step (b := 100) h3 (by rw [W])
  have w4 := word_has h3'.left
  have h4 := step (b := 132) h3' (by rw [W])
  have a1 := h4.left
  unfold actionArg at a1
  have a2 := step (b := 164) a1 (by rw [W])
  have a3 := step (b := 196) a2 (by rw [W])
  have a4 := step (b := 228) a3 (by rw [W])
  have a5 := step (b := 260) a4 (by rw [W])
  have a6 := step (b := 292) a5 (by rw [W])
  have a7 := step (b := 324) a6 (by rw [W])
  have a8 := step (b := 356) a7 (by rw [W])
  have a9 := step (b := 388) a8 (by rw [W])
  unfold bytesArg padded at a9
  have a10 := (step (b := 420) a9 (by rw [W])).left
  have b1 := step (b := cellsAt xs.length - 32) h4 (by rw [hA, cellsAt]; omega)
  have b2 := step (b := cellsAt xs.length) b1 (by rw [W, cellsAt]; omega)
  have hH : (itemHeads (cellArg cs) n n).length = 32 * n := itemHeads_length ..
  have b3 := step (b := cellsAt xs.length + 32 * n) b2 (by rw [hH])
  have total : cellsAt xs.length + 32 * n + (itemBytes (cellArg cs) n).length = ctx.calldata.length := by
    rw [h]
    simp only [question, request, List.length_append, W, hA, hH, cellsAt, List.length_cons, List.length_nil]; omega
  have hcell (i : Nat) (hi : i < n) : Has ctx.calldata (cellPlace xs.length cs n i) (cellArg cs i) ∧
      cellPlace xs.length cs n i + (cellArg cs i).length ≤ ctx.calldata.length := by
    obtain ⟨ys, hy⟩ := itemBytes_split (cellArg cs) hi
    rw [hy] at b3 total
    refine ⟨(step (b := cellPlace xs.length cs n i) b3 rfl).left, ?_⟩
    simp only [List.length_append] at total
    unfold cellPlace; omega
  have hcellLen (i : Nat) : (cellArg cs i).length = 160 + ((cs i).2.length + 31) / 32 * 32 := by
    simp only [cellArg, List.length_append, W, bytesArg_length]; omega
  have hc (i : Nat) (hi : i < n) := by
    have c1 := (hcell i hi).1
    unfold cellArg bytesArg padded at c1
    have c2 := step (b := cellPlace xs.length cs n i + 32) c1 (by rw [W])
    have c3 := step (b := cellPlace xs.length cs n i + 64) c2 (by rw [W])
    have c4 := step (b := cellPlace xs.length cs n i + 96) c3 (by rw [W])
    have c5 := step (b := cellPlace xs.length cs n i + 128) c4 (by rw [W])
    have c6 := step (b := cellPlace xs.length cs n i + 160) c5 (by rw [W])
    exact And.intro (word_has c1.left) (And.intro (word_has c2.left) (And.intro (word_has c3.left) (And.intro (word_has c4.left)
      (And.intro (word_has c5.left) c6.left))))
  have high (i : Nat) (hi : i < n) : cellPlace xs.length cs n i + 160 + (cs i).2.length ≤ ctx.calldata.length := by
    have := (hcell i hi).2; rw [hcellLen] at this; omega
  have hin : 420 + xs.length ≤ ctx.calldata.length := by unfold cellsAt at total; omega
  refine ⟨hl, ?_, w1, w2, ?_, w4, word_has a1.left, word_has a2.left, word_has a3.left, word_has a9.left, hin,
    bytes_has hl hin a10, word_has b1.left, by omega, fun i hi => ?_, fun i hi => (hc i hi).1, fun i hi => (hc i hi).2.1,
    fun i hi => (hc i hi).2.2.1, fun i hi => (hc i hi).2.2.2.1, fun i hi => (hc i hi).2.2.2.2.1, high,
    fun i hi => bytes_has hl (high i hi) (hc i hi).2.2.2.2.2⟩
  · have h4 : 4 ≤ ctx.calldata.length := by omega
    have h5 : ctx.calldata.take 4 = [0xc4, 0xb4, 0x15, 0xe1] := by rw [h]; rfl
    exact calldataSelectorWord_shr (by rw [← calldataSelector_take_four, h5]; decide) (by decide)
  · rw [w3, hA]; congr 1; unfold cellsAt; omega
  · obtain ⟨ys, hy⟩ := itemHeads_split (cellArg cs) n hi
    have b4 := b2.left
    rw [hy] at b4
    have hH' : (itemHeads (cellArg cs) n i).length = 32 * i := itemHeads_length ..
    rw [word_has (step (b := cellsAt xs.length + 32 * i) b4 (by rw [hH'])).left]
    congr 1; unfold cellPlace; omega

/-! ### Its readers -/

/-- A byte. -/
theorem byte_enter {a k : Nat} (h : wordOf ctx a = k.toU256) (ha : a < 2 ^ 256) (hk : k < 256) :
    Enter prog ctx 196 ⟨a.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨k.toU256 :: s, m⟩) := by
  have e : k.toU256 - k.toU256 = 0 := (sub_eq_zero_iff ..).2 rfl
  steps [code 196, toNat_word ha, h, kind_byte' hk, kind_byte hk, e, ite_true]

/-- An account. -/
theorem account_enter {a k : Nat} (h : wordOf ctx a = k.toU256) (ha : a < 2 ^ 256) (hk : k < 2 ^ 64) :
    Enter prog ctx 205 ⟨a.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨k.toU256 :: s, m⟩) := by
  have e : k.toU256 - k.toU256 = 0 := (sub_eq_zero_iff ..).2 rfl
  steps [code 205, toNat_word ha, h, low64 hk, low64' hk, e, ite_true]

/-- **A string** whose head is at `b + o`. -/
theorem string_enter {b a o n : Nat} (hl : ctx.calldata.length < 2 ^ 32) (ho : wordOf ctx a = o.toU256) (ha : a < 2 ^ 256)
    (hn : wordOf ctx (b + o) = n.toU256) (hh : b + o + 32 + n ≤ ctx.calldata.length) :
    Enter prog ctx 197 ⟨b.toU256 :: a.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨n.toU256 :: (b + o + 32).toU256 :: s, m⟩) := by
  have e1 : ctx.calldata.length.toU256 - b.toU256 + ~~~ Nat.toU256 30 = (ctx.calldata.length - b - 31).toU256 := by
    refine eq_word ?_
    rw [U256.toNat_add, U256.toNat_sub, show (~~~ Nat.toU256 30).toNat = 2 ^ 256 - 31 by decide, toNat_word (by omega), toNat_word (by omega),
      Nat.lowBits_eq, Nat.lowBits_eq]; omega
  have e2 : ctx.calldata.length.toU256 - n.toU256 = (ctx.calldata.length - n).toU256 := by
    refine eq_word ?_
    rw [U256.toNat_sub, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq]; omega
  steps [code 197, toNat_word ha, ho, e1, Nat.toU256_add_toU256, toNat_word (show b + o < 2 ^ 256 by omega), hn, e2]
  have t1 : ¬ (Nat.toU256 o).sltCheck (Nat.toU256 (ctx.calldata.length - b - 31)) = 0 := by rw [small_slt (by omega) (by omega)]; omega
  have t2 : (Nat.toU256 (32 + (b + o))).sgtCheck (Nat.toU256 (ctx.calldata.length - n)) = 0 := by
    rw [U256.sgtCheck_eq_zero_iff, not_lt, toInt_small (by rw [toNat_word (by omega)]; omega), toInt_small (by rw [toNat_word (by omega)]; omega),
      toNat_word (by omega), toNat_word (by omega)]
    omega
  rw [ite_eq_left (by rwa [U256.eqCheck_eq_zero_iff]), ite_eq_left (by rw [gt_mask64, toNat_word (by omega)]; omega), ite_eq_left t2, Nat.add_comm 32]

/-- **The place of opened cell** `i`. -/
theorem opened_enter {b n i o : Nat} (hl : ctx.calldata.length < 2 ^ 32) (hi : i < n) (hb : b + 32 * n ≤ ctx.calldata.length)
    (ho : wordOf ctx (b + 32 * i) = o.toU256) (hh : b + o + 160 ≤ ctx.calldata.length) :
    Enter prog ctx 203 ⟨b.toU256 :: n.toU256 :: i.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨(b + o).toU256 :: s, m⟩) := by
  have e1 : ctx.calldata.length.toU256 - b.toU256 + ~~~ Nat.toU256 126 = (ctx.calldata.length - b - 127).toU256 := by
    refine eq_word ?_
    rw [U256.toNat_add, U256.toNat_sub, show (~~~ Nat.toU256 126).toNat = 2 ^ 256 - 127 by decide, toNat_word (by omega), toNat_word (by omega),
      Nat.lowBits_eq, Nat.lowBits_eq]; omega
  steps [code 203, word_shl (show i * 2 ^ 5 < 2 ^ 256 by omega), Nat.toU256_add_toU256, e1, show b + 2 ^ 5 * i = b + 32 * i from rfl,
    toNat_word (show b + 32 * i < 2 ^ 256 by omega), ho]
  have t1 : ¬ (Nat.toU256 o).sltCheck (Nat.toU256 (ctx.calldata.length - b - 127)) = 0 := by rw [small_slt (by omega) (by omega)]; omega
  have t2 : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 n) = 0 := by rw [lt_zero (by omega) (by omega)]; omega
  rw [ite_eq_left (by rwa [U256.eqCheck_eq_zero_iff]), ite_eq_left (by rwa [U256.eqCheck_eq_zero_iff])]

/-- **The place of cell** `i` of a question. -/
theorem Question.opened {room : Prop} [Decidable room] {xs : Bytes} {signer pos k n i : Nat} {cs : Nat → Raw × Bytes} (h : Question ctx k xs signer pos cs n room) (hi : i < n) :
    Enter prog ctx 203 ⟨(cellsAt xs.length).toU256 :: n.toU256 :: i.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(cellPlace xs.length cs n i).toU256 :: s, m⟩) := by
  have := h.high i hi
  have hO : cellsAt xs.length ≤ cellPlace xs.length cs n i := by unfold cellPlace; omega
  rw [opened_enter h.short hi h.places (h.place i hi) (by omega), Nat.add_sub_cancel' hO]

/-- **The string of its value**. -/
theorem Question.string {room : Prop} [Decidable room] {xs : Bytes} {signer pos k n i : Nat} {cs : Nat → Raw × Bytes} (h : Question ctx k xs signer pos cs n room) (hi : i < n) :
    Enter prog ctx 197 ⟨(cellPlace xs.length cs n i).toU256 :: (cellPlace xs.length cs n i + 96).toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(cs i).2.length.toU256 :: (cellPlace xs.length cs n i + 160).toU256 :: s, m⟩) := by
  have := h.high i hi
  have := h.short
  exact string_enter h.short (h.value i hi) (by omega) (h.length i hi) (by omega)

end Knomosis.StepLaws
