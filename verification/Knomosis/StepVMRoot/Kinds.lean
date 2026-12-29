-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Sets

/-!
Knomosis.StepVMRoot.Kinds: the write set of each action, one theorem for each
branch of `StepWrites.deriveWriteSet` (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.FaultProof.StepVMCoherence

variable {ctx : Env} {Q : Res → Prop} {m m' m₀ : Memory} {s : List U256}
  {f f₀ p : Nat} {cs : List (Option Raw)}

/-- Where the write set is complete but for its first place. -/
theorem at_first {q : St} : Ends prog ctx t_101d_c29 q Q ↔ Enter prog ctx 29 q Q :=
  (Enter.of (show prog[29]? = some t_101d_c29 from rfl)).symm

/-- Where both lists are complete. -/
theorem at_merge {q : St} : Ends prog ctx t_1163_c31 q Q ↔ Enter prog ctx 31 q Q :=
  (Enter.of (show prog[31]? = some t_1163_c31 from rfl)).symm

/-- A word of the array. -/
theorem lt_len {a n : Nat} (hn : n < 2 ^ 256) (ha : a < 2 ^ 256) (h : a ≤ n) :
    (Nat.toU256 n).ltCheck (Nat.toU256 a) = 0 :=
  U256.ltCheck_eq_zero_of_toNat_le (by rwa [toNat_word hn, toNat_word ha])

/-- The compiler's room for a cell, where the array's memory ends. -/
theorem Making.alloc {ret : U256} (h : Making m₀ f₀ m f p cs) (ht : f + 96 < 2 ^ 64) :
    Enter prog ctx allocFn ⟨f.toU256 :: ret :: s, m'⟩ Q ↔
      Q (.returned ⟨s, m'.write 64 (f + 96).toU256.toBytes⟩) :=
  have := h.base
  alloc_enter ht

/-- A place in the memory in use, or in the next cell. -/
theorem Making.nat (_ : Making m₀ f₀ m f p cs) (ht : f + 96 < 2 ^ 64) (k : Nat) (hk : k ≤ 96) :
    (f + k).toU256.toNat = f + k := toNat_word (by omega)

/-- A place in the array. -/
theorem Making.at (h : Making m₀ f₀ m f p cs) (i : Nat) (hi : i < cs.length) :
    (p + 32 + 32 * i).toU256.toNat = p + 32 + 32 * i := by
  have h1 := h.cells.high
  have h2 := h.grown.free.top
  exact toNat_word (by omega)

/-- The code that makes one cell of three words and puts it into the array: `out[i] = Cell(…)`. -/
macro "cell_into" h:term "," i:num "," idx:ident "," c:term "," "[" ls:Lean.Parser.Tactic.simpLemma,* "]"
    "=>" h':ident : tactic => `(tactic| (
  have hb1 := ($h).cells.low
  have hb2 := ($h).cells.high
  have hb3 : _ = _ := ($h).nat (by omega) 0 (by omega)
  simp only [List.length_set, List.length_replicate, List.length_cons] at hb2
  steps [wordAt_extend, ($h).grown.free.ptr, ($h).alloc (by omega), Nat.toU256_add_toU256, hb3,
    ($h).nat (by omega) 32 (by omega), ($h).nat (by omega) 64 (by omega), $ls,*]
  rw [$idx:ident (by read_word; exact ($h).cells.len) $h (by simp)]
  steps [($h).at $i (by simp)]
  put_cell $h, $i, $c => $h'
  rw [$idx:ident ($h').cells.len $h' (by simp)]
  steps [↓at_merge, $ls,*]))

/-- **The write set of kind `k`**: `deriveWriteSet` makes an array of the cells `cs`, whose
first place is still empty, and goes on to the budget cell. -/
def Writes (ctx : Env) (m : Memory) (f : Nat) (d : U256) (len signer poster : Nat)
    (nextWd : U256) (k : Nat) (cs : List (Option Raw)) : Prop :=
  ∀ {Q : Res → Prop} {x64 act a : U256} {s : List U256},
    (∀ m' p f', Making m f m' f' p cs → f' ≤ f + 2560 →
      Enter prog ctx 29 ⟨poster.toU256 :: act :: x64 :: p.toU256 :: a :: s, m'⟩ Q) →
    Ends prog ctx t_0f6d_c287 ⟨poster.toU256 :: k.toU256 :: d :: signer.toU256 :: nextWd :: act ::
      x64 :: len.toU256 :: a :: s, m⟩ Q

/-- A new array of `n` places. -/
theorem Making.new {n : Nat} (g : Grown m m' f f₀) (h : CellsAt m' f₀ f (List.replicate n none)) :
    Making m f m' f₀ f (List.replicate n none) := ⟨g, h, Nat.le_refl _⟩

/-- A cell of small numbers. -/
abbrev raw (k x y : Nat) : Raw := (k.toU256, x.toU256, y.toU256)

variable {d nextWd : U256} {xs : List UInt8} {signer poster : Nat}

/-- What the memory needs, and the signer. -/
structure ReadyToWrite (ctx : CallContext) (m : Memory) (f : Nat) (d : U256) (xs : List UInt8)
    (signer : Nat) : Prop where
  /-- Where free memory begins. -/
  free : Free m f
  /-- It is past the words that the compiler keeps, and there is room. -/
  room : 288 ≤ f ∧ f + 4096 < 2 ^ 64
  /-- The action's fields. -/
  fields : BytesIn ctx d xs
  /-- The signer. -/
  signer : signer < 2 ^ 64

/-- `_need` finds enough bytes. -/
theorem ReadyToWrite.enough (h : ReadyToWrite ctx m f d xs signer) {n : Nat} (hl : n ≤ xs.length) :
    (Nat.toU256 xs.length).ltCheck (Nat.toU256 n) = 0 := by
  have h1 := h.fields.high
  have h2 := h.fields.short
  exact lt_len (by omega) (by omega) hl

/-- `transfer`. -/
theorem transfer_writes {r snd rcv : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (uint64BE r).data.toList) (h1 : Has xs 8 (uint64BE snd).data.toList)
    (h2 : Has xs 16 (uint64BE rcv).data.toList) (hl : 56 ≤ xs.length)
    (hr : r < 2 ^ 64) (hs : snd < 2 ^ 64) (hv : rcv < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 0
      [none, some (raw 0 r snd), some (raw 0 r rcv), some (raw 1 signer 0),
        some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have := h.room
  steps_lit [h.enough hl]
  refine array5 hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps [field8_0 h.fields h0 hr, field8_8 h.fields h1 hs]
  cell_into k0, 1, index1, (raw 0 r snd), [low64 hr, low64 hs] => k1
  steps [field8_16 h.fields h2 hv]
  cell_into k1, 2, index2, (raw 0 r rcv), [low64 hr, low64 hv] => k2
  refine uniform3_enter hf (k2.extend hf) (by simp) h.signer (by omega) fun m' k3 => ?_
  rw [then_returned, at_first]
  exact hQ _ _ _ k3 (by omega)

/-- A mint, a burn or a reward. -/
theorem mint_writes {r acc : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (hr : Has xs 0 (uint64BE r).data.toList) (br : r < 2 ^ 64)
    (hacc : Has xs 8 (uint64BE acc).data.toList) (bacc : acc < 2 ^ 64)
    (hl : 48 ≤ xs.length) :
    Writes ctx m f d xs.length signer poster nextWd 1
      [none, some (raw 0 r acc), some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have := h.room
  steps_lit [code 52, code 53, h.enough hl]
  refine array4 hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps [field8_0 h.fields hr br, field8_8 h.fields hacc bacc]
  cell_into k0, 1, index1, (raw 0 r acc), [low64 br, low64 bacc] => k1
  refine uniform2_enter hf (k1.extend hf) (by simp) h.signer (by omega) fun _ k2 => ?_
  steps []
  exact hQ _ _ _ k2 (by omega)

/-- A mint, a burn or a reward. -/
theorem burn_writes {r acc : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (hr : Has xs 0 (uint64BE r).data.toList) (br : r < 2 ^ 64)
    (hacc : Has xs 8 (uint64BE acc).data.toList) (bacc : acc < 2 ^ 64)
    (hl : 48 ≤ xs.length) :
    Writes ctx m f d xs.length signer poster nextWd 2
      [none, some (raw 0 r acc), some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have := h.room
  steps_lit [code 52, code 53, h.enough hl]
  refine array4 hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps [field8_0 h.fields hr br, field8_8 h.fields hacc bacc]
  cell_into k0, 1, index1, (raw 0 r acc), [low64 br, low64 bacc] => k1
  refine uniform2_enter hf (k1.extend hf) (by simp) h.signer (by omega) fun _ k2 => ?_
  steps []
  exact hQ _ _ _ k2 (by omega)

/-- A mint, a burn or a reward. -/
theorem reward_writes {r acc : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (hr : Has xs 0 (uint64BE r).data.toList) (br : r < 2 ^ 64)
    (hacc : Has xs 8 (uint64BE acc).data.toList) (bacc : acc < 2 ^ 64)
    (hl : 48 ≤ xs.length) :
    Writes ctx m f d xs.length signer poster nextWd 5
      [none, some (raw 0 r acc), some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have := h.room
  steps_lit [code 52, code 53, h.enough hl]
  refine array4 hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps [field8_0 h.fields hr br, field8_8 h.fields hacc bacc]
  cell_into k0, 1, index1, (raw 0 r acc), [low64 br, low64 bacc] => k1
  refine uniform2_enter hf (k1.extend hf) (by simp) h.signer (by omega) fun _ k2 => ?_
  steps []
  exact hQ _ _ _ k2 (by omega)
/-- `replaceKey`. -/
theorem replaceKey_writes {acc : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (hacc : Has xs 0 (uint64BE acc).data.toList) (bacc : acc < 2 ^ 64)
    (hl : 8 ≤ xs.length) :
    Writes ctx m f d xs.length signer poster nextWd 4
      [none, some (raw 2 acc 0), some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have := h.room
  steps_lit [code 52, code 53, h.enough hl]
  refine array4 hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps [field8_0 h.fields hacc bacc]
  cell_into k0, 1, index1, (raw 2 acc 0), [low64 bacc] => k1
  refine uniform2_enter hf (k1.extend hf) (by simp) h.signer (by omega) fun _ k2 => ?_
  steps []
  exact hQ _ _ _ k2 (by omega)
/-- `declareLocalPolicy` and `revokeLocalPolicy`. -/
theorem declarePolicy_writes (h : ReadyToWrite ctx m f d xs signer) :
    Writes ctx m f d xs.length signer poster nextWd 15
      [none, some (raw 3 signer 0), some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have := h.room
  steps_lit [code 52, code 53, code 54]
  refine array4 hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  cell_into k0, 1, index1, (raw 3 signer 0), [low64 h.signer] => k1
  refine uniform2_enter hf (k1.extend hf) (by simp) h.signer (by omega) fun _ k2 => ?_
  steps []
  exact hQ _ _ _ k2 (by omega)

/-- `declareLocalPolicy` and `revokeLocalPolicy`. -/
theorem revokePolicy_writes (h : ReadyToWrite ctx m f d xs signer) :
    Writes ctx m f d xs.length signer poster nextWd 16
      [none, some (raw 3 signer 0), some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have := h.room
  steps_lit [code 52, code 53, code 54]
  refine array4 hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  cell_into k0, 1, index1, (raw 3 signer 0), [low64 h.signer] => k1
  refine uniform2_enter hf (k1.extend hf) (by simp) h.signer (by omega) fun _ k2 => ?_
  steps []
  exact hQ _ _ _ k2 (by omega)
/-- `deposit`. -/
theorem deposit_writes {r acc dep : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (hr : Has xs 0 (uint64BE r).data.toList) (br : r < 2 ^ 64)
    (hacc : Has xs 8 (uint64BE acc).data.toList) (bacc : acc < 2 ^ 64)
    (hdep : Has xs 48 (uint64BE dep).data.toList) (bdep : dep < 2 ^ 64)
    (hl : 56 ≤ xs.length) :
    Writes ctx m f d xs.length signer poster nextWd 13
      [none, some (raw 0 r acc), some (raw 1 signer 0), some (raw 13 signer 0), some (raw 4 dep 0)] := fun hQ => by
  have hf := h.free
  have := h.room
  steps_lit [code 52, code 53, code 54, h.enough hl]
  refine array5 hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps [field8_0 h.fields hr br, field8_8 h.fields hacc bacc]
  cell_into k0, 1, index1, (raw 0 r acc), [low64 br, low64 bacc] => k1
  refine uniform2_enter hf (k1.extend hf) (by simp) h.signer (by omega) fun _ k2 => ?_
  rw [then_returned]
  steps [field8_48 h.fields hdep bdep]
  cell_into k2, 4, index4, (raw 4 dep 0), [low64 bdep] => k3
  exact hQ _ _ _ (k3.extend hf) (by omega)
/-- `depositWithFee`. -/
theorem depositWithFee_writes {acc dep : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (hacc : Has xs 0 (uint64BE acc).data.toList) (bacc : acc < 2 ^ 64)
    (hdep : Has xs 72 (uint64BE dep).data.toList) (bdep : dep < 2 ^ 64)
    (hl : 112 ≤ xs.length) :
    Writes ctx m f d xs.length signer poster nextWd 19
      [none, some (raw 0 0 acc), some (raw 0 0 1), some (raw 0 0 3), some (raw 4 dep 0), some (raw 1 signer 0), some (raw 13 signer 0), some (raw 13 acc 0)] := fun hQ => by
  have hf := h.free
  have := h.room
  steps_lit [code 52, code 53, code 54, h.enough hl]
  refine array8 hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps [field8_0 h.fields hacc bacc]
  cell_into k0, 1, index1, (raw 0 0 acc), [low64 bacc] => k1
  cell_into k1, 2, index2, (raw 0 0 1), [] => k2
  cell_into k2, 3, index3, (raw 0 0 3), [] => k3
  steps [field8_72 h.fields hdep bdep]
  cell_into k3, 4, index4, (raw 4 dep 0), [low64 bdep] => k4
  refine uniform5_enter hf (k4.extend hf) (by simp) h.signer (by omega) fun _ k5 => ?_
  steps []
  cell_into k5, 7, index7, (raw 13 acc 0), [low64 bacc] => k6
  exact hQ _ _ _ (k6.extend hf) (by omega)
/-- `topUpActionBudget`. -/
theorem topUp_writes {acc : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (hacc : Has xs 0 (uint64BE acc).data.toList) (bacc : acc < 2 ^ 64)
    (hl : 16 ≤ xs.length) :
    Writes ctx m f d xs.length signer poster nextWd 20
      [none, some (raw 0 0 signer), some (raw 0 0 1), some (raw 1 signer 0), some (raw 13 signer 0), some (raw 13 acc 0)] := fun hQ => by
  have hf := h.free
  have := h.room
  steps_lit [code 52, code 53, code 54, h.enough hl]
  refine array6 hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  cell_into k0, 1, index1, (raw 0 0 signer), [low64 h.signer] => k1
  cell_into k1, 2, index2, (raw 0 0 1), [] => k2
  refine uniform3_enter hf (k2.extend hf) (by simp) h.signer (by omega) fun _ k3 => ?_
  rw [then_returned]
  steps [field8_0 h.fields hacc bacc]
  cell_into k3, 5, index5, (raw 13 acc 0), [low64 bacc] => k4
  exact hQ _ _ _ (k4.extend hf) (by omega)
/-- `sellBudget`. -/
theorem sellBudget_writes (h : ReadyToWrite ctx m f d xs signer)
    (hl : 8 ≤ xs.length) :
    Writes ctx m f d xs.length signer poster nextWd 32
      [none, some (raw 0 0 1), some (raw 0 0 signer), some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have := h.room
  steps_lit [code 52, code 53, code 54, h.enough hl]
  refine array5 hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  cell_into k0, 1, index1, (raw 0 0 1), [] => k1
  cell_into k1, 2, index2, (raw 0 0 signer), [low64 h.signer] => k2
  refine uniform3_enter hf (k2.extend hf) (by simp) h.signer (by omega) fun _ k3 => ?_
  steps []
  exact hQ _ _ _ k3 (by omega)

end Knomosis.StepVMRoot
