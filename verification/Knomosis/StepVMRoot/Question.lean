-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.Evm.Answer
import Knomosis.StepVMRoot.Step

/-!
Knomosis.StepVMRoot.Question: what `planStep` asks the laws of rooms and
swaps, `KnomosisStepLaws.run`, byte for byte (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256}

/-! ### The bytes of a call -/

/-- `xs` stands in memory from `p` on. -/
def Wrote (m : Memory) (p : Nat) (xs : Bytes) : Prop := ∀ i < xs.length, m.byteAt (p + i) = xs.getD i 0

/-- Zeros up to a whole number of words. -/
def padded (xs : Bytes) : Bytes := xs ++ List.replicate ((xs.length + 31) / 32 * 32 - xs.length) 0

/-- A `bytes` in the call data of a call: its length, and its bytes. -/
def bytesArg (xs : Bytes) : Bytes := xs.length.toU256.toBytes ++ padded xs

/-- An action, as the call takes it. -/
def actionArg (k : Nat) (xs : Bytes) (signer : Nat) (queued : Bool) (charge poster pay : Nat)
    (relayed : Bool) : Bytes :=
  k.toU256.toBytes ++ ((Nat.toU256 256).toBytes ++ (signer.toU256.toBytes ++ ((yes queued).toBytes ++
    (charge.toU256.toBytes ++ (poster.toU256.toBytes ++ (pay.toU256.toBytes ++ ((yes relayed).toBytes ++
      bytesArg xs)))))))

/-- Opened cell `j`, as the call takes it. -/
def cellArg (cs : Nat → Raw × Bytes) (j : Nat) : Bytes :=
  (cs j).1.1.toBytes ++ ((cs j).1.2.1.toBytes ++ ((cs j).1.2.2.toBytes ++ ((Nat.toU256 128).toBytes ++
    bytesArg (cs j).2)))

/-- The first `i` of the strings `arg`, one after the other. -/
def itemBytes (arg : Nat → Bytes) (i : Nat) : Bytes := (List.range i).flatMap arg

/-- Where the first `i` of `n` strings stand. -/
def itemHeads (arg : Nat → Bytes) (n i : Nat) : Bytes :=
  (List.range i).flatMap fun j => (32 * n + (itemBytes arg j).length).toU256.toBytes

/-- **What a contract of laws is asked with**: an action, a position, `n` opened cells, and whether
what came before fits. -/
def request (action : Bytes) (pos : U256) (cs : Nat → Raw × Bytes) (n : Nat) (room : Prop) [Decidable room] : Bytes :=
  (Nat.toU256 128).toBytes ++ (pos.toBytes ++ ((128 + action.length).toU256.toBytes ++ ((yes room).toBytes ++
    (action ++ (n.toU256.toBytes ++ (itemHeads (cellArg cs) n n ++ itemBytes (cellArg cs) n))))))

/-- **The call data of the question**: `run`, which the contract of the laws and the gate both have. -/
def question (action : Bytes) (pos : U256) (cs : Nat → Raw × Bytes) (n : Nat) (room : Prop) [Decidable room] : Bytes :=
  [0xc4, 0xb4, 0x15, 0xe1] ++ request action pos cs n room

/-! ### What stands in memory -/

/-- One after the other. -/
theorem Wrote.append {p : Nat} {xs ys : Bytes} (h : Wrote m p xs) (h' : Wrote m (p + xs.length) ys) :
    Wrote m p (xs ++ ys) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hx : i < xs.length
  · rw [h i hx, List.getD_append _ _ _ _ hx]
  · have := h' (i - xs.length) (by omega)
    rw [show p + xs.length + (i - xs.length) = p + i by omega] at this
    rw [this, List.getD_append_right _ _ _ _ (by omega)]

/-- It stays when its bytes do. -/
theorem Wrote.same {p : Nat} {xs : Bytes} (h : Wrote m p xs) (hs : Same m m' p xs.length) : Wrote m' p xs :=
  fun i hi => (hs _ (by omega) (by omega)).trans (h i hi)

/-- What is written is what is read. -/
theorem Wrote.read {p : Nat} {xs : Bytes} (h : Wrote m p xs) : (m.read p xs.length).1 = xs := by
  rw [Memory.read_eq_map]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [h i h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- How long a `bytes` is. -/
theorem bytesArg_length (xs : Bytes) : (bytesArg xs).length = 32 + (xs.length + 31) / 32 * 32 := by
  simp only [bytesArg, padded, List.length_append, U256.length_toBytes, List.length_replicate]
  omega

/-- The head of a `bytes` in the call data, checked. -/
theorem taken_enter {x b ret : U256} :
    Enter prog ctx 260 ⟨b :: x :: ret :: s, m⟩ Q ↔
      if InData ctx b x 0 then Q (.returned ⟨lenOf ctx b x :: dataOf ctx b x :: s, m⟩)
      else Q (.reverted (m.read 0 0).1) := by
  have e1 : wordOf ctx x.toNat + b = headOf ctx b x := U256.add_comm
  have e2 : headOf ctx b x + Nat.toU256 32 = dataOf ctx b x := U256.add_comm
  have e3 : (lenOf ctx b x) <<< 0 = lenOf ctx b x := by
    refine U256.toNat_inj _ _ ?_
    rw [U256.toNat_shiftLeft, Nat.shiftLeft_zero, Nat.mod_eq_of_lt (U256.toNat_lt _)]
  steps [code 260, e1, e2]
  rw [← inData_checks, e3]
  rfl

/-- A byte in the call data. -/
theorem byteArg_enter {x ret : U256} {k : Nat} (h : wordOf ctx x.toNat = k.toU256) (hk : k < 256) :
    Enter prog ctx 259 ⟨x :: ret :: s, m⟩ Q ↔ Q (.returned ⟨k.toU256 :: s, m⟩) := by
  have e : k.toU256 - k.toU256 = 0 := (sub_eq_zero_iff ..).2 rfl
  steps [code 259, h, kind_byte' hk, kind_byte hk, e, ite_true]

/-- An account in the call data. -/
theorem accountArg_enter {x ret : U256} {k : Nat} (h : wordOf ctx x.toNat = k.toU256) (hk : k < 2 ^ 64) :
    Enter prog ctx 262 ⟨x :: ret :: s, m⟩ Q ↔ Q (.returned ⟨k.toU256 :: s, m⟩) := by
  have e : k.toU256 - k.toU256 = 0 := (sub_eq_zero_iff ..).2 rfl
  steps [code 262, h, low64 hk, low64' hk, e, ite_true]

/-- A truth value in the call data. -/
theorem flagArg_enter {x ret : U256} {p : Prop} [Decidable p] (h : wordOf ctx x.toNat = yes p) :
    Enter prog ctx 263 ⟨x :: ret :: s, m⟩ Q ↔ Q (.returned ⟨yes p :: s, m⟩) := by
  have e : yes p - yes p = 0 := (sub_eq_zero_iff ..).2 rfl
  steps [code 263, h, yes_not, not_not, e, ite_true]

/-- **A `bytes` handed over**: its length at `p`, its bytes, and zeros. -/
theorem putBytes_enter {d ret : U256} {l p : Nat} (hl : l < 2 ^ 32) (hp : p < 2 ^ 64) :
    Enter prog ctx 261 ⟨d :: l.toU256 :: p.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(p + 32 + (l + 31) / 32 * 32).toU256 :: s,
        ((m.write p l.toU256.toBytes).write (p + 32) (ctx.calldata.sliceD d.toNat l 0)).write (p + 32 + l)
          (Nat.toU256 0).toBytes⟩) := by
  have e1 : (~~~Nat.toU256 31).and (Nat.toU256 31 + l.toU256) + p.toU256 + Nat.toU256 32 =
      (p + 32 + (l + 31) / 32 * 32).toU256 := by
    refine eq_word ?_
    rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel,
      Nat.toU256_add_toU256, U256.toNat_add, U256.toNat_add, U256.toNat_and, toNat_word (by omega),
      toNat_word (by omega), toNat_word (by omega), toNat_word (by omega), and_block (by omega) (by omega),
      Nat.lowBits_eq, Nat.lowBits_eq]
    omega
  have e2 : (p.toU256 + Nat.toU256 32).toNat = p + 32 := by
    rw [Nat.toU256_add_toU256, toNat_word (by omega)]
  have e3 : (Nat.toU256 32 + (l.toU256 + p.toU256)).toNat = p + 32 + l := by
    rw [Nat.toU256_add_toU256, Nat.toU256_add_toU256, toNat_word (by omega)]; omega
  steps [code 261, e1, e2, e3, toNat_word (show p < 2 ^ 256 by omega), toNat_word (show l < 2 ^ 256 by omega)]

/-- The two truth values of an action. -/
structure FlagsIn (ctx : CallContext) (a : U256) (queued relayed : Bool) : Prop where
  /-- Whether it came through the queue. -/
  queuedAt : wordOf ctx (a + Nat.toU256 96).toNat = yes queued
  /-- Whether it came in a relayed batch. -/
  relayedAt : wordOf ctx (a + Nat.toU256 224).toNat = yes relayed

/-- Opened cell `i`, as the call takes it over. -/
def passed (ctx : CallContext) (o : U256) (i : Nat) : Raw × Bytes :=
  ((kindAt ctx o i, keyAAt ctx o i, keyBAt ctx o i), valueAt ctx o i)

/-- A string in memory after a write elsewhere. -/
theorem Wrote.keep {p b : Nat} {xs ys : Bytes} (h : Wrote m p xs)
    (hd : p + xs.length ≤ b ∨ b + ys.length ≤ p) : Wrote (m.write b ys) p xs :=
  h.same (.write hd)

/-- A string just written. -/
theorem Wrote.put {p : Nat} {xs : Bytes} : Wrote (m.write p xs) p xs := fun i hi => by
  rw [Memory.byteAt_write_in (by omega) (by omega), Nat.add_sub_cancel_left]

/-- Zeros of a word just written. -/
theorem Wrote.zeros {p k : Nat} (hk : k ≤ 32) :
    Wrote (m.write p (Nat.toU256 0).toBytes) p (List.replicate k 0) := fun i hi => by
  rw [List.length_replicate] at hi
  rw [Memory.byteAt_write_in (by omega) (by rw [U256.length_toBytes]; omega), Nat.add_sub_cancel_left,
    List.getD_replicate _ hi]
  have : (Nat.toU256 0).toBytes = List.replicate 32 0 := by decide +kernel
  rw [this, List.getD_replicate _ (by omega)]

/-- A `bytes` handed over stands in memory. -/
theorem Wrote.bytesArg {p l : Nat} {xs : Bytes} (hl : xs.length = l) :
    Wrote (((m.write p l.toU256.toBytes).write (p + 32) xs).write (p + 32 + l) (Nat.toU256 0).toBytes) p
      (bytesArg xs) := by
  subst hl
  have h32 {w : U256} : w.toBytes.length = 32 := U256.length_toBytes w
  refine ((Wrote.put.keep ?_).keep ?_).append (.append (.keep ?_ ?_) ?_)
  · rw [h32]; omega
  · rw [h32]; omega
  · rw [h32]; exact .put
  · rw [h32]; omega
  · rw [h32]; exact .zeros (by omega)

/-- How long an opened cell is. -/
def cellSize (c : Raw × Bytes) : Nat := 160 + (c.2.length + 31) / 32 * 32

theorem cellArg_length (cs : Nat → Raw × Bytes) (j : Nat) : (cellArg cs j).length = cellSize (cs j) := by
  simp only [cellArg, List.length_append, U256.length_toBytes, bytesArg_length, cellSize]
  omega

theorem itemBytes_succ (arg : Nat → Bytes) (i : Nat) : itemBytes arg (i + 1) = itemBytes arg i ++ arg i := by
  simp [itemBytes, List.range_succ]

theorem itemHeads_succ (arg : Nat → Bytes) (n i : Nat) :
    itemHeads arg n (i + 1) = itemHeads arg n i ++ (32 * n + (itemBytes arg i).length).toU256.toBytes := by
  simp [itemHeads, List.range_succ]

theorem itemHeads_length (arg : Nat → Bytes) (n i : Nat) : (itemHeads arg n i).length = 32 * i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [itemHeads_succ, List.length_append, ih, U256.length_toBytes]; omega

/-- **The first `i` opened cells stand in memory**: their number at `e`, their places after it, and
then they. -/
structure Listed (m m' : Memory) (cs : Nat → Raw × Bytes) (e n i : Nat) : Prop where
  /-- What stood before them stays. -/
  same : Same m m' 0 (e + 32)
  /-- Their places. -/
  heads : Wrote m' (e + 32) (itemHeads (cellArg cs) n i)
  /-- They. -/
  cells : Wrote m' (e + 32 + 32 * n) (itemBytes (cellArg cs) i)

/-- Two memories with the same bytes. -/
def Alike (m m' : Memory) : Prop := ∀ j, m'.byteAt j = m.byteAt j

theorem Alike.refl : Alike m m := fun _ => rfl

theorem Alike.extend {a k : Nat} (h : Alike m m') : Alike m (m'.extend a k) := fun j =>
  (Memory.byteAt_extend ..).trans (h j)

theorem Alike.write {a : Nat} {xs : Bytes} (h : Alike m m') : Alike (m.write a xs) (m'.write a xs) := fun j => by
  by_cases h1 : j < a
  · rw [Memory.byteAt_write_of_lt h1, Memory.byteAt_write_of_lt h1, h]
  by_cases h2 : j < a + xs.length
  · rw [Memory.byteAt_write_in (by omega) h2, Memory.byteAt_write_in (by omega) h2]
  · rw [Memory.byteAt_write_of_ge (by omega), Memory.byteAt_write_of_ge (by omega), h]

/-- The same writes, with more memory in between. -/
macro "alike" : tactic =>
  `(tactic| repeat first
    | with_reducible exact Alike.refl
    | with_reducible refine Alike.extend ?_
    | with_reducible refine Alike.write ?_)

/-- They stand there still in a memory with the same bytes. -/
theorem Listed.alike {M : Memory} {cs : Nat → Raw × Bytes} {e n i : Nat} (h : Listed m m' cs e n i) (ha : Alike m' M) :
    Listed m M cs e n i :=
  ⟨h.same.trans fun j _ _ => ha j, h.heads.same fun j _ _ => ha j, h.cells.same fun j _ _ => ha j⟩

/-- Growing memory is no change. -/
theorem Wrote.extend {p a k : Nat} {xs : Bytes} (h : Wrote m p xs) : Wrote (m.extend a k) p xs := h.same .extend

/-- A string that later writes left alone. -/
macro "wrote" : tactic =>
  `(tactic| (repeat' first
      | with_reducible exact Wrote.put
      | with_reducible refine Wrote.keep ?_ ?_
      | with_reducible refine Wrote.extend ?_
      | ((try simp only [U256.length_toBytes]); omega)))

/-- No change. -/
theorem Same.refl {a k : Nat} : Same m m a k := fun _ _ _ => rfl

/-- Memory that the writes left alone. -/
macro "untouched" : tactic =>
  `(tactic| (repeat' first
      | with_reducible exact Same.refl
      | with_reducible refine Same.trans ?_ (Same.write ?_)
      | with_reducible refine Same.trans ?_ Same.extend
      | ((try simp only [U256.length_toBytes]); omega)))

/-- One more. -/
theorem Listed.next {M : Memory} {cs : Nat → Raw × Bytes} {e n i cur l : Nat} {w x y : U256} {xs : Bytes}
    (h : Listed m M cs e n i) (hi : i < n) (hcur : cur = e + 32 + 32 * n + (itemBytes (cellArg cs) i).length)
    (hw : w = (32 * n + (itemBytes (cellArg cs) i).length).toU256) {k : U256} (hc : cs i = ((k, x, y), xs))
    (hl : xs.length = l) :
    Listed m (((((((((M.write (e + 32 + 32 * i) w.toBytes).write cur k.toBytes).write (cur + 32) x.toBytes).write
      (cur + 64) y.toBytes).write (cur + 96) (Nat.toU256 128).toBytes).write (cur + 128) l.toU256.toBytes).write
        (cur + 128 + 32) xs).write (cur + 128 + 32 + l) (Nat.toU256 0).toBytes)) cs e n (i + 1) := by
  have h32 {w : U256} : w.toBytes.length = 32 := U256.length_toBytes w
  have hh := itemHeads_length (cellArg cs) n i
  refine ⟨?_, ?_, ?_⟩
  · refine h.same.trans ?_
    untouched
  · rw [itemHeads_succ, ← hw]
    refine .append (h.heads.same (by untouched)) ?_
    rw [hh]
    wrote
  · rw [itemBytes_succ, cellArg, hc]
    refine .append (h.cells.same (by untouched)) ?_
    rw [← hcur]
    refine .append (by wrote) (.append ?_ (.append ?_ (.append ?_ ?_))) <;>
      simp only [h32, Nat.add_assoc, Nat.reduceAdd]
    · wrote
    · wrote
    · wrote
    · simpa only [Nat.add_assoc, Nat.reduceAdd] using Wrote.bytesArg (p := cur + 128) hl

/-- The opened cells take less than this. -/
theorem cellBytes_length (cs : Nat → Raw × Bytes) {n b : Nat} (h : ∀ j < n, (cs j).2.length < b) :
    ∀ i ≤ n, (itemBytes (cellArg cs) i).length ≤ i * (b + 192) := by
  intro i hi
  induction i with
  | zero => simp [itemBytes]
  | succ i ih =>
    have := ih (by omega)
    have := h i (by omega)
    rw [itemBytes_succ, List.length_append, cellArg_length, cellSize, Nat.succ_mul]
    omega

/-- **The opened cells handed over**, from cell `i` on, and then what came before. -/
theorem request_loop {ret : U256} {n e f : Nat} {o : U256} {V : Prop} [Decidable V] (m0 : Memory) (hn : n < 2 ^ 20)
    (he : e < 2 ^ 63) (hcd : ctx.calldata.length < 2 ^ 32) (hfe : f + 128 ≤ e)
    (hr : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z))
    (h : ∀ m' cur, Listed m0 m' (passed ctx o) e n n → cur = e + 32 + 32 * n + (itemBytes (cellArg (passed ctx o)) n).length →
      (∀ j < n, (valueAt ctx o j).length ≤ ctx.calldata.length) →
      Q (.returned ⟨cur.toU256 :: s, m'.write (f + 96) (yes V).toBytes⟩)) :
    ∀ (d i : Nat) (m : Memory) (cur : Nat), i + d = n → Listed m0 m (passed ctx o) e n i →
      cur = e + 32 + 32 * n + (itemBytes (cellArg (passed ctx o)) i).length →
      (∀ j < i, (valueAt ctx o j).length ≤ ctx.calldata.length) →
      Enter prog ctx 264 ⟨e.toU256 :: (e + 32 + 32 * i).toU256 :: o :: i.toU256 :: n.toU256 ::
        (ctx.calldata.length.toU256 - o + ~~~ Nat.toU256 126) :: cur.toU256 :: (o + (32 * i).toU256) :: f.toU256 :: ret ::
          yes V :: s, m⟩ Q := by
  intro d
  induction d with
  | zero =>
    intro i m cur hi hm hcur hsz
    obtain rfl : i = n := by omega
    have hlt : (Nat.toU256 i).ltCheck (Nat.toU256 i) = 0 :=
      U256.ltCheck_eq_zero_of_toNat_le (Nat.le_refl _)
    rw [code 264]
    steps_mem [hlt, ite_true, yes_not, not_not]
    exact h m cur hm hcur hsz
  | succ d ih =>
    intro i m cur hi hm hcur hsz
    have hsum := cellBytes_length (n := i) (passed ctx o) (fun j hj => (hsz j hj).trans_lt hcd) i (Nat.le_refl _)
    have hbad : ¬ Fine ctx o i → ∀ z, Q (.reverted z) := fun h => hr fun hf => h (hf i (by omega))
    have e1 : o + wordOf ctx (o + (32 * i).toU256).toNat = cellAt ctx o i := rfl
    have e1' : wordOf ctx (o + (32 * i).toU256).toNat + o = cellAt ctx o i := U256.add_comm
    have hlt : ¬ (Nat.toU256 i).ltCheck (Nat.toU256 n) = 0 :=
      U256.ltCheck_ne_zero_of_toNat_lt (by
        rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    rw [code 264]
    steps_mem [hlt, ite_false, e1, e1', U256.eqCheck_eq_zero_iff]
    split
    swap
    · next hc => exact hbad (fun hf => hc (U256.sltCheck_ne_zero_iff.2 hf.place)) _
    by_cases hk : (kindAt ctx o i).toNat < 256
    swap
    · steps_mem [code 259, e1, e1']
      split
      · next hc => exact absurd (byte_check.1 hc) hk
      · exact hbad (fun hf => hk hf.kind) _
    have hk' : wordOf ctx (cellAt ctx o i).toNat = (kindAt ctx o i).toNat.toU256 := eq_word rfl
    refine (byteArg_enter hk' hk).2 ?_
    steps [kind_byte hk, taken_enter]
    split
    swap
    · next hc => exact hbad (fun hf => hc hf.value) _
    next hv =>
    have hl := (hv.value_le hcd).2
    have hshort : (lenOf ctx (cellAt ctx o i) (valueHead ctx o i)).toNat ≤ ctx.calldata.length := by
      by_cases h0 : lenOf ctx (cellAt ctx o i) (valueHead ctx o i) = 0
      · rw [h0]; exact Nat.zero_le _
      · have := (hv.value_le hcd).1 h0; omega
    have hlen : (valueAt ctx o i).length = (lenOf ctx (cellAt ctx o i) (valueHead ctx o i)).toNat := by
      rw [valueAt, sliceD_eq_map, List.length_map, List.length_range]
    generalize hle : (lenOf ctx (cellAt ctx o i) (valueHead ctx o i)).toNat = l at *
    have hle' : lenOf ctx (cellAt ctx o i) (valueHead ctx o i) = l.toU256 := eq_word hle
    steps_mem [hle', Nat.add_comm 128 cur, putBytes_enter hl]
    have hi' : (cur.toU256 - e.toU256 + ~~~ Nat.toU256 31) =
        (32 * n + (itemBytes (cellArg (passed ctx o)) i).length).toU256 := by
      refine eq_word ?_
      rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, U256.toNat_add, U256.toNat_sub,
        toNat_word (by omega), toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq, Nat.lowBits_eq]
      omega
    have ho : o + (32 * i).toU256 + Nat.toU256 32 = o + (32 * (i + 1)).toU256 := by
      refine U256.toNat_inj _ _ ?_
      simp only [U256.toNat_add, Nat.lowBits_eq, toNat_word (show 32 * i < 2 ^ 256 by omega),
        toNat_word (show 32 * (i + 1) < 2 ^ 256 by omega), toNat_word (show 32 < 2 ^ 256 by omega)]
      omega
    have hkk : Nat.toU256 ((kindAt ctx o i).toNat &&& 255) = kindAt ctx o i := by
      rw [show 255 = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hk]
      exact (eq_word rfl).symm
    have hsz' : ∀ j < i + 1, (valueAt ctx o j).length ≤ ctx.calldata.length := fun j hj => by
      by_cases hji : j = i
      · rw [hji]; exact hlen ▸ hshort
      · exact hsz j (by omega)
    have hcur' : cur + 128 + 32 + (l + 31) / 32 * 32 =
        e + 32 + 32 * n + (itemBytes (cellArg (passed ctx o)) (i + 1)).length := by
      rw [itemBytes_succ, List.length_append, cellArg_length, cellSize, passed, hlen]
      omega
    have hval : ctx.calldata.sliceD (dataOf ctx (cellAt ctx o i) (valueHead ctx o i)).toNat l 0 =
        valueAt ctx o i := by rw [valueAt, hle]
    rw [ho, hkk, hval]
    refine ih (i + 1) _ _ (by omega) ((hm.next (k := kindAt ctx o i) (x := keyAAt ctx o i) (y := keyBAt ctx o i)
      (xs := valueAt ctx o i) (by omega) hcur hi' rfl ?_).alike (by alike)) hcur' hsz'
    exact hlen

/-- The first bytes of a string. -/
theorem Wrote.left {p : Nat} {xs ys : Bytes} (h : Wrote m p (xs ++ ys)) : Wrote m p xs := fun i hi => by
  rw [h i (by rw [List.length_append]; omega), List.getD_append _ _ _ _ hi]

/-- How long an action is. -/
theorem actionArg_length {k signer charge poster pay : Nat} {xs : Bytes} {queued relayed : Bool} :
    (actionArg k xs signer queued charge poster pay relayed).length = 288 + (xs.length + 31) / 32 * 32 := by
  simp only [actionArg, List.length_append, U256.length_toBytes, bytesArg_length]
  omega

/-- The bytes, taken as a whole. -/
theorem BytesIn.slice {d : U256} {xs : List UInt8} (h : BytesIn ctx d xs) :
    ctx.calldata.sliceD d.toNat xs.length 0 = xs := by
  rw [sliceD_eq_map]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [h.bytes i h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- A string where memory has the same bytes. -/
theorem Wrote.alike {p : Nat} {xs : Bytes} (h : Wrote m p xs) (ha : Alike m m') : Wrote m' p xs := h.same fun j _ _ => ha j

/-- **The question, written** at `f`: `request`, and nothing before it changes. -/
theorem request_enter {a pos o ret d : U256} {k signer charge poster pay n f : Nat} {xs : List UInt8}
    {queued relayed : Bool} {V : Prop} [Decidable V] (hf : f < 2 ^ 62) (hn : n < 2 ^ 20) (hcd : ctx.calldata.length < 2 ^ 32)
    (hA : ActionIn ctx a k d xs signer charge poster pay) (hF : FlagsIn ctx a queued relayed)
    (hr : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z))
    (h : ∀ m' q, (∀ i < n, (valueAt ctx o i).length ≤ ctx.calldata.length) →
      q = request (actionArg k xs signer queued charge poster pay relayed) pos (passed ctx o) n V →
      Wrote m' f q → Same m m' 0 f → q.length < 2 ^ 55 → Q (.returned ⟨(f + q.length).toU256 :: s, m'⟩)) :
    Enter prog ctx 194 ⟨f.toU256 :: a :: pos :: o :: n.toU256 :: yes V :: ret :: s, m⟩ Q := by
  have hl : xs.length < 2 ^ 32 := by have := hA.fields.high; omega
  have h1 := hA.signer_lt
  have h2 := hA.poster_lt
  have h32 {w : U256} : w.toBytes.length = 32 := U256.length_toBytes w
  have at_x {q' : St} : Ends prog ctx t_1fe5_c194 q' Q ↔ Enter prog ctx 264 q' Q :=
    (Enter.of (show prog[264]? = some t_1fe5_c194 from rfl)).symm
  have hxs : ctx.calldata.sliceD d.toNat xs.length 0 = xs := hA.fields.slice
  have e1 : (f + 384 + 32 + (xs.length + 31) / 32 * 32).toU256 - f.toU256 =
      (128 + (actionArg k xs signer queued charge poster pay relayed).length).toU256 := by
    refine eq_word ?_
    rw [actionArg_length, U256.toNat_sub, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq]
    omega
  have e2 : (f + 384 + 32 + (xs.length + 31) / 32 * 32).toU256 + n.toU256 <<< 5 + Nat.toU256 32 =
      (f + 384 + 32 + (xs.length + 31) / 32 * 32 + 32 + 32 * n).toU256 := by
    refine eq_word ?_
    rw [U256.toNat_add, U256.toNat_add, U256.toNat_shiftLeft, toNat_word (by omega), toNat_word (by omega),
      toNat_word (by omega), Nat.lowBits_eq, Nat.lowBits_eq, Nat.shiftLeft_eq]
    omega
  steps_mem [code 194, byteArg_enter hA.kind hA.small, kind_byte' hA.small, taken_enter, hA.inside,
    ite_true, hA.len, hA.data, putBytes_enter hl, accountArg_enter hA.signerAt h1, accountArg_enter hA.posterAt h2, low64 h1,
    low64 h2, wordAt_copied, flagArg_enter hF.queuedAt, flagArg_enter hF.relayedAt, hA.chargeAt, hA.payAt, yes_not, not_not, ↓at_x]
  rw [e2]
  generalize hM : Memory.write _ (f + 384 + 32 + (xs.length + 31) / 32 * 32) n.toU256.toBytes = M
  have hlen : (actionArg k xs signer queued charge poster pay relayed).length =
    288 + (xs.length + 31) / 32 * 32 := actionArg_length
  have key (m0 : Memory) : Wrote (((m0.write (f + 384) xs.length.toU256.toBytes).write (f + 416) xs).write
      (f + (416 + xs.length)) (Nat.toU256 0).toBytes) (f + 384) (bytesArg xs) := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using Wrote.bytesArg (m := m0) (p := f + 384) (xs := xs) rfl
  have hact : Wrote M (f + 128) (actionArg k xs signer queued charge poster pay relayed) := by
    subst hM
    refine .append ?_ (.append ?_ (.append ?_ (.append ?_ (.append ?_ (.append ?_ (.append ?_
      (.append ?_ ?_))))))) <;> simp only [h32, Nat.add_assoc, Nat.reduceAdd]
    iterate 8 (· wrote)
    repeat with_reducible refine .keep ?_ (by rw [bytesArg_length]; simp only [h32]; omega)
    rw [hxs]
    exact key _
  have hn' : Wrote M (f + 384 + 32 + (xs.length + 31) / 32 * 32) n.toU256.toBytes := by
    subst hM; wrote
  have hoff : Wrote M f (Nat.toU256 128).toBytes := by subst hM; wrote
  have hpos : Wrote M (f + 32) pos.toBytes := by subst hM; wrote
  have hlist : Wrote M (f + 64) (128 + (actionArg k xs signer queued charge poster pay relayed).length).toU256.toBytes := by
    subst hM; rw [e1]; wrote
  have hS : Same m M 0 f := by
    subst hM; untouched
  clear hM
  obtain ⟨e, he⟩ : ∃ e, e = f + 384 + 32 + (xs.length + 31) / 32 * 32 := ⟨_, rfl⟩
  rw [← he] at hn' ⊢
  have eo : o + (32 * 0).toU256 = o := U256.toNat_inj _ _ (by
    rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]
    exact Nat.mod_eq_of_lt (U256.toNat_lt o))
  have key := fun h => request_loop (ctx := ctx) (Q := Q) (ret := ret) (V := V)
    (o := o) (s := s) (n := n) (e := e) (f := f) M hn (by omega) hcd (by omega) hr h n 0 M
    (e + 32 + 32 * n) (by omega)
    ⟨.refl, fun i hi => absurd hi (by simp [itemHeads]), fun i hi => absurd hi (by simp [itemBytes])⟩
    (by simp [itemBytes]) (by omega)
  rw [eo] at key
  refine key fun m1 cur hL hcur hsz => ?_
  have hsum := cellBytes_length (n := n) (passed ctx o) (fun j hj => (hsz j hj).trans_lt hcd) n (Nat.le_refl _)
  have hhead := itemHeads_length (cellArg (passed ctx o)) n n
  have hq : (request (actionArg k xs signer queued charge poster pay relayed) pos (passed ctx o) n V).length =
      cur - f := by
    simp only [request, List.length_append, h32, hlen, hhead]
    omega
  have low {b : Nat} {ys : Bytes} (hw : Wrote M b ys) (hb : b + ys.length ≤ e + 32) (hd : b + ys.length ≤ f + 96 ∨ f + 128 ≤ b) :
      Wrote (m1.write (f + 96) (yes V).toBytes) b ys :=
    (hw.same (hL.same.part (Nat.zero_le _) (by omega))).keep (by rw [h32]; omega)
  have far {b : Nat} {ys : Bytes} (hw : Wrote m1 b ys) (hb : f + 128 ≤ b) :
      Wrote (m1.write (f + 96) (yes V).toBytes) b ys := hw.keep (.inr (by rw [h32]; omega))
  have hlow := (hS.trans (hL.same.part (Nat.zero_le _) (by omega))).trans
    (Same.word (m := m1) (a := 0) (n := f) (b := f + 96) (w := yes V) (.inl (by omega)))
  have key := h _ _ hsz rfl ?_ hlow (by rw [hq]; omega)
  · rw [hq, show f + (cur - f) = cur by omega] at key
    exact key
  · refine .append (low hoff ?_ ?_) (.append (low hpos ?_ ?_) (.append (low hlist ?_ ?_)
      (.append (Wrote.put (p := f + 96)) (.append (low hact ?_ ?_) (.append ?_ (.append ?_ ?_))))))
    rotate_right 3
    · exact cast (congrArg (Wrote _ · _) (by rw [h32, h32, h32, h32, hlen]; omega)) (low hn' (by rw [h32]) (.inr (by omega)))
    · exact cast (congrArg (Wrote _ · _) (by rw [h32, h32, h32, h32, h32, hlen]; omega)) (far hL.heads (by omega))
    · exact cast (congrArg (Wrote _ · _) (by rw [h32, h32, h32, h32, h32, hlen, hhead]; omega)) (far hL.cells (by omega))
    all_goals simp only [h32, hlen]; omega

end Knomosis.StepVMRoot
