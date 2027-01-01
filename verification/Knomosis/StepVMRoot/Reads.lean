-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Fields
import Knomosis.StepVMRoot.Leaves

/-!
Knomosis.StepVMRoot.Reads: `CBEDecode.readUint`, from the deployed bytes, reads
the number that the ledger's encoder wrote (MV.1c). The fields of a room's
action are the ledger's own encoding.
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.Encoding

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256}

/-- What the loop has after `i` turns: the first `i` bytes of the word, lowest first. -/
def gather (w : U256) : Nat → U256
  | 0 => Nat.toU256 0
  | i + 1 => ((w.toBytes.getD i 0).toU256 <<< (8 * i)).or (gather w i)

/-- The first `i` bytes are those of the number. -/
theorem gather_eq {w : U256} {n k : Nat} (hk : k ≤ 32)
    (hw : ∀ i < k, w.toBytes.getD i 0 = UInt8.ofNat (n >>> (8 * i))) :
    ∀ i ≤ k, (gather w i).toNat = n % 2 ^ (8 * i) := by
  intro i
  induction i with
  | zero => intro _; simp [gather, toNat_word, Nat.mod_one]
  | succ i ih =>
    intro hi
    rw [gather, U256.toNat_or, ih (by omega), hw i (by omega), U256.toNat_shiftLeft]
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
      Nat.testBit_mod_two_pow, show (UInt8.toU256 (UInt8.ofNat (n >>> (8 * i)))).toNat =
        n >>> (8 * i) % 2 ^ 8 from ?_, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    · by_cases h1 : j < 8 * i
      · simp [h1, show j < 8 * (i + 1) by omega, show ¬ 8 * i ≤ j by omega]
      · by_cases h2 : j < 8 * (i + 1)
        · simp [h1, h2, show j < 256 by omega, show 8 * i ≤ j by omega, show j - 8 * i < 8 by omega]
        · simp [h1, h2, show ¬ j - 8 * i < 8 by omega]
    · rw [UInt8.toNat_toU256, UInt8.toNat_ofNat']

/-- The compiler's loop over the bytes of a number, one for each place that inlines it. The last
argument is how it keeps the word, the turn and the number so far on the stack. -/
local macro "gather_of" n:num fn:num head:ident name:ident "(" xs:ident* ")" st:term : command => `(
  /-- The loop over the bytes of a number. -/
  theorem $name {w $xs* : U256} {s : List U256} (k : Nat) : ∀ i, i + k = $n →
      (Enter prog ctx $fn ⟨$st w i.toU256 (gather w i) s, m⟩ Q ↔
        Enter prog ctx $fn ⟨$st w (Nat.toU256 $n) (gather w $n) s, m⟩ Q) := by
    beta_reduce
    induction k with
    | zero =>
      intro i hi
      have h8 : i = $n := by omega
      subst h8
      exact Iff.rfl
    | succ k ih =>
      intro i hi
      rw [← ih (i + 1) (by omega), gather, Enter.of (show prog[$fn]? = some $head from rfl)]
      generalize gather w i = g
      have hlt : ¬ i.toU256.ltCheck (Nat.toU256 $n) = 0 :=
        U256.ltCheck_ne_zero_of_toNat_lt (by
          rw [toNat_word (by omega), toNat_word (by omega)]; omega)
      have h8 : (i.toU256 <<< 3).toNat = 8 * i := by
        rw [U256.toNat_shiftLeft, toNat_word (by omega), Nat.shiftLeft_eq]; omega
      steps [hlt, ↓reduceIte, Nat.toU256_add_toU256, h8, toNat_word (show i < 2 ^ 256 by omega)])

gather_of 8 244 t_42c7_c244 gather244 (r) fun w i g s => i :: g :: r :: w :: s
gather_of 8 228 t_4381_c228 gather228 (r) fun w i g s => i :: g :: r :: w :: s
gather_of 8 273 t_43de_c273 gather273 (r) fun w i g s => i :: g :: r :: w :: s
gather_of 8 245 t_4324_c245 gather245 (r) fun w i g s => i :: g :: r :: w :: s
gather_of 8 274 t_4452_c274 gather274 () fun w i g s => w :: g :: i :: s
gather_of 8 222 t_4bcc_c222 gather222 () fun w i g s => w :: g :: i :: s
gather_of 8 166 t_0d35_c166 gather166 () fun w i g s => w :: g :: i :: s
gather_of 8 168 t_0e11_c168 gather168 () fun w i g s => w :: g :: i :: s
gather_of 8 249 t_37ff_c249 gather249 () fun w i g s => w :: g :: i :: s
gather_of 8 253 t_39e3_c253 gather253 (x1 x3 x4 x5) fun w i g s => i :: x1 :: g :: x3 :: x4 :: x5 :: w :: s
gather_of 8 254 t_394a_c254 gather254 (x4 x5 y) fun w i g s => w :: i :: y :: g :: x4 :: x5 :: y :: s
gather_of 8 270 t_4840_c270 gather270 () fun w i g s => w :: g :: i :: s
gather_of 32 269 t_4888_c269 gather269 () fun w i g s => w :: i :: g :: s
gather_of 32 271 t_4806_c271 gather271 (d r l) fun w i g s => w :: i :: d :: g :: r :: l :: s
gather_of 32 272 t_4794_c272 gather272 (c) fun w i g s => w :: i :: c :: g :: s
gather_of 32 280 t_4df5_c280 gather280 () fun w i g s => w :: i :: g :: s
gather_of 8 281 t_4e86_c281 gather281 () fun w i g s => w :: g :: i :: s
gather_of 32 282 t_4e4d_c282 gather282 (l d) fun w i g s => w :: i :: l :: d :: g :: s

/-- The compiler's masks come on either side. -/
theorem and_comm' (a b : U256) : a.and b = b.and a :=
  U256.toNat_inj _ _ (by rw [U256.toNat_and, U256.toNat_and, Nat.and_comm])

/-- The loop is over after eight turns. -/
theorem last_turn : (Nat.toU256 8).ltCheck (Nat.toU256 8) = 0 := by decide +kernel

/-- What the loop gathers from an encoded number. -/
theorem gather_number {d : U256} {xs : List UInt8} {o n : Nat} (h : BytesIn ctx d xs)
    (hx : Has xs o (Encodable.encode (T := Nat) n)) (hn : n < 2 ^ 64) :
    gather (wordOf ctx (d.toNat + o + 1)) 8 = n.toU256 := by
  have hxl : (Encodable.encode (T := Nat) n).length = 9 := rfl
  have hl := hx.length (fun e => by rw [e] at hxl; cases hxl)
  rw [hxl] at hl
  have hg := gather_eq (w := wordOf ctx (d.toNat + o + 1)) (n := n) (by omega) (fun i hi => by
    rw [wordOf_getD (by omega), show d.toNat + o + 1 + i = d.toNat + (o + (i + 1)) by omega,
      h.bytes _ (by omega), hx.getD (by omega), ← natToBytesLE_getD n 8 i hi]
    rfl) 8 (Nat.le_refl _)
  rw [Nat.mod_eq_of_lt (by simpa using hn)] at hg
  exact eq_word hg

/-- The compiler's `uint64` of what the loop gathers from an encoded number. -/
theorem gather_uint {d : U256} {xs : List UInt8} {o n : Nat} (h : BytesIn ctx d xs)
    (hx : Has xs o (Encodable.encode (T := Nat) n)) (hn : n < 2 ^ 64) :
    (gather (wordOf ctx (d.toNat + o + 1)) 8).and (Nat.toU256 1 <<< 64 - Nat.toU256 1) = n.toU256 ∧
      wordOf ctx (d.toNat + o) >>> 248 = 0 ∧ o + 9 ≤ xs.length := by
  have hxl : (Encodable.encode (T := Nat) n).length = 9 := rfl
  have hl := hx.length (fun e => by rw [e] at hxl; cases hxl)
  rw [hxl] at hl
  have hb : ∀ i < 9, (wordOf ctx (d.toNat + o)).toBytes.getD i 0 =
      (Encodable.encode (T := Nat) n).getD i 0 := fun i hi => by
    rw [wordOf_getD (by omega), Nat.add_assoc, h.bytes _ (by omega), hx.getD (by omega)]
  refine ⟨?_, ?_, hl⟩
  · exact (congrArg (U256.and · _) (gather_number h hx hn)).trans (low64 hn)
  · refine U256.toNat_inj _ _ ?_
    rw [U256.toNat_shiftRight, word_top, hb 0 (by omega)]
    rfl

/-- **`readUint` at the front** of the fields reads the first number. -/
theorem readFirst_enter {d ret : U256} {xs : List UInt8} {n : Nat} (h : BytesIn ctx d xs)
    (hx : Has xs 0 (Encodable.encode (T := Nat) n)) (hn : n < 2 ^ 64) :
    Enter prog ctx 165 ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨Nat.toU256 9 :: n.toU256 :: s, m⟩) := by
  obtain ⟨h1, h2, h3⟩ := gather_uint h hx hn
  have hh := h.high
  have hs := h.short
  rw [Nat.add_zero] at h1 h2
  have hz : xs.length.toU256.eqCheck 0 = 0 := U256.eqCheck_eq_zero_iff.mpr fun e => by
    have e := congrArg U256.toNat e
    rw [toNat_word (by omega)] at e
    exact absurd (show xs.length = 0 from e) (by omega)
  have hg : (Nat.toU256 9).gtCheck xs.length.toU256 = 0 := U256.gtCheck_eq_zero_of_toNat_le (by
    rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  have hd : (Nat.toU256 1 + d).toNat = d.toNat + 1 := by
    rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega
  have at_loop {q : St} : Ends prog ctx t_42c7_c165 q Q ↔ Enter prog ctx 244 q Q :=
    (Enter.of (show prog[244]? = some t_42c7_c165 from rfl)).symm
  steps [code 165, hz, hg, h2, hd, ↓at_loop, ite_true]
  refine (gather244 8 0 rfl).trans ?_
  rw [at_loop.symm]
  steps [last_turn, ↓reduceIte]
  exact Iff.of_eq (congrArg (fun w => Q (.returned ⟨Nat.toU256 9 :: w :: s, m⟩)) ((and_comm' _ _).trans h1))

/-- What the compiler checks and computes before it reads `k` bytes after a tag at `o`. -/
structure Fits (ctx : CallContext) (d : U256) (len o k : Nat) : Prop where
  /-- The tag's place is inside the fields. -/
  inside : (o.toU256.ltCheck len.toU256).eqCheck 0 = 0
  /-- The sums do not wrap. -/
  first : o.toU256.gtCheck (Nat.toU256 (o + 1)) = 0
  /-- The sums do not wrap. -/
  last : (Nat.toU256 (o + 1)).gtCheck (Nat.toU256 (o + (k + 1))) = 0
  /-- The bytes are inside the fields. -/
  enough : (Nat.toU256 (o + (k + 1))).gtCheck len.toU256 = 0
  /-- The tag's place. -/
  tag : (d + o.toU256).toNat = d.toNat + o
  /-- The first byte's place. -/
  body : (Nat.toU256 1 + (o.toU256 + d)).toNat = d.toNat + o + 1
  /-- The first byte's place, added the other way round. -/
  body' : (d + o.toU256 + Nat.toU256 1).toNat = d.toNat + o + 1

/-- They hold where the bytes are inside the fields. -/
theorem BytesIn.fits {d : U256} {xs : List UInt8} (h : BytesIn ctx d xs) {o k : Nat}
    (hl : o + (k + 1) ≤ xs.length) : Fits ctx d xs.length o k := by
  have hh := h.high
  have hs := h.short
  have hg {a b : Nat} (hb : b < 2 ^ 32) (hab : a ≤ b) : a.toU256.gtCheck b.toU256 = 0 :=
    U256.gtCheck_eq_zero_of_toNat_le (by rwa [toNat_word (by omega), toNat_word (by omega)])
  refine ⟨U256.eqCheck_eq_zero_iff.mpr (U256.ltCheck_ne_zero_of_toNat_lt (by
    rw [toNat_word (by omega), toNat_word (by omega)]; omega)), hg (by omega) (by omega),
    hg (by omega) (by omega), hg (by omega) (by omega), ?_, ?_, ?_⟩
  · rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega
  all_goals
    rw [U256.toNat_add, U256.toNat_add, toNat_word (by omega), toNat_word (by omega),
      Nat.lowBits_eq, Nat.lowBits_eq]; omega

/-- **`readUint`** at a place in the fields. -/
theorem readUint_enter {d ret : U256} {xs : List UInt8} {n o : Nat} (h : BytesIn ctx d xs)
    (hx : Has xs o (Encodable.encode (T := Nat) n)) (hn : n < 2 ^ 64) :
    Enter prog ctx 223 ⟨d :: xs.length.toU256 :: o.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(o + 9).toU256 :: n.toU256 :: s, m⟩) := by
  obtain ⟨h1, h2, h3⟩ := gather_uint h hx hn
  obtain ⟨r1, r2, r3, r4, r5, -, r6⟩ := h.fits (o := o) (k := 8) h3
  have at_loop {q : St} : Ends prog ctx t_4452_c223 q Q ↔ Enter prog ctx 274 q Q :=
    (Enter.of (show prog[274]? = some t_4452_c223 from rfl)).symm
  simp only [Nat.reduceAdd] at r3 r4
  steps [code 223, code 146, r1, r2, r3, r4, r5, r6, h2, ↓at_loop, ite_true, Nat.toU256_add_toU256]
  refine (gather274 8 0 rfl).trans ?_
  rw [at_loop.symm]
  steps [last_turn, ↓reduceIte]
  exact Iff.of_eq (congrArg (fun w => Q (.returned ⟨(o + 9).toU256 :: w :: s, m⟩)) h1)

/-- **`readAmount`** at a place in the fields. -/
theorem readAmount_enter {d ret : U256} {xs : List UInt8} {n o : Nat} (h : BytesIn ctx d xs)
    (hx : Has xs o (encodeAmount n)) (hn : n < 2 ^ 256) :
    Enter prog ctx 207 ⟨d :: xs.length.toU256 :: o.toU256 :: ret :: s, m⟩ Q ↔
      Q (.returned ⟨(o + 33).toU256 :: n.toU256 :: s, m⟩) := by
  have hxl : (encodeAmount n).length = 33 := rfl
  have hl := hx.length (fun e => by rw [e] at hxl; cases hxl)
  rw [hxl] at hl
  have hh := h.high
  obtain ⟨r1, r2, r3, r4, r5, r6, -⟩ := h.fits (o := o) (k := 32) hl
  have hg := gather_eq (w := wordOf ctx (d.toNat + o + 1)) (n := n) (by omega) (fun i hi => by
    rw [wordOf_getD (by omega), show d.toNat + o + 1 + i = d.toNat + (o + (i + 1)) by omega,
      h.bytes _ (by omega), hx.getD (by omega), ← natToBytesLE_getD n 32 i hi]
    rfl) 32 (Nat.le_refl _)
  rw [Nat.mod_eq_of_lt (by simpa using hn)] at hg
  have h2 : wordOf ctx (d.toNat + o) >>> 248 = Nat.toU256 6 := by
    refine U256.toNat_inj _ _ ?_
    rw [U256.toNat_shiftRight, word_top, wordOf_getD (by omega), Nat.add_assoc,
      h.bytes _ (by omega), hx.getD (by omega)]
    rfl
  have at_loop {q : St} : Ends prog ctx t_4794_c207 q Q ↔ Enter prog ctx 272 q Q :=
    (Enter.of (show prog[272]? = some t_4794_c207 from rfl)).symm
  have hz : Nat.toU256 6 - Nat.toU256 6 = 0 := by decide +kernel
  have hlt : (Nat.toU256 32).ltCheck (Nat.toU256 32) = 0 := by decide +kernel
  simp only [Nat.reduceAdd] at r3 r4
  steps [code 207, code 146, r1, r2, r3, r4, r5, r6, h2, hz, ↓at_loop, ite_true,
    Nat.toU256_add_toU256]
  refine (gather272 32 0 rfl).trans ?_
  rw [at_loop.symm]
  steps [hlt, ↓reduceIte]
  exact Iff.of_eq (congrArg (fun w => Q (.returned ⟨(o + 33).toU256 :: w :: s, m⟩)) (eq_word hg))

/-- What the compiler checks and computes before it reads an encoded number at a fixed place `o`. -/
structure FitsAt (ctx : CallContext) (d : U256) (len o : Nat) : Prop where
  /-- The tag's place is inside the fields. -/
  inside : ((Nat.toU256 o).ltCheck len.toU256).eqCheck 0 = 0
  /-- The bytes are inside the fields. -/
  enough : (Nat.toU256 (o + 9)).gtCheck len.toU256 = 0
  /-- The tag's place. -/
  tag : (d + Nat.toU256 o).toNat = d.toNat + o
  /-- The first byte's place. -/
  body : (Nat.toU256 (o + 1) + d).toNat = d.toNat + o + 1
  /-- The first byte's place, added the other way round. -/
  body' : (d + Nat.toU256 (o + 1)).toNat = d.toNat + o + 1

/-- They hold where the bytes are inside the fields. -/
theorem BytesIn.fitsAt {d : U256} {xs : List UInt8} (h : BytesIn ctx d xs) {o : Nat}
    (hl : o + 9 ≤ xs.length) : FitsAt ctx d xs.length o := by
  have hh := h.high
  have hs := h.short
  refine ⟨(h.fits (k := 8) hl).inside, (h.fits (k := 8) hl).enough, (h.fits (k := 8) hl).tag, ?_, ?_⟩ <;>
    (rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega)

/-- The compiler reads one encoded number at a fixed place, and gives the place after it. -/
local macro "uint_at" name:ident fn:num loop:num head:ident gather:ident o:num : command => `(
  /-- **`readUint`** at this place in the fields. -/
  theorem $name {d ret : U256} {xs : List UInt8} {n : Nat} (h : BytesIn ctx d xs)
      (hx : Has xs $o (Encodable.encode (T := Nat) n)) (hn : n < 2 ^ 64) :
      Enter prog ctx $fn ⟨d :: xs.length.toU256 :: ret :: s, m⟩ Q ↔
        Q (.returned ⟨Nat.toU256 ($o + 9) :: n.toU256 :: s, m⟩) := by
    obtain ⟨h1, h2, h3⟩ := gather_uint h hx hn
    obtain ⟨r1, r2, r3, r4, r5⟩ := h.fitsAt h3
    have at_loop {q : St} : Ends prog ctx $head q Q ↔ Enter prog ctx $loop q Q :=
      (Enter.of (show prog[$loop]? = some $head from rfl)).symm
    simp only [Nat.reduceAdd] at r2 r4 r5 ⊢
    steps [code $fn, r1, r2, r3, r4, r5, h2, ↓at_loop, ite_true]
    refine ($gather 8 0 rfl).trans ?_
    rw [at_loop.symm]
    steps [last_turn, ↓reduceIte]
    exact Iff.of_eq (congrArg (fun w => Q (.returned ⟨_ :: w :: s, m⟩)) ((and_comm' _ _).trans h1)))

uint_at readUint9 169 245 t_4324_c169 gather245 9
uint_at readUint18 133 228 t_4381_c133 gather228 18
uint_at readUint27 221 273 t_43de_c221 gather273 27

end Knomosis.StepVMRoot
