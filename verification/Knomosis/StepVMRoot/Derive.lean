-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Reply
import Knomosis.StepVMRoot.Texts

/-!
Knomosis.StepVMRoot.Derive: the value of a cell after the step, as
`_deriveValueMulti` makes it (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.FaultProof.StepVMCoherence

variable {ctx : CallContext} {Q : Res → Prop} {m m' M : Memory} {s : List U256}

/-- Leave out the later writes that did not touch a string. -/
syntax "peel" : tactic
macro_rules
  | `(tactic| peel) => `(tactic| repeat first
      | with_reducible refine Wrote.extend ?_
      | (with_reducible refine Wrote.keep ?_ ?_; rotate_left
         · (simp only [U256.length_toBytes, List.length_singleton, natToBytesLE_length]); omega))

/-- The first bytes of a word just written. -/
theorem Wrote.cut {p : Nat} {w : U256} {xs : Bytes} (hx : xs.length ≤ 32)
    (hw : ∀ i < xs.length, w.toBytes.getD i 0 = xs.getD i 0) : Wrote (m.write p w.toBytes) p xs := fun i hi => by
  rw [Memory.byteAt_write_in (by omega) (by rw [U256.length_toBytes]; omega), Nat.add_sub_cancel_left, hw i hi]

theorem encodeBytesList_length (xs : List UInt8) : (encodeBytesList xs).length = xs.length + 9 := by
  simp only [encodeBytesList, cborHeadEncode, List.length_append, List.length_cons, natToBytesLE_length]
  omega

/-- What the encoder of strings leaves in memory. -/
theorem stringAt {f a b c d k l i j : Nat} {t w : U256} {xs : Bytes} {N : Memory} (hf : Free m f)
    (hf' : f + 2 ^ 33 < 2 ^ 64) (hl : xs.length < 2 ^ 32) (ht : t.toBytes.getD 0 0 = cbeTagBytes)
    (hw : ∀ i < 8, w.toBytes.getD i 0 = (natToBytesLE xs.length 8).getD i 0)
    (hN : N = ((((((((((m.extend a k).extend b l).write (f + 32) t.toBytes).write (f + 33) w.toBytes).extend c i).extend
      d j).write (f + 41) xs).write (f + xs.length + 41) (Nat.toU256 0).toBytes).write f
      (encodeBytesList xs).length.toU256.toBytes).write 64 (f + (xs.length + 41 + 31) / 32 * 32).toU256.toBytes)) :
    Grown m N f (f + (xs.length + 41 + 31) / 32 * 32) ∧
    Held N (f + (xs.length + 41 + 31) / 32 * 32) f (encodeBytesList xs) := by
  subst hN
  have h3 := hf.low
  have h9 := encodeBytesList_length xs
  refine ⟨⟨⟨Memory.wordAt_write_self .., by omega, by omega, ?_⟩, by omega, ?_⟩,
    ⟨?_, ?_⟩, by omega, by omega⟩
  · refine Eq.trans ?_ hf.zero
    refine Same.wordAt (a := 96) (n := 32) ?_ (Nat.le_refl _) (Nat.le_refl _)
    untouched
  · untouched
  · refine Wrote.wordAt ?_
    wrote
  · refine Wrote.append (xs := cborHeadEncode cbeTagBytes xs.length) (Wrote.append (xs := [cbeTagBytes])
      (ys := natToBytesLE xs.length 8) ?_ ?_) ?_
    · peel
      exact .cut (by simp) fun i hi => by
        obtain rfl : i = 0 := by simpa using hi
        exact ht
    · rw [List.length_singleton]
      peel
      refine .cut (by rw [natToBytesLE_length]; omega) fun i hi => ?_
      rw [natToBytesLE_length] at hi
      exact hw i hi
    · rw [show f + 32 + (cborHeadEncode cbeTagBytes xs.length).length = f + 41 by
        simp only [cborHeadEncode, List.length_cons, natToBytesLE_length]]
      wrote

/-- **A string of bytes, encoded**: its head, its length, and it. -/
theorem bytesValue_enter {f t : Nat} {xs : List UInt8} {ret : U256} (hf : Free m f) (hf' : f + 2 ^ 34 < 2 ^ 64)
    (hx : Held m f t xs) (hl : xs.length < 2 ^ 32)
    (h : ∀ M' f', Grown m M' f f' → f' ≤ f + xs.length + 128 → Held M' f' f (encodeBytesList xs) →
      Q (.returned ⟨f.toU256 :: s, M'⟩)) :
    Enter prog ctx 235 ⟨t.toU256 :: ret :: s, m⟩ Q := by
  have h1 := hx.high
  have h2 := hx.low
  have hx1 := hx.str.1
  steps_mem [code 235, hx1]
  refine head_enter (fun hc => absurd hc (by rw [toNat_word (by omega)]; omega)) fun _ => ?_
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := xs.length + 41) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  have h3 := hf.low
  have e1 : (f + xs.length).toU256 - f.toU256 = xs.length.toU256 := by
    rw [word_sub (by omega) (by omega), Nat.add_sub_cancel_left]
  have e2 : (xs.length + 41).toU256 + ~~~Nat.toU256 31 = (encodeBytesList xs).length.toU256 := by
    refine eq_word ?_
    rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, U256.toNat_add, toNat_word (by omega),
      toNat_word (by omega), Nat.lowBits_eq, encodeBytesList_length]
    omega
  steps_mem [hx1, hf.ptr, e1, e2, hroom, headWord_and]
  rw [Wrote.read (xs := xs) ?_]
  swap
  · refine Wrote.same (m := m) hx.str.2 ?_
    untouched
  have hw : ((Nat.toU256 1 <<< 64 - Nat.toU256 1) <<< 192).and (headWord xs.length.toU256) =
      headWord xs.length.toU256 := by
    rw [show (Nat.toU256 1 <<< 64 - Nat.toU256 1) <<< 192 = ~~~ (Nat.toU256 1 <<< 192 - Nat.toU256 1) by decide +kernel]
    refine Eq.trans (U256.toNat_inj _ _ ?_) (headWord_and _)
    rw [U256.toNat_and, U256.toNat_and, Nat.and_comm]
  rw [hw]
  generalize hN : Memory.write _ 64 _ = N
  have h9 := stringAt (t := Nat.toU256 1 <<< 249) (w := headWord xs.length.toU256) hf (by omega) hl (by decide +kernel)
    (fun i hi => by rw [headWord_getD _ hi, natToBytesLE_getD _ _ _ hi, toNat_word (by omega)]) hN.symm
  exact h _ _ h9.1 (by omega) h9.2

/-- **Two strings, joined.** -/
theorem strings_enter {f L L' : Nat} {xs ys : Bytes} {ret : U256} (hf : Free m f)
    (hf' : f + (xs.length + ys.length) + 128 < 2 ^ 64) (hx : Held m f L xs) (hy : Held m f L' ys)
    (h0 : 128 ≤ L) (h0' : 128 ≤ L')
    (h : ∀ M' f', Grown m M' f f' → f' ≤ f + (xs.length + ys.length) + 63 → Held M' f' f (xs ++ ys) →
      Q (.returned ⟨f.toU256 :: s, M'⟩)) :
    Enter prog ctx 197 ⟨L.toU256 :: L'.toU256 :: ret :: s, m⟩ Q := by
  have text {l : Nat} {zs : Bytes} (hz : Held m f l zs) : Text m l zs :=
    ⟨hz.str.1, fun t ht => by rw [← hz.str.2 t ht]; congr 1; omega⟩
  have h1 := hf.low
  refine concat_enter hf hf' (text hx) (text hy) h0 h0' hx.high hy.high fun m' p' g hp hp' ht => ?_
  refine h m' p' g hp ⟨⟨ht.len, fun i hi => ?_⟩, by omega, by rw [List.length_append]; omega⟩
  rw [← ht.byte i hi]; congr 1; omega

section Cell

variable {i n k signer charge poster pay : Nat} {q o a pos p d ret : U256} {xs : List UInt8}

/-- What every kind of cell starts with. -/
theorem derive_kind (hn : n < 2 ^ 64) (hi : i < n) (hr : ¬ Fine ctx o i → ∀ z, Q (.reverted z))
    (hA : ActionIn ctx a k d xs signer charge poster pay)
    (h : (kindAt ctx o i).toNat < 256 → Ends prog ctx t_35aa_c174
      ⟨kindAt ctx o i :: xs.length.toU256 :: d :: pos :: q :: a :: o :: n.toU256 :: i.toU256 :: p :: ret :: s, m⟩ Q) :
    Enter prog ctx 174 ⟨i.toU256 :: q :: o :: n.toU256 :: a :: pos :: p :: ret :: s, m⟩ Q := by
  steps_mem [code 174, hA.fields_enter]
  refine cell_enter hn hi (fun h z => hr h z) ?_
  steps_mem []
  exact kind_enter (fun h z => hr h z) h

/-- **A function gives the string `v`**: it returns the address of `v` in memory, and what was in use
before it stays. -/
def Gives (Q : Res → Prop) (m : Memory) (f : Nat) (s : List U256) (v : List UInt8) : Prop :=
  ∀ M' f' t, Grown m M' f f' → f' ≤ f + 2 ^ 34 → Held M' f' t v → Q (.returned ⟨t.toU256 :: s, M'⟩)

/-- What `_deriveValueMulti` does from here on. -/
abbrev Derives (ctx : CallContext) (Q : Res → Prop) (k : Nat) (len : Nat) (d pos q a o : U256) (n i : Nat) (p ret : U256)
    (s : List U256) (m : Memory) : Prop :=
  Ends prog ctx t_35aa_c174
    ⟨k.toU256 :: len.toU256 :: d :: pos :: q :: a :: o :: n.toU256 :: i.toU256 :: p :: ret :: s, m⟩ Q

/-- **A room's cell or a swap's**: the plan's record. -/
theorem derive_record {k l f p r bal0 bal1 bal2 fits applies f0 recipient units sg sum po py : Nat} {m0 : Memory}
    {rs : Nat → List UInt8} (h1 : 15 ≤ k) (h2 : k < 22)
    (P : Planned m0 m f0 p f r bal0 bal1 bal2 fits applies recipient units sg sum po py rs)
    (h : Gives Q m f s (rs (k - 15))) :
    Derives ctx Q k l d pos q a o n i p.toU256 ret s m := by
  have c1 := P.high
  have c2 := P.grown.free.top
  have hr := P.plan.records
  have r2 := P.records.high
  obtain ⟨t, a1, a2, a3⟩ := P.records.item (k - 15) (by omega)
  have go : ∀ j, j = k - 15 → m.wordAt ((32 * j).toU256 + r.toU256).toNat = t.toU256 := by
    rintro j rfl
    rw [Nat.toU256_add_toU256, toNat_word (by omega), Nat.add_comm]; exact a1
  have fin (b1 l1 b2 l2) : Q (.returned ⟨t.toU256 :: s, (m.extend b1 l1).extend b2 l2⟩) :=
    have g := (P.grown.free.extend (a := b1) (n := l1)).trans P.grown.free
      ((P.grown.free.extend (a := b1) (n := l1)).free.extend (a := b2) (n := l2))
    h _ f t g (by omega) (a2.grown g)
  have num : ∀ k < 22, 15 ≤ k → (~~~Nat.toU256 14 + Nat.toU256 k).gtCheck (Nat.toU256 255) = 0 ∧
      (((~~~Nat.toU256 14 + Nat.toU256 k).and (Nat.toU256 255)).ltCheck (Nat.toU256 7)).eqCheck 0 = 0 ∧
      (Nat.toU256 8160).and ((~~~Nat.toU256 14 + Nat.toU256 k) <<< 5) = (32 * (k - 15)).toU256 := by
    decide +kernel
  obtain ⟨n1, n2, n3⟩ := num k h2 h1
  unfold Derives
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 := by
    omega
  all_goals
    steps_mem []
    rw [ite_eq_left n1, ite_eq_left n2, hr, n3, go _ rfl]
    exact fin ..

/-- **A counter's cell**: one more. -/
theorem derive_counter {k l f : Nat} (hk : k = 6 ∨ (k = 1 ∧ wordOf ctx (a + Nat.toU256 96).toNat = yes False))
    (hf : Free m f) (hf' : f + 2 ^ 34 < 2 ^ 64)
    (hn : n < 2 ^ 64) (hi : i < n) (hr : ¬ Fine ctx o i → ∀ z, Q (.reverted z)) (hcd : ctx.calldata.length < 2 ^ 32)
    (hz : (∀ c, c + 1 < 2 ^ 64 → decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ ≠ some c) → ∀ z, Q (.reverted z))
    (h : ∀ c, c + 1 < 2 ^ 64 → decodeNatCellValue ⟨(valueAt ctx o i).toArray⟩ = some c →
      Gives Q m f s (natCellValue (c + 1)).data.toList) :
    Derives ctx Q k l d pos q a o n i p ret s m := by
  have at_x {q' : St} : Ends prog ctx t_35f7_c74 q' Q ↔ Enter prog ctx 74 q' Q :=
    (Enter.of (show prog[74]? = some t_35f7_c74 from rfl)).symm
  have hq0 : yes False - ((yes False).eqCheck 0).eqCheck 0 = 0 := by decide +kernel
  suffices key : ∀ j1, Enter prog ctx 74 ⟨j1 :: Nat.toU256 0 :: o :: n.toU256 :: i.toU256 :: Nat.toU256 0 :: ret :: s, m⟩ Q by
    unfold Derives
    rcases hk with rfl | ⟨rfl, hq⟩
    · steps_mem [↓at_x]
      exact key _
    · steps_mem [↓at_x, hq, hq0, ite_true]
      exact key _
  intro j1
  steps_mem [code 74]
  refine cell_enter hn hi (fun h z => hr h z) ?_
  steps_mem []
  refine value_enter (fun h z => hr h z) fun hv => ?_
  steps_mem []
  obtain ⟨hv1, hv2⟩ := hv.value_le hcd
  refine copy_enter hf hcd (by omega) hv1 hv2 (fun hc z => hr (fun hfine => hc hfine.inside) z)
    fun m1 p1 g1 hp1 hd1 => ?_
  steps_mem []
  refine decode_enter g1.free hd1 (fun hc z => hz (fun c _ hc' => ?_) z) fun m2 c g2 hc hdec => ?_
  · have := decodeNat_none hc
    rw [valueAt, this] at hc'
    cases hc'
  have hgt : c.toU256.gtCheck (c + 1).toU256 = 0 := by
    refine U256.gtCheck_eq_zero_of_toNat_le ?_
    rw [toNat_word (by omega), toNat_word (by omega)]; omega
  have hx : (c + 1).toU256.toNat = c + 1 := toNat_word (by omega)
  steps_mem []
  rw [ite_eq_left hgt]
  have g3 := g1.trans hf g2
  refine uint_enter g3.free (by omega) (fun hbig z => ?_) fun m3 hsmall g4 hd4 => ?_
  · steps [hz (fun c' hc1 hc2 => by
      rw [valueAt, hdec] at hc2
      cases hc2
      omega) z]
  steps_mem []
  rw [hx] at hsmall hd4
  exact h c hsmall hdec _ _ _ (g3.trans hf g4) (by omega) hd4

/-- **A queued action uses no nonce**: the cell stays. -/
theorem derive_nonce {l f : Nat} (hq : wordOf ctx (a + Nat.toU256 96).toNat = yes True)
    (hf : Free m f) (hf' : f + 2 ^ 34 < 2 ^ 64)
    (hn : n < 2 ^ 64) (hi : i < n) (hr : ¬ Fine ctx o i → ∀ z, Q (.reverted z)) (hcd : ctx.calldata.length < 2 ^ 32)
    (h : Gives Q m f s (valueAt ctx o i)) :
    Derives ctx Q 1 l d pos q a o n i p ret s m := by
  unfold Derives
  have hq0 : yes True - ((yes True).eqCheck 0).eqCheck 0 = 0 := by decide +kernel
  have hq1 : yes True ≠ 0 := by decide +kernel
  steps_mem [hq, hq0, ite_true, code 74, hq1]
  refine cell_enter hn hi (fun h z => hr h z) ?_
  steps_mem []
  refine value_enter (fun h z => hr h z) fun hv => ?_
  steps_mem []
  obtain ⟨hv1, hv2⟩ := hv.value_le hcd
  refine copy_enter hf hcd (by omega) hv1 hv2 (fun hc z => hr (fun hfine => hc hfine.inside) z)
    fun m1 p1 g1 hp1 hd1 => ?_
  steps_mem []
  exact h _ _ _ g1 (by omega) hd1

/-- A part of the bytes in the call data. -/
theorem BytesIn.part (h : BytesIn ctx d xs) {d' : U256} {b l : Nat} (hd : d'.toNat = d.toNat + b)
    (hl : b + l ≤ xs.length) : BytesIn ctx d' ((xs.drop b).take l) := by
  have h1 := h.high
  have e : ((xs.drop b).take l).length = l := by rw [List.length_take, List.length_drop]; omega
  refine ⟨by rw [e]; omega, h.short, fun j hj => ?_⟩
  rw [e] at hj
  rw [hd, Nat.add_assoc, h.bytes _ (by omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, ite_eq_left hj]

/-- Copy bytes of the call data. -/
theorem BytesIn.copy {f : Nat} (h : BytesIn ctx d xs) (hf : Free m f) (hf' : f + 2 ^ 34 < 2 ^ 64)
    (hQ : ∀ M' f', Grown m M' f f' → f' ≤ f + 2 ^ 32 + 64 → Held M' f' f xs → Q (.returned ⟨f.toU256 :: s, M'⟩)) :
    Enter prog ctx 175 ⟨d :: xs.length.toU256 :: ctx.calldata.length.toU256 :: ret :: s, m⟩ Q := by
  have h1 := h.high
  have h2 := h.short
  have e : xs.length.toU256.toNat = xs.length := toNat_word (by omega)
  refine copy_enter hf h2 (by omega) (fun _ => by omega) (by omega) (fun hc => absurd (by omega) hc)
    fun m' p' g hp' hd => ?_
  rw [e, h.slice] at hd
  exact hQ m' p' g hp' hd

/-- **A key's cell**: the key registered. -/
theorem derive_registry {f : Nat} (hA : ActionIn ctx a k d xs signer charge poster pay) (hf : Free m f) (hf' : f + 2 ^ 35 < 2 ^ 64) (hcd : ctx.calldata.length < 2 ^ 32)
    (h : 8 ≤ xs.length → Gives Q m f s (encodeBytesList (xs.drop 8))) (hs : xs.length < 8 → ∀ z, Q (.reverted z)) :
    Derives ctx Q 2 xs.length d pos q a o n i p ret s m := by
  have h1 := hA.fields.high
  have h2 := hA.fields.short
  have e8 : (Nat.toU256 8).gtCheck xs.length.toU256 = 0 ↔ 8 ≤ xs.length := by
    rw [U256.gtCheck_eq_zero_iff, U256.lt_iff_toNat_lt_toNat, toNat_word (by omega), toNat_word (by omega), Nat.not_lt]
  unfold Derives
  steps_mem [e8]
  by_cases h8 : 8 ≤ xs.length
  swap
  · rw [ite_eq_right h8]
    exact hs (by omega) _
  rw [ite_eq_left h8]
  have hp := hA.fields.part (d' := Nat.toU256 8 + d) (b := 8) (l := xs.length - 8)
    (by rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega) (by omega)
  rw [List.take_of_length_le (by rw [List.length_drop])] at hp
  have e : ~~~Nat.toU256 7 + xs.length.toU256 = (xs.drop 8).length.toU256 := by
    refine eq_word ?_
    rw [show ~~~ Nat.toU256 7 = Nat.toU256 (2 ^ 256 - 8) by decide +kernel, U256.toNat_add, toNat_word (by omega),
      toNat_word (by omega), Nat.lowBits_eq, List.length_drop]
    omega
  rw [e]
  refine hp.copy hf (by omega) fun m1 f1 g1 hf1 hd1 => ?_
  steps_mem []
  refine bytesValue_enter g1.free (by omega) hd1 (by rw [List.length_drop]; omega) fun m2 f2 g2 hf2 hd2 => ?_
  rw [List.length_drop] at hf2
  steps_mem []
  exact h h8 _ _ _ (g1.trans hf g2) (by omega) hd2

/-- **A policy's cell**: the policy declared, or nothing. -/
theorem derive_policy {f : Nat} (hA : ActionIn ctx a k d xs signer charge poster pay)
    (hf : Free m f) (hf' : f + 2 ^ 34 < 2 ^ 64) (hcd : ctx.calldata.length < 2 ^ 32)
    (h : Gives Q m f s (if k = 15 then xs else [])) :
    Derives ctx Q 3 xs.length d pos q a o n i p ret s m := by
  unfold Derives
  have h2 := hA.small
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 32) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  steps_mem [hA.kind_enter, kind_word (show k.toU256.toNat < 256 by rwa [toNat_word (by omega)]), hf.ptr,
    word_sub_eq_zero (show k < 2 ^ 256 by omega) (show 15 < 2 ^ 256 by omega), hroom]
  by_cases hk : k = 15
  · rw [ite_eq_left hk] at h ⊢
    refine hA.fields.copy hf (by omega) fun m1 f1 g1 hf1 hd1 => ?_
    steps_mem []
    exact h _ _ _ g1 (by omega) hd1
  rw [ite_eq_right hk] at h ⊢
  have h3 := hf.low
  refine h _ (f + 32) f ⟨⟨?_, by omega, by omega, ?_⟩, by omega, ?_⟩ (by omega)
    ⟨⟨Memory.wordAt_write_self .., fun _ hi => absurd hi (Nat.not_lt_zero _)⟩, by omega, by simp⟩
  · refine Wrote.wordAt ?_
    wrote
  · refine Eq.trans (Same.wordAt (a := 96) (n := 32) ?_ (Nat.le_refl _) (Nat.le_refl _)) hf.zero
    untouched
  · untouched

/-- A deposit's record, from its resource on. -/
theorem consumed_enter {f r x : Nat} (hf : Free m f) (hf' : f + 2 ^ 34 < 2 ^ 64) (hx : x < 2 ^ 256)
    {m1 : Memory} (g1 : Grown m m1 f (f + 64)) (h1 : Held m1 (f + 64) f (natCellValue r).data.toList)
    (h : Gives Q m f s ((natCellValue r).data.toList ++ encodeAmount x)) :
    Enter prog ctx 210 ⟨x.toU256 :: Nat.toU256 18284 :: f.toU256 :: Nat.toU256 8990 :: Nat.toU256 8990 :: ret :: s,
      m1⟩ (Then prog ctx t_476c_c236 (Then prog ctx t_231e_c174 Q)) := by
  have h0 := hf.low
  have hz1 : (natCellValue r).data.toList.length = 9 := by
    simp only [natCellValue, Encodable.encode, cborHeadEncode, List.length_cons, natToBytesLE_length]
  have hz2 : (encodeAmount x).length = 33 := by
    simp [encodeAmount, cborAmountHeadEncode, natToBytesLE_length]
  refine amount_enter g1.free (by omega) fun m2 g2 h2 => ?_
  rw [toNat_word hx] at h2
  steps_mem []
  have g := g1.trans hf g2
  refine strings_enter g.free (by omega) (h1.grown g2) h2 (by omega) (by omega) fun m3 f3 g3 hf3 h3 => ?_
  steps_mem []
  exact h _ _ _ (g.trans hf g3) (by omega) h3

/-- **A deposit's cell**. -/
theorem derive_consumed {f r x : Nat} (hA : ActionIn ctx a k d xs signer charge poster pay)
    (hf : Free m f) (hf' : f + 2 ^ 34 < 2 ^ 64) (hr : r < 2 ^ 64) (hx : x < 2 ^ 256)
    (h13 : k = 13 → Has xs 0 (uint64BE r).data.toList ∧ Has xs 16 (uint256BE x).data.toList)
    (h14 : k ≠ 13 → ∃ y z, Has xs 8 (uint256BE y).data.toList ∧ Has xs 40 (uint256BE z).data.toList ∧
      y + z = x ∧ r = 0)
    (h : Gives Q m f s ((natCellValue r).data.toList ++ encodeAmount x)) :
    Derives ctx Q 4 xs.length d pos q a o n i p ret s m := by
  have h2 := hA.small
  unfold Derives
  steps_mem [hA.kind_enter, kind_word (show k.toU256.toNat < 256 by rwa [toNat_word (by omega)]),
    code 236, kind_byte h2, yes_eq (show 13 < 2 ^ 256 by omega) (show k < 2 ^ 256 by omega), yes_eq_zero]
  by_cases hk : 13 = k
  · obtain ⟨a1, a2⟩ := h13 hk.symm
    steps_mem [hk, not_true_eq_false, field8_0 hA.fields a1 hr, field32_16 hA.fields a2 hx]
    refine uint_enter hf (by omega) (fun hc => absurd hc (by rw [toNat_word (by omega)]; omega)) fun m1 _ g1 h1 => ?_
    rw [toNat_word (by omega)] at h1
    steps_mem []
    exact consumed_enter hf hf' hx g1 h1 h
  · obtain ⟨y, z, a1, a2, rfl, rfl⟩ := h14 (Ne.symm hk)
    steps_mem [hk, not_false_eq_true, field32_8 hA.fields a1 (by omega), field32_40 hA.fields a2 (by omega), sum_enter hx]
    refine uintZero_enter hf (by omega) fun m1 g1 h1 => ?_
    steps_mem []
    exact consumed_enter hf hf' hx g1 h1 h

/-- A string, read. -/
theorem Held.read {f t : Nat} {xs : Bytes} (h : Held m f t xs) : (m.read (t + 32) xs.length).1 = xs :=
  Wrote.read (fun i hi => h.str.2 i hi)

/-- What is written higher does not change what is read. -/
theorem read_below {a b n : Nat} {ys : Bytes} (h : b + n ≤ a) : ((m.write a ys).read b n).1 = (m.read b n).1 := by
  rw [Memory.read_eq_map, Memory.read_eq_map]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  exact Memory.byteAt_write_of_lt (by omega)

/-- **Six strings, joined.** -/
theorem join_enter6 {l f t1 t2 t3 t4 t5 t6 : Nat} {x1 x2 x3 x4 x5 x6 : Bytes} (hf : Free m f)
    (h1 : Held m f t1 x1) (h2 : Held m f t2 x2) (h3 : Held m f t3 x3) (h4 : Held m f t4 x4) (h5 : Held m f t5 x5)
    (h6 : Held m f t6 x6) (hl : x1.length + x2.length + x3.length + x4.length + x5.length + x6.length = l)
    (hf' : f + l + 128 < 2 ^ 64)
    (h : ∀ M' f', Grown m M' f f' → f' ≤ f + l + 64 → Held M' f' f (x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ x6) →
      Q (.returned ⟨f.toU256 :: s, M'⟩)) :
    Ends prog ctx t_3721_c174 ⟨t6.toU256 :: Nat.toU256 32 :: Nat.toU256 32 :: t3.toU256 :: Nat.toU256 32 :: t4.toU256 ::
      Nat.toU256 32 :: t5.toU256 :: Nat.toU256 32 :: t2.toU256 :: Nat.toU256 32 :: t1.toU256 :: Nat.toU256 8990 ::
      Nat.toU256 32 :: ret :: s, m⟩ Q := by
  have a1 := h1.high
  have a2 := h2.high
  have a3 := h3.high
  have a4 := h4.high
  have a5 := h5.high
  have a6 := h6.high
  have a0 := hf.low
  have e1 : (f + x1.length + x2.length + 32 + x3.length + x4.length + x5.length + x6.length).toU256 - f.toU256 =
      (l + 32).toU256 := by
    rw [word_sub (by omega) (by omega)]; congr 1; omega
  have e2 : (l + 32).toU256 + ~~~Nat.toU256 31 = l.toU256 := by
    refine eq_word ?_
    rw [show ~~~ Nat.toU256 31 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel, U256.toNat_add, toNat_word (by omega),
      toNat_word (by omega), Nat.lowBits_eq]
    omega
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := l + 32) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  steps_mem [hf.ptr, h1.str.1, h2.str.1, h3.str.1, h4.str.1, h5.str.1, h6.str.1, wordAt_below, read_below, read_extend,
    h1.read, h2.read, h3.read, h4.read, h5.read, h6.read, e1, e2, hroom]
  have hl' : (x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ x6).length = l := by simp only [List.length_append]; exact hl
  refine h _ (f + (l + 32 + 31) / 32 * 32) ⟨⟨Memory.wordAt_write_self .., by omega, by omega, ?_⟩, by omega, ?_⟩ (by omega)
    ⟨⟨?_, ?_⟩, by omega, by omega⟩
  · refine Eq.trans (Same.wordAt (a := 96) (n := 32) ?_ (Nat.le_refl _) (Nat.le_refl _)) hf.zero
    untouched
  · untouched
  · rw [hl']
    refine Wrote.wordAt ?_
    wrote
  · have at_ {N : Memory} {b b' : Nat} {xs : Bytes} (h : Wrote N b xs) (e : b' = b) : Wrote N b' xs := e ▸ h
    refine Wrote.append (Wrote.append (Wrote.append (Wrote.append (Wrote.append ?_ ?_) ?_) ?_) ?_) ?_
    · wrote
    · refine at_ (b := f + x1.length + 32) ?_ (by omega)
      wrote
    · refine at_ (b := f + x1.length + x2.length + 32) ?_ (by simp only [List.length_append]; omega)
      wrote
    · refine at_ (b := f + x1.length + x2.length + 32 + x3.length) ?_ (by simp only [List.length_append]; omega)
      wrote
    · refine at_ (b := f + x1.length + x2.length + 32 + x3.length + x4.length) ?_
        (by simp only [List.length_append]; omega)
      wrote
    · refine at_ (b := f + x1.length + x2.length + 32 + x3.length + x4.length + x5.length) ?_
        (by simp only [List.length_append]; omega)
      wrote

/-- A withdrawal's record. -/
def pendingBytes (r : Nat) (adr : Bytes) (x y pos id : Nat) : Bytes :=
  (natCellValue r).data.toList ++ encodeBytesList adr ++ encodeAmount x ++ encodeAmount y ++
    (natCellValue pos).data.toList ++ (natCellValue id).data.toList

/-- A short string of the call data, copied. -/
theorem addressAt {f a k l : Nat} {ys : Bytes} {N : Memory} (hf : Free m f) (hf' : f + 128 < 2 ^ 64) (hy : ys.length = 20)
    (hN : N = (((((m.extend a k).write 64 (f + 64).toU256.toBytes).write f l.toU256.toBytes).write (f + 32) ys).write
      (f + 52) (Nat.toU256 0).toBytes)) (hl : l = 20) : Grown m N f (f + 64) ∧ Held N (f + 64) f ys := by
  subst hN hl
  have h3 := hf.low
  refine ⟨⟨⟨?_, by omega, by omega, ?_⟩, by omega, ?_⟩, ⟨?_, ?_⟩, by omega, by omega⟩
  · refine Wrote.wordAt ?_
    wrote
  · refine Eq.trans (Same.wordAt (a := 96) (n := 32) ?_ (Nat.le_refl _) (Nat.le_refl _)) hf.zero
    untouched
  · untouched
  · rw [hy]
    refine Wrote.wordAt ?_
    wrote
  · refine Wrote.keep .put (.inl ?_)
    omega

/-- **A withdrawal's cell**. -/
theorem derive_pending {f r x y ps id : Nat} (hA : ActionIn ctx a k d xs signer charge poster pay)
    (hf : Free m f) (hf' : f + 2 ^ 35 < 2 ^ 64) (hrs : r < 2 ^ 64) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256)
    (hn : n < 2 ^ 64) (hi : i < n) (hr : ¬ Fine ctx o i → ∀ z, Q (.reverted z))
    (hid : wordOf ctx (cellAt ctx o i + Nat.toU256 32).toNat = id.toU256)
    (hpz : ¬ (ps < 2 ^ 64 ∧ id < 2 ^ 64) → ∀ z, Q (.reverted z)) (hps' : ps < 2 ^ 256) (hid' : id < 2 ^ 256)
    (hl : 100 ≤ xs.length) (h1 : Has xs 0 (uint64BE r).data.toList) (h2 : Has xs 16 (uint256BE x).data.toList)
    (h3 : Has xs 68 (uint256BE y).data.toList)
    (h : Gives Q m f s (pendingBytes r ((xs.drop 48).take 20) x y ps id)) :
    Derives ctx Q 5 xs.length d ps.toU256 q a o n i p ret s m := by
  have b1 := hA.fields.high
  have b2 := hA.fields.short
  have gt {l : Nat} (h : l ≤ 100) : l.toU256.gtCheck xs.length.toU256 = 0 :=
    U256.gtCheck_eq_zero_of_toNat_le (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  have hroom {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    room_enter (ctx := ctx) (m := M) (n := 64) (ret := r) (s := s') (Q := Q') (p := f) (by omega)
  unfold Derives
  steps_mem [field8_0 hA.fields h1 hrs, gt (show 68 ≤ 100 by omega), gt (show 100 ≤ 100 by omega),
     field32_16 hA.fields h2 hx]
  refine cell_enter hn hi (fun h z => hr h z) ?_
  have b3 := word_field hA.fields h3 hy
  unfold wordOf at hid b3
  have b4 : (d + Nat.toU256 68).toNat = d.toNat + 68 := by
    rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega
  have b5 : (Nat.toU256 48 + d).toNat = d.toNat + 48 := by
    rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega
  have b6 : ctx.calldata.length.toU256.ltCheck (d + Nat.toU256 68) = 0 :=
    U256.ltCheck_eq_zero_of_toNat_le (by rw [b4, toNat_word (by omega)]; omega)
  steps_mem [hf.ptr, hid, b4, b3, sizeOf_enter, hroom, b5, b6]
  have b7 := (hA.fields.part b5 (show 48 + 20 ≤ xs.length by omega)).slice
  have b8 : ((xs.drop 48).take 20).length = 20 := by rw [List.length_take, List.length_drop]; omega
  rw [b8] at b7
  rw [show d + Nat.toU256 48 = Nat.toU256 48 + d from U256.add_comm .., b7]
  generalize hN : Memory.write _ (f + 52) _ = N
  obtain ⟨g0, a0⟩ := addressAt hf (by omega) b8 hN.symm rfl
  refine uint_enter g0.free (by omega) (fun hc => absurd hc (by rw [toNat_word (by omega)]; omega)) fun m1 _ g1 a1 => ?_
  rw [toNat_word (by omega)] at a1
  steps_mem []
  refine bytesValue_enter g1.free (by omega) (a0.grown g1) (by omega) fun m2 f2 g2 hf2 a2 => ?_
  rw [b8] at hf2
  steps_mem []
  refine amount_enter g2.free (by omega) fun m3 g3 a3 => ?_
  steps_mem []
  refine amount_enter g3.free (by omega) fun m4 g4 a4 => ?_
  steps_mem []
  refine uint_enter g4.free (by omega) (fun hc => ?_) fun m5 hps g5 a5 => ?_
  · intro z
    steps_mem [hpz (fun h => by rw [toNat_word hps'] at hc; omega)]
  rw [toNat_word hps'] at hps a5
  steps_mem []
  refine uint_enter g5.free (by omega) (fun hc => ?_) fun m6 hid2 g6 a6 => ?_
  · intro z
    steps_mem [hpz (fun h => by rw [toNat_word hid'] at hc; omega)]
  rw [toNat_word hid'] at a6
  rw [toNat_word hx] at a3
  rw [toNat_word hy] at a4
  have k0 := hf.low
  have k1 {z : Nat} : (natCellValue z).data.toList.length = 9 := by
    simp only [natCellValue, Encodable.encode, cborHeadEncode, List.length_cons, natToBytesLE_length]
  have k2 {z : Nat} : (encodeAmount z).length = 33 := by
    simp [encodeAmount, cborAmountHeadEncode, natToBytesLE_length]
  have w5 := (g4.trans g3.free g5).trans g3.free g6
  have w3 := g3.trans g2.free w5
  have w2 := g2.trans g1.free w3
  change Ends prog ctx t_3721_c174 _ Q
  refine join_enter6 (l := 122) g6.free (a1.grown w2) (a2.grown w3) (a3.grown w5) (a4.grown (g5.trans g4.free g6))
    (a5.grown g6) a6 ?_ (by omega) fun m7 f7 g7 hf7 a7 => ?_
  · simp only [k1, k2, encodeBytesList_length, b8]
  exact h _ _ _ ((g0.trans hf (g1.trans g0.free w2)).trans hf g7) (by omega) a7

/-- A budget after the step: what it buys, the poster's pay and the charge move only when the signer can pay. -/
def movedBudget (c t tg recipient units signer charge poster pay : Nat) : Nat :=
  if charge ≤ c + (if recipient = signer then units else 0) then
    t + (if tg = recipient then units else 0) + (if tg = poster then pay else 0) - (if tg = signer then charge else 0)
  else t

section Moves

/-- Reading grows memory, and moves nothing. -/
local macro "only_read" : tactic => `(tactic|
  (iterate 6 (try with_reducible refine Grown.extend ?_)
   exact ⟨‹Free _ _›, Nat.le_refl _, Same.refl⟩))

variable {f b v t tg recipient units charge : Nat}

set_option hygiene false in
/-- What the charge leaves of a budget. -/
local macro "charged" : tactic => `(tactic|
  (have hq : signer.toU256.eqCheck tg.toU256 = 0 ↔ ¬ signer = tg := by
     rw [yes_eq (by omega) (by omega), yes_eq_zero]
   by_cases e3 : signer = tg
   · rw [ite_eq_left e3.symm] at h
     replace hq := iff_false_intro (fun h => hq.1 h e3)
     steps_mem [hm.signer, show 96 + b = b + 96 by omega, hm.charge, low64 b3, hq, code 237, code 238, ite_false,
       less_enter (hle e3.symm) (show v < 2 ^ 256 by omega)]
     refine h _ ?_
     only_read
   · rw [ite_eq_right (Ne.symm e3), Nat.sub_zero] at h
     replace hq := iff_true_intro (hq.2 e3)
     steps_mem [hm.signer, low64 b3, hq, code 237, ite_true]
     refine h _ ?_
     only_read))

/-- The charge is taken, if the budget is the signer's. -/
theorem charged_enter {M : Memory} (hf : Free M f)
    (hm : MovesAt M b recipient units signer charge poster pay) (hb : b + 192 < 2 ^ 64) (hv : v < 2 ^ 256)
    (b3 : signer < 2 ^ 64) (b7 : tg < 2 ^ 64) (hle : tg = signer → charge ≤ v)
    (h : ∀ M', Grown M M' f f → Enter prog ctx 208 ⟨(v - if tg = signer then charge else 0).toU256 :: ret :: s, M'⟩ Q) :
    Enter prog ctx 239 ⟨tg.toU256 :: b.toU256 :: v.toU256 :: ret :: s, M⟩ Q := by
  steps_mem [code 239]
  charged

/-- The same inside `_deriveValueMulti`. -/
theorem charged_ends {M : Memory} (hf : Free M f)
    (hm : MovesAt M b recipient units signer charge poster pay) (hb : b + 192 < 2 ^ 64) (hv : v < 2 ^ 256)
    (b3 : signer < 2 ^ 64) (b7 : tg < 2 ^ 64) (hle : tg = signer → charge ≤ v)
    (h : ∀ M', Grown M M' f f → Enter prog ctx 208 ⟨(v - if tg = signer then charge else 0).toU256 :: ret :: s, M'⟩
      (Then prog ctx t_231e_c174 Q)) :
    Ends prog ctx t_38c1_c174 ⟨tg.toU256 :: b.toU256 :: v.toU256 :: ret :: s, M⟩ Q := by
  steps_mem []
  charged

/-- Budget moves stay. -/
theorem MovesAt.same {M M' : Memory} (hm : MovesAt M b recipient units signer charge poster pay) (hb : 96 ≤ b)
    (hbf : b + 192 ≤ f) (hs : Same M M' 96 (f - 96)) : MovesAt M' b recipient units signer charge poster pay := by
  have w {i : Nat} {x : U256} (h : M.wordAt (b + i) = x) (hi : i + 32 ≤ 192) : M'.wordAt (b + i) = x :=
    (hs.wordAt (by omega) (by omega)).trans h
  exact ⟨w (i := 0) hm.recipient (by omega), w hm.units (by omega), w hm.signer (by omega), w hm.charge (by omega),
    w hm.poster (by omega), w hm.pay (by omega)⟩

set_option hygiene false in
/-- What the poster's pay adds. -/
local macro "paid" : tactic => `(tactic|
  (have hq : tg.toU256.eqCheck poster.toU256 = 0 ↔ ¬ tg = poster := by
     rw [yes_eq (by omega) (by omega), yes_eq_zero]
   by_cases e2 : tg = poster
   · rw [ite_eq_left e2] at h hle
     replace hq := iff_false_intro (fun h => hq.1 h e2)
     steps_mem [hm.poster, hm.pay, low64 b5, hq, ite_false,
       sum_enter (show v + pay < 2 ^ 256 by omega)]
     refine (fun (g : Grown M _ f f) => charged_enter g.free (hm.same hb' hb g.same) (by omega) (by omega) b3 b7 hle
       fun M' g' => h M' (g.trans hf g')) ?_
     only_read
   · rw [ite_eq_right e2, Nat.add_zero] at h hle
     replace hq := iff_true_intro (hq.2 e2)
     steps_mem [hm.poster, low64 b5, hq, ite_true]
     charged))

/-- The poster is paid, if the budget is the poster's, and the charge taken. -/
theorem paid_enter {M : Memory} (hf : Free M f)
    (hm : MovesAt M b recipient units signer charge poster pay) (hb' : 96 ≤ b) (hb : b + 192 ≤ f)
    (hv : v < 2 ^ 65) (b3 : signer < 2 ^ 64) (b5 : poster < 2 ^ 64) (b6 : pay < 2 ^ 64) (b7 : tg < 2 ^ 64)
    (hle : tg = signer → charge ≤ v + if tg = poster then pay else 0)
    (h : ∀ M', Grown M M' f f → Enter prog ctx 208
      ⟨(v + (if tg = poster then pay else 0) - if tg = signer then charge else 0).toU256 :: ret :: s, M'⟩
      Q) :
    Enter prog ctx 240 ⟨tg.toU256 :: b.toU256 :: v.toU256 :: ret :: s, M⟩ Q := by
  have ht := hf.top
  steps_mem [code 240]
  paid

/-- The same inside `_deriveValueMulti`. -/
theorem paid_ends {M : Memory} (hf : Free M f)
    (hm : MovesAt M b recipient units signer charge poster pay) (hb' : 96 ≤ b) (hb : b + 192 ≤ f)
    (hv : v < 2 ^ 65) (b3 : signer < 2 ^ 64) (b5 : poster < 2 ^ 64) (b6 : pay < 2 ^ 64) (b7 : tg < 2 ^ 64)
    (hle : tg = signer → charge ≤ v + if tg = poster then pay else 0)
    (h : ∀ M', Grown M M' f f → Enter prog ctx 208
      ⟨(v + (if tg = poster then pay else 0) - if tg = signer then charge else 0).toU256 :: ret :: s, M'⟩
      (Then prog ctx t_231e_c174 Q)) :
    Ends prog ctx t_38ac_c174 ⟨tg.toU256 :: b.toU256 :: v.toU256 :: ret :: s, M⟩ Q := by
  have ht := hf.top
  steps_mem []
  paid

/-- The moves of a budget, made. -/
theorem moved_ends {M : Memory} (hf : Free M f)
    (hm : MovesAt M b recipient units signer charge poster pay) (hb' : 96 ≤ b) (hb : b + 192 ≤ f)
    (hv : v < 2 ^ 64) (b1 : recipient < 2 ^ 64) (b2 : units < 2 ^ 64) (b3 : signer < 2 ^ 64) (b5 : poster < 2 ^ 64)
    (b6 : pay < 2 ^ 64) (b7 : tg < 2 ^ 64)
    (hle : tg = signer → charge ≤ v + (if tg = recipient then units else 0) + if tg = poster then pay else 0)
    (h : ∀ M', Grown M M' f f → Enter prog ctx 208
      ⟨(v + (if tg = recipient then units else 0) + (if tg = poster then pay else 0) -
        if tg = signer then charge else 0).toU256 :: ret :: s, M'⟩ (Then prog ctx t_231e_c174 Q)) :
    Ends prog ctx t_389a_c174 ⟨tg.toU256 :: b.toU256 :: v.toU256 :: ret :: s, M⟩ Q := by
  have ht := hf.top
  have hq : tg.toU256.eqCheck recipient.toU256 = 0 ↔ ¬ tg = recipient := by
    rw [yes_eq (by omega) (by omega), yes_eq_zero]
  by_cases e1 : tg = recipient
  · rw [ite_eq_left e1] at h hle
    replace hq := iff_false_intro (fun h => hq.1 h e1)
    steps_mem [hm.recipient, hm.units, low64 b1, hq, ite_false, sum_enter (show v + units < 2 ^ 256 by omega)]
    have g := (hf.extend (a := b) (n := 32)).extend (a := b + 32) (n := 32)
    exact paid_enter g.free (hm.same hb' hb g.same) hb' hb (by omega) b3 b5 b6 b7 hle fun M' g' => h M' (g.trans hf g')
  · rw [ite_eq_right e1, Nat.add_zero] at h hle
    replace hq := iff_true_intro (hq.2 e1)
    steps_mem [hm.recipient, low64 b1, hq, ite_true]
    paid

end Moves

/-- **A budget's cell**. -/
theorem derive_budget {l f p r bal0 bal1 bal2 fits applies f0 recipient units sg sum po py tg : Nat} {m0 : Memory}
    {rs : Nat → List UInt8} (hA : ActionIn ctx a k d xs signer charge poster pay)
    (P : Planned m0 m f0 p f r bal0 bal1 bal2 fits applies recipient units signer sum po py rs)
    (hf0 : Free m0 f0) (hu : units < 2 ^ 64) (hre : recipient < 2 ^ 64) (hsum : sum < 2 ^ 256)
    (hf' : f + 2 ^ 35 < 2 ^ 64) (hn : n < 2 ^ 20) (hi : i < n) (hcd : ctx.calldata.length < 2 ^ 32)
    (hr : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z))
    (htg : wordOf ctx (cellAt ctx o i + Nat.toU256 32).toNat = tg.toU256) (ht : tg < 2 ^ 64)
    (hpo : po < 2 ^ 64) (hpy : py < 2 ^ 64) (hfi : First ctx o n (Nat.toU256 13) tg.toU256 0 i)
    (hs : (∀ c, ¬ BudgetHeld ctx o n signer c) → ∀ z, Q (.reverted z))
    (hz : (∀ t, ¬ BudgetHeld ctx o n tg t) → ∀ z, Q (.reverted z))
    (hsm : ∀ c t, BudgetHeld ctx o n signer c → BudgetHeld ctx o n tg t →
      movedBudget c t tg recipient units signer sum po py < 2 ^ 64)
    (h : ∀ c t, BudgetHeld ctx o n signer c → BudgetHeld ctx o n tg t →
      Gives Q m f s (natCellValue (movedBudget c t tg recipient units signer sum po py)).data.toList) :
    Derives ctx Q 13 l d pos q a o n i p.toU256 ret s m := by
  have c1 := P.high
  have c2 := P.grown.free.top
  unfold Derives
  have b1 := hA.signer_lt
  have b2 : f + 2 ^ 32 + 128 < 2 ^ 64 := by omega
  have hf := P.grown.free
  unfold wordOf at htg
  have hfine : (¬ Fine ctx o i) → ∀ z, Q (.reverted z) := fun h => hr fun h' => h (h' i hi)
  steps_mem [P.plan.budget, hA.signer_enter, low64 b1]
  refine opened_enter (by omega) (fun h z => ?_) (fun h z => ?_) fun j hj hd => ?_
  · steps [hr h z]
  · steps [hs (fun c ⟨j, hj, _⟩ => h j hj.1 hj.2.1) z]
  obtain ⟨hl1, hl2⟩ := hd.value_le hcd
  steps_mem []
  refine cell_enter (by omega) hi (fun h z => hfine h z) ?_
  steps_mem []
  refine value_enter (fun h z => hfine h z) fun hv => ?_
  obtain ⟨hv1, hv2⟩ := hv.value_le hcd
  steps_mem [P.plan.budget]
  refine cell_enter (by omega) hi (fun h z => hfine h z) ?_
  steps_mem [htg, low64 ht, low64' ht]
  have g0 := hf.extend (a := p + 96) (n := 32)
  refine copy_enter (p := f) g0.free hcd b2 hl1 hl2 (fun hc z => ?_) fun m1 f1 g1 hf1 hd1 => ?_
  · steps [hr (fun hfine => hc (hfine j hj.1).inside) z]
  replace hd1 : Held m1 f1 f (valueAt ctx o j) := hd1
  steps_mem []
  refine copy_enter (p := f1) g1.free hcd (by omega) hv1 hv2 (fun hc z => ?_) fun m2 f2 g2 hf2 hd2 => ?_
  · steps [hfine (fun hfine => hc hfine.inside) z]
  steps_mem []
  have G2 := ((P.grow hf0 g0).grow hf0 g1).grow hf0 g2
  refine decode_enter g2.free hd2 (fun hc z => ?_) fun m3 t g3 ht3 hdt => ?_
  · steps [hz (fun t ⟨j', hj', hv'⟩ => by exact absurd ((first_same hj' hfi ▸ hv').symm.trans (decodeNat_none hc)) nofun) z]
  steps_mem []
  have G3 := G2.grow hf0 g3
  have l0 : 128 ≤ p + 640 := by omega
  have l1 : p + 640 + 192 ≤ f2 := G3.high
  refine canPay_enter g3.free ((hd1.grown g2).grown g3) G3.moves l0 l1 hre hu b1 hsum
    (fun hc z => ?_) fun m4 c g4 hc hdc => ?_
  · steps [hs (fun c ⟨j', hj', hv'⟩ => by exact absurd ((first_same hj' hj ▸ hv').symm.trans (decodeNat_none hc)) nofun) z]
  have G4 := G3.grow hf0 g4
  have hcs : BudgetHeld ctx o n signer c := ⟨j, hj, hdc⟩
  have htt : BudgetHeld ctx o n tg t := ⟨i, hfi, hdt⟩
  have hsm' := hsm c t hcs htt
  have h' := h c t hcs htt
  have G5 : Grown m m4 f f2 := ((g0.trans hf g1).trans hf (g2.trans g1.free g3)).trans hf (g4.trans g3.free (Grown.refl g4.free))
  rw [then_returned]
  have last {M : Memory} (g : Grown m4 M f2 f2) : Enter prog ctx 208
      ⟨(movedBudget c t tg recipient units signer sum po py).toU256 :: Nat.toU256 8990 :: ret :: s, M⟩
      (Then prog ctx t_231e_c174 Q) := by
    refine uint_enter g.free (by omega) (fun hc => absurd hc (by rw [toNat_word (by omega)]; omega))
      fun m5 _ g5 h5 => ?_
    rw [toNat_word (by omega)] at h5
    steps_mem []
    exact h' _ _ _ ((G5.trans hf g).trans hf g5) (by omega) h5
  unfold t_388e_c174
  rw [ends_dest, ends_push, ends_branch]
  by_cases hC : sum ≤ c + if recipient = signer then units else 0
  · rw [ite_eq_right (mt yes_eq_zero.1 (not_not.2 hC))]
    rw [movedBudget, ite_eq_left hC] at last
    refine moved_ends g4.free G4.moves (by omega) l1 (by omega) hre hu b1 hpo hpy ht (fun e => ?_) fun M g => last g
    subst e
    obtain rfl : c = t := by
      have := hdc.symm.trans ((congrArg (fun j => decodeNatCellValue ⟨(valueAt ctx o j).toArray⟩) (first_same hj hfi)).trans hdt)
      exact Option.some.inj this
    simp only [eq_comm (a := tg) (b := recipient)]
    omega
  · rw [ite_eq_left (yes_eq_zero.2 hC)]
    rw [movedBudget, ite_eq_right hC] at last
    steps_mem []
    exact last (Grown.refl g4.free)

/-- One place of the plan's balances. -/
theorem balance_round {M : Memory} {f b qc j v : Nat} {cells : List Raw} {x y : U256} (hc : ListAt M f qc cells)
    (hcl : cells.length < 2 ^ 20) (hb : M.wordAt (b + 32 * j) = v.toU256) (hb' : b + 96 ≤ f) (hj : j < 3)
    (hx : keyAAt ctx o i = x) (hy : keyBAt ctx o i = y) (hn : n < 2 ^ 20) (hi : i < n) (hfine : ¬ Fine ctx o i → ∀ z, Q (.reverted z))
    (hj' : j + 1 < cells.length) (hv : v < 2 ^ 256) (hf' : f + 160 < 2 ^ 64) (hqc : qc < 2 ^ 64)
    (h : cells[j + 1] = (Nat.toU256 0, x, y) → ∀ M', Grown M M' f (f + 96) → Held M' (f + 96) f (encodeAmount v) →
      Q (.returned ⟨f.toU256 :: s, M'⟩))
    (hno : cells[j + 1] ≠ (Nat.toU256 0, x, y) → ∀ M', Grown M M' f f → Enter prog ctx 209 ⟨(j + 1).toU256 :: o ::
      n.toU256 :: Nat.toU256 0 :: qc.toU256 :: b.toU256 :: i.toU256 :: ret :: s, M'⟩ Q) :
    Enter prog ctx 75 ⟨yes True :: Nat.toU256 1 :: j.toU256 :: o :: n.toU256 :: Nat.toU256 0 :: qc.toU256 ::
      b.toU256 :: i.toU256 :: ret :: s, M⟩ Q := by
  have hf := hc.free
  have h0 := hf.low
  obtain ⟨c, a1, a2, a3, a4, a5, a6, a7, a8, a9, enter⟩ := hc.item hj'
  have hsm := hc.small _ (List.getElem_mem hj')
  revert a7 a8 a9 hsm h hno
  generalize cells[j + 1] = w
  obtain ⟨k1, x1, y1⟩ := w
  intro h hno a7 a8 a9 hsm
  replace hsm : k1.toNat < 256 := hsm
  replace a7 : M.wordAt c = k1 := a7
  replace a8 : M.wordAt (c + 32) = x1 := a8
  replace a9 : M.wordAt (c + 64) = y1 := a9
  have byte : k1.and (Nat.toU256 255) = k1 := kind_word hsm
  have y0 : ¬ yes True = 0 := by decide +kernel
  unfold keyAAt at hx
  unfold keyBAt at hy
  have gt : j.toU256.gtCheck (j + 1).toU256 = 0 :=
    U256.gtCheck_eq_zero_of_toNat_le (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  have eq {u v : U256} : u.eqCheck v = 0 ↔ ¬ u = v := U256.eqCheck_eq_zero_iff
  steps_mem [code 75, gt, y0, show (yes True).eqCheck 0 = 0 by decide +kernel, ite_true, ite_false]
  refine (enter fun _ => rfl).2 ?_
  have grow : Grown M (M.extend qc 32) f f := hf.extend
  -- Another cell: the next one.
  have other (hne : (k1, x1, y1) ≠ (Nat.toU256 0, x, y)) {M' : Memory} (g : Grown M M' f f) : Enter prog ctx 155
      ⟨j.toU256 :: Nat.toU256 14790 :: o :: n.toU256 :: Nat.toU256 0 :: qc.toU256 :: b.toU256 :: i.toU256 :: ret :: s, M'⟩
      (Then prog ctx t_39c6_c77 Q) := by
    rw [next_enter (by omega)]
    obtain ⟨K, hK⟩ : ∃ K : St → Prop, ∀ q, Enter prog ctx 209 q Q ↔ K q := ⟨_, fun _ => Iff.rfl⟩
    steps_mem [hK]
    exact (hK _).1 (hno hne M' g)
  steps_mem [a2, a3, a4, a7, byte, eq]
  by_cases e1 : k1 = Nat.toU256 0
  swap
  · simp only [e1, not_false_eq_true, ite_true]
    refine other (fun h => e1 (congrArg Prod.fst h)) ?_
    exact hf.extend.extend.extend
  simp only [e1, not_true_eq_false, ite_false]
  refine cell_enter (by omega) hi (fun h z => hfine h z) ?_
  steps_mem [a8, hx, eq, code 76]
  by_cases e2 : x = x1
  swap
  · simp only [e2, not_false_eq_true, ite_true]
    refine other (fun h => e2 (congrArg (fun w => w.2.1) h).symm) ?_
    exact hf.extend.extend.extend.extend
  simp only [e2, not_true_eq_false, ite_false]
  refine cell_enter (by omega) hi (fun h z => hfine h z) ?_
  steps_mem [a9, hy, eq, code 77]
  by_cases e3 : y = y1
  swap
  · simp only [e3, not_false_eq_true, ite_true]
    refine other (fun h => e3 (congrArg (fun w => w.2.2) h).symm) ?_
    exact hf.extend.extend.extend.extend.extend
  simp only [e3, not_true_eq_false, ite_false]
  have sh : (j.toU256 <<< 5 + b.toU256).toNat = b + 32 * j := by
    rw [(show ∀ j : Nat, j < 3 → Nat.toU256 j <<< 5 = Nat.toU256 (32 * j) by decide +kernel) j hj, Nat.toU256_add_toU256, toNat_word (by omega),
      Nat.add_comm]
  rw [sh, hb]
  have g := (((((hf.extend (a := qc) (n := 32)).extend (a := qc + 32 + 32 * (j + 1)) (n := 32)).extend (a := c)
    (n := 32)).extend (a := c + 32) (n := 32)).extend (a := c + 64) (n := 32)).extend (a := b + 32 * j) (n := 32)
  refine amount_enter g.free (by omega) fun M' g' h' => ?_
  rw [toNat_word hv] at h'
  steps_mem []
  exact h (by rw [e1, e2, e3]) M' (g.trans hf g') h'

/-- **The balances of the plan**, tried one after the other. -/
theorem balance_loop {f b qc : Nat} {v : Nat → Nat} {cells : List Raw} {x y : U256} (hf : Free m f) (hcl : cells.length < 2 ^ 20)
    (hb' : b + 96 ≤ f) (hb0 : 96 ≤ b) (hx : keyAAt ctx o i = x) (hy : keyBAt ctx o i = y) (hn : n < 2 ^ 20) (hi : i < n)
    (hfine : ¬ Fine ctx o i → ∀ z, Q (.reverted z)) (hv : ∀ j < 3, v j < 2 ^ 256) (hf' : f + 160 < 2 ^ 64) (hqc : qc < 2 ^ 64)
    (h : ∀ j < 3, ∀ hj : j + 1 < cells.length, cells[j + 1] = (Nat.toU256 0, x, y) →
      ∀ M', Grown m M' f (f + 96) → Held M' (f + 96) f (encodeAmount (v j)) → Q (.returned ⟨f.toU256 :: s, M'⟩))
    (hz : (∀ j < 3, ∀ hj : j + 1 < cells.length, cells[j + 1] ≠ (Nat.toU256 0, x, y)) → ∀ z, Q (.reverted z)) :
    ∀ k j M, k + j = 3 → Grown m M f f → ListAt M f qc cells → (∀ t < 3, M.wordAt (b + 32 * t) = (v t).toU256) →
      (∀ t < j, ∀ hj : t + 1 < cells.length, cells[t + 1] ≠ (Nat.toU256 0, x, y)) →
      Enter prog ctx 209 ⟨j.toU256 :: o :: n.toU256 :: Nat.toU256 0 :: qc.toU256 :: b.toU256 :: i.toU256 :: ret :: s, M⟩ Q := by
  intro k
  induction k with
  | zero =>
    intro j M hj g hc hb hne
    obtain rfl : j = 3 := by omega
    steps_mem [code 209, code 75, hz hne]
  | succ k ih =>
    intro j M hj g hc hb hne
    have w := hc.array.len
    rw [List.length_map] at w
    have hq : qc.toU256.toNat = qc := toNat_word (by omega)
    have gt : j.toU256.gtCheck (j + 1).toU256 = 0 :=
      U256.gtCheck_eq_zero_of_toNat_le (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
    have more : cells.length.toU256.gtCheck (j + 1).toU256 = yes (j + 1 < cells.length) := yes_gt (by omega) (by omega)
    have one : Nat.toU256 1 ≠ 0 := by decide +kernel
    have g1 := g.free.extend (a := qc) (n := 32)
    steps_mem [code 209, hq, w, show j < 3 by omega, ite_true, gt, one, ite_false, more]
    by_cases hl : j + 1 < cells.length
    · rw [show yes (j + 1 < cells.length) = yes True by simp only [yes, hl]]
      refine balance_round (hc.grown g1) hcl (v := v j) ?_ hb' (by omega) hx hy hn hi hfine hl (hv j (by omega)) hf' hqc
        (fun e M' g' hd => h j (by omega) hl e _ (g.trans hf (g1.trans g.free g')) hd)
        fun e M' g' => ?_
      · rw [wordAt_extend]; exact hb j (by omega)
      · have g2 := g1.trans g.free g'
        exact ih (j + 1) M' (by omega) (g.trans hf g2) (hc.grown g2)
          (fun t ht => (g2.same.wordAt (by omega) (by omega)).trans (hb t ht)) fun t ht hl' => by
            rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
            · exact hne t ht hl'
            · exact e
    · steps_mem [code 75, hl, yes_eq_zero, not_false_eq_true]
      refine hz (fun t ht hl' => ?_) _
      exact hne t (by omega) hl'

/-- Room for three words. -/
theorem three_enter {f : Nat} {ret : U256} (hf : f + 96 < 2 ^ 64) :
    Enter prog ctx 118 ⟨f.toU256 :: ret :: s, m⟩ Q ↔ Q (.returned ⟨s, m.write 64 (f + 96).toU256.toBytes⟩) := by
  have e1 : (f + 96).toU256.gtCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = 0 := by
    rw [gt_mask64, toNat_word (by omega)]; exact hf
  have e2 : (f + 96).toU256.ltCheck f.toU256 = 0 :=
    U256.ltCheck_eq_zero_of_toNat_le (by rw [toNat_word (by omega), toNat_word (by omega)]; omega)
  steps_mem [code 118, e1, e2, show (0 : U256).or 0 = 0 by decide +kernel, ite_true]

/-- Three words, written. -/
theorem threeAt {f a b c d k l i j : Nat} {u v w : U256} {N : Memory} (hf : Free m f) (hf' : f + 96 < 2 ^ 64)
    (hN : N = (((((((m.extend a k).write 64 (f + 96).toU256.toBytes).extend b l).write f u.toBytes).extend c i).write
      (f + 32) v.toBytes).extend d j).write (f + 64) w.toBytes) :
    Grown m N f (f + 96) ∧ N.wordAt f = u ∧ N.wordAt (f + 32) = v ∧ N.wordAt (f + 64) = w := by
  have h0 := hf.low
  subst hN
  refine ⟨⟨⟨?_, by omega, by omega, ?_⟩, by omega, ?_⟩, ?_, ?_, ?_⟩
  · simp (disch := omega) only [wordAt_other, wordAt_same, wordAt_extend]
  · simp (disch := omega) only [wordAt_other, wordAt_extend]; exact hf.zero
  · untouched
  · simp (disch := omega) only [wordAt_other, wordAt_same, wordAt_extend]
  · simp (disch := omega) only [wordAt_other, wordAt_same, wordAt_extend]
  · simp (disch := omega) only [wordAt_same]

/-- **A balance's cell**. -/
theorem derive_balance {l f p qc r bal0 bal1 bal2 fits applies f0 recipient units sg sum po py : Nat} {m0 : Memory}
    {rs : Nat → List UInt8} {cells : List Raw} {x y : U256}
    (P : Planned m0 m f0 p f r bal0 bal1 bal2 fits applies recipient units sg sum po py rs)
    (hc : ListAt m f qc cells) (hcl : cells.length < 2 ^ 20) (hz : kindAt ctx o i = 0) (hx : keyAAt ctx o i = x) (hy : keyBAt ctx o i = y)
    (hf0 : Free m0 f0) (hf' : f + 2 ^ 34 < 2 ^ 64) (hn : n < 2 ^ 20) (hi : i < n)
    (hfine : ¬ Fine ctx o i → ∀ z, Q (.reverted z)) (hv0 : bal0 < 2 ^ 256) (hv1 : bal1 < 2 ^ 256) (hv2 : bal2 < 2 ^ 256)
    (h : ∀ j < 3, ∀ hj : j + 1 < cells.length, cells[j + 1] = (Nat.toU256 0, x, y) →
      Gives Q m f s (encodeAmount (if j = 0 then bal0 else if j = 1 then bal1 else bal2)))
    (hz : (∀ j < 3, ∀ hj : j + 1 < cells.length, cells[j + 1] ≠ (Nat.toU256 0, x, y)) → ∀ z, Q (.reverted z)) :
    Derives ctx Q 0 l d pos qc.toU256 a o n i p.toU256 ret s m := by
  have c1 := P.high
  have hf := P.grown.free
  have h0 := hf.low
  have w := hc.array.len
  have c2 := P.low
  have c3 := hf0.low
  have q1 := hc.array.high
  have q2 := hc.array.low
  have hq : qc.toU256.toNat = qc := toNat_word (by omega)
  unfold Derives
  steps_mem [hf.ptr, three_enter, P.plan.bal0, P.plan.bal1, P.plan.bal2, wordAt_other, wordAt_same, hq, w]
  generalize hN : Memory.write _ (f + 64) _ = N
  obtain ⟨g, r0, r1, r2⟩ := threeAt hf (by omega) hN.symm
  have loop := balance_loop (ctx := ctx) (Q := Q) (m := N) (s := s) (f := f + 96) (b := f) (qc := qc) (o := o) (n := n)
    (ret := ret) (v := fun j => if j = 0 then bal0 else if j = 1 then bal1 else bal2) (cells := cells) g.free hcl (by omega) (by omega) hx hy hn hi hfine
    (fun j hj => by split <;> [skip; split] <;> assumption) (by omega) (by omega)
    (fun j hj hl e M' g' hd => h j hj hl e M' _ _ (g.trans hf g') (by omega) hd) hz 3 0 N rfl (Grown.refl g.free) (hc.grown g)
    (fun t ht => by
      obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      · exact r0
      · exact r1
      · exact r2)
    (fun t ht => absurd ht (Nat.not_lt_zero t))
  refine Iff.mp ?_ loop
  steps_mem [code 209, hq, (hc.grown g).array.len]

end Cell

end Knomosis.StepVMRoot
