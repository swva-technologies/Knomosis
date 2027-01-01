-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepVMRoot.Rooms

/-!
Knomosis.StepVMRoot.Deals: the write set of each deal action (MV.1c). Their
fields are the ledger's own encoding. A payment's two cells are made together.
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.Encoding

variable {ctx : Env} {Q : Res → Prop} {m m' m₀ : Memory} {s : List U256}
  {f f₀ p : Nat} {cs : List (Option Raw)} {d nextWd : U256} {xs : List UInt8}
  {signer poster : Nat}

/-- The two cells of a payment, `a` to `b`, where free memory began. -/
local macro "payment_of" fn:num a:term "," b:term "=>" name:ident x:ident : command => `(
  /-- The cells of a payment between an account and the court. -/
  theorem $name {r $x : Nat} {ret : U256} (hf : Free m f) (ht : f + 384 < 2 ^ 64) (hr : r < 2 ^ 64)
      (hx : $x < 2 ^ 64)
      (hQ : ∀ m', Grown m m' f (f + 384) →
        Holds m' (f + 192) (raw 0 r $a).1 (raw 0 r $a).2.1 (raw 0 r $a).2.2 →
        Holds m' (f + 288) (raw 0 r $b).1 (raw 0 r $b).2.1 (raw 0 r $b).2.2 →
        Q (.returned ⟨(f + 288).toU256 :: (f + 192).toU256 :: s, m'⟩)) :
      Enter prog ctx $fn ⟨r.toU256 :: Nat.toU256 $x :: ret :: s, m⟩ Q := by
    have hlo := hf.low
    steps [code $fn]
    refine zero_enter hf.ptr (by omega) (by omega) fun m1 a1 _ b1 => ?_
    steps []
    refine zero_enter a1 (by omega) (by omega) fun m2 a2 _ b2 => ?_
    have g2 : Grown m m2 f (f + 96 + 96) :=
      hf.grow (by omega) (by omega) a2 (b1.trans (b2.part (Nat.le_refl _) (by omega)))
    have ha {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
      alloc_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
        (show f + 96 + 96 + 96 < 2 ^ 64 by omega)
    have hb {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
      alloc_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
        (show f + 96 + 96 + 96 + 96 < 2 ^ 64 by omega)
    steps [g2.free.ptr, ha, Nat.toU256_add_toU256, low64 hr, low64 hx,
      toNat_word (show f + 96 + 96 < 2 ^ 256 by omega),
      toNat_word (show f + 96 + 96 + 32 < 2 ^ 256 by omega),
      toNat_word (show f + 96 + 96 + 64 < 2 ^ 256 by omega)]
    generalize hw : Memory.wordAt _ 64 = w
    rw [show w = (f + 96 + 96 + 96).toU256 by rw [← hw]; read_word]
    clear hw
    refine Free.cell g2.free (raw 0 r $a) (by omega) (by read_word)
      (And.intro ?_ (And.intro ?_ ?_)) ?_ fun m3 g3 h3 => ?_
    iterate 3
      · read_word
    · same_mem
    steps [hb, Nat.toU256_add_toU256, low64 hr, low64 hx,
      toNat_word (show f + 96 + 96 + 96 < 2 ^ 256 by omega),
      toNat_word (show f + 96 + 96 + 96 + 32 < 2 ^ 256 by omega),
      toNat_word (show f + 96 + 96 + 96 + 64 < 2 ^ 256 by omega)]
    refine hQ _ ((g2.trans hf g3).trans hf (g3.free.grow (by omega) (by omega) ?_ ?_))
      (h3.same ?_) (And.intro ?_ (And.intro ?_ ?_))
    · read_word
    · same_mem
    · same_mem
    iterate 3
      · read_word)

payment_of 240 x, 2 => payIn_enter x
payment_of 237 2, x => payOut_enter x

/-- `openPool`. -/
theorem openPool_writes {pool : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) pool)) (b0 : pool < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 35
      [none, some (raw 22 pool 0), some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have hlo := hf.low
  have hroom := h.room
  steps_lit [lit_sub, code 50, code 50, code 50, code 52, code 56, code 180, code 181, code 87,
    readFirst_enter h.fields h0 b0]
  refine newArray (n := 4) hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps []
  cell_into k0, 1, index1, (raw 22 pool 0), [low64 b0] => k1
  steps_lit [code 87]
  uniform_last k1, 2, hf, h.signer => k2
  exact hQ _ _ _ k2 (by omega)

/-- `setPlace`. -/
theorem setPlace_writes {pool place : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) pool)) (b0 : pool < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) place)) (b1 : place < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 36
      [none, some (raw 22 pool 0), some (raw 23 (pool <<< 64 ||| place) 0), some (raw 1 signer 0),
        some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have hlo := hf.low
  have hroom := h.room
  steps_lit [lit_sub, code 50, code 50, code 50, code 52, code 56, code 180, code 181, code 87,
    readFirst_enter h.fields h0 b0, pick_enter]
  refine newArray (n := 5) hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps []
  cell_into k0, 1, index1, (raw 22 pool 0), [low64 b0] => k1
  steps_lit [readUint9 h.fields h1 b1]
  cell_into k1, 2, index2, (raw 23 (pool <<< 64 ||| place) 0),
    [low64 b1, low8 (show 23 < 256 by decide), pair_word b0 b1] => k2
  steps_lit [code 87]
  uniform_last k2, 3, hf, h.signer => k3
  exact hQ _ _ _ k3 (by omega)

/-- What the code does first for an action on a deal: it reads the deal's name. -/
macro "deal_first" h:term "," h0:term "," b0:term "," h1:term "," b1:term : tactic => `(tactic|
  steps_lit [lit_sub, code 50, code 50, code 50, code 52, code 56, code 180, code 181,
    readFirst_enter ($h).fields $h0 $b0, readUint9 ($h).fields $h1 $b1, low64 $b0, low64' $b0,
    pick_enter])

/-- An action on a deal with one payment: the array, its two balances and the deal. -/
macro "deal_pays" h:term "," h0:term "," b0:term "," h1:term "," b1:term "," h2:term "," b2:term ","
    n:num "," pay:ident "," deal:term "," a:term "," b:term "=>" k:ident : tactic => `(tactic| (
  have hf := ($h).free
  have hlo := hf.low
  have hroom := ($h).room
  deal_first $h, $h0, $b0, $h1, $b1
  refine newArray (n := $n) hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  have hb1 := k0.cells.low
  steps_lit [code 252, readUint_enter ($h).fields $h2 $b2]
  refine $pay k0.grown.free (by omega) $b2 ($h).signer fun m2 g2 p1 p2 => ?_
  have k0 := k0.after hf g2
  try steps_lit [code 251]
  place_once k0, 2, index2, $b, p2, [] => k1 keep
  place_once k1, 1, index1, $a,
    (keep p1 (by omega) (by simp only [List.length_replicate]; omega) (by omega)), [] => k2 _keep
  steps_lit [code 85, low64 $b1, pair_word $b0 $b1]
  cell_into k2, 3, Making.item, $deal, [Nat.reduceAdd] => $k
  steps_lit [lit_sub, code 81, code 82, code 86]))

/-- An array that is being filled stays, when more memory is taken. -/
theorem Making.after {f' : Nat} (h : Making m₀ f₀ m f p cs) (hf : Free m₀ f₀)
    (g : Grown m m' f f') : Making m₀ f₀ m' f' p cs :=
  ⟨h.grown.trans hf g, h.cells.grown g, h.base⟩

/-- `accept`. -/
theorem accept_writes {payer num : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) payer)) (b0 : payer < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) num)) (b1 : num < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 38
      [none, some (raw 25 (payer <<< 64 ||| num) 0), some (raw 1 signer 0),
        some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have hlo := hf.low
  have hroom := h.room
  deal_first h, h0, b0, h1, b1
  refine array4 hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  steps_lit [code 85, low64 b1, pair_word b0 b1]
  cell_into k0, 1, Making.item, (raw 25 (payer <<< 64 ||| num) 0), [] => k1
  steps_lit [lit_sub, code 86]
  uniform_last k1, 2, hf, h.signer => k2
  exact hQ _ _ _ k2 (by omega)

/-- `offer`. -/
theorem offer_writes {payer num r : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) payer)) (b0 : payer < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) num)) (b1 : num < 2 ^ 64)
    (h2 : Has xs 92 (Encodable.encode (T := Nat) r)) (b2 : r < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 39
      [none, some (raw 0 r signer), some (raw 0 r 2), some (raw 25 (payer <<< 64 ||| num) 0),
        some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  deal_pays h, h0, b0, h1, b1, h2, b2, 6, payIn_enter, (raw 25 (payer <<< 64 ||| num) 0), (raw 0 r signer), (raw 0 r 2) => k2
  uniform_last k2, 4, h.free, h.signer => k3
  exact hQ _ _ _ k3 (by omega)

/-- `appeal`. -/
theorem appeal_writes {payer num r : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) payer)) (b0 : payer < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) num)) (b1 : num < 2 ^ 64)
    (h2 : Has xs 18 (Encodable.encode (T := Nat) r)) (b2 : r < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 41
      [none, some (raw 0 r signer), some (raw 0 r 2), some (raw 25 (payer <<< 64 ||| num) 0),
        some (raw 1 signer 0), some (raw 13 signer 0)] := fun hQ => by
  deal_pays h, h0, b0, h1, b1, h2, b2, 6, payIn_enter, (raw 25 (payer <<< 64 ||| num) 0), (raw 0 r signer), (raw 0 r 2) => k2
  uniform_last k2, 4, h.free, h.signer => k3
  exact hQ _ _ _ k3 (by omega)

/-- `ballot`. -/
theorem ballot_writes {payer num r : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) payer)) (b0 : payer < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) num)) (b1 : num < 2 ^ 64)
    (h2 : Has xs 81 (Encodable.encode (T := Nat) r)) (b2 : r < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 40
      [none, some (raw 0 r 2), some (raw 0 r signer), some (raw 25 (payer <<< 64 ||| num) 0),
        some (raw 26 (payer <<< 64 ||| num) signer), some (raw 1 signer 0),
        some (raw 13 signer 0)] := fun hQ => by
  deal_pays h, h0, b0, h1, b1, h2, b2, 7, payOut_enter, (raw 25 (payer <<< 64 ||| num) 0),
    (raw 0 r 2), (raw 0 r signer) => k2
  cell_into k2, 4, Making.item, (raw 26 (payer <<< 64 ||| num) signer), [low64 h.signer] => k3
  uniform_last k3, 5, h.free, h.signer => k4
  exact hQ _ _ _ k4 (by omega)

/-! ### Arrays that the compiler makes in place -/

/-- The loop that fills a new array with cells of zeros, where it stands among other words. -/
local macro "fill_of" fn:num done:ident name:ident st:term : command => do
  let n := Lean.mkIdent `n
  `(
  /-- The loop that fills this new array with cells of zeros. -/
  theorem $name {$n : Nat} {y0 y1 y2 : U256} (h0 : 96 ≤ p)
      (hp : p + 32 + 128 * $n < 2 ^ 64) :
      ∀ (k i : Nat) (m : Memory), i + k = $n → m.wordAt 64 = (p + 32 + 32 * $n + 96 * i).toU256 →
      (∀ m', m'.wordAt 64 = (p + 32 + 128 * $n).toU256 → Same m m' 96 (p + 32 - 96) →
        Ends prog ctx $done ⟨$st (32 * $n).toU256 (32 * $n).toU256 p.toU256 y0 y1 y2 s, m'⟩ Q) →
      Enter prog ctx $fn ⟨$st (32 * i).toU256 (32 * $n).toU256 p.toU256 y0 y1 y2 s, m⟩ Q := by
    beta_reduce
    intro k
    induction k with
    | zero =>
      intro i m hi h64 h
      have hin : i = $n := by omega
      subst hin
      have hlt : (Nat.toU256 (32 * i)).ltCheck (Nat.toU256 (32 * i)) = 0 :=
        U256.ltCheck_eq_zero_of_toNat_le (Nat.le_refl _)
      steps [code $fn, hlt, ite_true]
      have := h m (h64.trans (by congr 1; omega)) fun _ _ _ => rfl
      simp only [evm_step] at this
      exact this
    | succ k ih =>
      intro i m hi h64 h
      have hlt : ¬ (Nat.toU256 (32 * i)).ltCheck (Nat.toU256 (32 * $n)) = 0 :=
        U256.ltCheck_ne_zero_of_toNat_lt (by
          rw [toNat_word (by omega), toNat_word (by omega)]; omega)
      steps [code $fn, hlt, ite_false]
      refine zero_enter h64 (by omega) (by omega) fun m1 h1 _ h3 => ?_
      steps [Nat.toU256_add_toU256]
      rw [toNat_word (by omega)]
      refine ih (i + 1) _ (by omega) ?_ fun m' h4 h5 => h m' h4 ?_
      · read_word
        rw [h1, show p + 32 + 32 * $n + 96 * i + 96 = p + 32 + 32 * $n + 96 * (i + 1) by omega]
      · exact (h3.part (by omega) (by omega)).trans ((Same.word (by omega)).trans h5))

fill_of 245 t_3918_c255 fill256 fun i n p y0 y1 y2 s => i :: n :: y0 :: y1 :: y2 :: p :: s

/-- The array is there when the loop is done. -/
theorem Making.filled {n : Nat} (hf : Free m f) (ht : f + 32 + 128 * n < 2 ^ 64)
    (h : m'.wordAt 64 = (f + 32 + 128 * n).toU256) (hl : m'.wordAt f = n.toU256)
    (hs : Same m m' 96 (f - 96)) (hb : 288 ≤ f := by omega) :
    Making m f m' (f + 32 + 128 * n) f (List.replicate n none) := by
  have h0 := hf.low
  refine Making.new (hf.grow ht (by omega) h hs)
    ⟨by rwa [List.length_replicate], hb, by rw [List.length_replicate]; omega, fun i hi c hc => ?_⟩
  rw [List.length_replicate] at hi
  rw [List.getElem?_replicate_of_lt hi] at hc
  cases hc

/-- What the compiler checks to read a number in place, with the sum on either side. -/
theorem BytesIn.inPlace {d : U256} {xs : List UInt8} (h : BytesIn ctx d xs) {o : Nat}
    (hl : o + 9 ≤ xs.length) : (Nat.toU256 (o + 1) + d).toNat = d.toNat + o + 1 := by
  have hh := h.high
  have hs := h.short
  rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega

/-- The head of the loop that reads the resource. -/
theorem at_resource {q : St} : Ends prog ctx t_394a_c255 q Q ↔ Enter prog ctx 254 q Q :=
  (Enter.of (show prog[254]? = some t_394a_c255 from rfl)).symm

/-- The head of the loop that reads the payee. -/
theorem at_paid {q : St} : Ends prog ctx t_3f66_c156 q Q ↔ Enter prog ctx 239 q Q :=
  (Enter.of (show prog[239]? = some t_3f66_c156 from rfl)).symm

/-- The head of the loop that reads the appellant. -/
theorem at_appellant {q : St} : Ends prog ctx t_3fe4_c239 q Q ↔ Enter prog ctx 249 q Q :=
  (Enter.of (show prog[249]? = some t_3fe4_c239 from rfl)).symm

/-- The head of the loop that reads the payer. -/
theorem at_payer {q : St} : Ends prog ctx t_39e3_c254 q Q ↔ Enter prog ctx 253 q Q :=
  (Enter.of (show prog[253]? = some t_39e3_c254 from rfl)).symm

set_option maxRecDepth 4000 in
/-- The head of the loop that fills the array of seven. -/
theorem at_fill256 {q : St} : Ends prog ctx t_3910_c181 q Q ↔ Enter prog ctx 255 q Q :=
  (Enter.of (show prog[255]? = some t_3910_c181 from rfl)).symm

/-- The compiler cuts a word twice. -/
theorem and_again (a b : U256) : (a.and b).and b = a.and b :=
  U256.toNat_inj _ _ (by simp only [U256.toNat_and, Nat.and_assoc, Nat.and_self])

/-- `openDeal`. -/
theorem openDeal_writes {num res payer : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) num)) (b0 : num < 2 ^ 64)
    (h1 : Has xs 50 (Encodable.encode (T := Nat) res)) (b1 : res < 2 ^ 64)
    (h2 : Has xs 59 (Encodable.encode (T := Nat) payer)) (b2 : payer < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 37
      [none, some (raw 0 res signer), some (raw 0 res 2), some (raw 24 signer 0),
        some (raw 25 (payer <<< 64 ||| num) 0), some (raw 1 signer 0),
        some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have hlo := hf.low
  have hroom := h.room
  have hr {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} :=
    reserve_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
      (show f + 32 * (7 + 1) < 2 ^ 64 by omega)
  have hw : ~~~ Nat.toU256 31 + Nat.toU256 (32 * (7 + 1)) = (32 * 7).toU256 := by decide +kernel
  simp only [Nat.reduceAdd, Nat.reduceMul] at hr hw
  steps_lit [lit_sub, code 50, code 50, code 50, code 52, code 56, code 180, code 181,
    readFirst_enter h.fields h0 b0, low64 b0, hf.ptr, hr, hw,
    toNat_word (show f < 2 ^ 256 by omega), ↓at_fill256]
  refine fill256 (n := 7) (by omega) (by omega) 7 0 _ rfl ?_ fun m1 h3 h4 => ?_
  · read_word
  have k0 := Making.filled (n := 7) hf (by omega) h3
    ((h4.wordAt (by omega) (by omega)).trans (by read_word))
    (Same.trans (by same_mem) (h4.part (Nat.le_refl _) (by omega)))
  obtain ⟨p1, p2, p3⟩ := gather_uint h.fields h1 b1
  obtain ⟨q1, q2, q3⟩ := gather_uint h.fields h2 b2
  obtain ⟨r1, r2, r3, -, r4⟩ := h.fields.fitsAt p3
  obtain ⟨s1, s2, s3, -, -⟩ := h.fields.fitsAt q3
  have s4 := h.fields.inPlace q3
  simp only [Nat.reduceAdd] at r2 r4 s2 s4
  steps [r1, r2, r3, r4, p2, ↓at_resource, ite_true]
  refine (gather254 8 0 rfl).mpr ?_
  steps [code 254, last_turn, ↓reduceIte, p1]
  refine payIn_enter k0.grown.free (by omega) b1 h.signer fun m2 g2 c1 c2 => ?_
  have k0 := k0.after hf g2
  steps []
  place_once k0, 2, index2, (raw 0 res 2), c2, [] => k1 keep
  place_once k1, 1, index1, (raw 0 res signer),
    (keep c1 (by omega) (by simp only [List.length_replicate]; omega) (by omega)), [] => k2 _keep
  cell_into k2, 3, index3, (raw 24 signer 0), [low64 h.signer, ↓at_payer] => k3
  steps [s1, s2, s3, s4, q2, ↓at_payer, ite_true]
  refine (gather253 8 0 rfl).mpr ?_
  steps [code 253, last_turn, ↓reduceIte, gather_number h.fields h2 b2]
  cell_into k3, 4, index4, (raw 25 (payer <<< 64 ||| num) 0),
    [and_again, pair_word b2 b0, low8 (show 25 < 256 by decide)] => k4
  refine uniform5_enter hf (k4.extend hf) (by simp) h.signer (by omega) fun _ k5 => ?_
  steps []
  exact hQ _ _ _ k5 (by omega)

/-- `close`. -/
theorem close_writes {payer num r payee appellant : Nat} (h : ReadyToWrite ctx m f d xs signer)
    (h0 : Has xs 0 (Encodable.encode (T := Nat) payer)) (b0 : payer < 2 ^ 64)
    (h1 : Has xs 9 (Encodable.encode (T := Nat) num)) (b1 : num < 2 ^ 64)
    (h2 : Has xs 18 (Encodable.encode (T := Nat) r)) (b2 : r < 2 ^ 64)
    (h3 : Has xs 27 (Encodable.encode (T := Nat) payee)) (b3 : payee < 2 ^ 64)
    (h4 : Has xs 36 (Encodable.encode (T := Nat) appellant)) (b4 : appellant < 2 ^ 64) :
    Writes ctx m f d xs.length signer poster nextWd 42
      [none, some (raw 0 r 2), some (raw 0 r payer), some (raw 0 r payee), some (raw 0 r appellant),
        some (raw 25 (payer <<< 64 ||| num) 0), some (raw 1 signer 0),
        some (raw 13 signer 0)] := fun hQ => by
  have hf := h.free
  have hlo := hf.low
  have hroom := h.room
  deal_first h, h0, b0, h1, b1
  refine array8 hf (by omega) fun m1 g1 c1 => ?_
  have k0 := Making.new g1 c1
  obtain ⟨p1, p2, p3⟩ := gather_uint h.fields h4 b4
  obtain ⟨r1, r2, r3, -, r4⟩ := h.fields.fitsAt p3
  have r5 := h.fields.inPlace p3
  obtain ⟨-, q2, q3⟩ := gather_uint h.fields h3 b3
  obtain ⟨u1, u2, u3, -, u4⟩ := h.fields.fitsAt q3
  simp only [Nat.reduceAdd] at r2 r4 r5 u2 u4
  steps [readUint18 h.fields h2 b2]
  refine payOut_enter k0.grown.free (by omega) b2 b0 fun m2 g2 c1 c2 => ?_
  have k0 := k0.after hf g2
  steps []
  place_once k0, 2, index2, (raw 0 r payer), c2, [] => k1 keep
  place_once k1, 1, index1, (raw 0 r 2),
    (keep c1 (by omega) (by simp only [List.length_replicate]; omega) (by omega)), [u1, u2, u3, u4, q2, ↓at_paid, ite_true] => k2 _keep
  refine (gather239 8 0 rfl).mpr ?_
  steps [code 239, last_turn, ↓reduceIte]
  cell_into k2, 3, index3, (raw 0 r payee), [low64 b2, low64 b3, u4, gather_number h.fields h3 b3, r1, r2, r3, r4, r5, p2, ↓at_appellant, ite_true] => k3
  refine (gather249 8 0 rfl).mpr ?_
  steps [code 249, last_turn, ↓reduceIte]
  cell_into k3, 4, index4, (raw 0 r appellant), [low64 b2, low64 b4, r5, gather_number h.fields h4 b4] => k4
  steps_lit [lit_sub, code 85]
  cell_into k4, 5, Making.item, (raw 25 (payer <<< 64 ||| num) 0), [Nat.reduceAdd, low64 b1, pair_word b0 b1] => k5
  steps_lit [lit_sub, code 86]
  uniform_last k5, 6, hf, h.signer => k6
  exact hQ _ _ _ k6 (by omega)

end Knomosis.StepVMRoot
