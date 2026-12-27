-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.OrderLaw
import Knomosis.StepLaws.Settle
import Knomosis.StepLaws.Room

/-!
Knomosis.StepLaws.Swap: a swap action in `KnomosisStepLaws`, from the call to
the answer (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.Swaps
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {k n signer pos : Nat} {xs : Bytes} {cs : Nat → Raw × Bytes} {room : Prop} [Decidable room]

/-- The stack under a swap's law: what the answer needs. -/
abbrev awaited : List U256 := [Nat.toU256 181, yes True]

set_option maxRecDepth 8000 in
/-- **The cells of a swap action, read**: the pool, the round's record and the order's amount are in memory after the twelve values.
Nothing is read if something else does not fit. -/
theorem swap_drawn (h : Question ctx k xs signer pos cs n room) (hv : ctx.value = 0) (hk : k = 33 ∨ k = 34) (hsg : signer < 2 ^ 64) (hn : n ≤ 64)
    (hj : ∀ i < n, ∃ j < 27, (cs i).1.1 = j.toU256 ∧ (j < 15 ∨ 19 ≤ j)) (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (bad : room → ∀ i < n, (cs i).1.1.toNat = 0 → amountOf (cs i).2 = none → ∀ z, Q (.reverted z))
    (no : room → ∀ i < n, ∀ d, (∀ d', ¬ Takes (cs i).1.1.toNat (cs i).2 d d') → ∀ z, Q (.reverted z))
    (unfit : ¬ room → (reply False False fun _ => []).length < 2 ^ 40 → Q (.finished (reply False False fun _ => [])))
    (hQ : room → ∀ m M p f P q r a, Table m p 128 P (valuesOf cs n) → Same m M 96 (p - 96) → (∀ i < n, (cs i).1.1.toNat = 0 → ∃ v, amountOf (cs i).2 = some v) →
      Drew cs n (q, r, a) → Drafted M p q r.round → Free M f → p + 384 ≤ f → f ≤ 2 ^ 35 →
      Enter prog ctx 201 ⟨reading xs.length n pos signer k p n r.orders.toNat a awaited, M⟩ (Then prog ctx t_00b5_c0 Q)) :
    Enter prog ctx 0 ⟨[], .empty⟩ Q := by
  have small (i : Nat) (hi : i < n) : (cs i).1.1.toNat < 27 ∧ ((cs i).1.1.toNat < 15 ∨ 19 ≤ (cs i).1.1.toNat) := by
    obtain ⟨j, h1, h2, h3⟩ := hj i hi
    rw [h2, toNat_word (by omega)]; exact ⟨h1, h3⟩
  refine read_run (E := True) h hv (by omega) hn (fun h => absurd hk h) (fun _ => trivial) (fun i hi => (hj i hi).imp fun j h => ⟨h.1, h.2.1⟩) hlen
    (fun _ i hi h1 h2 => by have := small i hi; omega) (fun hr => unfit fun h => hr ⟨h, trivial⟩) fun hr _ m p P hp t => ?_
  refine swap_enter h hk hsg hn (by omega) t fun M1 g1 r1 r2 r3 => ?_
  have := t.free.low
  exact draft_enter (Q := Then prog ctx t_00b5_c0 Q) h rfl hn (fun i hi => by have := small i hi; omega) hlen this (by omega) (bad hr.1) (no hr.1)
    (fun M2 f q r a hb hd dr hs hf h1 h2 => hQ hr.1 m M2 p f P q r a t ((g1.same.part (by omega) (by omega)).trans hs) hb hd dr hf h1 h2)
    n 0 (p + 384) ⟨0, .zero, 0, 0⟩ ⟨.zero, 0⟩ 0 M1 (by omega) (by omega) (Nat.le_refl _) g1.free (fun _ _ _ => rfl) ⟨r1, r2, r3⟩ rfl (fun _ h => absurd h (Nat.not_lt_zero _))

/-- The round of the slot. -/
theorem now_word (h : pos < 2 ^ 64) :
    ((pos.toU256 / Nat.toU256 3272) >>> 1).and (Nat.toU256 9223372036854775807) = (roundOf (Governance.turnOf pos)).toNat.toU256 := by
  refine eq_word ?_
  rw [U256.toNat_and, show (Nat.toU256 9223372036854775807).toNat = 2 ^ 63 - 1 by decide +kernel, Nat.and_two_pow_sub_one_eq_mod, U256.toNat_shiftRight,
    U256.toNat_div (by decide), toNat_word (by omega), toNat_word (by omega), roundOf, UInt64.toNat_div, Governance.turnOf, Governance.slotsPerTurn, UInt64.toNat_ofNat',
    show (2 : UInt64).toNat = 2 from rfl]
  omega

set_option maxRecDepth 8000 in
/-- **To the order's law**, and its answer. -/
theorem to_order {p a : Nat} {orders : UInt64} {m : Memory} (hn : n ≤ 64) (hpos : pos < 2 ^ 64)
    (go : Enter prog ctx 192 ⟨Nat.toU256 128 :: p.toU256 :: orders.toNat.toU256 :: a.toU256 :: Nat.toU256 420 :: xs.length.toU256 :: signer.toU256 ::
      (roundOf (Governance.turnOf pos)).toNat.toU256 :: (cellsAt xs.length).toU256 :: n.toU256 :: Nat.toU256 889 :: Nat.toU256 128 :: awaited, m⟩ (Then prog ctx t_0379_c201 Q)) :
    Enter prog ctx 201 ⟨reading xs.length n pos signer 33 p n orders.toNat a awaited, m⟩ Q := by
  refine (code 201).2 ?_
  steps [reading, turning]
  rw [ite_eq_left (by rw [lt_zero (by omega) (by omega)]), ite_eq_left (by decide), now_word hpos]
  exact go

set_option maxRecDepth 8000 in
/-- **To the settlement's law**, and its answer. -/
theorem to_settle {p a : Nat} {orders : UInt64} {m : Memory} (hn : n ≤ 64) (hpos : pos < 2 ^ 64)
    (go : Enter prog ctx 193 ⟨Nat.toU256 128 :: p.toU256 :: (p + 256).toU256 :: orders.toNat.toU256 :: a.toU256 :: Nat.toU256 420 :: xs.length.toU256 ::
      (roundOf (Governance.turnOf pos)).toNat.toU256 :: Nat.toU256 889 :: Nat.toU256 128 :: awaited, m⟩ (Then prog ctx t_0379_c201 Q)) :
    Enter prog ctx 201 ⟨reading xs.length n pos signer 34 p n orders.toNat a awaited, m⟩ Q := by
  refine (code 201).2 ?_
  steps [reading, turning]
  rw [ite_eq_left (by rw [lt_zero (by omega) (by omega)]), ite_eq_right (by decide), now_word hpos]
  exact go

/-- Back from a swap's law. -/
theorem swap_back {w : U256} {m : Memory} (h : Q (.returned ⟨[Nat.toU256 128, w, yes True], m⟩)) :
    Then prog ctx t_0379_c201 Q (.returned ⟨w :: Nat.toU256 128 :: awaited, m⟩) := by
  steps_mem []
  exact h

/-- The law's word is the answer's flag, with the values after it. -/
theorem swap_ends {ok : Prop} [Decidable ok] {m : Memory} {f : Nat} {P : Nat → Nat} {w : Nat → List UInt8} (hf : f < 2 ^ 39) (t : Table m f 128 P w)
    (hw : ∀ i < 12, (w i).length < 2 ^ 34) (hQ : (reply True ok w).length < 2 ^ 40 → Q (.finished (reply True ok w))) :
    Then prog ctx t_0379_c201 (Then prog ctx t_00b5_c0 Q) (.returned ⟨yes ok :: Nat.toU256 128 :: awaited, m⟩) :=
  swap_back (answer_enter t (by omega) hw hQ)

/-- How long a pool's encoding is. -/
theorem pool_length (q : Pool) : (Encodable.encode q).length = 207 := by
  rw [show Encodable.encode q = Encodable.encode q.number ++ (Encodable.encode q.round ++ (encodeAmount q.owedX ++ encodeAmount q.owedY)) from rfl]
  simp only [List.length_append, number_length, round_length, amount_length]

/-- How long a round's record is. -/
theorem record_length (r : RoundRecord) : (Encodable.encode r).length = 141 := by
  rw [show Encodable.encode r = Encodable.encode r.round ++ Encodable.encode r.orders from rfl, List.length_append, number_length, round_length]

/-- What is written of a pool, a round and an order is short. -/
theorem written_short {v : Nat → List UInt8} (hv : ∀ i < 12, (v i).length < 2 ^ 32) {q : Pool} {x y : List UInt8} (hx : x.length < 200) (hy : y.length < 200) :
    ∀ i < 12, (upd (upd (upd v 4 (Encodable.encode q)) 5 x) 6 y i).length < 2 ^ 34 := by
  intro i hi
  have := hv i hi
  simp only [upd]
  split
  · omega
  · split
    · omega
    · split
      · rw [pool_length]; decide
      · omega

set_option maxRecDepth 8000 in
/-- **An order, from the call to the answer.** -/
theorem order_answer {number paid least X Y : Nat} {source : LegalKernel.ResourceId} (h : Question ctx 33 xs signer pos cs n room) (hv : ctx.value = 0) (hsg : signer < 2 ^ 64)
    (hn : n ≤ 64) (hpos : pos < 2 ^ 64) (hj : ∀ i < n, ∃ j < 27, (cs i).1.1 = j.toU256 ∧ (j < 15 ∨ 19 ≤ j)) (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (hval : ∀ i < 12, (valuesOf cs n i).length < 2 ^ 32)
    (F : OrderFields xs number source.toNat paid least) (hnb : number < 2 ^ 64) (hpd : paid < 2 ^ 256) (hls : least < 2 ^ 256)
    (bad : room → ∀ i < n, (cs i).1.1.toNat = 0 → amountOf (cs i).2 = none → ∀ z, Q (.reverted z))
    (no : room → ∀ i < n, ∀ d, (∀ d', ¬ Takes (cs i).1.1.toNat (cs i).2 d d') → ∀ z, Q (.reverted z))
    (unfit : ¬ room → (reply False False fun _ => []).length < 2 ^ 40 → Q (.finished (reply False False fun _ => [])))
    (hX : room → (∀ i < n, (cs i).1.1.toNat = 0 → ∃ v, amountOf (cs i).2 = some v) → (∃ d, Drew cs n d) → (source.toNat ≤ 1 → Owns cs n 0 X ∧ Owns cs n 1 Y) ∧ X < 2 ^ 256 ∧ Y < 2 ^ 256)
    (hd : room → (∀ i < n, (cs i).1.1.toNat = 0 → ∃ v, amountOf (cs i).2 = some v) → ∀ q r a, Drew cs n (q, r, a) → Pool.fieldsBounded q ∧ a < sizeLimit)
    (refused : room → ∀ q r a, Drew cs n (q, r, a) → (∀ q', ¬ Orders (valuesOf cs n) (roundOf (Governance.turnOf pos)) X Y signer number source paid least q r.orders.toNat a q') →
      (∀ i < n, (cs i).1.1.toNat = 0 → ∃ v, amountOf (cs i).2 = some v) → (reply True False (valuesOf cs n)).length < 2 ^ 40 → Q (.finished (reply True False (valuesOf cs n))))
    (taken : room → ∀ q r a q', Drew cs n (q, r, a) → Orders (valuesOf cs n) (roundOf (Governance.turnOf pos)) X Y signer number source paid least q r.orders.toNat a q' →
      (∀ i < n, (cs i).1.1.toNat = 0 → ∃ v, amountOf (cs i).2 = some v) → ∀ w, w = (upd (upd (upd (valuesOf cs n) 4 (Encodable.encode ({ q' with round := q'.round.payIn source paid } : Pool))) 5
        (Encodable.encode (⟨q'.round.payIn source paid, if (valuesOf cs n 6).length = 0 then r.orders + 1 else r.orders⟩ : RoundRecord)))
        6 (Encodable.encode (⟨a + paid⟩ : Order))) → (reply True True w).length < 2 ^ 40 → Q (.finished (reply True True w))) :
    Enter prog ctx 0 ⟨[], .empty⟩ Q := by
  refine swap_drawn h hv (.inl rfl) hsg hn hj hlen bad no unfit fun hr m M p f P q r a t hs hb dr hD hf h1 h2 => ?_
  obtain ⟨o0, bX, bY⟩ := hX hr hb ⟨_, dr⟩
  obtain ⟨bq, ba⟩ := hd hr hb q r a dr
  have := t.free.low
  refine to_order hn hpos (order_run h hn (fun i hi => ?_) hlen F hnb hsg hpd hls o0 bX bY t hs (Nat.le_refl _) hval hf (by omega)
    ⟨hD.pool, hD.last, this, Nat.le_refl _, by omega⟩ bq ba (fun hc M' f' P' hf' t' => ?_) fun q' o M' f' P' hf' t' => ?_)
  · obtain ⟨j, h1, h2, -⟩ := hj i hi
    rw [h2, toNat_word (by omega)]; omega
  · exact swap_ends (ok := False) hf' t' (fun i hi => Nat.lt_trans (hval i hi) (by decide)) (refused hr q r a dr hc hb)
  · exact swap_ends (ok := True) hf' t' (written_short hval (by rw [record_length]; decide)
      (by simp [Encodable.encode, amount_length])) (taken hr q r a q' dr o hb _ rfl)

set_option maxRecDepth 8000 in
/-- **A settlement, from the call to the answer.** -/
theorem settle_answer {number account out : Nat} {source : LegalKernel.ResourceId} (h : Question ctx 34 xs signer pos cs n room) (hv : ctx.value = 0) (hsg : signer < 2 ^ 64)
    (hn : n ≤ 64) (hpos : pos < 2 ^ 64) (hj : ∀ i < n, ∃ j < 27, (cs i).1.1 = j.toU256 ∧ (j < 15 ∨ 19 ≤ j)) (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (hval : ∀ i < 12, (valuesOf cs n i).length < 2 ^ 32)
    (F : SettleFields xs number source.toNat account out) (hnb : number < 2 ^ 64) (hac : account < 2 ^ 64) (hob : out < 2 ^ 256)
    (bad : room → ∀ i < n, (cs i).1.1.toNat = 0 → amountOf (cs i).2 = none → ∀ z, Q (.reverted z))
    (no : room → ∀ i < n, ∀ d, (∀ d', ¬ Takes (cs i).1.1.toNat (cs i).2 d d') → ∀ z, Q (.reverted z))
    (unfit : ¬ room → (reply False False fun _ => []).length < 2 ^ 40 → Q (.finished (reply False False fun _ => [])))
    (hd : room → (∀ i < n, (cs i).1.1.toNat = 0 → ∃ v, amountOf (cs i).2 = some v) → ∀ q r a, Drew cs n (q, r, a) → Pool.fieldsBounded q ∧ Round.fieldsBounded r.round ∧ a < sizeLimit)
    (refused : room → ∀ q r a, Drew cs n (q, r, a) → (∀ q', ¬ Settles (valuesOf cs n) (roundOf (Governance.turnOf pos)) number source account out q r.round a q') →
      (∀ i < n, (cs i).1.1.toNat = 0 → ∃ v, amountOf (cs i).2 = some v) →
      (reply True False (valuesOf cs n)).length < 2 ^ 40 → Q (.finished (reply True False (valuesOf cs n))))
    (taken : room → ∀ q r a q', Drew cs n (q, r, a) → Settles (valuesOf cs n) (roundOf (Governance.turnOf pos)) number source account out q r.round a q' →
      (∀ i < n, (cs i).1.1.toNat = 0 → ∃ v, amountOf (cs i).2 = some v) →
      ∀ w, w = (upd (upd (upd (valuesOf cs n) 4 (Encodable.encode q')) 5 (if r.orders = 1 then [] else Encodable.encode (⟨r.round, r.orders - 1⟩ : RoundRecord))) 6 []) →
        (reply True True w).length < 2 ^ 40 → Q (.finished (reply True True w))) :
    Enter prog ctx 0 ⟨[], .empty⟩ Q := by
  refine swap_drawn h hv (.inr rfl) hsg hn hj hlen bad no unfit fun hr m M p f P q r a t hs hb dr hD hf h1 h2 => ?_
  obtain ⟨bq, br, ba⟩ := hd hr hb q r a dr
  have := t.free.low
  refine to_settle hn hpos (settle_run h.bytes F hnb hac hob t hs (Nat.le_refl _) hval hf (by omega) ⟨hD.pool, hD.last, this, Nat.le_refl _, by omega⟩ bq hD.mine br h1 ba
    (fun hc M' f' P' hf' t' => ?_) fun q' o M' f' P' hf' t' => ?_)
  · exact swap_ends (ok := False) hf' t' (fun i hi => Nat.lt_trans (hval i hi) (by decide)) (refused hr q r a dr hc hb)
  · exact swap_ends (ok := True) hf' t' (written_short hval (by split <;> [decide; (rw [record_length]; decide)])
      (by simp)) (taken hr q r a q' dr o hb _ rfl)

end Knomosis.StepLaws
