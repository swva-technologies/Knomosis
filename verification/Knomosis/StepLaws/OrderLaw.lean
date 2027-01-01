-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.Ordering

/-! # The order law -/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel.Encoding LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open LegalKernel.Swaps

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {ret : U256} {f k n signer pos p : Nat} {xs : Bytes}
  {cs : Nat → Raw × Bytes} {room : Prop} [Decidable room]

/-- **An order applies**, and `q'` is the pool whose round takes it. -/
structure Orders (v : Nat → List UInt8) (now : UInt64) (X Y signer number : Nat) (source : LegalKernel.ResourceId) (paid least : Nat)
    (q : Pool) (orders a : Nat) (q' : Pool) : Prop where
  /-- The round is the one that runs. -/
  round : number = now.toNat
  /-- A resource of the pool. -/
  known : source.toNat ≤ 1
  /-- The reserve does not trade. -/
  trader : signer ≠ 3
  /-- The round, before the order. -/
  runs : Running (Stale v q now) now X Y q q'
  /-- The price stays in the band. -/
  sound : (q'.round.payIn source paid).sound
  /-- It is enough. -/
  enough : max 1 least ≤ (q'.round.payIn source paid).least source paid
  /-- One more order can be counted. -/
  counted : orders + 1 < 2 ^ 64
  /-- The account's orders of the round can be added up. -/
  added : a + paid < sizeLimit

/-- A sound round with an order in it was small, and so is the order. -/
theorem small_of_sound {R : Round} {source : LegalKernel.ResourceId} {paid : Nat} (h : (R.payIn source paid).sound) :
    R.x < 2 ^ 112 ∧ R.y < 2 ^ 112 ∧ paid < 2 ^ 112 ∧ (R.payIn source paid).tx < 2 ^ 112 ∧ (R.payIn source paid).ty < 2 ^ 112 := by
  obtain ⟨x, y, tx, ty⟩ := R
  obtain ⟨-, -, h1, h2, -⟩ := h
  unfold Round.num at h1
  unfold Round.den at h2
  unfold Round.payIn at *
  by_cases h0 : source = 0 <;> simp only [h0, ite_true, ite_false, sizeLimit, LegalKernel.Amount] at h1 h2 ⊢ <;> omega

/-- One pool runs. -/
theorem Running.unique {St : Prop} {now : UInt64} {X Y : Nat} {q a b : Pool} (h : Running St now X Y q a) (h' : Running St now X Y q b) : a = b := by
  obtain ⟨h1, -, rfl⟩ | ⟨h1, -, rfl⟩ := h <;> obtain ⟨h2, -, rfl⟩ | ⟨h2, -, rfl⟩ := h'
  exacts [rfl, absurd h1 h2, absurd h2 h1, rfl]

/-- The round that runs is small but for its reserves. -/
theorem Running.bounds {St : Prop} {now : UInt64} {X Y : Nat} {q q' : Pool} (h : Running St now X Y q q') (hb : Pool.fieldsBounded q)
    (hX : X < 2 ^ 256) (hY : Y < 2 ^ 256) : q'.round.x < 2 ^ 256 ∧ q'.round.y < 2 ^ 256 ∧ q'.round.tx < 2 ^ 112 ∧ q'.round.ty < 2 ^ 112 ∧
      q'.owedX < 2 ^ 256 ∧ q'.owedY < 2 ^ 256 := by
  obtain ⟨-, h1, rfl⟩ | ⟨-, -, rfl⟩ := h
  · exact ⟨Nat.lt_of_le_of_lt (Nat.sub_le ..) hX, Nat.lt_of_le_of_lt (Nat.sub_le ..) hY, Nat.two_pow_pos _, Nat.two_pow_pos _, h1.1, h1.2⟩
  · obtain ⟨⟨b1, b2, b3, b4⟩, b5, b6⟩ := hb
    exact ⟨Nat.lt_trans b1 (by decide), Nat.lt_trans b2 (by decide), b3, b4, b5, b6⟩

set_option maxRecDepth 4000 in
/-- **`_order`.** -/
theorem order_run {number paid least C a X Y f1 w : Nat} {source : LegalKernel.ResourceId} {now orders : UInt64} {q : Pool} {P : Nat → Nat} {v : Nat → List UInt8}
    (h : Question ctx k xs signer pos cs n room) (hn : n ≤ 64) (hj : ∀ i < n, (cs i).1.1.toNat < 256) (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (R : RequestAt m w ⟨number, source.toNat, signer, paid, least⟩) (hw0 : 96 ≤ w) (hw : w + 160 ≤ p) (hnb : number < 2 ^ 64) (hsg : signer < 2 ^ 64) (hpd : paid < 2 ^ 256) (hls : least < 2 ^ 256)
    (hX : source.toNat ≤ 1 → Owns cs n 0 X ∧ Owns cs n 1 Y) (hXb : X < 2 ^ 256) (hYb : Y < 2 ^ 256) (t : Table m' f1 C P v)
    (hs : Same m' m 96 (p - 96)) (hf1 : f1 ≤ p) (hv : ∀ i < 16, (v i).length < 2 ^ 32) (hf : Free m f) (hff : f < 2 ^ 36) (hq : PoolAt m f p (p + 128) q) (hb : Pool.fieldsBounded q) (ha : a < 2 ^ 112)
    (no : (∀ q', ¬ Orders v now X Y signer number source paid least q orders.toNat a q') → ∀ M f' P', f' < 2 ^ 39 → Table M f' C P' v → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (go : ∀ q', Orders v now X Y signer number source paid least q orders.toNat a q' → ∀ M f' P', f' < 2 ^ 39 →
      Table M f' C P' (upd (upd (upd v 4 (Encodable.encode ({ q' with round := q'.round.payIn source paid } : Pool))) 5
        (Encodable.encode (⟨q'.round.payIn source paid, if (v 6).length = 0 then orders + 1 else orders⟩ : RoundRecord)))
        6 (Encodable.encode (⟨a + paid⟩ : Order))) → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 211 ⟨C.toU256 :: p.toU256 :: orders.toNat.toU256 :: a.toU256 :: w.toU256 :: now.toNat.toU256 ::
      (cellsAt xs.length).toU256 :: n.toU256 :: ret :: s, m⟩ Q := by
  have := t.low; have := t.high; have := t.free.low
  have := hq.low; have := hq.after; have := hq.high
  have hs0 := hs
  have t1 : Table m f C P v := t.grown ⟨hf, by omega, hs.part (by omega) (by omega)⟩
  have p4 := t.held 4 (by omega)
  have := p4.high
  -- A refusal leaves the values as they were.
  have out {M : Memory} {f' : Nat} (hM : Free M f') (hle : f1 ≤ f') (hf' : f' < 2 ^ 39) (hs : Same m M 96 (p - 96))
      (hno : ∀ q', ¬ Orders v now X Y signer number source paid least q orders.toNat a q') : Q (.returned ⟨Nat.toU256 0 :: s, M⟩) :=
    no hno M f' P hf' (t.grown ⟨hM, hle, (hs0.trans hs).part (by omega) (by omega)⟩)
  refine order_begins R (by omega) hnb source.toNat_lt hsg hq.pool.one (by omega) (by omega) (t1.ptr 4 (by omega)) (by omega) (t1.held 4 (by omega)).str.1 (hv 4 (by omega))
    (fun hc M hM => out (hM.free hf) (by omega) (by omega) (hM.part (by omega) (by omega)) fun q' o => hc ⟨o.round, o.known, o.trader⟩) fun h1 h2 h3 M1 l1 => ?_
  have f1' := l1.free hf
  refine run_enter h rfl hn hj hlen (hX h2).1 (hX h2).2 hXb hYb f1' hff (hq.same (l1.part (by omega) (by omega))) hb
    (fun hc M hM hs => out hM (by omega) (by omega) ((l1.part (by omega) (by omega)).trans hs) fun q' o => hc q' o.runs) fun q' hr M2 f2 r fr2 b2 hq2 s2 => ?_
  have s2' := (l1.part (by omega) (by omega)).trans s2
  obtain ⟨b1, b3, b4, b5, b6, b7⟩ := hr.bounds hb hXb hYb
  have := hq2.after; have := hq2.high
  refine sizes_enter (w := w) (by omega) ((s2'.wordAt (by omega) (by omega)).trans R.amount) hpd hq2.pool hq2.last b1 b3 (by omega) (by omega)
    (fun hc M hM => out (hM.free fr2) (by omega) (by omega) (s2'.trans (hM.part (by omega) (by omega))) fun q'' o => ?_) fun c1 c2 c3 M3 l3 => ?_
  · obtain rfl := hr.unique o.runs
    have := small_of_sound o.sound
    exact hc ⟨this.1, this.2.1, this.2.2.1⟩
  refine payIn_enter (l3.free fr2) (by omega) (by omega) hq2.after hq2.high (hq2.pool.like l3 (by omega)) (hq2.last.like l3 (by omega)) b4 b5 c3
    fun M4 fr4 q4 r4 s4 => ?_
  have s4' := (s2'.trans (l3.part (by omega) (by omega))).trans s4
  have c4 : (q'.round.payIn source paid).x = q'.round.x := by unfold Round.payIn; split <;> rfl
  have c5 : (q'.round.payIn source paid).y = q'.round.y := by unfold Round.payIn; split <;> rfl
  have c6 : (q'.round.payIn source paid).tx < 2 ^ 113 ∧ (q'.round.payIn source paid).ty < 2 ^ 113 := by
    unfold Round.payIn
    generalize q'.round = R at b4 b5
    obtain ⟨x, y, tx, ty⟩ := R
    split <;> simp only [LegalKernel.Amount] at * <;> omega
  refine banded_enter (w := w) (by omega) (by omega) ((s4'.wordAt (by omega) (by omega)).trans R.least) hls (by omega) r4 (c4 ▸ c1) (c5 ▸ c2) c6.1 c6.2 c3
    (fun hc M hM => out (hM.free fr4) (by omega) (by omega) (s4'.trans (hM.part (by omega) (by omega))) fun q'' o => ?_) fun d1 d2 M5 g1 g2 l5 => ?_
  · obtain rfl := hr.unique o.runs
    exact hc ⟨o.sound, o.enough⟩
  have s5 := s4'.trans (l5.part (by omega) (by omega))
  have fr5 := l5.free fr4
  have sm := small_of_sound d1
  refine ordered_enter (q := { q' with round := q'.round.payIn source paid }) (t.grown ⟨fr5, by omega, (hs0.trans s5).part (by omega) (by omega)⟩) (by omega)
    ⟨q4.like l5 (by omega), r4.like l5 (by omega), hq2.low, hq2.after, hq2.high⟩ ⟨⟨c4 ▸ sm.1, c5 ▸ sm.2.1, sm.2.2.2.1, sm.2.2.2.2⟩, b6, b7⟩ ha c3 (by omega)
    (hv 6 (by omega)) (fun hc M hM hs => out hM (by omega) (by omega) (s5.trans (hs.part (by omega) (by omega))) fun q'' o => hc ⟨o.counted, o.added⟩)
    fun e1 e2 => go q' ⟨h1, h2, h3, hr, d1, d2, e1, e2⟩

end Knomosis.StepLaws
