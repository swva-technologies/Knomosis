-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealPool
import Knomosis.StepLaws.DealOpen
import Knomosis.StepLaws.Copies
import Knomosis.StepLaws.TermsFit

/-!
Knomosis.StepLaws.DealNew: opening a deal, whoever pays (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.Deals LegalKernel.Governance LegalKernel.Authority
open LegalKernel.Swaps (sizeLimit)
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {d ret : U256} {xs : List UInt8} {f f' C D R : Nat} {P : Nat → Nat}
  {v : Nat → List UInt8} {t : DealTerms} {q : JuryPool} {now : Turn} {q₁ q₂ : Nat}

/-- One more test of the terms: `before` says whether an earlier one failed, and then this one is skipped. -/
local macro "test_of" name:ident fn:num next:num ":" b:term : command => `(
  set_option maxRecDepth 8000 in
  /-- One test of the terms. -/
  theorem $name {before : Prop} [Decidable before] {w1 w2 w3 : U256} (hf : Free m f) (h : Row m D (termWords q₁ q₂ t)) (hr : Row m R (poolWords (some q)))
      (hb : DealTerms.fieldsBounded t) (hq : JuryPool.fieldsBounded q) (hD : D + 576 ≤ f) (hR : R + 128 ≤ f)
      (hQ : ∀ M, Grown m M f f → Enter prog ctx $next ⟨yes (before ∨ $b t q now) :: w1 :: w2 :: now.toNat.toU256 :: D.toU256 :: R.toU256 :: w3 :: ret :: s, M⟩ Q) :
      Enter prog ctx $fn ⟨yes before :: w1 :: w2 :: now.toNat.toU256 :: D.toU256 :: R.toU256 :: w3 :: ret :: s, m⟩ Q := by
    have := hf.top
    have n1 := t.payer.toNat_lt; have n2 := t.agent.toNat_lt; have n3 := t.payee.toNat_lt; have n4 := now.toNat_lt; have n5 := t.last.toNat_lt
    have n6 := t.resource.toNat_lt; have n7 := q.resource.toNat_lt
    obtain ⟨-, b1, b2, b3⟩ := hb
    have big {n : Nat} (h : n < sizeLimit) : 3 * n < 2 ^ 256 ∧ n < 2 ^ 256 := by
      have : sizeLimit = 2 ^ 112 := rfl
      omega
    obtain ⟨-, c1⟩ := big b1; obtain ⟨-, c2⟩ := big b2; obtain ⟨c4, c3⟩ := big b3; obtain ⟨-, c5⟩ := big hq
    have W : m.wordAt D = t.resource.toNat.toU256 ∧ m.wordAt (D + 32) = t.payer.toNat.toU256 ∧ m.wordAt (D + 64) = t.agent.toNat.toU256 ∧
        m.wordAt (D + 96) = t.payee.toNat.toU256 ∧ m.wordAt (D + 160) = t.amount.toU256 ∧ m.wordAt (D + 192) = t.fallback.toU256 ∧
        m.wordAt (D + 224) = t.last.toNat.toU256 ∧ m.wordAt (D + 256) = t.minPay.toU256 :=
      ⟨h 0 (by simp [termWords]), h 1 (by simp [termWords]), h 2 (by simp [termWords]), h 3 (by simp [termWords]), h 5 (by simp [termWords]),
        h 6 (by simp [termWords]), h 7 (by simp [termWords]), h 8 (by simp [termWords])⟩
    have W' : m.wordAt (R + 64) = q.resource.toNat.toU256 ∧ m.wordAt (R + 96) = q.maxDeal.toU256 :=
      ⟨hr 2 (by simp [poolWords]), hr 3 (by simp [poolWords])⟩
    by_cases hb : before
    · replace hQ := hQ m ⟨hf, Nat.le_refl _, .refl⟩
      rw [yes_congr (q := True) (iff_true_intro (.inl hb)), code $next] at hQ
      rw [yes_congr (q := True) (iff_true_intro hb)]
      revert hQ
      steps_mem [code $fn, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true]
      exact id
    · rw [yes_congr (q := False) (iff_false_intro hb)]
      simp only [hb, false_or] at hQ
      steps_mem [code $fn, W, W', low64 n1, low64 n2, low64 n3, low64' n1, low64' n2, low64' n3, low64 n4, low64' n4, low64 n5, low64' n5, low64 n6, low64' n6, low64 n7, low64' n7,
        yes_not, yes_eq, yes_lt, yes_eq_zero, zero_test, not_true_eq_false, not_false_eq_true, Nat.toU256_mul_toU256]
      first
        | exact hQ _ hf.extend
        | exact hQ _ (hf.extend.trans hf hf.extend.free.extend)
        | (rw [show Nat.toU256 (3 * t.minPay) / Nat.toU256 3 - Nat.toU256 t.minPay = 0 by
              rw [word_div c4 (by omega) (by decide), Nat.mul_div_cancel_left _ (by decide), U256.sub_self], ite_eq_left rfl]
           exact hQ _ (hf.extend.trans hf hf.extend.free.extend)))

test_of test156 156 157 : fun t _ _ => t.payee.toNat = t.payer.toNat
test_of test157 157 158 : fun t _ _ => t.payer.toNat = 2
test_of test158 158 159 : fun t _ _ => t.agent.toNat = 2
test_of test159 159 160 : fun t _ _ => t.payee.toNat = 2
test_of test160 160 161 : fun t _ _ => t.amount = 0
test_of test161 161 162 : fun t _ _ => t.amount < t.fallback
test_of test162 162 163 : fun t _ _ => t.minPay = 0
test_of test163 163 164 : fun t _ _ => t.amount < 3 * t.minPay
test_of test164 164 165 : fun t _ now => ¬ now.toNat < t.last.toNat
test_of test165 165 166 : fun t q _ => ¬ q.resource.toNat = t.resource.toNat
test_of test166 166 167 : fun t q _ => q.maxDeal < t.amount

/-- Terms are known from their bytes. -/
theorem terms_injective {t' : DealTerms} (h1 : DealTerms.fieldsBounded t) (h2 : DealTerms.fieldsBounded t')
    (h : Has (Encodable.encode t) 0 (Encodable.encode t')) : t' = t := by
  have l1 := terms_length h1.1; have l2 := terms_length h2.1
  have e : Encodable.encode t = Encodable.encode t' := by
    unfold Has at h
    rwa [List.drop_zero, l2, ← l1, List.take_length] at h
  exact (Codec.dealTerms.injective h1 h2 e).symm

/-- A deal takes bytes. -/
theorem deal_nonempty (e : Deal) : (Encodable.encode e).length ≠ 0 := by
  have h : Encodable.encode e = Encodable.encode e.terms ++ (Encodable.encode e.opened ++ (Encodable.encode e.places ++ (Encodable.encode e.accepted ++
    (Codec.offer.encode e.byPayer ++ (Codec.offer.encode e.byPayee ++ (Encodable.encode e.offered ++ (Encodable.encode e.first ++ Encodable.encode e.appeal))))))) := rfl
  rw [h]; simp only [List.length_append, number_length]; omega

/-- **The deal is written**, unless a test failed. -/
theorem begin_last {bad : Prop} [Decidable bad] {m₀ : Memory} (T : Table m₀ D C P v) (g : Grown m₀ m D f) (h : BytesIn ctx d (Encodable.encode t)) (hf : f + 2 ^ 19 < 2 ^ 64)
    (hD' : D + 960 ≤ f) (a : DealAt m D (D + 576) (D + 768) (some ⟨t, 0, 0, false, none, none, 0, none, none⟩)) (hb : DealTerms.fieldsBounded t)
    (hr : Row m R (poolWords (some q))) (hR : R + 128 ≤ D)
    (no : bad → ∀ M, Table M f C P v → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (hQ : ¬ bad → ∀ M f' P', Table M f' C P' (upd v 10 (Encodable.encode (Deal.mk t now q.places false none none 0 none none))) → f' ≤ f + 2 ^ 14 → P' 2 = P 2 →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 167 ⟨yes bad :: (Encodable.encode t).length.toU256 :: d :: now.toNat.toU256 :: D.toU256 :: R.toU256 :: (C + 320).toU256 :: ret :: s, m⟩ Q := by
  have := T.low; have := T.high
  have hh := h.high; have hs := h.short
  have n1 := now.toNat_lt; have n2 := q.places.toNat_lt
  by_cases hc : bad
  · rw [yes_congr (q := True) (iff_true_intro hc)]
    steps_mem [code 167, code 34, yes_eq_zero, not_true_eq_false]
    exact no hc m (T.grown g)
  · rw [yes_congr (q := False) (iff_false_intro hc)]
    have l1 := terms_length hb.1
    have w1 : m.wordAt (R + 32) = q.places.toNat.toU256 := hr 1 (by simp [poolWords])
    steps_mem [code 167, yes_eq_zero, not_false_eq_true, w1, low64 n1, low64' n1, low64 n2, low64' n2]
    have hd : d = d.toNat.toU256 := eq_word rfl
    rw [hd]
    generalize hM : Memory.write _ (D + 288) _ = M0
    have F := g.free
    have F0 : Free M0 f := by
      rw [← hM]
      exact ⟨by simp (disch := omega) only [wordAt_extend, wordAt_other]; exact F.ptr, F.low, F.top,
        by simp (disch := omega) only [wordAt_extend, wordAt_other]; exact F.zero⟩
    have a0 : DealAt M0 D (D + 576) (D + 768) (some ⟨t, now, q.places, false, none, none, 0, none, none⟩) := by
      rw [← hM]
      exact ⟨(((a.own.extend).set 10 (v := q.places.toNat) rfl).set 9 (v := now.toNat) rfl).to rfl,
        a.first.imp fun _ a => (a.extend.other (by rw [roundWords_length]; omega)).other (by rw [roundWords_length]; omega),
        a.appeal.imp fun _ a => (a.extend.other (by rw [roundWords_length]; omega)).other (by rw [roundWords_length]; omega)⟩
    have G0 : Grown m₀ M0 D f := ⟨F0, by omega, by rw [← hM]; exact g.same.trans (Same.extend.trans ((Same.word (by omega)).trans (.word (by omega))))⟩
    refine copy_enter F0 (by omega) (by omega) hh (by omega) fun M1 g1 k1 => ?_
    rw [slice_bytes (hd ▸ h) (by omega)] at k1
    steps_mem []
    rw [l1] at g1
    have a1 := a0.same (g1.same.part (by omega) (by omega)) (g1.same.part (by omega) (by omega)) (g1.same.part (by omega) (by omega))
    have hT : Held (M1.write f (Nat.toU256 194).toBytes) (f + 32 + (194 + 31) / 32 * 32) f (Encodable.encode t) := by
      rw [l1] at k1
      refine ⟨⟨by rw [wordAt_same rfl, l1], fun i hi => ?_⟩, k1.low, k1.high⟩
      rw [Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega)]
      exact k1.str.2 i hi
    refine dealValue_enter (d := ⟨t, now, q.places, false, none, none, 0, none, none⟩) g1.free (by omega) a1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ⟨hb, nofun, nofun⟩ hb.1 hT (by omega) (by omega) (by omega) (by omega) fun M2 f2 p2 g2 l2 l3 k2 => ?_
    steps_mem []
    have g0 : Grown M0 (M1.write f (Nat.toU256 194).toBytes) f (f + 32 + (194 + 31) / 32 * 32) := by
      exact ⟨⟨by rw [wordAt_other (by omega)]; exact g1.free.ptr, g1.free.low, g1.free.top, by rw [wordAt_other (by omega)]; exact g1.free.zero⟩, g1.le,
        g1.same.trans (.word (by omega))⟩
    exact hQ hc _ _ _ ((T.grown G0).set (i := 10) (by omega) (g0.trans F0 g2) k2 (.inl (by omega))) (by omega) rfl

/-- The law of an opened deal, where there is a pool. -/
theorem begunDeal_eq {o : Option Deal} : begunDeal now (some q) o t = if t.valid ∧ now < t.last ∧ o = none ∧ t.resource = q.resource ∧ t.amount ≤ q.maxDeal then
    some ⟨t, now, q.places, false, none, none, 0, none, none⟩ else none := by
  simp only [begunDeal, Option.bind_eq_bind, Option.bind_some, guard]
  split <;> rfl

/-- The tests are the terms' rule. -/
theorem terms_valid {o : Option Deal} : (t.valid ∧ now < t.last ∧ o = none ∧ t.resource = q.resource ∧ t.amount ≤ q.maxDeal) ↔
    ¬ (((((((((((((cellBytes o).length ≠ 0 ∨ t.payee.toNat = t.agent.toNat) ∨ t.payee.toNat = t.payer.toNat) ∨ t.payer.toNat = 2) ∨ t.agent.toNat = 2) ∨
    t.payee.toNat = 2) ∨ t.amount = 0) ∨ t.amount < t.fallback) ∨ t.minPay = 0) ∨ t.amount < 3 * t.minPay) ∨ ¬ now.toNat < t.last.toNat) ∨
    ¬ q.resource.toNat = t.resource.toNat) ∨ q.maxDeal < t.amount) := by
  have e (a b : UInt64) : a = b ↔ a.toNat = b.toNat := UInt64.toNat_inj.symm
  have c : Bridge.courtActor.toNat = 2 := rfl
  have k : o = none ↔ (cellBytes o).length = 0 := (cell_empty deal_nonempty).symm
  have aux : ∀ p a e n l x y z r r' b : Nat, ∀ k : Nat, ((¬ a = e ∧ ¬ p = e ∧ ¬ p = 2 ∧ ¬ a = 2 ∧ ¬ e = 2 ∧ 0 < x ∧ y ≤ x ∧ 0 < z ∧ 3 * z ≤ x) ∧ n < l ∧ k = 0 ∧ r = r' ∧ x ≤ b ↔
      ¬ ((((((((((((k ≠ 0 ∨ e = a) ∨ e = p) ∨ p = 2) ∨ a = 2) ∨ e = 2) ∨ x = 0) ∨ x < y) ∨ z = 0) ∨ x < 3 * z) ∨ ¬ n < l) ∨ ¬ r' = r) ∨ b < x)) := by omega
  simp only [DealTerms.valid, ne_eq, e, c, k, UInt64.lt_iff_toNat_lt]
  exact aux ..

/-- **`open`** opens the deal, if the terms allow it and there is none. -/
theorem begin_enter {o : Option Deal} (T : Table m f C P v) (hv : v 10 = cellBytes o) (hp : v 7 = cellBytes (some q)) (hr : Row m R (poolWords (some q)))
    (h : BytesIn ctx d (Encodable.encode t)) (hf : f + 2 ^ 20 < 2 ^ 64) (hR : R + 128 ≤ f) (hR' : 128 ≤ R)
    (hb : DealTerms.fieldsBounded t) (hq : JuryPool.fieldsBounded q)
    (no : begunDeal now (some q) o t = none → ∀ M f', Table M f' C P v → f' ≤ f + 960 → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (hQ : ∀ e, begunDeal now (some q) o t = some e → ∀ M f' P', Table M f' C P' (upd v 10 (Encodable.encode e)) → f' ≤ f + 2 ^ 15 → P' 2 = P 2 →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 266 ⟨C.toU256 :: R.toU256 :: d :: (Encodable.encode t).length.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have hC := T.low; have hC' := T.high; have F := T.free; have F0 := F.low; have F1 := F.top
  have n1 := t.payer.toNat_lt; have n2 := t.agent.toNat_lt; have n3 := t.payee.toNat_lt; have n4 := now.toNat_lt
  obtain ⟨u1, u2, u3, u4⟩ := T.length (i := 7) (by omega)
  have hz : (v 7).length = 60 := by rw [hp]; exact juryPool_length q
  simp only [Nat.reduceMul] at u1
  steps_mem [code 266, u1, u2, hz]
  refine newDeal_enter F.extend.free.extend.free (by omega) fun M1 g1 a1 => ?_
  steps_mem []
  refine readTerms_enter h (by omega) a1.own (fun hc => absurd ⟨t, hb, by unfold Has; rw [List.drop_zero, List.take_length]⟩ hc) fun t' M2 b2 h2 _ r2 s2 => ?_
  obtain rfl := terms_injective hb b2 h2
  have g2 : Grown m M2 f (f + 960) := by
    have k := g1.free
    have g1 := (Grown.look (a := C + 224) (k := 32) (.refl F)).trans F ((Grown.look (a := P 7) (k := 32) (.refl F.extend.free)).trans F.extend.free g1)
    exact ⟨⟨((s2 64 32 (.inl (by omega))).wordAt (by omega) (by omega)).trans k.ptr, k.low, k.top,
      ((s2 96 32 (.inl (by omega))).wordAt (by omega) (by omega)).trans k.zero⟩, g1.le, g1.same.trans (s2 _ _ (.inl (by omega)))⟩
  have T2 := T.grown g2
  obtain ⟨w1, w2, w3, w4⟩ := T2.length (i := 10) (by omega)
  simp only [Nat.reduceMul] at w1
  have W : M2.wordAt (f + 64) = t'.agent.toNat.toU256 ∧ M2.wordAt (f + 96) = t'.payee.toNat.toU256 := ⟨r2 2 (by simp [termWords]), r2 3 (by simp [termWords])⟩
  have hl : (v 10).length < 2 ^ 256 := by omega
  have at148 {q : St} : Ends prog ctx t_44de_c156 q Q ↔ Enter prog ctx 156 q Q := (code 156).symm
  have hz : (v 10).length = (cellBytes o).length := by rw [hv]
  have r3 {M : Memory} (g : Grown M2 M (f + 960) (f + 960)) : Row M f (termWords (f + 576) (f + 768) t') :=
    r2.same (g.same.part (by omega) (show f + 32 * 18 ≤ _ by omega))
  have r4 {M : Memory} (g : Grown M2 M (f + 960) (f + 960)) : Row M R (poolWords (some q)) :=
    (hr.same (g2.same.part (by omega) (show R + 32 * 4 ≤ _ by omega))).same (g.same.part (by omega) (show R + 32 * 4 ≤ _ by omega))
  -- The tests go one after another, whichever the first one finds.
  have rest {M3 : Memory} (G : Grown M2 M3 (f + 960) (f + 960)) : Enter prog ctx 156 ⟨yes ((cellBytes o).length ≠ 0 ∨ t'.payee.toNat = t'.agent.toNat) :: (Encodable.encode t').length.toU256 ::
      d :: now.toNat.toU256 :: f.toU256 :: R.toU256 :: (C + 320).toU256 :: ret :: s, M3⟩ Q := by
    refine test156 G.free (r3 G) (r4 G) hb hq (by omega) (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test157 G.free (r3 G) (r4 G) hb hq (by omega) (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test158 G.free (r3 G) (r4 G) hb hq (by omega) (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test159 G.free (r3 G) (r4 G) hb hq (by omega) (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test160 G.free (r3 G) (r4 G) hb hq (by omega) (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test161 G.free (r3 G) (r4 G) hb hq (by omega) (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test162 G.free (r3 G) (r4 G) hb hq (by omega) (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test163 G.free (r3 G) (r4 G) hb hq (by omega) (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test164 G.free (r3 G) (r4 G) hb hq (by omega) (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test165 G.free (r3 G) (r4 G) hb hq (by omega) (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test166 G.free (r3 G) (r4 G) hb hq (by omega) (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine begin_last T (g2.trans F G) h (by omega) (Nat.le_refl _) ⟨r3 G, ?_, ?_⟩ hb (r4 G) (by omega) (fun hh M t => no ?_ M _ t (by omega)) fun hh M f' P' t l => hQ _ ?_ M f' P' t (by omega)
    · exact a1.first.imp fun _ h => h.same ((s2 _ _ (.inr (Nat.le_refl _))).trans (G.same.part (by omega) (show f + 576 + 32 * 6 ≤ _ by omega)))
    · exact a1.appeal.imp fun _ h => h.same ((s2 _ _ (.inr (by omega))).trans (G.same.part (by omega) (show f + 768 + 32 * 6 ≤ _ by omega)))
    · exact begunDeal_eq.trans (ite_eq_right fun e => terms_valid.1 e hh)
    · exact begunDeal_eq.trans (ite_eq_left (terms_valid.2 hh))
  steps_mem [↓at148, w1, w2, W, low64 n2, low64 n3, yes_eq, zero_test, yes_not, hz]
  have G := (Grown.look (a := C + 320) (k := 32) (.refl g2.free)).look (a := P 10) (k := 32)
  split
  · next h =>
    have h := yes_eq_zero.1 h
    have go := rest G
    rwa [yes_congr (iff_true_intro (.inl h)), ← yes_congr (iff_true_intro h)] at go
  · next h =>
    have h := not_not.1 fun e => h (yes_eq_zero.2 e)
    have go := rest ((G.look (a := f + 64) (k := 32)).look (a := f + 96) (k := 32))
    rwa [yes_congr (or_iff_right (not_not.2 h))] at go

/-- **`open`**, whether there is a pool or not. -/
theorem begun_enter {p : Option JuryPool} {o : Option Deal} (T : Table m f C P v) (hv : v 10 = cellBytes o) (hp : v 7 = cellBytes p) (hr : Row m R (poolWords p))
    (h : BytesIn ctx d (Encodable.encode t)) (hf : f + 2 ^ 20 < 2 ^ 64) (hR : R + 128 ≤ f) (hR' : 128 ≤ R)
    (hb : DealTerms.fieldsBounded t) (hq : ∀ q, p = some q → JuryPool.fieldsBounded q)
    (no : begunDeal now p o t = none → ∀ M f', Table M f' C P v → f' ≤ f + 960 → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (hQ : ∀ e, begunDeal now p o t = some e → ∀ M f' P', Table M f' C P' (upd v 10 (Encodable.encode e)) → f' ≤ f + 2 ^ 15 → P' 2 = P 2 →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 266 ⟨C.toU256 :: R.toU256 :: d :: (Encodable.encode t).length.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  cases p with
  | some q => exact begin_enter T hv hp hr h hf hR hR' hb (hq q rfl) no hQ
  | none =>
    have := T.low; have := T.high; have := T.free.top
    obtain ⟨u1, u2, u3, u4⟩ := T.length (i := 7) (by omega)
    have hz : (v 7).length = 0 := by rw [hp]; rfl
    simp only [Nat.reduceMul] at u1
    steps_mem [code 266, code 53, u1, u2, hz]
    exact no rfl _ _ T.extend.extend (by omega)

/-- What the fields of an opened deal are. -/
theorem openDeal_fields {number : UInt64} (hx : xs = Codec.dealAction.encodeFields (.openDeal number t)) (hb : DealTerms.fieldsBounded t) :
    Tagged xs 0 0 8 number.toNat ∧ Tagged xs 59 0 8 t.payer.toNat ∧ xs.length = 203 ∧ xs.drop 9 = Encodable.encode t := by
  have e : xs = Encodable.encode number ++ Encodable.encode t := hx
  have l := terms_length hb.1
  have hx' := hx
  rw [has_all, encode_deal] at hx
  simp only [has_both, number_length, Nat.zero_add] at hx
  have g := (terms_place hb.1).2 hx.1.2
  refine ⟨number_iff.2 hx.1.1, g.2.2.1, by rw [e, List.length_append, l, number_length], ?_⟩
  rw [e]; exact List.drop_left' (number_length _)

/-- The count as the contract keeps it. -/
theorem count_word {o : Option UInt64} {n : UInt64} : o.elim 0 (·.toNat) = n.toNat ↔ n = o.getD 0 := by
  cases o with
  | none => exact eq_comm.trans (UInt64.toNat_inj (b := 0))
  | some x => exact eq_comm.trans UInt64.toNat_inj

set_option maxRecDepth 8000 in
/-- **`_openDeal`** is the law. -/
theorem openDeal_enter {number : UInt64} {signer : ActorId} {O : Nat} {c : DealCells} (w : Desk m f C P v O c) (hv : v = c.values) (h : BytesIn ctx d xs)
    (hx : xs = Codec.dealAction.encodeFields (.openDeal number t)) (hb : DealTerms.fieldsBounded t) (hq : ∀ q, c.pool = some q → JuryPool.fieldsBounded q)
    (hf : f + 2 ^ 20 < 2 ^ 64) (hQ : DealLawful Q s f C c (dealLaw now signer c (.openDeal number t))) :
    Enter prog ctx 311 ⟨C.toU256 :: O.toU256 :: d :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  obtain ⟨x0, x1, l, e⟩ := openDeal_fields hx hb
  have hlow := w.table.low; have := w.low; have := w.high; have := w.table.free.top
  have ls := signer.toNat_lt; have ln := now.toNat_lt; have lm := number.toNat_lt; have lp := t.payer.toNat_lt
  steps_mem [code 311]
  refine readUint0_enter h (fun hc => absurd ⟨_, x0⟩ hc) fun n hn => ?_
  obtain rfl := hn.inj x0
  have hh := h.high; have hs := h.short
  have s1 : (d + Nat.toU256 9).toNat = d.toNat + 9 := by rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega
  have hd : BytesIn ctx (d + Nat.toU256 9) (Encodable.encode t) := e ▸ h.from s1 (by omega)
  have lt := terms_length hb.1
  have c1 : ~~~Nat.toU256 8 + Nat.toU256 203 = Nat.toU256 194 := by decide +kernel
  have c2 : (Nat.toU256 9).gtCheck (Nat.toU256 203) = 0 := by decide +kernel
  have W := w.words
  have w96 : m.wordAt (96 + O) = (c.count.elim 0 (·.toNat)).toU256 := by rw [Nat.add_comm]; exact W.2.2.2.2
  have lc : c.count.elim 0 (·.toNat) < 2 ^ 64 := by cases c.count with
    | none => exact Nat.two_pow_pos _
    | some x => exact x.toNat_lt
  have mx : Nat.toU256 1 <<< 64 - Nat.toU256 1 = (2 ^ 64 - 1).toU256 := by decide +kernel
  have mi : number.toNat.toU256.eqCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = yes (number.toNat = 2 ^ 64 - 1) := by rw [mx, yes_eq (by omega) (by omega)]
  have eq : dealLaw now signer c (.openDeal number t) = if signer = t.payer ∧ number = c.count.getD 0 ∧ number.toNat + 1 < 2 ^ 64 then
      (begunDeal now c.pool c.deal t).map fun d => { c with deal := some d, count := some (number + 1) } else none := by
    simp only [dealLaw, Option.bind_eq_bind, guard]
    split
    · cases begunDeal now c.pool c.deal t <;> rfl
    · rfl
  rw [eq] at hQ
  have x2 : Tagged (Encodable.encode t) 50 0 8 t.payer.toNat := by
    have := ((terms_place (xs := Encodable.encode t) (o := 0) hb.1).2 (by unfold Has; rw [List.drop_zero, List.take_length])).2.2.1
    rwa [Nat.zero_add] at this
  rw [l]
  have c6 : Nat.toU256 9 + d = d + Nat.toU256 9 := U256.add_comm ..
  steps_mem [c1, c2, c6]
  rw [← lt]
  refine number50_enter hd x2 ?_
  by_cases a1 : signer.toNat = t.payer.toNat
  · by_cases a2 : c.count.elim 0 (·.toNat) = number.toNat
    · by_cases a3 : number.toNat = 2 ^ 64 - 1
      · steps_mem [low64 ls, low64' ls, low64 lp, low64' lp, yes_eq, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, W, w96, low64 lc, low64' lc, low64' lm, low64 lm, mi, a1, a2, eq_true a3, code 65, code 86, code 87, code 88]
        exact hQ.no (ite_eq_right fun e => by have := e.2.2; omega) (hv ▸ w.table.extend) (by omega)
      · steps_mem [low64 ls, low64' ls, low64 lp, low64' lp, yes_eq, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, W, w96, low64 lc, low64' lc, low64' lm, low64 lm, mi, a1, a2, a3, code 65, code 86, code 87, code 88]
        have g : signer = t.payer ∧ number = c.count.getD 0 ∧ number.toNat + 1 < 2 ^ 64 := ⟨UInt64.toNat_inj.1 a1, count_word.1 a2, by omega⟩
        rw [ite_eq_left g] at hQ
        refine begun_enter (p := c.pool) w.table.extend.extend (by rw [hv]; rfl) (by rw [hv]; rfl) w.opened.pool.extend.extend hd hf (by omega) (by omega) hb hq (fun e M f' T l => ?_) fun e he M f' P' T l _ => ?_
        · steps_mem [code 88, code 65]
          exact hQ.no (by rw [e]; rfl) (hv ▸ T) (by omega)
        · steps_mem [code 88, code 65, succ_enter (show number.toNat + 1 < 2 ^ 64 by omega), low64 (show number.toNat + 1 < 2 ^ 64 by omega)]
          refine made_enter T.free (by omega) (by omega) fun M2 g2 k2 => ?_
          steps_mem []
          have ms : (number + 1).toNat = number.toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by have : (1 : UInt64).toNat = 1 := rfl; omega)
          refine hQ.yes (by rw [he]; rfl) (T.set (i := 9) (by omega) g2 k2 (.inl (Nat.le_refl _))) ?_ (by omega)
          rw [hv, ← ms]
          exact (congrArg (upd · 9 _) values_deal).trans values_count
    · have a2' : ¬ number.toNat = c.count.elim 0 (·.toNat) := fun e => a2 e.symm
      steps_mem [low64 ls, low64' ls, low64 lp, low64' lp, yes_eq, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, W, w96, low64 lc, low64' lc, low64' lm, low64 lm, mi, a1, a2', code 65, code 86, code 87, code 88]
      exact hQ.no (ite_eq_right fun e => a2 (count_word.2 e.2.1)) (hv ▸ w.table.extend) (by omega)
  · steps_mem [low64 ls, low64' ls, low64 lp, low64' lp, yes_eq, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, W, w96, low64 lc, low64' lc, low64' lm, low64 lm, mi, a1, code 65, code 86, code 87, code 88]
    exact hQ.no (ite_eq_right fun e => a1 (congrArg _ e.1)) (hv ▸ w.table) (by omega)

end Knomosis.StepLaws
