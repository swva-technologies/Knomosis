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

/-!
Knomosis.StepLaws.DealNew: opening a deal, whoever pays (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.Deals LegalKernel.Governance LegalKernel.Authority
open LegalKernel.Swaps (sizeLimit)
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' : Memory} {s : List U256} {d ret : U256} {xs : List UInt8} {f f' C D : Nat} {P : Nat → Nat}
  {v : Nat → List UInt8} {t : DealTerms} {now : Turn} {q₁ q₂ : Nat}

/-- One more test of the terms: `before` says whether an earlier one failed, and then this one is skipped. -/
local macro "test_of" name:ident fn:num next:num last:num ":" b:term : command => `(
  /-- One test of the terms. -/
  theorem $name {before : Prop} [Decidable before] {w1 w2 w3 : U256} (hf : Free m f) (h : Row m D (termWords q₁ q₂ t)) (hb : DealTerms.fieldsBounded t)
      (hD : D + 512 ≤ f)
      (hQ : ∀ M, Grown m M f f → Enter prog ctx $next ⟨(if $last = 0 then now.toNat.toU256 else Nat.toU256 0) :: yes (before ∨ $b t now) :: w1 :: D.toU256 :: w2 :: w3 :: ret :: s, M⟩ Q) :
      Enter prog ctx $fn ⟨now.toNat.toU256 :: yes before :: w1 :: D.toU256 :: w2 :: w3 :: ret :: s, m⟩ Q := by
    have := hf.top
    have n1 := t.payer.toNat_lt; have n2 := t.agent.toNat_lt; have n3 := t.payee.toNat_lt; have n4 := now.toNat_lt; have n5 := t.last.toNat_lt
    obtain ⟨-, b1, b2, b3⟩ := hb
    have big {n : Nat} (h : n < sizeLimit) : 3 * n < 2 ^ 256 ∧ n < 2 ^ 256 := by
      have : sizeLimit = 2 ^ 112 := rfl
      omega
    obtain ⟨-, c1⟩ := big b1; obtain ⟨-, c2⟩ := big b2; obtain ⟨c4, c3⟩ := big b3
    have W : m.wordAt (D + 32) = t.payer.toNat.toU256 ∧ m.wordAt (D + 64) = t.agent.toNat.toU256 ∧ m.wordAt (D + 96) = t.payee.toNat.toU256 ∧
        m.wordAt (D + 160) = t.amount.toU256 ∧ m.wordAt (D + 192) = t.fallback.toU256 ∧ m.wordAt (D + 224) = t.last.toNat.toU256 ∧
        m.wordAt (D + 256) = t.minPay.toU256 :=
      ⟨h 1 (by simp [termWords]), h 2 (by simp [termWords]), h 3 (by simp [termWords]), h 5 (by simp [termWords]), h 6 (by simp [termWords]),
        h 7 (by simp [termWords]), h 8 (by simp [termWords])⟩
    by_cases hb : before
    · replace hQ := hQ m ⟨hf, Nat.le_refl _, .refl⟩
      rw [yes_congr (q := True) (iff_true_intro (.inl hb)), code $next] at hQ
      rw [yes_congr (q := True) (iff_true_intro hb)]
      revert hQ
      steps_mem [code $fn, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true]
      exact id
    · rw [yes_congr (q := False) (iff_false_intro hb)]
      simp only [hb, false_or] at hQ
      steps_mem [code $fn, W, low64 n1, low64 n2, low64 n3, low64' n1, low64' n2, low64' n3, low64 n4, low64 n5, yes_not, yes_eq, yes_lt, yes_eq_zero, zero_test,
        not_true_eq_false, not_false_eq_true, Nat.toU256_mul_toU256]
      first
        | exact hQ _ hf.extend
        | exact hQ _ (hf.extend.trans hf hf.extend.free.extend)
        | (rw [show Nat.toU256 (3 * t.minPay) / Nat.toU256 3 - Nat.toU256 t.minPay = 0 by
              rw [word_div c4 (by omega) (by decide), Nat.mul_div_cancel_left _ (by decide), U256.sub_self], ite_eq_left rfl]
           exact hQ _ (hf.extend.trans hf hf.extend.free.extend)))

test_of test146 146 147 0 : fun t _ => t.payee.toNat = t.payer.toNat
test_of test147 147 148 0 : fun t _ => 2 = t.payer.toNat
test_of test148 148 149 0 : fun t _ => 2 = t.agent.toNat
test_of test149 149 150 0 : fun t _ => 2 = t.payee.toNat
test_of test150 150 151 0 : fun t _ => t.amount = 0
test_of test151 151 152 0 : fun t _ => t.amount < t.fallback
test_of test152 152 153 0 : fun t _ => t.minPay = 0
test_of test153 153 154 0 : fun t _ => t.amount < 3 * t.minPay
test_of test154 154 155 1 : fun t now => ¬ now.toNat < t.last.toNat

/-- Terms are known from their bytes. -/
theorem terms_injective {t' : DealTerms} (h1 : DealTerms.fieldsBounded t) (h2 : DealTerms.fieldsBounded t')
    (h : Has (Encodable.encode t) 0 (Encodable.encode t')) : t' = t := by
  have l1 := terms_length h1.1; have l2 := terms_length h2.1
  have e : Encodable.encode t = Encodable.encode t' := by
    unfold Has at h
    rwa [List.drop_zero, l2, ← l1, List.take_length] at h
  have r1 := dealTerms_roundtrip t [] h1
  have r2 := dealTerms_roundtrip t' [] h2
  rw [e, r2] at r1
  injection r1 with r; injection r

/-- **The deal is written**, unless a test failed. -/
theorem begin_last {bad : Prop} [Decidable bad] {x : U256} (T : Table m f C P v) (h : BytesIn ctx d (Encodable.encode t)) (hf : f + 2 ^ 19 < 2 ^ 64)
    (hD : C + 384 ≤ D) (hD' : D + 960 ≤ f) (a : DealAt m D (D + 512) (D + 736) (some ⟨t, false, none, none, 0, none, none⟩)) (hb : DealTerms.fieldsBounded t)
    (no : bad → ∀ M, Table M f C P v → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (hQ : ¬ bad → ∀ M f' P', Table M f' C P' (upd v 10 (Encodable.encode (Deal.mk t false none none 0 none none))) → f' ≤ f + 2 ^ 14 → P' 2 = P 2 →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 155 ⟨x :: yes bad :: (Encodable.encode t).length.toU256 :: D.toU256 :: d :: (C + 320).toU256 :: ret :: s, m⟩ Q := by
  have := T.low
  have hh := h.high; have hs := h.short
  by_cases hc : bad
  · rw [yes_congr (q := True) (iff_true_intro hc)]
    steps_mem [code 155, code 29, yes_eq_zero, not_true_eq_false]
    exact no hc m T
  · rw [yes_congr (q := False) (iff_false_intro hc)]
    have l1 := terms_length hb.1
    steps_mem [code 155, yes_eq_zero, not_false_eq_true]
    have hd : d = d.toNat.toU256 := eq_word rfl
    rw [hd]
    refine copy_enter T.free (by omega) (by omega) hh (by omega) fun M1 g1 k1 => ?_
    rw [slice_bytes (hd ▸ h) (by omega)] at k1
    steps_mem []
    rw [l1] at g1
    have a1 := a.same (g1.same.part (by omega) (by omega)) (g1.same.part (by omega) (by omega)) (g1.same.part (by omega) (by omega))
    have hT : Held (M1.write f (Nat.toU256 194).toBytes) (f + 32 + (194 + 31) / 32 * 32) f (Encodable.encode t) := by
      rw [l1] at k1
      refine ⟨⟨by rw [wordAt_same rfl, l1], fun i hi => ?_⟩, k1.low, k1.high⟩
      rw [Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega)]
      exact k1.str.2 i hi
    refine dealValue_enter (d := ⟨t, false, none, none, 0, none, none⟩) g1.free (by omega) a1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ⟨hb, nofun, nofun⟩ hb.1 hT (by omega) (by omega) (by omega) (by omega) fun M2 f2 p2 g2 l2 l3 k2 => ?_
    steps_mem []
    have g0 : Grown m (M1.write f (Nat.toU256 194).toBytes) f (f + 32 + (194 + 31) / 32 * 32) := by
      exact ⟨⟨by rw [wordAt_other (by omega)]; exact g1.free.ptr, g1.free.low, g1.free.top, by rw [wordAt_other (by omega)]; exact g1.free.zero⟩, g1.le,
        g1.same.trans (.word (by omega))⟩
    exact hQ hc _ _ _ (T.set (i := 10) (by omega) (g0.trans T.free g2) k2 (.inl (by omega))) (by omega) rfl

/-- A deal takes bytes. -/
theorem deal_nonempty (e : Deal) : (Encodable.encode e).length ≠ 0 := by
  have h : Encodable.encode e = Encodable.encode e.terms ++ (Encodable.encode e.accepted ++ (encodeOffer e.byPayer ++ (encodeOffer e.byPayee ++
    (Encodable.encode e.offered ++ (Encodable.encode e.first ++ Encodable.encode e.appeal))))) := rfl
  rw [h]; simp only [List.length_append, encodeOffer, amount_length]; omega

/-- The tests are the terms' rule. -/
theorem terms_valid : t.valid ∧ now < t.last ↔ ¬ (((((((((t.payee.toNat = t.agent.toNat ∨ t.payee.toNat = t.payer.toNat) ∨ 2 = t.payer.toNat) ∨ 2 = t.agent.toNat) ∨
    2 = t.payee.toNat) ∨ t.amount = 0) ∨ t.amount < t.fallback) ∨ t.minPay = 0) ∨ t.amount < 3 * t.minPay) ∨ ¬ now.toNat < t.last.toNat) := by
  have e (a b : UInt64) : a = b ↔ a.toNat = b.toNat := UInt64.toNat_inj.symm
  have c : Bridge.courtActor.toNat = 2 := rfl
  have aux : ∀ p a e n l x y z : Nat, ((¬ a = e ∧ ¬ p = e ∧ ¬ p = 2 ∧ ¬ a = 2 ∧ ¬ e = 2 ∧ 0 < x ∧ y ≤ x ∧ 0 < z ∧ 3 * z ≤ x) ∧ n < l ↔
      ¬ (((((((((e = a ∨ e = p) ∨ 2 = p) ∨ 2 = a) ∨ 2 = e) ∨ x = 0) ∨ x < y) ∨ z = 0) ∨ x < 3 * z) ∨ ¬ n < l)) := by omega
  simp only [DealTerms.valid, ne_eq, e, c, UInt64.lt_iff_toNat_lt]
  exact aux ..

/-- **`open`** opens the deal, if the terms allow it and there is none. -/
theorem begin_enter {o : Option Deal} (T : Table m f C P v) (hv : v 10 = cellBytes o) (h : BytesIn ctx d (Encodable.encode t)) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hb : DealTerms.fieldsBounded t)
    (no : begunDeal now o t = none → ∀ M f', Table M f' C P v → f' ≤ f + 960 → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (hQ : ∀ e, begunDeal now o t = some e → ∀ M f' P', Table M f' C P' (upd v 10 (Encodable.encode e)) → f' ≤ f + 2 ^ 15 → P' 2 = P 2 →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 247 ⟨C.toU256 :: d :: (Encodable.encode t).length.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have hC := T.low; have hC' := T.high; have F := T.free; have F0 := F.low
  have n1 := t.payer.toNat_lt; have n2 := t.agent.toNat_lt; have n3 := t.payee.toNat_lt; have n4 := now.toNat_lt
  steps_mem [code 247]
  refine newDeal_enter F (by omega) fun M1 g1 a1 => ?_
  steps_mem []
  refine readTerms_enter h (by omega) a1.own (fun hc => absurd ⟨t, hb, by unfold Has; rw [List.drop_zero, List.take_length]⟩ hc) fun t' M2 b2 h2 _ r2 s2 => ?_
  obtain rfl := terms_injective hb b2 h2
  have g2 : Grown m M2 f (f + 960) := by
    have k := g1.free
    exact ⟨⟨((s2 64 32 (.inl (by omega))).wordAt (by omega) (by omega)).trans k.ptr, k.low, k.top,
      ((s2 96 32 (.inl (by omega))).wordAt (by omega) (by omega)).trans k.zero⟩, g1.le, g1.same.trans (s2 _ _ (.inl (by omega)))⟩
  have T2 := T.grown g2
  obtain ⟨w1, w2, w3, w4⟩ := T2.length (i := 10) (by omega)
  simp only [Nat.reduceMul] at w1
  have W : M2.wordAt (f + 64) = t'.agent.toNat.toU256 ∧ M2.wordAt (f + 96) = t'.payee.toNat.toU256 := ⟨r2 2 (by simp [termWords]), r2 3 (by simp [termWords])⟩
  have hl : (v 10).length < 2 ^ 256 := by omega
  cases o with
  | some e =>
    have hz : (v 10).length ≠ 0 := by rw [hv]; exact deal_nonempty e
    steps_mem [w1, w2, hz, zero_test, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, code 29]
    exact no (by simp [begunDeal]) _ _ T2.extend.extend (Nat.le_refl _)
  | none =>
    have hz : (v 10).length = 0 := by rw [hv]; rfl
    steps_mem [w1, w2, hz, W, low64 n2, low64 n3, yes_eq]
    have r3 {M : Memory} (g : Grown M2 M (f + 960) (f + 960)) : Row M f (termWords (f + 512) (f + 736) t') :=
      r2.same (g.same.part (by omega) (show f + 32 * 16 ≤ _ by omega))
    have G := (((Grown.look (a := C + 320) (k := 32) (.refl g2.free)).look (a := P 10) (k := 32)).look (a := f + 64) (k := 32)).look (a := f + 96) (k := 32)
    refine test146 G.free (r3 G) hb (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test147 G.free (r3 G) hb (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test148 G.free (r3 G) hb (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test149 G.free (r3 G) hb (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test150 G.free (r3 G) hb (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test151 G.free (r3 G) hb (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test152 G.free (r3 G) hb (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test153 G.free (r3 G) hb (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine test154 G.free (r3 G) hb (by omega) fun M3 g3 => ?_
    replace G := G.trans g2.free g3
    clear g3
    refine begin_last (T2.grown G) h (by omega) (by omega) (Nat.le_refl _) ⟨r3 G, ?_, ?_⟩ hb (fun hh M t => no ?_ M _ t (by omega)) fun hh M f' P' t l => hQ _ ?_ M f' P' t (by omega)
    · exact a1.first.imp fun _ h => h.same ((s2 _ _ (.inr (Nat.le_refl _))).trans (G.same.part (by omega) (show f + 512 + 32 * 7 ≤ _ by omega)))
    · exact a1.appeal.imp fun _ h => h.same ((s2 _ _ (.inr (by omega))).trans (G.same.part (by omega) (show f + 736 + 32 * 7 ≤ _ by omega)))
    · exact ite_eq_right fun e => (terms_valid.1 ⟨e.1, e.2.1⟩) hh
    · have e := terms_valid.2 hh
      exact ite_eq_left ⟨e.1, e.2, rfl⟩

gather_of 8 326 gather326

/-- What the fields of an opened deal are. -/
theorem openDeal_fields {number : UInt64} (hx : xs = DealAction.encodeFields (.openDeal number t)) (hb : DealTerms.fieldsBounded t) :
    Tagged xs 0 0 8 number.toNat ∧ Tagged xs 59 0 8 t.payer.toNat ∧ xs.length = 203 ∧ xs.drop 9 = Encodable.encode t := by
  have e : xs = Encodable.encode number ++ Encodable.encode t := hx
  have l := terms_length hb.1
  have hx' := hx
  rw [has_all, DealAction.encodeFields] at hx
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
    (hx : xs = DealAction.encodeFields (.openDeal number t)) (hb : DealTerms.fieldsBounded t) (hf : f + 2 ^ 20 < 2 ^ 64)
    (hQ : DealLawful Q s f C c (dealLaw now signer c (.openDeal number t))) :
    Enter prog ctx 301 ⟨C.toU256 :: O.toU256 :: d :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  obtain ⟨x0, x1, l, e⟩ := openDeal_fields hx hb
  have hlow := w.table.low; have := w.low; have := w.high; have := w.table.free.top
  have ls := signer.toNat_lt; have ln := now.toNat_lt; have lm := number.toNat_lt; have lp := t.payer.toNat_lt
  obtain ⟨i1, i2, i3, i4, i5⟩ := x1.seen h (by omega)
  replace i3 : _ = Nat.toU256 0 := i3
  simp only [Nat.reduceAdd] at i2 i4 i5
  steps_mem [code 301]
  refine readUint0_enter h (fun hc => absurd ⟨_, x0⟩ hc) fun n hn => ?_
  obtain rfl := hn.inj x0
  have hh := h.high; have hs := h.short
  have s1 : (d + Nat.toU256 9).toNat = d.toNat + 9 := by rw [U256.toNat_add, toNat_word (by omega), Nat.lowBits_eq]; omega
  have hd : BytesIn ctx (d + Nat.toU256 9) (Encodable.encode t) := e ▸ h.from s1 (by omega)
  have lt := terms_length hb.1
  have c1 : ~~~Nat.toU256 8 + Nat.toU256 203 = Nat.toU256 194 := by decide +kernel
  have c2 : (Nat.toU256 9).gtCheck (Nat.toU256 203) = 0 := by decide +kernel
  have c3 : ((Nat.toU256 50).ltCheck (Nat.toU256 194)).eqCheck 0 = 0 := by decide +kernel
  have c4 : (Nat.toU256 59).gtCheck (Nat.toU256 194) = 0 := by decide +kernel
  have c5 : d + Nat.toU256 9 + Nat.toU256 50 = d + Nat.toU256 59 := U256.toNat_inj _ _ (by
    rw [U256.toNat_add, U256.toNat_add d (Nat.toU256 59), s1, toNat_word (by omega), toNat_word (by omega)])
  have W := w.words
  have w96 : m.wordAt (96 + O) = (c.count.elim 0 (·.toNat)).toU256 := by rw [Nat.add_comm]; exact W.2.2.2.2
  have lc : c.count.elim 0 (·.toNat) < 2 ^ 64 := by cases c.count with
    | none => exact Nat.two_pow_pos _
    | some x => exact x.toNat_lt
  have mx : Nat.toU256 1 <<< 64 - Nat.toU256 1 = (2 ^ 64 - 1).toU256 := by decide +kernel
  have mi : number.toNat.toU256.eqCheck (Nat.toU256 1 <<< 64 - Nat.toU256 1) = yes (number.toNat = 2 ^ 64 - 1) := by rw [mx, yes_eq (by omega) (by omega)]
  have eq : dealLaw now signer c (.openDeal number t) = if signer = t.payer ∧ number = c.count.getD 0 ∧ number.toNat + 1 < 2 ^ 64 then
      (begunDeal now c.deal t).map fun d => { c with deal := some d, count := some (number + 1) } else none := by
    simp only [dealLaw, Option.bind_eq_bind, guard]
    split
    · cases begunDeal now c.deal t <;> rfl
    · rfl
  rw [eq] at hQ
  rw [l]
  steps_mem [c1, c2, c3, c4, c5, i3]
  refine (gather326 7 1 rfl).2 ?_
  by_cases a1 : signer.toNat = t.payer.toNat
  · by_cases a2 : c.count.elim 0 (·.toNat) = number.toNat
    · by_cases a3 : number.toNat = 2 ^ 64 - 1
      · steps_mem [code 326, i4, i5, low64 ls, low64 lp, yes_eq, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, W, w96, low64 lc, low64' lm, low64 lm, mi, a1, a2, eq_true a3, code 45, code 69, code 70, code 71]
        exact hQ.no (ite_eq_right fun e => by have := e.2.2; omega) (hv ▸ w.table.extend) (by omega)
      · steps_mem [code 326, i4, i5, low64 ls, low64 lp, yes_eq, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, W, w96, low64 lc, low64' lm, low64 lm, mi, a1, a2, a3, code 45, code 69, code 70, code 71]
        rw [← lt]
        have g : signer = t.payer ∧ number = c.count.getD 0 ∧ number.toNat + 1 < 2 ^ 64 := ⟨UInt64.toNat_inj.1 a1, count_word.1 a2, by omega⟩
        rw [ite_eq_left g] at hQ
        refine begin_enter w.table.extend (by rw [hv]; rfl) hd hf hb (fun e M f' T l => ?_) fun e he M f' P' T l _ => ?_
        · steps_mem [code 71, code 45]
          exact hQ.no (by rw [e]; rfl) (hv ▸ T) (by omega)
        · steps_mem [code 71, code 45, succ_enter (show number.toNat + 1 < 2 ^ 64 by omega), low64 (show number.toNat + 1 < 2 ^ 64 by omega)]
          refine made_enter T.free (by omega) (by omega) fun M2 g2 k2 => ?_
          steps_mem []
          have ms : (number + 1).toNat = number.toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by have : (1 : UInt64).toNat = 1 := rfl; omega)
          refine hQ.yes (by rw [he]; rfl) (T.set (i := 9) (by omega) g2 k2 (.inl (Nat.le_refl _))) ?_ (by omega)
          rw [hv, ← ms]
          exact (congrArg (upd · 9 _) values_deal).trans values_count
    · steps_mem [code 326, i4, i5, low64 ls, low64 lp, yes_eq, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, W, w96, low64 lc, low64' lm, low64 lm, mi, a1, a2, code 45, code 69, code 70, code 71]
      exact hQ.no (ite_eq_right fun e => a2 (count_word.2 e.2.1)) (hv ▸ w.table.extend) (by omega)
  · steps_mem [code 326, i4, i5, low64 ls, low64 lp, yes_eq, yes_not, yes_eq_zero, not_true_eq_false, not_false_eq_true, W, w96, low64 lc, low64' lm, low64 lm, mi, a1, code 45, code 69, code 70, code 71]
    exact hQ.no (ite_eq_right fun e => a1 (congrArg _ e.1)) (hv ▸ w.table) (by omega)

end Knomosis.StepLaws
