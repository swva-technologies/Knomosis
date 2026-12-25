-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Pays



/-!
Knomosis.StepVMRoot.Step: `StepPlan.planStep` from the deployed bytes, up to the
call of the laws of rooms and swaps (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.FaultProof.StepVMCoherence LegalKernel.Encoding

variable {ctx : CallContext} {Q : Res → Prop} {m M : Memory} {s : List U256} {f p q f' r n : Nat}
  {recipient units signer charge poster pay : Nat} {rs : Nat → List UInt8} {o : U256}

/-- Whether everything fits, written. -/
theorem Planned.fitted {bal0 bal1 bal2 fits applies ok : Nat} (hf : Free m f)
    (h : Planned m M f p f' r bal0 bal1 bal2 fits applies recipient units signer charge poster pay rs) :
    Planned m (M.write (p + 160) (Nat.toU256 ok).toBytes) f p f' r bal0 bal1 bal2 ok applies
      recipient units signer charge poster pay rs := by
  have c0 := hf.low
  have c1 := h.low
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.plan
  refine h.set hf (Same.write (.inl (by omega)))
    (Same.write (.inr (by rw [U256.length_toBytes]; omega))) h.records ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := omega) only [wordAt_other, wordAt_same, *]

/-- The plan's `fits`, stored; the plan is returned as it is when it is zero. -/
theorem fits_store {d l k laws pos o' n' a ret : U256} {W : Prop} [Decidable W] (hf : Free m f)
    (h : Planned m M f p f' r 0 0 0 0 0 recipient units signer charge poster pay rs)
    (ht : f' < 2 ^ 64)
    (hsig : ∀ {M : Memory} {ret : U256} {s : List U256} {Q : Res → Prop},
      Enter prog ctx 114 ⟨(a + Nat.toU256 64) :: ret :: s, M⟩ Q ↔ Q (.returned ⟨signer.toU256 :: s, M⟩))
    (hno : ¬ W → ∀ M', Planned m M' f p f' r 0 0 0 0 0 recipient units signer charge poster pay rs →
      Q (.returned ⟨p.toU256 :: s, M'⟩))
    (hyes : W → ∀ M', Planned m M' f p f' r 0 0 0 1 0 recipient units signer charge poster pay rs →
      Ends prog ctx t_276b_c48 ⟨signer.toU256 :: q.toU256 :: d :: l :: k :: laws ::
        Nat.toU256 224 :: pos :: n' :: o' :: a :: ret :: p.toU256 :: s, M'⟩ Q) :
    Enter prog ctx 48 ⟨yes W :: p.toU256 :: q.toU256 :: d :: l :: k :: laws :: Nat.toU256 224 ::
      pos :: n' :: o' :: a :: ret :: p.toU256 :: s, M⟩ Q := by
  have c0 := hf.low
  have c1 := h.low
  have c2 := h.high
  by_cases hW : W
  · have h1 : ¬ Nat.toU256 1 = 0 := by decide +kernel
    have h2 : ((Nat.toU256 1).eqCheck 0).eqCheck 0 = Nat.toU256 1 := by decide +kernel
    have h3 : ¬ (Nat.toU256 1).eqCheck 0 ≠ 0 := by decide +kernel
    rw [show yes W = Nat.toU256 1 by rw [yes, ite_eq_left hW]]
    steps_mem [code 48, h2, h3, ite_true, ite_false]
    refine hsig.2 ?_
    exact hyes hW _ (h.fitted hf)
  · rw [show yes W = Nat.toU256 0 by rw [yes, ite_eq_right hW]]
    have h2 : ((Nat.toU256 0).eqCheck 0).eqCheck 0 = Nat.toU256 0 := by decide +kernel
    have h3 : (Nat.toU256 0).eqCheck 0 ≠ 0 := by decide +kernel
    steps_mem [code 48, h2, h3, ite_true, ite_false]
    exact hno hW _ (h.fitted hf)

set_option maxRecDepth 4000 in
/-- **Whether everything the step writes fits**: the action's own cells, then the two budgets it
credits. -/
theorem all_fit {d l k laws pos a ret : U256} {W : Prop} [Decidable W] (hf : Free m f)
    (h : Planned m M f p f' r 0 0 0 0 0 recipient units signer charge poster pay rs)
    (ht : f' + 2 ^ 34 < 2 ^ 64) (hn : n < 2 ^ 63) (hcd : ctx.calldata.length < 2 ^ 32)
    (hsig : ∀ {M : Memory} {ret : U256} {s : List U256} {Q : Res → Prop},
      Enter prog ctx 114 ⟨(a + Nat.toU256 64) :: ret :: s, M⟩ Q ↔ Q (.returned ⟨signer.toU256 :: s, M⟩))
    (hpost : ∀ {M : Memory} {ret : U256} {s : List U256} {Q : Res → Prop},
      Enter prog ctx 114 ⟨(a + Nat.toU256 160) :: ret :: s, M⟩ Q ↔ Q (.returned ⟨poster.toU256 :: s, M⟩))
    (hpay : wordOf ctx (a + Nat.toU256 192).toNat = pay.toU256)
    (b1 : recipient < 2 ^ 64) (b2 : units < 2 ^ 256) (b3 : poster < 2 ^ 64) (b4 : pay < 2 ^ 256)
    (hr : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z))
    (hr1 : W → units ≠ 0 → (∀ i < n, ¬ Is ctx o (Nat.toU256 13) recipient.toU256 0 i) → ∀ z, Q (.reverted z))
    (hr2 : W → pay ≠ 0 → (∀ i < n, ¬ Is ctx o (Nat.toU256 13) poster.toU256 0 i) → ∀ z, Q (.reverted z))
    (hno : ∀ M' f'' v1 v2, f'' ≤ f' + 2 ^ 33 + 128 →
      (W → units ≠ 0 → units < 2 ^ 64 → pay < 2 ^ 64 → BudgetIs ctx o n recipient v1) →
      (W → HasRoom units recipient v1 recipient units poster pay →
        pay ≠ 0 → units < 2 ^ 64 → pay < 2 ^ 64 → BudgetIs ctx o n poster v2) →
      ¬ (W ∧ HasRoom units recipient v1 recipient units poster pay ∧
        HasRoom pay poster v2 recipient units poster pay) →
      Planned m M' f p f'' r 0 0 0 0 0 recipient units signer charge poster pay rs →
      Q (.returned ⟨p.toU256 :: s, M'⟩))
    (hyes : ∀ M' f'' v1 v2, f'' ≤ f' + 2 ^ 33 + 128 →
      (units ≠ 0 → units < 2 ^ 64 → pay < 2 ^ 64 → BudgetIs ctx o n recipient v1) →
      (pay ≠ 0 → units < 2 ^ 64 → pay < 2 ^ 64 → BudgetIs ctx o n poster v2) →
      W → HasRoom units recipient v1 recipient units poster pay →
      HasRoom pay poster v2 recipient units poster pay →
      Planned m M' f p f'' r 0 0 0 1 0 recipient units signer charge poster pay rs →
      Ends prog ctx t_276b_c48 ⟨signer.toU256 :: q.toU256 :: d :: l :: k :: laws ::
        Nat.toU256 224 :: pos :: n.toU256 :: o :: a :: ret :: p.toU256 :: s, M'⟩ Q) :
    Then prog ctx t_2741_c158 Q (.returned ⟨yes W :: units.toU256 :: o :: n.toU256 ::
      recipient.toU256 :: p.toU256 :: q.toU256 :: d :: l :: k :: laws :: Nat.toU256 224 :: pos ::
      n.toU256 :: o :: a :: ret :: p.toU256 :: s, M⟩) := by
  have c0 := hf.low
  have c1 := h.low
  have c2 := h.high
  have at_x {q' : St} : Ends prog ctx t_2748_c47 q' Q ↔ Enter prog ctx 47 q' Q :=
    (Enter.of (show prog[47]? = some t_2748_c47 from rfl)).symm
  have at_y {q' : St} : Ends prog ctx t_2752_c48 q' Q ↔ Enter prog ctx 48 q' Q :=
    (Enter.of (show prog[48]? = some t_2752_c48 from rfl)).symm
  -- The last question, once the first two are answered.
  have second : ∀ (V : Prop) [Decidable V] N g v1, g ≤ f' + 2 ^ 32 + 64 →
      (W → units ≠ 0 → units < 2 ^ 64 → pay < 2 ^ 64 → BudgetIs ctx o n recipient v1) →
      (V ↔ W ∧ HasRoom units recipient v1 recipient units poster pay) →
      Planned m N f p g r 0 0 0 0 0 recipient units signer charge poster pay rs → ∀ j1 j2 j3 j4,
      Enter prog ctx 47 ⟨j1 :: j2 :: j3 :: j4 :: yes V :: p.toU256 :: q.toU256 :: d :: l :: k :: laws ::
        Nat.toU256 224 :: pos :: n.toU256 :: o :: a :: ret :: p.toU256 :: s, N⟩ Q := by
    intro V _ N g v1 hg hv1 hV hN j1 j2 j3 j4
    have c3 := hN.high
    by_cases hv : V
    · obtain ⟨hw, hr1'⟩ := hV.1 hv
      steps_mem [code 47, yes_eq_zero, hv, not_true_eq_false, ite_false, hN.plan.budget, hpost, hpay, ↓at_y]
      have h' := hN.grow hf (hN.grown.free.extend (a := p + 96) (n := 32))
      refine credit_fits h'.grown.free (by omega) h'.moves (by omega) (by omega) hn hcd b3 b4 b1 b2 b3 b4
        (fun hc z => ?_) (fun h0 hc z => ?_) fun M' g2 v2 g1 hg2 hv2 => ?_
      · steps [hr hc z]
      · steps [hr2 hw h0 hc z]
      steps [↓at_y]
      refine fits_store hf (h'.grow hf g1) (by omega) hsig (fun hz M2 h2 => ?_) fun hz M2 h2 => ?_
      · exact hno M2 g2 v1 v2 (by omega) hv1 (fun _ _ => hv2) (fun hh => hz hh.2.2) h2
      · exact hyes M2 g2 v1 v2 (by omega) (hv1 hw) hv2 hw hr1' hz h2
    · steps_mem [code 47, yes_eq_zero, hv, not_false_eq_true, ite_true, ↓at_y]
      refine fits_store (W := False) hf hN (by omega) hsig (fun _ M' h' => ?_) fun hv' => hv'.elim
      exact hno M' g v1 0 (by omega) hv1 (fun hw hh => absurd (hV.2 ⟨hw, hh⟩) hv) (fun hh => hv (hV.2 ⟨hh.1, hh.2.1⟩)) h'
  steps_mem [yes_eq_zero, h.plan.budget, ↓at_x, ↓at_y]
  by_cases hW : W
  swap
  · rw [ite_eq_left hW]
    exact second W M f' 0 (by omega) (fun h => absurd h hW) (by simp only [hW, false_and]) h _ _ _ _
  rw [ite_eq_right (not_not.2 hW)]
  have h' := h.grow hf (h.grown.free.extend (a := p + 96) (n := 32))
  refine credit_fits h'.grown.free (by omega) h'.moves (by omega) (by omega) hn hcd b1 b2 b1 b2 b3 b4 
    (fun hc z => ?_) (fun h0 hc z => ?_) fun M' g v g1 hg hv => ?_
  · steps [hr hc z]
  · steps [hr1 hW h0 hc z]
  steps [↓at_x]
  exact second _ M' g v hg (fun _ => hv) (by simp only [hW, true_and]) (h'.grow hf g1) _ _ _ _

/-- **Which budgets the plan looks at**, and what they hold: the buyer's and the poster's, each
only where it matters. -/
structure Budgets (ctx : CallContext) (o : U256) (n recipient units poster pay : Nat) (W : Prop)
    (v1 v2 : Nat) : Prop where
  /-- The buyer's. -/
  buyer : W → units ≠ 0 → units < 2 ^ 64 → pay < 2 ^ 64 → BudgetIs ctx o n recipient v1
  /-- The poster's. -/
  poster : W → HasRoom units recipient v1 recipient units poster pay →
    pay ≠ 0 → units < 2 ^ 64 → pay < 2 ^ 64 → BudgetIs ctx o n poster v2

/-- Whether all of it fits. -/
def AllFit (W : Prop) (recipient units poster pay v1 v2 : Nat) : Prop :=
  W ∧ HasRoom units recipient v1 recipient units poster pay ∧
    HasRoom pay poster v2 recipient units poster pay

/-- The contract finds that what the action itself writes fits exactly when `W`; it reverts
when `R`. -/
def FitsAs (ctx : CallContext) (k : Nat) (d : U256) (len : Nat) (o : U256) (n : Nat) (W R : Prop)
    [Decidable W] : Prop :=
  ∀ {Q : Res → Prop} {m : Memory} {f : Nat} {ret : U256} {s : List U256}, Free m f →
    f + 2 ^ 33 < 2 ^ 64 → ((¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z)) →
    (R → ∀ z, Q (.reverted z)) →
    (¬ R → ∀ m' f', Grown m m' f f' → f' ≤ f + 2 ^ 32 + 2048 → Q (.returned ⟨yes W :: s, m'⟩)) →
    Enter prog ctx 232 ⟨k.toU256 :: d :: len.toU256 :: o :: n.toU256 :: ret :: s, m⟩ Q

/-- The contract makes the balances `F` says, whether they apply first. -/
def BalancesAs (ctx : CallContext) (k : Nat) (d : U256) (len signer : Nat)
    (F : Nat → Nat → Nat → Nat × Nat × Nat × Nat) : Prop :=
  ∀ x y z, x < 2 ^ 256 → y < 2 ^ 256 → z < 2 ^ 256 → (F x y z).1 < 2 ∧
    ∀ {Q : Res → Prop} {m : Memory} {ret : U256} {s : List U256},
      Enter prog ctx 182 ⟨k.toU256 :: d :: len.toU256 :: signer.toU256 :: x.toU256 :: y.toU256 ::
          z.toU256 :: ret :: s, m⟩ Q ↔
        Q (.returned ⟨(F x y z).2.2.2.toU256 :: (F x y z).2.2.1.toU256 :: (F x y z).2.1.toU256 ::
          (F x y z).1.toU256 :: s, m⟩)

/-- The three balances before the step. -/
structure BalancesAre (ctx : CallContext) (o : U256) (n : Nat) (cells : List Raw) (x y z : Nat) : Prop where
  /-- The first. -/
  first : BalanceIs ctx o n cells 0 x
  /-- The second. -/
  second : BalanceIs ctx o n cells 1 y
  /-- The third. -/
  third : BalanceIs ctx o n cells 2 z

/-- **`planStep` up to the laws' contract**: a plan is returned at once when something does not fit,
and otherwise the new balances are in it. -/
theorem plan_balances {laws a pos o ret : U256} {k acc sold : Nat} {d : U256} {xs : List UInt8}
    {cells : List Raw} {W R : Prop} [Decidable W] {F : Nat → Nat → Nat → Nat × Nat × Nat × Nat}
    (hl : ListAt m f q cells) (ht : f + 2 ^ 36 < 2 ^ 64) (hn : n < 2 ^ 63) (hcd : ctx.calldata.length < 2 ^ 32)
    (hA : ActionIn ctx a k d xs signer charge poster pay)
    (hb : Buys ctx k d xs.length acc units) (hacc : acc < 2 ^ 64) (hun : units < 2 ^ 256)
    (hsold : Sells ctx k d xs.length sold) (hsum : charge + sold < 2 ^ 256)
    (hW : FitsAs ctx k d xs.length o n W R) (hF : BalancesAs ctx k d xs.length signer F)
    (hr : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z))
    (hR : R → ∀ z, Q (.reverted z))
    (hr1 : W → units ≠ 0 → (∀ i < n, ¬ Is ctx o (Nat.toU256 13) acc.toU256 0 i) → ∀ z, Q (.reverted z))
    (hr2 : W → pay ≠ 0 → (∀ i < n, ¬ Is ctx o (Nat.toU256 13) poster.toU256 0 i) → ∀ z, Q (.reverted z))
    (hz : ∀ v1 v2, Budgets ctx o n acc units poster pay W v1 v2 → AllFit W acc units poster pay v1 v2 →
      (∀ x y z, ¬ BalancesAre ctx o n cells x y z) → ∀ z, Q (.reverted z))
    (hno : ¬ R → ∀ M' f' v1 v2, f' ≤ f + 2 ^ 34 → Budgets ctx o n acc units poster pay W v1 v2 →
      ¬ AllFit W acc units poster pay v1 v2 →
      Planned m M' f f f' (f + 416) 0 0 0 0 0 acc units signer (charge + sold) poster pay (fun _ => []) →
      Q (.returned ⟨f.toU256 :: s, M'⟩))
    (h1 : ¬ R → ¬ HasLaw k → ∀ M' f' v1 v2 x y z, f' ≤ f + 2 ^ 35 → Budgets ctx o n acc units poster pay W v1 v2 →
      AllFit W acc units poster pay v1 v2 → BalancesAre ctx o n cells x y z →
      (F x y z).1 < 2 → Planned m M' f f f' (f + 416) (F x y z).2.1 (F x y z).2.2.1 (F x y z).2.2.2 1 (F x y z).1
        acc units signer (charge + sold) poster pay (fun _ => []) →
      Enter prog ctx 56 ⟨laws :: Nat.toU256 224 :: pos :: n.toU256 :: o :: a :: ret :: f.toU256 :: s, M'⟩ Q)
    (h2 : ¬ R → HasLaw k → ∀ M' f' v1 v2 x y z, f' ≤ f + 2 ^ 35 → Budgets ctx o n acc units poster pay W v1 v2 →
      AllFit W acc units poster pay v1 v2 → BalancesAre ctx o n cells x y z →
      (F x y z).1 < 2 → Planned m M' f f f' (f + 416) (F x y z).2.1 (F x y z).2.2.1 (F x y z).2.2.2 1 (F x y z).1
        acc units signer (charge + sold) poster pay (fun _ => []) →
      Ends prog ctx t_293e_c55
        ⟨laws :: Nat.toU256 224 :: pos :: n.toU256 :: o :: a :: ret :: f.toU256 :: s, M'⟩ Q) :
    Enter prog ctx 158 ⟨laws :: a :: pos :: q.toU256 :: o :: n.toU256 :: ret :: s, m⟩ Q := by
  have hf := hl.free
  have c0 := hf.low
  refine plan_new hf (by omega) hA hb hacc hsold hsum fun M1 g1 hp1 hrec hm1 => ?_
  have P1 : Planned m M1 f f (f + 832) (f + 416) 0 0 0 0 0 acc units signer (charge + sold) poster pay
      (fun _ => []) :=
    ⟨g1, Nat.le_refl _, Nat.le_refl _, hp1, hm1, by omega, by omega, fun i hi =>
      ⟨96, hrec i hi, g1.free.empty, .inl ⟨rfl, rfl⟩⟩⟩
  refine hW P1.grown.free (by omega) (fun hc z => ?_) (fun hc z => ?_) fun hnr M2 f2 g2 hf2 => ?_
  · steps [hr hc z]
  · steps [hR hc z]
  have P2 := P1.grow hf g2
  refine all_fit hf P2 (by omega) hn hcd hA.signer_enter hA.poster_enter hA.payAt hacc hun hA.poster_lt
    hA.pay_lt hr hr1 hr2 (fun M' f'' v1 v2 hf' b1 b2 hnot h => hno hnr M' f'' v1 v2 (by omega) ⟨b1, b2⟩ hnot h)
    fun M' f'' v1 v2 hf' b1 b2 hw hh1 hh2 P3 => ?_
  have hB : Budgets ctx o n acc units poster pay W v1 v2 := ⟨fun _ => b1, fun _ _ => b2⟩
  have hfit : AllFit W acc units poster pay v1 v2 := ⟨hw, hh1, hh2⟩
  have hz' := hz v1 v2 hB hfit
  refine before_first (hl.grown P3.grown) (by omega) hn hcd hr (fun hc => hz' fun x _ _ h => hc x h.first)
    fun M4 f4 x g4 hf4 hx hbx => ?_
  have P4 := P3.grow hf g4
  refine before_second (hl.grown P4.grown) (by omega) hn hcd hr (fun hc => hz' fun _ x _ h => hc x h.second)
    fun M5 f5 y g5 hf5 hy hby => ?_
  have P5 := P4.grow hf g5
  refine before_third (hl.grown P5.grown) (by omega) hn hcd hr (fun hc => hz' fun _ _ x h => hc x h.third)
    fun M6 f6 z g6 hf6 hz hbz => ?_
  have P6 := P5.grow hf g6
  obtain ⟨hap, hen⟩ := hF x y z hx hy hz
  steps [code 54]
  refine hen.2 ?_
  exact store_balances hf hA.small hap P6
    (fun hlaw M' P => h1 hnr hlaw M' f6 v1 v2 x y z (by omega) hB hfit ⟨hbx, hby, hbz⟩ hap P)
    (fun hlaw M' P => h2 hnr hlaw M' f6 v1 v2 x y z (by omega) hB hfit ⟨hbx, hby, hbz⟩ hap P)

end Knomosis.StepVMRoot
