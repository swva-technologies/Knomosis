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
Knomosis.StepVMRoot.Step: `StepPlan.planStep` from the deployed bytes, before and
after the calls of the laws' contracts (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel.FaultProof
open LegalKernel.FaultProof.StepVMCoherence LegalKernel.Encoding

variable {ctx : Env} {Q : Res → Prop} {m M : Memory} {s : List U256} {f p q f' r n : Nat}
  {recipient units signer charge poster pay : Nat} {rs : Nat → List UInt8} {o : U256}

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

instance {W : Prop} [Decidable W] {recipient units poster pay v1 v2 : Nat} :
    Decidable (AllFit W recipient units poster pay v1 v2) := by unfold AllFit; infer_instance

/-- What the code holds past its first questions: whether the action has a law of its own, and the plan. -/
def Fitted (ctx : Env) (Q : Res → Prop) (k p q len n : Nat) (laws gate pos d o a ret : U256)
    (s : List U256) (M : Memory) : Prop :=
  Enter prog ctx 41 ⟨yes (HasLaw k) :: laws :: pos :: gate :: p.toU256 :: d :: q.toU256 :: k.toU256 :: len.toU256 ::
    Nat.toU256 128 :: n.toU256 :: o :: Nat.toU256 1 :: a :: ret :: p.toU256 :: s, M⟩ Q

set_option maxRecDepth 4000 in
/-- The plan's `fits`, stored, and the question whether the action's law is in a contract of its own. -/
theorem fits_store {d laws gate pos a ret o e0 e1 e2 e3 : U256} {k len : Nat} {V : Prop} [Decidable V] (hk : k < 256)
    (h : Planned m M f p f' r (fun _ => 0) 0 0 recipient units signer charge poster pay rs)
    (hQ : ∀ M', Planned m M' f p f' r (fun _ => 0) (if V then 1 else 0) 0 recipient units signer charge poster pay rs →
      Fitted ctx Q k p q len n laws gate pos d o a ret s M') :
    Enter prog ctx 40 ⟨e0 :: e1 :: e2 :: e3 :: yes V :: pos :: gate :: p.toU256 :: d :: q.toU256 :: k.toU256 :: len.toU256 ::
      Nat.toU256 128 :: n.toU256 :: o :: laws :: a :: ret :: p.toU256 :: s, M⟩ Q := by
  have c0 := h.base
  have c1 := h.low
  have c2 := h.high
  have c3 := h.spilled.free.top
  have at_law {q' : St} : Ends prog ctx t_2211_c41 q' Q ↔ Enter prog ctx 41 q' Q :=
    (Enter.of (show prog[41]? = some t_2211_c41 from rfl)).symm
  have hw : yes V = (if V then 1 else 0 : Nat).toU256 := by unfold yes; split <;> rfl
  have fin := hQ _ h.fitted
  rw [← hw] at fin
  steps_mem [code 40, kind_byte hk, kind_byte' hk, yes_lt, yes_eq, yes_not, not_not, yes_eq_zero, Nat.not_lt, ↓at_law]
  by_cases h26 : 26 ≤ k
  · rw [ite_eq_right (not_not.2 h26)]
    rw [yes_congr (show ¬ k = 32 ↔ HasLaw k from ⟨fun h => ⟨h26, h⟩, fun h => h.2⟩)]
    exact fin
  · rw [ite_eq_left h26, yes_congr (show 26 ≤ k ↔ HasLaw k from ⟨fun h => absurd h h26, fun h => h.1⟩)]
    exact fin

set_option maxRecDepth 4000 in
/-- **Whether everything the step writes fits**: the action's own cells, then the two budgets it
credits. -/
theorem all_fit {d laws gate pos a ret : U256} {k len : Nat} {W : Prop} [Decidable W] (hk : k < 256)
    (h : Planned m M f p f' r (fun _ => 0) 0 0 recipient units signer charge poster pay rs)
    (ht : f' + 2 ^ 34 < 2 ^ 64) (hn : n < 2 ^ 63) (hcd : ctx.calldata.length < 2 ^ 32)
    (hpost : ∀ {M : Memory} {ret : U256} {s : List U256} {Q : Res → Prop},
      Enter prog ctx 121 ⟨(a + Nat.toU256 160) :: ret :: s, M⟩ Q ↔ Q (.returned ⟨poster.toU256 :: s, M⟩))
    (b1 : recipient < 2 ^ 64) (b2 : units < 2 ^ 256) (b3 : poster < 2 ^ 64) (b4 : pay < 2 ^ 256)
    (hr : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z))
    (hr1 : W → units ≠ 0 → (∀ i < n, ¬ Is ctx o (Nat.toU256 13) recipient.toU256 0 i) → ∀ z, Q (.reverted z))
    (hr2 : W → pay ≠ 0 → (∀ i < n, ¬ Is ctx o (Nat.toU256 13) poster.toU256 0 i) → ∀ z, Q (.reverted z))
    (hQ : ∀ M' f'' v1 v2, f'' ≤ f' + 2 ^ 33 + 128 → Budgets ctx o n recipient units poster pay W v1 v2 →
      Planned m M' f p f'' r (fun _ => 0) (if AllFit W recipient units poster pay v1 v2 then 1 else 0) 0
        recipient units signer charge poster pay rs →
      Fitted ctx Q k p q len n laws gate pos d o a ret s M') :
    Then prog ctx t_21e6_c143 Q (.returned ⟨yes W :: units.toU256 :: (a + Nat.toU256 160) :: pay.toU256 :: o ::
      n.toU256 :: recipient.toU256 :: pos :: gate :: p.toU256 :: d :: q.toU256 :: k.toU256 :: len.toU256 ::
      Nat.toU256 128 :: n.toU256 :: o :: laws :: a :: ret :: p.toU256 :: s, M⟩) := by
  have c0 := h.base
  have c1 := h.low
  have c2 := h.high
  have at_x {q' : St} : Ends prog ctx t_21ed_c39 q' Q ↔ Enter prog ctx 39 q' Q :=
    (Enter.of (show prog[39]? = some t_21ed_c39 from rfl)).symm
  have at_y {q' : St} : Ends prog ctx t_21f5_c40 q' Q ↔ Enter prog ctx 40 q' Q :=
    (Enter.of (show prog[40]? = some t_21f5_c40 from rfl)).symm
  -- The last question, once the first two are answered.
  have second : ∀ (V : Prop) [Decidable V] N g v1, g ≤ f' + 2 ^ 32 + 64 →
      (W → units ≠ 0 → units < 2 ^ 64 → pay < 2 ^ 64 → BudgetIs ctx o n recipient v1) →
      (V ↔ W ∧ HasRoom units recipient v1 recipient units poster pay) →
      Planned m N f p g r (fun _ => 0) 0 0 recipient units signer charge poster pay rs → ∀ j1 j2,
      Enter prog ctx 39 ⟨j1 :: j2 :: (a + Nat.toU256 160) :: pay.toU256 :: o :: n.toU256 :: yes V :: pos :: gate ::
        p.toU256 :: d :: q.toU256 :: k.toU256 :: len.toU256 :: Nat.toU256 128 :: n.toU256 :: o :: laws :: a :: ret ::
        p.toU256 :: s, N⟩ Q := by
    intro V _ N g v1 hg hv1 hV hN j1 j2
    have c3 := hN.high
    by_cases hv : V
    · obtain ⟨hw, hr1'⟩ := hV.1 hv
      steps_mem [code 39, yes_eq_zero, hv, not_true_eq_false, ite_false, hN.plan.budget, hpost, ↓at_y]
      refine enter_grown (m := N) (f := g)
        (by repeat first | with_reducible refine Grown.extend ?_ | exact Grown.refl hN.spilled.free) fun N' gN => ?_
      have h' := hN.grow gN
      refine credit_fits h'.spilled.free (by omega) h'.moves (by omega) (by omega) hn hcd b3 b4 b1 b2 b3 b4
        (fun hc z => ?_) (fun h0 hc z => ?_) fun M' g2 v2 g1 hg2 hv2 => ?_
      · steps [hr hc z]
      · steps [hr2 hw h0 hc z]
      steps [↓at_y]
      have e : HasRoom pay poster v2 recipient units poster pay ↔ AllFit W recipient units poster pay v1 v2 :=
        ⟨fun h => ⟨hw, hr1', h⟩, fun h => h.2.2⟩
      rw [yes_congr e]
      exact fits_store hk (h'.grow g1) fun M2 h2 => hQ M2 g2 v1 v2 (by omega) ⟨hv1, fun _ _ => hv2⟩ h2
    · steps_mem [code 39, yes_eq_zero, hv, not_false_eq_true, ite_true, ↓at_y]
      have e : False ↔ AllFit W recipient units poster pay v1 0 :=
        ⟨False.elim, fun h => hv (hV.2 ⟨h.1, h.2.1⟩)⟩
      rw [yes_congr e]
      exact fits_store hk hN fun M2 h2 => hQ M2 g v1 0 (by omega)
        ⟨hv1, fun hw hh => absurd (hV.2 ⟨hw, hh⟩) hv⟩ h2
  steps_mem [yes_eq_zero, h.plan.budget, ↓at_x]
  by_cases hW : W
  swap
  · rw [ite_eq_left hW]
    exact second W M f' 0 (by omega) (fun h => absurd h hW) (by simp only [hW, false_and]) h _ _
  rw [ite_eq_right (not_not.2 hW)]
  refine enter_grown (m := M) (f := f')
    (by repeat first | with_reducible refine Grown.extend ?_ | exact Grown.refl h.spilled.free) fun N' gN => ?_
  have h' := h.grow gN
  refine credit_fits h'.spilled.free (by omega) h'.moves (by omega) (by omega) hn hcd b1 b2 b1 b2 b3 b4
    (fun hc z => ?_) (fun h0 hc z => ?_) fun M' g v g1 hg hv => ?_
  · steps [hr hc z]
  · steps [hr1 hW h0 hc z]
  steps [↓at_x]
  exact second _ M' g v hg (fun _ => hv) (by simp only [hW, true_and]) (h'.grow g1) _ _

/-- The contract finds that what the action itself writes fits exactly when `W`; it reverts
when `R`. -/
def FitsAs (ctx : Env) (k : Nat) (d : U256) (len : Nat) (o : U256) (n : Nat) (W R : Prop)
    [Decidable W] : Prop :=
  ∀ {Q : Res → Prop} {m : Memory} {f : Nat} {ret : U256} {s : List U256}, Free m f →
    f + 2 ^ 33 < 2 ^ 64 → ((¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z)) →
    (R → ∀ z, Q (.reverted z)) →
    (¬ R → ∀ m' f', Grown m m' f f' → f' ≤ f + 2 ^ 32 + 2560 → Q (.returned ⟨yes W :: s, m'⟩)) →
    Enter prog ctx 233 ⟨k.toU256 :: d :: len.toU256 :: o :: n.toU256 :: ret :: s, m⟩ Q

/-- The write set's cells stand in memory at `q`, below `p`. -/
def CellsIn (m : Memory) (p q : Nat) (cells : List Raw) : Prop :=
  ∃ m₀ f₀, ListAt m₀ f₀ q cells ∧ Same m₀ m 160 (f₀ - 160) ∧ f₀ ≤ p

/-- An action of a deal's. -/
def IsDeal (k : Nat) : Prop := 35 ≤ k ∧ k ≤ 42

instance {k : Nat} : Decidable (IsDeal k) := by unfold IsDeal; infer_instance

/-- The contract makes the balances `F` says, whether they apply first. -/
structure BalancesAs (ctx : Env) (k : Nat) (d : U256) (len signer : Nat) (cells : List Raw)
    (F : (Nat → Nat) → Nat × (Nat → Nat)) : Prop where
  /-- Yes, or no. -/
  applies : ∀ b, (F b).1 < 2
  /-- An action of a deal's pays from the first balance to the others. -/
  deal : IsDeal k → ∀ b, (∀ i < 4, b i < 2 ^ 256) →
    ∀ {Q : Res → Prop} {m : Memory} {f g C : Nat} {ret : U256} {s : List U256}, Free m f → f + 384 < 2 ^ 64 →
      160 ≤ g → g + 128 ≤ f → CellsIn m g C cells → Four m g b → Paid m f g (F b).2 Q (F b).1 s →
      Enter prog ctx 187 ⟨k.toU256 :: d :: len.toU256 :: C.toU256 :: g.toU256 :: ret :: s, m⟩ Q
  /-- Any other makes three balances. -/
  plain : ¬ IsDeal k → ∀ b, (∀ i < 4, b i < 2 ^ 256) → (F b).2 3 = b 3 ∧
    ∀ {Q : Res → Prop} {m : Memory} {ret : U256} {s : List U256},
      Enter prog ctx 188 ⟨k.toU256 :: d :: len.toU256 :: signer.toU256 :: (b 0).toU256 :: (b 1).toU256 ::
          (b 2).toU256 :: ret :: s, m⟩ Q ↔
        Q (.returned ⟨((F b).2 2).toU256 :: ((F b).2 1).toU256 :: ((F b).2 0).toU256 :: (F b).1.toU256 :: s, m⟩)

/-- The four balances before the step. -/
def BalancesAre (ctx : CallContext) (o : U256) (n : Nat) (cells : List Raw) (v : Nat → Nat) : Prop :=
  ∀ i < 4, v i < 2 ^ 256 ∧ BalanceIs ctx o n cells i (v i)

set_option maxRecDepth 4000 in
/-- **`planStep` before the calls of the laws' contracts.** -/
theorem plan_start {laws gate a pos ret : U256} {k acc sold : Nat} {d : U256} {xs : List UInt8} {W R : Prop} [Decidable W]
    (hf : Free m f) (h0 : 160 ≤ f) (ht : f + 2 ^ 36 < 2 ^ 64) (hn : n < 2 ^ 63) (hcd : ctx.calldata.length < 2 ^ 32)
    (hA : ActionIn ctx a k d xs signer charge poster pay)
    (hb : Buys ctx k d xs.length acc units) (hacc : acc < 2 ^ 64) (hun : units < 2 ^ 256)
    (hsold : Sells ctx k d xs.length sold) (hsum : charge + sold < 2 ^ 256)
    (hW : FitsAs ctx k d xs.length o n W R)
    (hr : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z))
    (hR : R → ∀ z, Q (.reverted z))
    (hr1 : W → units ≠ 0 → (∀ i < n, ¬ Is ctx o (Nat.toU256 13) acc.toU256 0 i) → ∀ z, Q (.reverted z))
    (hr2 : W → pay ≠ 0 → (∀ i < n, ¬ Is ctx o (Nat.toU256 13) poster.toU256 0 i) → ∀ z, Q (.reverted z))
    (hQ : ¬ R → ∀ M' f' v1 v2, f' ≤ f + 2 ^ 34 → Budgets ctx o n acc units poster pay W v1 v2 →
      Planned m M' f f f' (f + 480) (fun _ => 0) (if AllFit W acc units poster pay v1 v2 then 1 else 0) 0
        acc units signer (charge + sold) poster pay (fun _ => []) →
      Fitted ctx Q k f q xs.length n laws gate pos d o a ret s M') :
    Enter prog ctx 143 ⟨laws :: gate :: a :: pos :: q.toU256 :: o :: n.toU256 :: ret :: s, m⟩ Q := by
  refine plan_new hf h0 (by omega) hA hb hacc hsold hsum (by omega) fun M1 g1 hp1 hrec hm1 => ?_
  have P1 : Planned m M1 f f (f + 1184) (f + 480) (fun _ => 0) 0 0 acc units signer (charge + sold) poster pay
      (fun _ => []) :=
    ⟨g1, h0, Nat.le_refl _, Nat.le_refl _, hp1, hm1, Nat.le_refl _, by omega, fun i hi =>
      ⟨96, hrec i hi, g1.free.empty, .inl ⟨rfl, rfl⟩⟩⟩
  refine hW P1.spilled.free (by omega) (fun hc z => ?_) (fun hc z => ?_) fun hnr M2 f2 g2 hf2 => ?_
  · steps [hr hc z]
  · steps [hR hc z]
  exact all_fit hA.small (P1.grow g2) (by omega) hn hcd hA.poster_enter hacc hun hA.poster_lt hA.pay_lt hr hr1 hr2
    fun M' f'' v1 v2 hf' hB h => hQ hnr M' f'' v1 v2 (by omega) hB h

set_option maxRecDepth 4000 in
/-- **`planStep` after the calls of the laws' contracts**: a plan is returned at once when something does
not fit.  Otherwise the new balances are in it, and whether the action applies. -/
theorem plan_finish {j1 j2 j3 a ret : U256} {k acc : Nat} {d : U256} {cells : List Raw} {len : Nat} {L E : Prop} [Decidable L] [Decidable E]
    {F : (Nat → Nat) → Nat × (Nat → Nat)}
    (h : Planned m M f p f' r (fun _ => 0) (if E then 1 else 0) 0 acc units signer charge poster pay rs)
    (hc : CellsIn M p q cells) (hk : k < 256)
    (ht : f' + 2 ^ 36 < 2 ^ 64) (hn : n < 2 ^ 63) (hcd : ctx.calldata.length < 2 ^ 32)
    (hsig : ∀ {M : Memory} {ret : U256} {s : List U256} {Q : Res → Prop},
      Enter prog ctx 121 ⟨(a + Nat.toU256 64) :: ret :: s, M⟩ Q ↔ Q (.returned ⟨signer.toU256 :: s, M⟩))
    (b1 : acc < 2 ^ 64) (b2 : E → units < 2 ^ 64) (b3 : signer < 2 ^ 64) (b4 : charge < 2 ^ 256)
    (hF : E → BalancesAs ctx k d len signer cells F)
    (hr : (¬ ∀ i < n, Fine ctx o i) → ∀ z, Q (.reverted z))
    (hz : E → ∀ i < 4, (∀ v, ¬ BalanceIs ctx o n cells i v) → ∀ z, Q (.reverted z))
    (hs : E → ∀ v, BalancesAre ctx o n cells v → (F v).1 = 1 → L → (∀ c, ¬ BudgetHeld ctx o n signer c) → ∀ z, Q (.reverted z))
    (hno : ¬ E → ∀ M', Planned m M' f p f' r (fun _ => 0) 0 0 acc units signer charge poster pay rs →
      Q (.returned ⟨p.toU256 :: s, M'⟩))
    (hyes : E → ∀ M' f'' v c, f'' ≤ f' + 2 ^ 35 → BalancesAre ctx o n cells v →
      ((F v).1 = 1 ∧ L → BudgetHeld ctx o n signer c) →
      Planned m M' f p f'' r (F v).2 1
        (if ((F v).1 = 1 ∧ L) ∧ charge ≤ c + (if acc = signer then units else 0) then 1 else 0)
        acc units signer charge poster pay rs → Q (.returned ⟨p.toU256 :: s, M'⟩)) :
    Enter prog ctx 42 ⟨j1 :: j2 :: j3 :: p.toU256 :: d :: q.toU256 :: k.toU256 :: len.toU256 :: Nat.toU256 128 ::
      n.toU256 :: o :: yes L :: a :: ret :: p.toU256 :: s, M⟩ Q := by
  have c0 := h.base
  have c1 := h.low
  have c2 := h.high
  have c3 : M.wordAt (p + 96) = yes E := h.plan.fits.trans (by unfold yes; split <;> rfl)
  have at_loop {q' : St} : Ends prog ctx t_2226_c42 q' Q ↔ Enter prog ctx 192 q' Q :=
    (Enter.of (show prog[192]? = some t_2226_c42 from rfl)).symm
  have at_60 {q' : St} : Ends prog ctx t_2252_c43 q' Q ↔ Enter prog ctx 43 q' Q :=
    (Enter.of (show prog[43]? = some t_2252_c43 from rfl)).symm
  have h' := h.grow (h.spilled.free.extend (a := p + 96) (n := 32))
  steps_mem [code 42, c3, yes_eq_zero, yes_not, not_not, ↓at_loop]
  by_cases hE : E
  swap
  · rw [ite_eq_right hE]
    refine hno hE _ ?_
    simpa only [hE, ite_false] using h'
  rw [ite_eq_left hE]
  simp only [hE, ite_true] at h'
  have hc' : CellsIn (M.extend (p + 96) 32) p q cells := by
    obtain ⟨m₀, f₀, h1, h2, h3⟩ := hc
    exact ⟨m₀, f₀, h1, h2.trans .extend, h3⟩
  generalize M.extend (p + 96) 32 = N at h' hc'
  have hD : Drawn ctx N f' p (p + 160) q n cells :=
    ⟨hc', h'.plan.balances, by omega, by omega, by omega, hn, hcd⟩
  refine balances_loop hD hr (hz hE) (fun M1 f1 v hB hf1 hv => ?_) 4 0 N f' (fun _ => 0) rfl
    ⟨h'.spilled.free, Nat.le_refl _, fun _ _ _ _ _ => fun _ _ _ => rfl⟩ (by omega) (fun j hj => absurd hj (by omega))
  have hb4 : Four M1 (p + 160) v := fun i hi => (hv i hi).1
  have hbs : ∀ i < 4, v i < 2 ^ 256 := fun i hi => (hv i hi).2.1
  have hare : BalancesAre ctx o n cells v := fun i hi => (hv i hi).2
  have P1 := h'.balanced hB hb4
  have t1 := P1.spilled.free.top
  have c4 := hB.le
  have hap (w : Nat) (hw : w < 2) : ((w.toU256).eqCheck 0).eqCheck 0 = (if w = 1 then 1 else 0 : Nat).toU256 := by
    obtain rfl | rfl : w = 0 ∨ w = 1 := by omega
    all_goals decide +kernel
  have w5 := hap _ ((hF hE).applies v)
  -- The end, once the new balances are stored.
  have fin (M2 : Memory) (f2 : Nat) (hf2 : f2 ≤ f1 + 384)
      (P2 : Planned m M2 f p f2 r (F v).2 1 0 acc units signer charge poster pay rs) :
      Enter prog ctx 43 ⟨Nat.toU256 128 :: n.toU256 :: o :: yes L :: a :: ret :: p.toU256 :: s,
        M2.write (p + 128) (if (F v).1 = 1 then 1 else 0 : Nat).toU256.toBytes⟩ Q :=
    finish_plan (A := (F v).1 = 1) P2.applied (by omega) hn hcd hsig b1 (b2 hE) b3 b4 hr
      (fun h3 h4 => hs hE v hare h3.1 h3.2 h4) fun M' f'' c hf'' hc P => hyes hE M' f'' v c (by omega) hare hc P
  steps [isDeal_enter hk, yes_not, yes_eq_zero, not_not]
  by_cases hd : IsDeal k
  · rw [ite_eq_left (show 35 ≤ k ∧ k ≤ 42 from hd)]
    steps_mem [P1.plan.balances]
    have P2 := P1.grow (P1.spilled.free.extend (a := p) (n := 32))
    refine (hF hE).deal hd v hbs P2.spilled.free (by omega) (by omega) (by omega) ?_ P2.plan.bal ?_
    · obtain ⟨m₀, f₀, h1, h2, h3⟩ := hc'
      refine ⟨m₀, f₀, h1, (h2.trans ?_).trans Same.extend, by omega⟩
      exact hB.same _ _ (by omega) (by have := hD.room; omega) (by omega)
    intro M3 f3 h1 h2 h3 h4 h5
    have P3 := P2.balanced ⟨h1, h2, h5⟩ h4
    steps_mem [w5, ↓at_60]
    exact fin _ f3 h3 P3
  · rw [ite_eq_right (show ¬ (35 ≤ k ∧ k ≤ 42) from hd)]
    obtain ⟨e3, hp⟩ := (hF hE).plain hd v hbs
    have b0' := P1.plan.bal 0 (by omega)
    have b1' := P1.plan.bal 1 (by omega)
    have b2' := P1.plan.bal 2 (by omega)
    simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.reduceMul] at b0' b1' b2'
    steps_mem [hsig, P1.plan.balances, b0', b1', b2', hp, w5, ↓at_60]
    refine fin _ f1 (by omega) (P1.balanced ?_ fun i hi => ?_)
    · repeat first
        | with_reducible refine BesideFour.extend ?_
        | with_reducible refine BesideFour.word ?_ (by omega) (by omega) (by omega)
        | exact ⟨P1.spilled.free, Nat.le_refl _, fun _ _ _ _ _ => fun _ _ _ => rfl⟩
    · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      all_goals simp (disch := omega) only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.reduceMul, wordAt_other,
        wordAt_extend, wordAt_same]
      rw [e3]
      exact P1.plan.bal 3 (by omega)

end Knomosis.StepVMRoot
