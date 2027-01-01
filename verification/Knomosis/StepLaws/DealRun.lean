-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealClose
import Knomosis.StepLaws.DealJuror
import Knomosis.StepLaws.DealAppeal
import Knomosis.StepLaws.DealOpen
import Knomosis.StepLaws.DealNew

/-!
Knomosis.StepLaws.DealRun: the laws of deals and juries together (`run` of
`DealSteps`), on the cells that a step opens (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.Deals LegalKernel.Governance LegalKernel.Authority
open Knomosis.StepVMRoot hiding prog code

variable {e3 : U256}

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {ret D : U256} {xs : List UInt8} {f C O : Nat} {P : Nat → Nat}
  {v : Nat → List UInt8} {c : DealCells} {now : Turn} {signer : ActorId} {d : Deal} {cs : Nat → Raw × Bytes} {n k pos l : Nat} {room : Prop} [Decidable room]

/-- For a ballot: the ledger draws its juror with the hash that the contract has. -/
def DrawAgrees : DealAction → Prop
  | .ballot deal _ on seat _ _ random _ _ _ => PickIs random deal on seat
  | _ => True

/-- A test of a small number that is written out. -/
theorem kind_is {a b : Nat} (ha : a < 256) (hb : b < 256) : (a.toU256.eqCheck b.toU256 = 0) = ¬ a = b := by
  rw [yes_eq (by omega) (by omega), yes_eq_zero]

/-- What a law answers is what the laws together answer. -/
theorem DealLawful.back {Q' : Res → Prop} {s' : List U256} {o : Option DealCells} (h : DealLawful Q s f C c o)
    (hq : ∀ a M, Q (.returned ⟨a :: s, M⟩) → Q' (.returned ⟨a :: s', M⟩)) : DealLawful Q' s' f C c o :=
  fun M f' P' T hf => hq _ _ (h M f' P' T hf)

/-- **The laws that name a deal** first ask whether it is there. -/
theorem named_enter (w : Desk m f C P v O c) (hv : v = c.values) (hk : k ∈ [38, 39, 40, 41, 42])
    (no : c.deal = none → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (accept : k = 38 → ∀ d, c.deal = some d → ∀ M, Looked m M →
      Enter prog ctx 310 ⟨C.toU256 :: (O + 128).toU256 :: signer.toNat.toU256 :: e3 :: Nat.toU256 2172 :: s, M⟩ (Then prog ctx t_087c_c206 Q))
    (rest : ∀ j z, k = 39 ∧ j = 309 ∧ z = O + 128 ∨ k = 40 ∧ j = 308 ∧ z = O ∨ k = 41 ∧ j = 307 ∧ z = O + 128 ∨ k = 42 ∧ j = 306 ∧ z = O + 128 →
      ∀ d, c.deal = some d → ∀ M, Looked m M →
      Enter prog ctx j ⟨C.toU256 :: z.toU256 :: D :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: Nat.toU256 2172 :: ret :: s, M⟩ (Then prog ctx t_087c_c206 Q)) :
    Then prog ctx t_0dba_c206 Q (.returned ⟨O.toU256 :: Nat.toU256 255 :: C.toU256 :: D :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: k.toU256 :: ret :: s, m⟩) := by
  have := w.low; have := w.high; have := w.table.low
  have := w.table.free.top
  have W := w.words
  obtain ⟨-, a1, a2⟩ := w.value 10 (by decide)
  obtain ⟨-, -, a3, -⟩ := w.table.length (i := 10) (by decide)
  simp only [Nat.reduceMul, Nat.add_comm 320] at a1
  have hk' : k < 256 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  cases hd : c.deal with
  | none =>
    have hz : (v 10).length = 0 := by subst hv; show (cellBytes c.deal).length = 0; rw [hd]; rfl
    obtain rfl | rfl | rfl | rfl | rfl := hk
    all_goals
      steps_mem [low8 hk', kind_is, not_false_eq_true, ite_true, a1, a2, hz, code 21]
      exact no hd _ (by only_read)
  | some d =>
    have hz : (v 10).length ≠ 0 := by subst hv; show (cellBytes c.deal).length ≠ 0; rw [hd]; exact deal_nonempty d
    obtain rfl | rfl | rfl | rfl | rfl := hk
    all_goals steps_mem [low8 hk', kind_is, not_false_eq_true, not_true_eq_false, ite_true, a1, a2, zero_test, yes_eq_zero, hz, ite_false, W]
    · exact accept rfl d hd _ (by only_read)
    · exact rest 309 _ (.inl ⟨rfl, rfl, rfl⟩) d hd _ (by only_read)
    · exact rest 308 _ (.inr (.inl ⟨rfl, rfl, rfl⟩)) d hd _ (by only_read)
    · exact rest 307 _ (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))) d hd _ (by only_read)
    · exact rest 306 _ (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))) d hd _ (by only_read)

/-- **`run`** of the laws of deals decides the action's law on what its cells hold. -/
theorem deals_enter (a : DealAction) (T : Table m f C P v) (h : Question ctx (a.tag) xs signer.toNat pos cs n room) (hl : l = xs.length) (hk : ∀ i < n, (cs i).1.1.toNat ≤ 30)
    (once : ∀ i < n, ∀ i' < i, (cs i').1.1.toNat = (cs i).1.1.toNat → (cs i).1.1.toNat < 22) (hf : f + 2 ^ 22 < 2 ^ 64)
    (hx : BytesIn ctx D xs) (he : xs = Codec.dealAction.encodeFields a) (ha : DealAction.fieldsBounded a) (hh : DrawAgrees a) (hv : ∀ c, DealDrew cs n c → v = c.values)
    (no : ∀ i < n, ∀ c, (∀ c', ¬ DealTakes (cs i).1.1.toNat (cs i).2 c c') → ∀ z, Q (.reverted z))
    (hQ : ∀ c, DealDrew cs n c → DealLawful Q s (f + 1408) C c (dealLaw now signer c a)) :
    Enter prog ctx 206 ⟨C.toU256 :: (a.tag).toU256 :: D :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: (cellsAt l).toU256 :: n.toU256 :: ret :: s, m⟩ Q := by
  steps_mem [code 206]
  refine readDeals_enter h hl hk once T.free (by omega) no fun M c dc o g => ?_
  replace hQ := hQ c dc
  replace hv := hv c dc
  have w : Desk M (f + 1408) C P v f c := ⟨T.grown g, o, T.high, Nat.le_refl _, fun i hi => .inl (T.length hi).2.2.1⟩
  obtain ⟨bd, bq⟩ := dc.bounded
  have back (a : U256) (M : Memory) (h : Q (.returned ⟨a :: s, M⟩)) : Then prog ctx t_087c_c206 Q (.returned ⟨a :: ret :: s, M⟩) := by
    steps_mem []
    exact h
  cases a with
  | openPool pool x y =>
    unfold DealAction.tag
    steps_mem [low8 (show 35 < 256 by decide), kind_is, ite_true, ite_false]
    exact openPool_enter w hv hx he ha (by omega) (hQ.back back)
  | setPlace pool i juror =>
    unfold DealAction.tag
    steps_mem [low8 (show 36 < 256 by decide), kind_is, ite_true, ite_false]
    exact setPlace_enter w hv hx he bq (by omega) (hQ.back back)
  | openDeal number t =>
    unfold DealAction.tag
    steps_mem [low8 (show 37 < 256 by decide), kind_is, ite_true, ite_false]
    exact openDeal_enter w hv hx he ha bq (by omega) (hQ.back back)
  | accept deal =>
    exact named_enter w hv (k := 38) (by decide) (fun h M l => hQ.no (by simp only [dealLaw, h]; rfl) (hv ▸ (l.desk w).table) (by omega))
      (fun _ d hd M l => accept_enter (l.desk w) hv hd (bd d hd) (by omega) (hQ.back back)) (by simp)
  | offer deal share file r dep =>
    refine named_enter w hv (k := 39) (by decide) (fun h M l => hQ.no (by simp only [dealLaw, h]; rfl) (hv ▸ (l.desk w).table) (by omega)) nofun fun j z h d hd M l => ?_
    obtain ⟨rfl, rfl⟩ : j = 309 ∧ z = f + 128 := by omega
    exact offer_enter (l.desk w) hv hd (bd d hd) ha.1 ha.2.2 ha.2.1 hx he (by omega) (hQ.back back)
  | ballot deal pool on seat place period random choice r pay =>
    refine named_enter w hv (k := 40) (by decide) (fun h M l => hQ.no (by simp only [dealLaw, h]; rfl) (hv ▸ (l.desk w).table) (by omega)) nofun fun j z h d hd M l => ?_
    obtain ⟨rfl, rfl⟩ : j = 308 ∧ z = f := by omega
    exact ballot_enter (l.desk w) hv hd (bd d hd) (by omega) hx ha he hh (hQ.back back)
  | appeal deal r bond =>
    refine named_enter w hv (k := 41) (by decide) (fun h M l => hQ.no (by simp only [dealLaw, h]; rfl) (hv ▸ (l.desk w).table) (by omega)) nofun fun j z h d hd M l => ?_
    obtain ⟨rfl, rfl⟩ : j = 307 ∧ z = f + 128 := by omega
    exact appeal_enter (l.desk w) hv hd (bd d hd) ha hx he (by omega) (hQ.back back)
  | close deal r payee appellant x y z =>
    refine named_enter w hv (k := 42) (by decide) (fun h M l => hQ.no (by simp only [dealLaw, h]; rfl) (hv ▸ (l.desk w).table) (by omega)) nofun fun j z h d hd M l => ?_
    obtain ⟨rfl, rfl⟩ : j = 306 ∧ z = f + 128 := by omega
    exact close_enter (l.desk w) hv hd (bd d hd) (by omega) hx ha.1 ha.2.1 ha.2.2 he (hQ.back back)

end Knomosis.StepLaws
