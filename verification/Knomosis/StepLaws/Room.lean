-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Knomosis.StepLaws.Answer
import Knomosis.StepLaws.Entry

/-!
Knomosis.StepLaws.Room: `KnomosisStepLaws` on a room action and on a deal
action, from its call to its answer (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.FaultProof LegalKernel.Governance LegalKernel.Deals
open LegalKernel.Authority hiding Action
open LegalKernel.Authority (Action)
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {pos n k signed : Nat} {signer : ActorId} {xs : Bytes} {cs : Nat → Raw × Bytes} {room E : Prop} [Decidable room] [Decidable E]

/-- **From the call to the last turn of the loop**: nothing is decided where something does not fit. -/
theorem read_run (h : Question ctx k xs signed pos cs n room) (hv : ctx.value = 0) (hk : k < 256) (hn : n ≤ 64)
    (R : ¬ (k = 33 ∨ k = 34) → Readable k xs E) (hE : k = 33 ∨ k = 34 → E)
    (hj : ∀ i < n, ∃ j < 31, (cs i).1.1 = j.toU256) (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (no : room ∧ E → ∀ i < n, 15 ≤ (cs i).1.1.toNat → (cs i).1.1.toNat < 19 → ¬ Stored (cs i).1.1.toNat (cs i).2 → ∀ z, Q (.reverted z))
    (unfit : ¬ (room ∧ E) → (reply False False fun _ => []).length < 2 ^ 40 → Q (.finished (reply False False fun _ => [])))
    (hQ : room ∧ E → (∀ i < n, 15 ≤ (cs i).1.1.toNat → (cs i).1.1.toNat < 19 → Stored (cs i).1.1.toNat (cs i).2) → ∀ M f P q, f ≤ 2 ^ 33 → TradeWords k xs M q f →
      Table M f 128 P (valuesOf cs n) →
      Enter prog ctx 222 ⟨n.toU256 :: asked xs.length n pos q (Nat.toU256 180) (yes True) [], M⟩ (Then prog ctx t_00b4_c0 Q)) :
    Enter prog ctx 0 ⟨[], .empty⟩ Q := by
  refine entry_enter h hv hk R hE fun M f q w hf W t => ?_
  by_cases hr : room ∧ E
  · rw [yes_iff (iff_true_intro hr)]
    refine first_enter ?_
    refine cells_enter (Q := Then prog ctx t_00b4_c0 Q) h hn hj hlen (fun i hi h1 h2 h3 z => no hr i hi h1 h2 h3 z) (fun st M f P => hQ hr st M f P q) n 0 f _ M rfl (by omega) W t (fun _ h => absurd h (Nat.not_lt_zero _))
  · rw [yes_iff (iff_false_intro hr)]
    exact unfit_enter (answer_enter t (by omega) (fun _ _ => by simp) (unfit hr))

/-- The turn, as the contract reckons it. -/
theorem turn_word (hpos : pos < 2 ^ 64) : pos.toU256 / Nat.toU256 3272 = (turnOf pos).toNat.toU256 := by
  rw [turnOf_word hpos, word_div (by omega) (by omega) (by decide)]

set_option maxRecDepth 8000 in
/-- **After the last cell**, a room's law or a deal's has the word. -/
theorem law_enter {signed q : Nat} {ew : U256} {l : List U256} {m : Memory} (h : Question ctx k xs signed pos cs n room) (hk : 26 ≤ k ∧ k ≤ 31 ∨ 35 ≤ k ∧ k ≤ 42) (hpos : pos < 2 ^ 64) (hg : signed < 2 ^ 64)
    (rooms : k < 35 → ∀ (r : U256) (tail : List U256) (Q' : Res → Prop), (∀ z, Q (.reverted z) → Q' (.reverted z)) → (∀ j M, Q (.returned ⟨Nat.toU256 128 :: j :: ew :: l, M⟩) → Q' (.returned ⟨j :: tail, M⟩)) →
      Enter prog ctx 207 ⟨Nat.toU256 128 :: k.toU256 :: Nat.toU256 420 :: xs.length.toU256 :: signed.toU256 :: (turnOf pos).toNat.toU256 ::
        (cellsAt xs.length).toU256 :: n.toU256 :: r :: tail, m⟩ Q')
    (deals : 35 ≤ k → ∀ (r : U256) (tail : List U256) (Q' : Res → Prop), (∀ z, Q (.reverted z) → Q' (.reverted z)) → (∀ j M, Q (.returned ⟨Nat.toU256 128 :: j :: ew :: l, M⟩) → Q' (.returned ⟨j :: tail, M⟩)) →
      Enter prog ctx 206 ⟨Nat.toU256 128 :: k.toU256 :: Nat.toU256 420 :: xs.length.toU256 :: signed.toU256 :: (turnOf pos).toNat.toU256 ::
        (cellsAt xs.length).toU256 :: n.toU256 :: r :: tail, m⟩ Q') :
    Enter prog ctx 222 ⟨n.toU256 :: asked xs.length n pos q (Nat.toU256 180) ew l, m⟩ Q := by
  have hs := h.short
  have hlt : (Nat.toU256 n).ltCheck (Nat.toU256 n) = 0 := by have := h.places; rw [lt_zero (by omega) (by omega)]
  have fields {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := string_enter (ctx := ctx) (m := M) (ret := r) (s := s')
    (Q := Q') (b := 132) (a := 164) (o := 256) hs h.fields (by omega) h.size h.inside
  have at3 {q : St} : Ends prog ctx t_0339_c3 q Q ↔ Enter prog ctx 3 q Q := (code 3).symm
  have at4 {q : St} : Ends prog ctx t_038d_c4 q Q ↔ Enter prog ctx 4 q Q := (code 4).symm
  have kd {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := byte_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
    h.kind (by decide) (show k < 256 by omega)
  have acc {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := account_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q')
    h.signer (by decide) hg
  have e : k &&& 255 = k := by rw [Nat.and_two_pow_sub_one_eq_mod k 8]; exact Nat.mod_eq_of_lt (by omega)
  have l26 : k.toU256.ltCheck (Nat.toU256 26) = yes (k < 26) := yes_lt (by omega) (by omega)
  have l35 : k.toU256.ltCheck (Nat.toU256 35) = yes (k < 35) := yes_lt (by omega) (by omega)
  have g31 : k.toU256.gtCheck (Nat.toU256 31) = yes (31 < k) := yes_lt (by omega) (by omega)
  have g42 : k.toU256.gtCheck (Nat.toU256 42) = yes (42 < k) := yes_lt (by omega) (by omega)
  steps_mem [code 222, asked, hlt, kd, e, l35, yes_not, yes_eq_zero, not_not, ↓at3]
  rcases hk with hk | hk
  · have h1 : k < 35 := by omega
    have h2 : ¬ k < 26 := by omega
    have h3 : ¬ 31 < k := by omega
    steps_mem [h1, code 3, kd, e, l26, h2, g31, h3, yes_not, yes_eq_zero, not_not, not_true_eq_false, not_false_eq_true, ↓reduceIte, code 4,
      turn_word hpos, low64 (turnOf pos).toNat_lt, Nat.toU256_add_toU256, Nat.reduceAdd, fields, acc]
    refine rooms (by omega) _ _ _ (fun _ h => h) fun j M hj => ?_
    steps_mem []
    exact hj
  · have h1 : ¬ k < 35 := by omega
    have h3 : ¬ 42 < k := by omega
    steps_mem [h1, code 3, g42, h3, yes_not, yes_eq_zero, not_not, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      turn_word hpos, low64 (turnOf pos).toNat_lt, kd, Nat.toU256_add_toU256, Nat.reduceAdd, fields, acc]
    refine deals (by omega) _ _ _ (fun _ h => h) fun j M hj => ?_
    steps_mem []
    exact hj

set_option maxRecDepth 8000 in
/-- **A room action.**  The answer is the law on the sixteen values that the cells give, and there is none if one
of the cells cannot be a room's. -/
theorem room_run {a : RoomAction} (h : Question ctx a.tag xs signer.toNat pos cs n room) (hv : ctx.value = 0) (hn : n ≤ 64) (hpos : pos < 2 ^ 64)
    (hx : xs = Encoding.Codec.roomAction.encodeFields a) (ha : RoomAction.fieldsBounded a)
    (hj : ∀ i < n, ∃ j < 31, (cs i).1.1 = j.toU256) (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (once : ∀ i < n, ∀ i' < i, (cs i').1.1.toNat = (cs i).1.1.toNat → (cs i).1.1.toNat < 22)
    (no : room → ∀ i < n, 15 ≤ (cs i).1.1.toNat → (cs i).1.1.toNat < 19 → ¬ Stored (cs i).1.1.toNat (cs i).2 → ∀ z, Q (.reverted z))
    (no' : room → a.tag = 31 → ∀ i < n, ∀ c, (∀ c', ¬ DealTakes (cs i).1.1.toNat (cs i).2 c c') → ∀ z, Q (.reverted z))
    (unfit : ¬ room → (reply False False fun _ => []).length < 2 ^ 40 → Q (.finished (reply False False fun _ => [])))
    (hQ : room → (∀ i < n, 15 ≤ (cs i).1.1.toNat → (cs i).1.1.toNat < 19 → Stored (cs i).1.1.toNat (cs i).2) → (a.tag = 31 → ∃ c, DealDrew cs n c) →
      ∃ c : RoomCells, valuesOf cs n = c.values ∧
      c.Fits (enactedEffect a) ∧ (a.tag = 31 → ∀ D, DealDrew cs n D → D.pool = c.pool) ∧ ∀ (ok : Prop) [Decidable ok], (ok ↔ (roomLaw (turnOf pos) signer c a).isSome = true ∧ (roomDeal (turnOf pos) c.pool c.deal a).isSome = true) →
        (reply True ok (roomAfter (turnOf pos) signer c a).values).length < 2 ^ 40 → Q (.finished (reply True ok (roomAfter (turnOf pos) signer c a).values))) :
    Enter prog ctx 0 ⟨[], .empty⟩ Q := by
  have hk : 26 ≤ a.tag ∧ a.tag ≤ 31 := by cases a <;> simp [RoomAction.tag]
  have hsw : ¬ (a.tag = 33 ∨ a.tag = 34) := by omega
  refine read_run h hv (by omega) hn (fun _ => room_readable hx ha) (fun h => absurd h hsw) hj hlen (fun hr => no hr.1)
    (fun hr => unfit fun h => hr ⟨h, trivial⟩) fun hr st M f P q hf _ t => ?_
  replace hr := hr.1
  refine law_enter h (by omega) hpos signer.toNat_lt (fun hl r tail Q' gone back => ?_) (fun hl => absurd hl (by omega))
  refine rooms_enter t hx ha h.bytes (by omega) h (fun i hi => ?_) once ?_ fun hd => ?_
  · obtain ⟨j, h1, h2⟩ := hj i hi
    rw [h2, toNat_word (by omega)]; omega
  · exact fun hk i hi c h z => gone z (no' hr hk i hi c h z)
  obtain ⟨c, hc, fit, pool, hQ⟩ := hQ hr st hd
  refine ⟨c, hc, fit, pool, fun f' hf' M' f'' P' t' hf'' => back _ _ ?_⟩
  rw [flag_of]
  exact answer_enter (ok := (roomLaw (turnOf pos) signer c a).isSome = true ∧ (roomDeal (turnOf pos) c.pool c.deal a).isSome = true) t' (by omega)
    (fun i hi => by have := (t'.held i hi).high; omega) (hQ _ Iff.rfl)

set_option maxRecDepth 8000 in
/-- **A deal action**, likewise. -/
theorem deal_run {a : DealAction} (h : Question ctx a.tag xs signer.toNat pos cs n room) (hv : ctx.value = 0) (hn : n ≤ 64) (hpos : pos < 2 ^ 64)
    (hx : xs = Codec.dealAction.encodeFields a) (ha : InWords (.deal a)) (hb : Holdable (.deal a) → DealAction.fieldsBounded a) (hh : DrawAgrees a)
    (hj : ∀ i < n, ∃ j < 31, (cs i).1.1 = j.toU256) (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (once : ∀ i < n, ∀ i' < i, (cs i').1.1.toNat = (cs i).1.1.toNat → (cs i).1.1.toNat < 22)
    (no : room ∧ Holdable (.deal a) → ∀ i < n, 15 ≤ (cs i).1.1.toNat → (cs i).1.1.toNat < 19 → ¬ Stored (cs i).1.1.toNat (cs i).2 → ∀ z, Q (.reverted z))
    (no' : room ∧ Holdable (.deal a) → ∀ i < n, ∀ c, (∀ c', ¬ DealTakes (cs i).1.1.toNat (cs i).2 c c') → ∀ z, Q (.reverted z))
    (unfit : ¬ (room ∧ Holdable (.deal a)) → (reply False False fun _ => []).length < 2 ^ 40 → Q (.finished (reply False False fun _ => [])))
    (hc : ∀ c, DealDrew cs n c → valuesOf cs n = c.values)
    (hQ : room ∧ Holdable (.deal a) → ∀ c, DealDrew cs n c → ∀ (ok : Prop) [Decidable ok], (ok ↔ (dealLaw (turnOf pos) signer c a).isSome = true) →
        (reply True ok ((dealLaw (turnOf pos) signer c a).getD c).values).length < 2 ^ 40 → Q (.finished (reply True ok ((dealLaw (turnOf pos) signer c a).getD c).values))) :
    Enter prog ctx 0 ⟨[], .empty⟩ Q := by
  have hk : 35 ≤ a.tag ∧ a.tag < 43 := by cases a <;> simp [DealAction.tag]
  have hsw : ¬ (a.tag = 33 ∨ a.tag = 34) := by omega
  refine read_run h hv (by omega) hn (fun _ => deal_readable hx ha) (fun h => absurd h hsw) hj hlen no unfit fun hr st M f P q hf _ t => ?_
  refine law_enter h (by omega) hpos signer.toNat_lt (fun hl => absurd hl (by omega)) (fun hl r tail Q' gone back => ?_)
  refine deals_enter a t h rfl (fun i hi => ?_) once (by omega) h.bytes hx (hb hr.2) hh hc ?_ fun c hd M' f'' P' t' hf'' => ?_
  · obtain ⟨j, h1, h2⟩ := hj i hi
    rw [h2, toNat_word (by omega)]; omega
  · exact fun i hi c h z => gone z (no' hr i hi c h z)
  refine back _ _ ?_
  rw [flag_of]
  exact answer_enter (ok := (dealLaw (turnOf pos) signer c a).isSome = true) t' (by omega)
    (fun i hi => by have := (t'.held i hi).high; omega) (hQ hr c hd _ Iff.rfl)

end Knomosis.StepLaws
