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

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {ret D : U256} {xs : List UInt8} {f C O : Nat} {P : Nat → Nat}
  {v : Nat → List UInt8} {c : DealCells} {now : Turn} {signer : ActorId} {d : Deal} {cs : Nat → Raw × Bytes} {n k pos l : Nat} {room : Prop} [Decidable room]

/-- For a ballot: the ledger draws its juror with the hash that the contract has. -/
def DrawAgrees : DealAction → Prop
  | .ballot deal _ on seat _ _ random _ _ _ => PickIs random deal on seat
  | _ => True

/-- What the cells tell keeps its bounds. -/
theorem DealDrew.bounded : ∀ {i : Nat} {c : DealCells}, DealDrew cs i c → (∀ d ∈ c.deal, Deal.fieldsBounded d) ∧ ∀ q ∈ c.pool, JuryPool.fieldsBounded q := by
  intro i
  induction i with
  | zero => rintro c rfl; exact ⟨nofun, nofun⟩
  | succ i ih =>
    rintro c' ⟨c, h, ht⟩
    have hc := ih h
    unfold DealTakes at ht
    split at ht
    · subst ht; exact hc
    split at ht
    · obtain ⟨q, hq, -, rfl⟩ := ht
      exact ⟨hc.1, fun _ e => Option.some.inj e ▸ hq⟩
    split at ht
    · obtain ⟨_, -, rfl⟩ := ht; exact hc
    split at ht
    · obtain ⟨_, -, rfl⟩ := ht; exact hc
    split at ht
    · obtain ⟨d, hd, -, rfl⟩ := ht
      exact ⟨fun _ e => Option.some.inj e ▸ hd, hc.2⟩
    · obtain ⟨_, -, rfl⟩ := ht; exact hc

/-- The pool that an action on a deal names. -/
def namedPool : DealAction → Option PoolId
  | .openPool .. | .setPlace .. | .openDeal .. => none
  | .accept _ p | .offer _ p .. | .ballot _ p .. | .appeal _ p .. | .close _ p .. => some p

/-- Its law needs the deal, and the deal's pool. -/
theorem dealLaw_deal {a : DealAction} {p : PoolId} (h : namedPool a = some p) (hc : ∀ d, c.deal = some d → p ≠ d.terms.pool) : dealLaw now signer c a = none := by
  cases hd : c.deal with
  | none => cases a <;> first | (simp [namedPool] at h; done) | (simp only [dealLaw, hd]; rfl)
  | some d =>
    have := hc d hd
    cases a <;> first
      | (simp [namedPool] at h; done)
      | (cases Option.some.inj h; simp [dealLaw, hd, this])

/-- Three of them need the pool's cell. -/
theorem dealLaw_pool {a : DealAction} (h : a.tag = 38 ∨ a.tag = 39 ∨ a.tag = 41) (hc : c.pool = none) : dealLaw now signer c a = none := by
  cases a <;> first
    | (simp [DealAction.tag] at h; done)
    | (simp [dealLaw, hc])

/-- A test of a small number that is written out. -/
theorem kind_is {a b : Nat} (ha : a < 256) (hb : b < 256) : (a.toU256.eqCheck b.toU256 = 0) = ¬ a = b := by
  rw [yes_eq (by omega) (by omega), yes_eq_zero]

/-- Where the pool is named. -/
theorem named_at {a : DealAction} {p : PoolId} (h : namedPool a = some p) (he : xs = Codec.dealAction.encodeFields a) : Tagged xs 18 0 8 p.toNat := by
  have go {deal : DealId} {ys : List UInt8} (e : xs = Encodable.encode deal ++ (Encodable.encode p ++ ys)) : Tagged xs 18 0 8 p.toNat := by
    have l1 : (Encodable.encode deal).length = 18 := by
      show (Encodable.encode deal.1 ++ Encodable.encode deal.2).length = 18
      rw [List.length_append, number_length, number_length]
    rw [has_all] at e
    simp only [has_both, l1, Nat.zero_add] at e
    exact number_iff.2 e.1.2.1
  cases a <;> first
    | (simp [namedPool] at h; done)
    | (cases Option.some.inj h; exact go he)

/-- What a law answers is what the laws together answer. -/
theorem DealLawful.back {Q' : Res → Prop} {s' : List U256} {o : Option DealCells} (h : DealLawful Q s f C c o)
    (hq : ∀ a M, Q (.returned ⟨a :: s, M⟩) → Q' (.returned ⟨a :: s', M⟩)) : DealLawful Q' s' f C c o :=
  fun M f' P' T hf => hq _ _ (h M f' P' T hf)

/-- **The laws that name a deal** first ask whether it is there, and in the pool that the action names. -/
theorem named_enter {p : PoolId} (w : Desk m f C P v O c) (hv : v = c.values) (hx : BytesIn ctx D xs) (hn : Tagged xs 18 0 8 p.toNat) (hk : 37 < k) (hk' : k < 256)
    (no : (∀ d, c.deal = some d → p ≠ d.terms.pool) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes : ∀ d, c.deal = some d → p = d.terms.pool → ∀ M, Looked m M →
      Enter prog ctx 13 ⟨Nat.toU256 0 :: k.toU256 :: O.toU256 :: D :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: C.toU256 :: ret :: s, M⟩ Q) :
    Then prog ctx t_0ae1_c204 Q (.returned ⟨O.toU256 :: Nat.toU256 255 :: k.toU256 :: D :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: C.toU256 :: ret :: s, m⟩) := by
  have := w.low; have := w.high; have := w.table.low
  have := w.table.free.top
  obtain ⟨-, a1, a2⟩ := w.value 10 (by decide)
  obtain ⟨-, -, a3, -⟩ := w.table.length (i := 10) (by decide)
  have n1 : (k = 35) = False := eq_false (by omega)
  have n2 : (k = 36) = False := eq_false (by omega)
  have n3 : (k = 37) = False := eq_false (by omega)
  have at13 {q : St} : Ends prog ctx t_0b0a_c13 q Q ↔ Enter prog ctx 13 q Q := (code 13).symm
  simp only [Nat.reduceMul, Nat.add_comm 320] at a1
  cases hd : c.deal with
  | none =>
    have hz : (v 10).length = 0 := by subst hv; show (cellBytes c.deal).length = 0; rw [hd]; rfl
    steps_mem [low8 hk', kind_is, n1, n2, n3, not_false_eq_true, ite_true, a1, a2, hz, code 14]
    exact no (by simp [hd]) _ (by only_read)
  | some d =>
    have hz : (v 10).length ≠ 0 := by subst hv; show (cellBytes c.deal).length ≠ 0; rw [hd]; exact deal_nonempty d
    have W := w.words
    have W2 := w.dealWords hd
    have l1 := p.toNat_lt; have l2 := d.terms.pool.toNat_lt
    steps_mem [low8 hk', kind_is, n1, n2, n3, not_false_eq_true, not_true_eq_false, ite_true, a1, a2, zero_test, yes_eq_zero, hz, yes_eq, yes_not, ite_false, readUint18_at hx hn, W, W2, low64 l1, low64 l2]
    by_cases h : p = d.terms.pool
    · rw [yes_isnt (not_not.2 (congrArg _ h))]
      exact yes d hd h _ (by only_read)
    · rw [yes_is (p := ¬ p.toNat = d.terms.pool.toNat) fun e => h (UInt64.toNat_inj.1 e)]
      steps_mem [code 13, code 14]
      exact no (fun d' e => by cases hd.symm.trans e; exact h) _ (by only_read)

/-- Three laws need the pool's cell too. -/
theorem pooled_enter (w : Desk m f C P v O c) (hv : v = c.values) (hk : k = 38 ∨ k = 39 ∨ k = 41) (no : c.pool = none → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (accept : k = 38 → ∀ q, c.pool = some q → ∀ M, Looked m M →
      Enter prog ctx 213 ⟨C.toU256 :: O.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: Nat.toU256 2056 :: ret :: s, M⟩ (Then prog ctx t_0808_c13 Q))
    (rest : ∀ j, k = 39 ∧ j = 212 ∨ k = 41 ∧ j = 211 → ∀ q, c.pool = some q → ∀ M, Looked m M →
      Enter prog ctx j ⟨C.toU256 :: O.toU256 :: D :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: Nat.toU256 2056 :: ret :: s, M⟩ (Then prog ctx t_0808_c13 Q)) :
    Enter prog ctx 13 ⟨Nat.toU256 0 :: k.toU256 :: O.toU256 :: D :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: C.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have := w.table.free.top
  obtain ⟨-, a1, a2⟩ := w.value 7 (by decide)
  obtain ⟨-, -, a3, -⟩ := w.table.length (i := 7) (by decide)
  simp only [Nat.reduceMul, Nat.add_comm 224] at a1
  cases hq : c.pool with
  | none =>
    have hz : (v 7).length = 0 := by subst hv; show (cellBytes c.pool).length = 0; rw [hq]; rfl
    obtain rfl | rfl | rfl := hk
    all_goals
      steps_mem [code 13, kind_is, not_false_eq_true, ite_true, a1, a2, hz, code 14]
      exact no hq _ (by only_read)
  | some q =>
    have hz : (v 7).length ≠ 0 := by subst hv; show (cellBytes c.pool).length ≠ 0; rw [hq]; exact (juryPool_length q).symm ▸ by decide
    obtain rfl | rfl | rfl := hk
    all_goals steps_mem [code 13, kind_is, not_false_eq_true, not_true_eq_false, ite_true, ite_false, a1, a2, zero_test, yes_eq_zero, hz]
    · exact accept rfl q hq _ (by only_read)
    · exact rest 212 (.inl ⟨rfl, rfl⟩) q hq _ (by only_read)
    · exact rest 211 (.inr ⟨rfl, rfl⟩) q hq _ (by only_read)

/-- **`run`** of the laws of deals decides the action's law on what its cells hold. -/
theorem deals_enter (a : DealAction) (T : Table m f C P v) (h : Question ctx (a.tag) xs signer.toNat pos cs n room) (hl : l = xs.length) (hk : ∀ i < n, (cs i).1.1.toNat ≤ 26)
    (once : ∀ i < n, ∀ i' < i, (cs i').1.1.toNat = (cs i).1.1.toNat → (cs i).1.1.toNat < 22) (hf : f + 2 ^ 22 < 2 ^ 64)
    (hx : BytesIn ctx D xs) (he : xs = Codec.dealAction.encodeFields a) (ha : DealAction.fieldsBounded a) (hh : DrawAgrees a) (hv : ∀ c, DealDrew cs n c → v = c.values)
    (no : ∀ i < n, ∀ c, (∀ c', ¬ DealTakes (cs i).1.1.toNat (cs i).2 c c') → ∀ z, Q (.reverted z))
    (hQ : ∀ c, DealDrew cs n c → DealLawful Q s (f + 1376) C c (dealLaw now signer c a)) :
    Enter prog ctx 204 ⟨C.toU256 :: (a.tag).toU256 :: D :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: (cellsAt l).toU256 :: n.toU256 :: ret :: s, m⟩ Q := by
  steps_mem [code 204]
  refine readDeals_enter h hl hk once T.free (by omega) no fun M c dc o g => ?_
  replace hQ := hQ c dc
  replace hv := hv c dc
  have w : Desk M (f + 1376) C P v f c := ⟨T.grown g, o, T.high, Nat.le_refl _, fun i hi => .inl (T.length hi).2.2.1⟩
  obtain ⟨bd, bq⟩ := dc.bounded
  have back (a : U256) (M : Memory) (h : Q (.returned ⟨a :: s, M⟩)) : Then prog ctx t_0808_c204 Q (.returned ⟨a :: ret :: s, M⟩) := by
    steps_mem []
    exact h
  have back' (a : U256) (M : Memory) (h : Q (.returned ⟨a :: s, M⟩)) : Then prog ctx t_0808_c13 Q (.returned ⟨a :: ret :: s, M⟩) := by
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
    exact openDeal_enter w hv hx he ha (by omega) (hQ.back back)
  | accept deal p =>
    refine named_enter w hv hx (named_at (a := .accept deal p) rfl he) (k := 38) (by decide) (by decide) (fun h M l => (hQ.no (dealLaw_deal rfl h) (hv ▸ (l.desk w).table) (by omega))) fun d hd hp M l => ?_
    subst hp
    replace w := l.desk w
    exact pooled_enter w hv (.inl rfl) (fun h M l => hQ.no (dealLaw_pool (.inl rfl) h) (hv ▸ (l.desk w).table) (by omega)) (fun _ q hq M l => accept_enter (l.desk w) hv hd hq (bd d hd) (bq q hq) (by omega) (hQ.back back')) (by simp)
  | offer deal p share file r dep =>
    refine named_enter w hv hx (named_at (a := .offer deal p share file r dep) rfl he) (k := 39) (by decide) (by decide) (fun h M l => (hQ.no (dealLaw_deal rfl h) (hv ▸ (l.desk w).table) (by omega))) fun d hd hp M l => ?_
    subst hp
    replace w := l.desk w
    refine pooled_enter w hv (.inr (.inl rfl)) (fun h M l => hQ.no (dealLaw_pool (.inr (.inl rfl)) h) (hv ▸ (l.desk w).table) (by omega)) nofun fun j hj q hq M l => ?_
    obtain rfl : j = 212 := by omega
    exact offer_enter (l.desk w) hv hd hq (bd d hd) ha.1 ha.2.2 ha.2.1 hx he (by omega) (hQ.back back')
  | ballot deal p on seat place period random choice r pay =>
    refine named_enter w hv hx (named_at (a := .ballot deal p on seat place period random choice r pay) rfl he) (k := 40) (by decide) (by decide) (fun h M l => (hQ.no (dealLaw_deal rfl h) (hv ▸ (l.desk w).table) (by omega))) fun d hd hp M l => ?_
    subst hp
    steps_mem [code 13, kind_is, ite_true, ite_false]
    exact ballot_enter (l.desk w) hv hd (bd d hd) (by omega) hx ha he hh (hQ.back back')
  | appeal deal p r bond =>
    refine named_enter w hv hx (named_at (a := .appeal deal p r bond) rfl he) (k := 41) (by decide) (by decide) (fun h M l => (hQ.no (dealLaw_deal rfl h) (hv ▸ (l.desk w).table) (by omega))) fun d hd hp M l => ?_
    subst hp
    replace w := l.desk w
    refine pooled_enter w hv (.inr (.inr rfl)) (fun h M l => hQ.no (dealLaw_pool (.inr (.inr rfl)) h) (hv ▸ (l.desk w).table) (by omega)) nofun fun j hj q hq M l => ?_
    obtain rfl : j = 211 := by omega
    exact appeal_enter (l.desk w) hv hd hq (bd d hd) ha hx he (by omega) (hQ.back back')
  | close deal p r payee appellant x y z =>
    refine named_enter w hv hx (named_at (a := .close deal p r payee appellant x y z) rfl he) (k := 42) (by decide) (by decide) (fun h M l => (hQ.no (dealLaw_deal rfl h) (hv ▸ (l.desk w).table) (by omega))) fun d hd hp M l => ?_
    subst hp
    steps_mem [code 13, kind_is, ite_true, ite_false]
    exact close_enter (l.desk w) hv hd (bd d hd) bq (by omega) hx ha.1 ha.2.1 ha.2.2 he (hQ.back back')

end Knomosis.StepLaws
