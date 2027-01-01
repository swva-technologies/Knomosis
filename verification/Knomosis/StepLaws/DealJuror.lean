-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepLaws.DealVote

/-!
Knomosis.StepLaws.DealJuror: the ballot is a law of its own (MV.1e).
-/

namespace Knomosis.StepLaws

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepLaws LegalKernel LegalKernel.Encoding LegalKernel.Deals LegalKernel.Governance LegalKernel.Authority
open LegalKernel.Swaps (sizeLimit)
open Knomosis.StepVMRoot hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m m' M : Memory} {s : List U256} {ret D : U256} {xs : List UInt8} {f f' C O : Nat} {P : Nat → Nat}
  {v : Nat → List UInt8} {c : DealCells} {now : Turn} {signer : ActorId} {d d' : Deal} {on : Bool} {p : Nat} {j J : JuryRound} {choice : Side}

gather_on 8 333 gather333

/-- What the fields of a ballot are. -/
theorem ballot_fields {deal : DealId} {pool : PoolId} {seat place period random : UInt64} {r : ResourceId} {pay : Amount}
    (hx : xs = Codec.dealAction.encodeFields (.ballot deal pool on seat place period random choice r pay)) (h1 : pay < 2 ^ 256) :
    (Tagged xs 18 0 8 pool.toNat ∧ Tagged xs 27 0 8 (flagWord on) ∧ Tagged xs 36 0 8 seat.toNat ∧ Tagged xs 45 0 8 place.toNat ∧ Tagged xs 54 0 8 period.toNat ∧
      Tagged xs 72 0 8 (sideWord choice - 1) ∧ Tagged xs 81 0 8 r.toNat ∧ Tagged xs 90 6 32 pay) ∧ 123 ≤ xs.length ∧
    Has xs 0 (Encodable.encode deal) ∧ Has xs 27 (Encodable.encode on ++ Encodable.encode seat) ∧ Has xs 63 (Encodable.encode random) := by
  rw [has_all, encode_deal] at hx
  have l1 : (Encodable.encode deal).length = 18 := by
    show (Encodable.encode deal.1 ++ Encodable.encode deal.2).length = 18
    rw [List.length_append, number_length, number_length]
  have l2 : (Encodable.encode on).length = 9 := cborHeadEncode_length _ _
  simp only [has_both, number_length, side_length, l1, l2, Nat.zero_add, Nat.reduceAdd] at hx ⊢
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, -⟩ := hx
  have := a9.length (by simp [encodeAmount, cborAmountHeadEncode])
  rw [amount_length] at this
  exact ⟨⟨number_iff.2 a1, flag_iff.2 a2, number_iff.2 a3, number_iff.2 a4, number_iff.2 a5, side_iff.2 a7, number_iff.2 a8, h1, a9⟩, this, a0, ⟨a2, a3⟩, a6⟩

/-- The ledger draws with the hash that the contract has. -/
def PickIs (random : UInt64) (deal : DealId) (on : Bool) (seat : UInt64) : Prop :=
  pick random deal on seat = (keccakBytes (Encodable.encode random ++ (Encodable.encode deal ++ (Encodable.encode on ++ Encodable.encode seat)))).toNat

/-- The same remainder. -/
theorem PickIs.mod {random seat : UInt64} {deal : DealId} (h : PickIs random deal on seat) {n : Nat} : pick random deal on seat % n =
    (keccakBytes (Encodable.encode random ++ (Encodable.encode deal ++ (Encodable.encode on ++ Encodable.encode seat)))).toNat % n := by
  rw [PickIs] at h; rw [h]

/-- The place was drawn, and its turn has come. -/
structure DrawnOk (now : Turn) (d : Deal) (j : JuryRound) (deal : DealId) (on : Bool) (seat place period random : UInt64) : Prop where
  /-- The period draws this round. -/
  when_ : period.toNat = j.drawPeriod
  /-- It is over. -/
  due : j.drawPeriod * drawTurns ≤ now.toNat
  /-- The seat is open. -/
  open_ : seat.toNat < j.seats on now
  /-- The round still takes votes. -/
  cast : j.cast < jurySize on
  /-- There are places. -/
  places : d.places ≠ 0
  /-- The draw. -/
  drawn : pick random deal on seat % d.places.toNat = place.toNat

/-- The round's record, by its deal. -/
theorem Desk.round (w : Desk m f C P v O c) (hd : c.deal = some d) (hj : d.round on = some j) : ∃ u, Row m (roundAt O on) (roundWords u (some j)) := by
  cases on with
  | false => have r := w.first hd; rwa [show d.first = some j from hj] at r
  | true => have r := w.appeal hd; rwa [show d.appeal.map (·.1) = some j from hj] at r

/-- **The draw, and the vote.** -/
theorem picked_enter {seat place random : UInt64} {deal : DealId} (w : Desk m f C P v O c) (hv : v = c.values) (hd : c.deal = some d) (hj : d.round on = some j)
    (bd : Deal.fieldsBounded d) (hf : f + 2 ^ 20 < 2 ^ 64) (hx : BytesIn ctx D xs) (hl : 123 ≤ xs.length)
    (n2 : Tagged xs 45 0 8 place.toNat) (n4 : Tagged xs 72 0 8 (sideWord choice - 1)) (h0 : d.places ≠ 0)
    (h1 : Has xs 0 (Encodable.encode deal)) (h2 : Has xs 27 (Encodable.encode on ++ Encodable.encode seat)) (h3 : Has xs 63 (Encodable.encode random))
    (hh : PickIs random deal on seat)
    (yes : pick random deal on seat % d.places.toNat = place.toNat →
      ∀ M f' P', Table M f' C P' { c with deal := some (d.afterBallot on (j.vote on now choice)), ballot := some choice }.values → f' ≤ f + 2 ^ 15 → Q (.returned ⟨Nat.toU256 1 :: s, M⟩))
    (no : ¬ pick random deal on seat % d.places.toNat = place.toNat → ∀ M f' P', Table M f' C P' v → f' ≤ f + 2 ^ 15 → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 119 ⟨(D + Nat.toU256 27) :: Nat.toU256 0 :: xs.length.toU256 :: D :: (jurySize on).toU256 :: now.toNat.toU256 :: (roundAt O on).toU256 :: (O + 128).toU256 :: Nat.toU256 36 ::
      C.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have hp : O + 704 ≤ roundAt O on ∧ roundAt O on + 192 ≤ O + 1088 := by cases on <;> simp [roundAt]
  have l1 : (Encodable.encode deal).length = 18 := by
    show (Encodable.encode deal.1 ++ Encodable.encode deal.2).length = 18
    rw [List.length_append, number_length, number_length]
  have l2 : (Encodable.encode on ++ Encodable.encode seat).length = 18 := by
    rw [List.length_append, number_length]; exact congrArg (· + 9) (cborHeadEncode_length _ _)
  have s1 : ctx.calldata.sliceD D.toNat 18 0 = Encodable.encode deal := (slice hx (o := 0) (n := 18) (by omega) (by rfl)).trans (by have h := h1; rw [Has, l1] at h; exact h)
  have s2 : ctx.calldata.sliceD (D.toNat + 27) 18 0 = Encodable.encode on ++ Encodable.encode seat := (slice hx (o := 27) (n := 18) (by omega) (by rfl)).trans (by have h := h2; rw [Has, l2] at h; exact h)
  have s3 : ctx.calldata.sliceD (D.toNat + 63) 9 0 = Encodable.encode random := (slice hx (o := 63) (n := 9) (by omega) (by rfl)).trans (by have h := h3; rw [Has, number_length] at h; exact h)
  refine pick_stage w hd (by omega) h0 hx n2 (by omega) s3 s1 s2 (fun a6 M g => ?_) fun h M g =>
    no (fun e => h (hh.mod.symm.trans e)) M _ _ (w.grown g).table (by omega)
  exact vote_enter hx n4 (w.grown g) hv hd hj bd (by omega) fun M f' P' T l => yes (hh.mod.trans a6) M f' P' T (by omega)

/-- **The drawn juror's vote**: the seat, the place and the count. -/
theorem drawn_enter {seat place period random : UInt64} {deal : DealId} (w : Desk m f C P v O c) (hv : v = c.values) (hd : c.deal = some d) (hj : d.round on = some j)
    (bd : Deal.fieldsBounded d) (hf : f + 2 ^ 20 < 2 ^ 64) (hx : BytesIn ctx D xs) (hl : 123 ≤ xs.length)
    (n1 : Tagged xs 36 0 8 seat.toNat) (n2 : Tagged xs 45 0 8 place.toNat) (n3 : Tagged xs 54 0 8 period.toNat) (n4 : Tagged xs 72 0 8 (sideWord choice - 1))
    (h1 : Has xs 0 (Encodable.encode deal)) (h2 : Has xs 27 (Encodable.encode on ++ Encodable.encode seat)) (h3 : Has xs 63 (Encodable.encode random))
    (hh : PickIs random deal on seat)
    (yes : DrawnOk now d j deal on seat place period random →
      ∀ M f' P', Table M f' C P' { c with deal := some (d.afterBallot on (j.vote on now choice)), ballot := some choice }.values → f' ≤ f + 2 ^ 15 → Q (.returned ⟨Nat.toU256 1 :: s, M⟩))
    (no : ¬ (DrawnOk now d j deal on seat place period random) → ∀ M f' P', Table M f' C P' v → f' ≤ f + 2 ^ 15 → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) :
    Enter prog ctx 114 ⟨Nat.toU256 0 :: Nat.toU256 0 :: (flagWord on).toU256 :: xs.length.toU256 :: D :: (D + Nat.toU256 27) :: now.toNat.toU256 :: (roundAt O on).toU256 :: (O + 128).toU256 :: Nat.toU256 36 ::
      C.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have hp : O + 704 ≤ roundAt O on ∧ roundAt O on + 192 ≤ O + 1088 := by cases on <;> simp [roundAt]
  have round {M : Memory} (w : Desk M f C P v O c) := w.round hd hj
  have no' := no
  have no {M : Memory} {f1} (w : Desk M f1 C P v O c) (l : f1 ≤ f + 96) (h) := no h M f1 P w.table (by omega)
  have go : Enter prog ctx 115 ⟨(D + Nat.toU256 27) :: (flagWord on).toU256 :: xs.length.toU256 :: D :: (jurySize on).toU256 :: now.toNat.toU256 :: (roundAt O on).toU256 :: (O + 128).toU256 :: Nat.toU256 36 ::
      C.toU256 :: ret :: s, m⟩ Q := by
    obtain ⟨u, R⟩ := round w
    refine period_stage (by omega) R hx n3 (fun a1 a2 M l => ?_) fun h M l => no (l.desk w) (by omega) fun e => h ⟨e.when_, e.due⟩
    replace w := l.desk w
    refine place_word w hd (by omega) (fun a5 M l => ?_) fun h M l => no (l.desk w) (by omega) fun e => h e.places
    replace w := l.desk w
    refine seat_stage hx n1 a2 (fun a3 b e => ?_) fun h => no w (by omega) fun e => h e.open_
    obtain ⟨u, R⟩ := round w
    refine cast_stage (by omega) R (fun a4 M l => ?_) fun h M l => no (l.desk w) (by omega) fun e => h e.cast
    replace w := l.desk w
    exact picked_enter w hv hd hj bd hf hx hl n2 n4 a5 h1 h2 h3 hh (fun a6 => yes ⟨a1, a2, a3, a4, a5, a6⟩) fun h => no' fun e => h e.drawn
  have at93 {q : St} : Ends prog ctx t_2f8c_c115 q Q ↔ Enter prog ctx 115 q Q := (code 115).symm
  cases on with
  | false =>
    have e1 : (flagWord false).toU256 = Nat.toU256 0 := rfl
    steps_mem [code 114, ↓at93, e1]
    exact go
  | true =>
    have e1 : (flagWord true).toU256 = Nat.toU256 1 := rfl
    steps_mem [code 114, ↓at93, e1]
    exact go

/-- What a ballot needs, once its round has begun. -/
def BallotOk (now : Turn) (signer : ActorId) (c : DealCells) (d : Deal) (j : JuryRound) (l : Place) (deal : DealId) (pool : PoolId) (on : Bool)
    (seat place period random : UInt64) (r : ResourceId) (pay : Amount) : Prop :=
  pool = d.terms.pool ∧ d.result now = none ∧ (on ∨ d.appeal = none) ∧ r = d.terms.resource ∧ pay = d.jurorPay on ∧
    DrawnOk now d j deal on seat place period random ∧
    l.actor = signer ∧ l.sits d.opened j.start ∧ d.sideOf signer = none ∧ signer ≠ d.terms.payer ∧ c.ballot = none

noncomputable instance {l : Place} {deal : DealId} {pool : PoolId} {seat place period random : UInt64} {r : ResourceId} {pay : Amount} :
    Decidable (BallotOk now signer c d j l deal pool on seat place period random r pay) := Classical.propDecidable _

/-- **Every check of a ballot**, once its round has begun and no appeal is in its way. -/
theorem checks_enter {seat place period random : UInt64} {deal : DealId} {pool : PoolId} {pay : Amount} {r : ResourceId}
    (w : Desk m f C P v O c) (hv : v = c.values) (hd : c.deal = some d) (hj : d.round on = some j)
    (bd : Deal.fieldsBounded d) (hf : f + 2 ^ 20 + 2 ^ 10 < 2 ^ 64) (hx : BytesIn ctx D xs) (b1 : pay < 2 ^ 256)
    (he : xs = Codec.dealAction.encodeFields (.ballot deal pool on seat place period random choice r pay)) (ha : on ∨ d.appeal = none)
    (hh : PickIs random deal on seat)
    (hQ : DealLawful Q s f C c (dealLaw now signer c (.ballot deal pool on seat place period random choice r pay))) :
    Enter prog ctx 104 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: (flagWord on).toU256 :: xs.length.toU256 :: D :: (D + Nat.toU256 27) :: now.toNat.toU256 :: (roundAt O on).toU256 :: (O + 128).toU256 :: Nat.toU256 36 ::
      C.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have hp : O + 704 ≤ roundAt O on ∧ roundAt O on + 192 ≤ O + 1088 := by cases on <;> simp [roundAt]
  obtain ⟨⟨n0, -, n1, n2, n3, n4, n5, n6⟩, hl, x1, x2, x3⟩ := ballot_fields he b1
  cases hm : c.place with
  | none =>
    have no {M f' P'} := hQ.no (m := M) (f' := f') (P := P') (by simp only [dealLaw, hd, hj, hm, Option.bind_eq_bind, Option.bind_some, Option.bind_none])
    exact place_there hp w hv (by omega) (fun h => absurd hm h) fun _ M l => no (hv ▸ (l.desk w).table) (by omega)
  | some l =>
    have eq : dealLaw now signer c (.ballot deal pool on seat place period random choice r pay) = if BallotOk now signer c d j l deal pool on seat place period random r pay then
        some { c with deal := some (d.afterBallot on (j.vote on now choice)), ballot := some choice } else none := by
      simp only [dealLaw, hd, hj, hm, Option.bind_eq_bind, Option.bind_some, guard]
      exact guard_some.trans (if_congr ⟨fun ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b⟩ => ⟨b0, b1, b2, b3, b4, ⟨b5, b6, b7, b8, b9, b10⟩, b⟩,
        fun ⟨b0, b1, b2, b3, b4, ⟨b5, b6, b7, b8, b9, b10⟩, b⟩ => ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b⟩⟩ rfl rfl)
    rw [eq] at hQ
    have no {M : Memory} {f'} (w : Desk M f' C P v O c) (h : f' ≤ f + 96) (hh : ¬ BallotOk now signer c d j l deal pool on seat place period random r pay) :
        Q (.returned ⟨Nat.toU256 0 :: s, M⟩) := hQ.no (ite_eq_right hh) (hv ▸ w.table) (by omega)
    refine place_there hp w hv (by omega) (fun _ M l => ?_) fun h => absurd (by rw [hm]; exact Option.some_ne_none _) h
    replace w := l.desk w
    refine no_ballot hp w hv (by omega) (fun a15 M l => ?_) fun h M l => no (l.desk w) (by omega) fun e => h e.2.2.2.2.2.2.2.2.2.2
    replace w := l.desk w
    refine ballot_pool hp w hd hx n0 (by omega) (fun a0 M l => ?_) fun h M l => no (l.desk w) (by omega) fun e => h e.1
    replace w := l.desk w
    refine ballot_result hp w hd bd (by omega) (fun a1 M w => ?_) fun h M w => no w (by omega) fun e => h e.2.1
    refine ballot_resource hp w hd hx n5 (by omega) (fun a3 M l => ?_) fun h M l => no (l.desk w) (by omega) fun e => h e.2.2.2.1
    replace w := l.desk w
    refine ballot_pay hp w hd bd hx n6 (by omega) (fun a4 M l => ?_) fun h M l => no (l.desk w) (by omega) fun e => h e.2.2.2.2.1
    replace w := l.desk w
    refine ballot_juror hp w hm (by omega) (fun a11 M l => ?_) fun h M l => no (l.desk w) (by omega) fun e => h e.2.2.2.2.2.2.1
    replace w := l.desk w
    refine ballot_sits hp w hd hm (w.round hd hj) (by omega) (fun a12 M l => ?_) fun h M l => no (l.desk w) (by omega) fun e => h e.2.2.2.2.2.2.2.1
    replace w := l.desk w
    refine ballot_side w hd (by omega) (fun a13 M w => ?_) fun h M w => no w (by omega) fun e => h e.2.2.2.2.2.2.2.2.1
    refine ballot_payer w hd (by omega) (fun a14 M l => ?_) fun h M l => no (l.desk w) (by omega) fun e => h e.2.2.2.2.2.2.2.2.2.1
    replace w := l.desk w
    exact drawn_enter w hv hd hj bd (by omega) hx hl n1 n2 n3 n4 x1 x2 x3 hh
      (fun a5 M f' P' T l => hQ.yes (ite_eq_left ⟨a0, a1, ha, a3, a4, a5, a11, a12, a13, a14, a15⟩) T rfl (by omega))
      fun h M f' P' T l => hQ.no (ite_eq_right fun e => h e.2.2.2.2.2.1) (hv ▸ T) (by omega)

/-- **The round** has begun, and the first jury votes only while there is no appeal. -/
theorem begun_stage (w : Desk m f C P v O c) (hd : c.deal = some d)
    (yes : ∀ j, d.round on = some j → (on ∨ d.appeal = none) → ∀ M, Looked m M → Enter prog ctx 104 ⟨O.toU256 :: signer.toNat.toU256 :: Nat.toU256 0 :: (flagWord on).toU256 :: xs.length.toU256 :: D :: (D + Nat.toU256 27) :: now.toNat.toU256 :: (roundAt O on).toU256 :: (O + 128).toU256 :: Nat.toU256 36 :: C.toU256 :: ret :: s, M⟩ Q)
    (no : d.round on = none ∨ ¬ (on ∨ d.appeal = none) → ∀ M, Looked m M → Q (.returned ⟨Nat.toU256 0 :: s, M⟩)) (hf : f + 2 ^ 10 < 2 ^ 64) :
    Enter prog ctx 103 ⟨signer.toNat.toU256 :: O.toU256 :: (flagWord on).toU256 :: xs.length.toU256 :: D :: (D + Nat.toU256 27) :: now.toNat.toU256 :: (roundAt O on).toU256 :: (O + 128).toU256 :: Nat.toU256 36 ::
      C.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  have at73 {q : St} : Ends prog ctx t_2f36_c104 q Q ↔ Enter prog ctx 104 q Q := (code 104).symm
  obtain ⟨u1, R1⟩ := w.first hd
  obtain ⟨u2, R2⟩ := w.appeal hd
  have W1 := w.dealWords hd
  have len {u o} : 0 < (roundWords u o).length := by rw [roundWords_length]; omega
  replace R1 : m.wordAt (O + 704) = _ := R1 0 len
  replace R2 : m.wordAt (O + 896) = _ := R2 0 len
  cases on with
  | true =>
    have e1 : (flagWord true).toU256 = Nat.toU256 1 := rfl
    cases h : d.appeal with
    | none =>
      rw [h] at R2
      replace R2 : m.wordAt (O + 896) = Nat.toU256 0 := R2
      steps_mem [code 103, ↓at73, e1, show roundAt O true = O + 896 from rfl, R2, W1, code 132]
      refine (refused_ballot 82 (by decide)).2 (no (.inl ?_) _ (by only_read))
      rw [Deal.round, h]; rfl
    | some r =>
      rw [h] at R2
      replace R2 : m.wordAt (O + 896) = Nat.toU256 1 := R2
      steps_mem [code 103, ↓at73, e1, show roundAt O true = O + 896 from rfl, R2, W1, code 132]
      exact yes r.1 (by rw [Deal.round, h]; rfl) (.inl rfl) _ (by only_read)
  | false =>
    have e1 : (flagWord false).toU256 = Nat.toU256 0 := rfl
    cases h1 : d.first with
    | none =>
      rw [h1] at R1
      replace R1 : m.wordAt (O + 704) = Nat.toU256 0 := R1
      steps_mem [code 103, ↓at73, e1, show roundAt O false = O + 704 from rfl, R1, W1, code 132]
      refine (refused_ballot 82 (by decide)).2 (no (.inl h1) _ (by only_read))
    | some r =>
      rw [h1] at R1
      replace R1 : m.wordAt (O + 704) = Nat.toU256 1 := R1
      cases h : d.appeal with
      | none =>
        rw [h] at R2
        replace R2 : m.wordAt (O + 896) = Nat.toU256 0 := R2
        steps_mem [code 103, ↓at73, e1, show roundAt O false = O + 704 from rfl, R1, R2, W1, code 132]
        exact yes r h1 (.inr h) _ (by only_read)
      | some r2 =>
        rw [h] at R2
        replace R2 : m.wordAt (O + 896) = Nat.toU256 1 := R2
        steps_mem [code 103, ↓at73, e1, show roundAt O false = O + 704 from rfl, R1, R2, W1, code 132]
        refine (refused_ballot 82 (by decide)).2 (no (.inr fun e => ?_) _ (by only_read))
        cases e with
        | inl e => cases e
        | inr e => rw [h] at e; cases e

/-- **`_ballot`** is the law. -/
theorem ballot_enter {seat place period random : UInt64} {deal : DealId} {pool : PoolId} {pay : Amount} {r : ResourceId}
    (w : Desk m f C P v O c) (hv : v = c.values) (hd : c.deal = some d)
    (bd : Deal.fieldsBounded d) (hf : f + 2 ^ 21 < 2 ^ 64) (hx : BytesIn ctx D xs) (b1 : pay < 2 ^ 256)
    (he : xs = Codec.dealAction.encodeFields (.ballot deal pool on seat place period random choice r pay))
    (hh : PickIs random deal on seat)
    (hQ : DealLawful Q s f C c (dealLaw now signer c (.ballot deal pool on seat place period random choice r pay))) :
    Enter prog ctx 308 ⟨C.toU256 :: O.toU256 :: D :: xs.length.toU256 :: signer.toNat.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have := w.low; have := w.high; have := w.table.low
  obtain ⟨⟨-, n0, -⟩, -⟩ := ballot_fields he b1
  have W := w.words
  have W1 := w.dealWords hd
  have at72 {q : St} : Ends prog ctx t_2f2b_c103 q Q ↔ Enter prog ctx 103 q Q := (code 103).symm
  have rest (M) (l : Looked m M) : Enter prog ctx 103 ⟨signer.toNat.toU256 :: O.toU256 :: (flagWord on).toU256 :: xs.length.toU256 :: D :: (D + Nat.toU256 27) :: now.toNat.toU256 :: (roundAt O on).toU256 :: (O + 128).toU256 :: Nat.toU256 36 :: C.toU256 :: ret :: s, M⟩ Q := by
    replace w := l.desk w
    refine begun_stage w hd (fun j hj ha M l => checks_enter (l.desk w) hv hd hj bd (by omega) hx b1 he ha hh hQ) (fun h M l => ?_) (by omega)
    refine hQ.no ?_ (hv ▸ (l.desk w).table) (by omega)
    cases hj : d.round on with
    | none => simp only [dealLaw, hd, hj, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
    | some j =>
      have h := h.resolve_left (by rw [hj]; exact Option.some_ne_none _)
      cases hm : c.place with
      | none => simp only [dealLaw, hd, hj, hm, Option.bind_eq_bind, Option.bind_some, Option.bind_none]
      | some l =>
        simp only [dealLaw, hd, hj, hm, Option.bind_eq_bind, Option.bind_some, guard]
        exact guard_some.trans (ite_eq_right fun e => h e.2.2.1)
  have hs := hx.short; have hh := hx.high
  obtain ⟨p1, p2, p3, g1, g2, g3⟩ := field_at hx n0 (by decide)
  have hg := n0.gather hx (by decide)
  have g4 : (Nat.toU256 8).ltCheck (Nat.toU256 8) = 0 := by decide +kernel
  have g5 : (UInt8.toNat 0).toU256 = 0 := rfl
  have at_loop {q : St} : Ends prog ctx t_2874_c308 q Q ↔ Enter prog ctx 308 q Q := (code 308).symm
  rw [g5] at g1
  steps_mem [code 308, ↓at_loop, W, p1, p2, p3, g1, yes_lt, yes_gt, yes_not, yes_eq_zero, not_not, g2, g3, not_false_eq_true]
  refine (gather333 8 0 rfl).2 ?_
  rw [hg]
  cases on with
  | true =>
    have e1 : ((flagWord true).toU256.and (Nat.toU256 1 <<< 64 - Nat.toU256 1)).eqCheck (Nat.toU256 1) = Nat.toU256 1 := by decide +kernel
    steps_mem [code 308, g4, e1, W, W1, ↓at72]
    exact rest _ (by only_read)
  | false =>
    have e1 : ((flagWord false).toU256.and (Nat.toU256 1 <<< 64 - Nat.toU256 1)).eqCheck (Nat.toU256 1) = Nat.toU256 0 := by decide +kernel
    steps_mem [code 308, g4, e1, W, W1, ↓at72]
    exact rest _ (by only_read)

end Knomosis.StepLaws
