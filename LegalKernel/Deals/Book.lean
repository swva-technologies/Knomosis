-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Authority.DealGate
import LegalKernel.Swaps.Book

/-!
# LegalKernel.Deals.Book — what the laws keep of every deal

Genesis Plan §8.13; design `docs/planning/jury_design.md` §6 and §7.

`Kept` holds of the deals after every action: each fits its terms and its
juries, and stands under its payer's name.
From it follows how a deal ends:

* `Deal.split_sum`: it pays what the court holds for it, to the last unit;
* `Deal.result_final`: a final result stays;
* `Deal.ruling_is_an_offer`: a jury's result is what the winner offered;
* `Deal.result_isSome`: there is a result from 24 days after the last turn;
* `owed_apply`: an action changes what the court owes by what it pays in
  and out;
* `sits_apply`: nobody becomes a juror of a deal after it was opened, and
  nobody stops being one but by leaving.

`Runtime/DealReachable.lean` carries them along runs of the runtime.  Turns
are `Nat` here, so that a day added to one cannot overflow.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Deals

open Std
open LegalKernel.Bridge (courtActor)
open LegalKernel.Governance (pairCmp Turn)
open LegalKernel.Swaps (weigh weigh_insert weigh_insert_absent weigh_erase)

/-! ## What is kept -/

/-- How far a round is in turn `now`, and that its votes fit its size. -/
structure JuryRound.Good (r : JuryRound) (appeal : Bool) (now : Nat) : Prop where
  /-- It has begun. -/
  started : r.start.toNat ≤ now
  /-- Nobody votes in a full jury. -/
  fits : r.cast ≤ jurySize appeal
  /-- Without a majority there is no decision. -/
  undecided : r.decided = none → 2 * r.forPayer.toNat < jurySize appeal ∧
    2 * r.forPayee.toNat < jurySize appeal
  /-- A decision came while the jury had time. -/
  timely : ∀ t w, r.decided = some (t, w) →
    r.start.toNat ≤ t.toNat ∧ t.toNat < r.start.toNat + juryTurns ∧ t.toNat ≤ now

/-- What holds in turn `now` of every deal the ledger has. -/
structure Deal.Good (d : Deal) (now : Nat) : Prop where
  /-- Its terms are ones to open a deal with. -/
  valid : d.terms.valid
  /-- An offer is a part of the amount. -/
  payer : ∀ x, d.byPayer = some x → x ≤ d.terms.amount
  /-- So is the other. -/
  payee : ∀ x, d.byPayee = some x → x ≤ d.terms.amount
  /-- The first offer came before the last turn. -/
  offered : (d.byPayer.isSome ∨ d.byPayee.isSome) →
    d.offered.toNat < d.terms.last.toNat ∧ d.offered.toNat ≤ now
  /-- A jury begins once both offers are in. -/
  first : ∀ r, d.first = some r → r.Good false now ∧ d.byPayer.isSome ∧ d.byPayee.isSome ∧
    r.start.toNat < d.offered.toNat + answerTurns
  /-- An appeal begins within a day of the first ruling, by a side. -/
  appeal : ∀ r a, d.appeal = some (r, a) → r.Good true now ∧ (d.sideOf a).isSome ∧
    ∃ f t w, d.first = some f ∧ f.decided = some (t, w) ∧ r.start.toNat < t.toNat + dayTurns
  /-- It was opened by now. -/
  begun : d.opened.toNat ≤ now

/-- What every action keeps. -/
def Kept (s : DealState) (now : Nat) : Prop :=
  ∀ (n : DealId) (d : Deal), s.deal? n = some d →
    d.Good now ∧ d.terms.payer = n.1

/-- Time harms no round. -/
theorem JuryRound.Good.mono {r : JuryRound} {appeal : Bool} {now later : Nat}
    (h : r.Good appeal now) (h_le : now ≤ later) : r.Good appeal later :=
  ⟨Nat.le_trans h.started h_le, h.fits, h.undecided, fun a b e =>
    ⟨(h.timely a b e).1, (h.timely a b e).2.1, Nat.le_trans (h.timely a b e).2.2 h_le⟩⟩

/-- Time harms no deal. -/
theorem Deal.Good.mono {d : Deal} {now later : Nat} (h : d.Good now) (h_le : now ≤ later) :
    d.Good later :=
  ⟨h.valid, h.payer, h.payee, fun x => ⟨(h.offered x).1, Nat.le_trans (h.offered x).2 h_le⟩,
    fun r e => ⟨(h.first r e).1.mono h_le, (h.first r e).2⟩,
    fun r a e => ⟨(h.appeal r a e).1.mono h_le, (h.appeal r a e).2⟩, Nat.le_trans h.begun h_le⟩

/-- Time harms nothing that is kept. -/
theorem Kept.mono {s : DealState} {now later : Nat} (h : Kept s now) (h_le : now ≤ later) :
    Kept s later := fun n d hd => ⟨(h n d hd).1.mono h_le, (h n d hd).2⟩

/-! ## How a deal ends -/

namespace Deal

/-- What the first jury was paid is no more than a side's deposit. -/
theorem firstFee_le_deposit {d : Deal} {now : Nat} (h : d.Good now) :
    d.firstFee ≤ d.terms.deposit := by
  unfold firstFee DealTerms.deposit
  cases hf : d.first with
  | none => exact Nat.zero_le _
  | some r =>
    have h_cast : (r.cast : Nat) ≤ 3 := (h.first r hf).1.fits
    have h_gap : d.gap ≤ d.terms.amount := by
      unfold gap
      cases hx : d.byPayee with
      | none => exact Nat.le_trans (Nat.sub_le _ _) (Nat.zero_le _)
      | some x => exact Nat.le_trans (Nat.sub_le _ _) (h.payee x hx)
    have h_pay : d.pay ≤ max d.terms.minPay (d.terms.amount / 30) :=
      Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.le_trans (Nat.div_le_div_right h_gap) (Nat.le_max_right _ _)⟩
    show d.pay * r.cast ≤ _
    rw [Nat.mul_comm 3]
    exact Nat.mul_le_mul h_pay h_cast

/-- **What a deal pays is what the court holds for it**, however it ends. -/
theorem split_sum {d : Deal} {now : Nat} (h : d.Good now) (res : Result)
    (h_share : res.share ≤ d.terms.amount) :
    (d.split res).1 + (d.split res).2.1 + (d.split res).2.2 = d.held := by
  have h_fee := firstFee_le_deposit h
  have h_payee : d.firstFee = 0 ∨ d.byPayee.isSome := by
    cases hf : d.first with
    | none => exact .inl (by simp [firstFee, hf])
    | some r => exact .inr (h.first r hf).2.2.1
  -- The amounts, as numbers.
  have sums {amount share deposit fee left : Nat} (h₁ : share ≤ amount) (h₂ : fee ≤ deposit) :
      (amount - share + deposit - fee + (share + deposit) + left =
          amount + deposit + deposit - fee + left) ∧
        (amount - share + deposit + (share + deposit - fee) + left =
          amount + deposit + deposit - fee + left) ∧
        (amount - share + deposit - (fee - fee / 2) + (share + deposit - fee / 2) + left =
          amount + deposit + deposit - fee + left) ∧
        amount - share + deposit + share + left = amount + deposit + left := by omega
  obtain ⟨s₁, s₂, s₃, s₄⟩ := sums (left := d.bondLeft) h_share h_fee
  unfold split held
  rcases h_payee with h0 | h0
  · have h_none (s : Side) : d.owes res s = 0 := by
      unfold owes; rw [h0]; cases res.loser <;> cases s <;> simp
    obtain ⟨_, _, _, t⟩ := sums (left := d.payeeDeposit + d.bondLeft) h_share
      (Nat.zero_le d.terms.deposit)
    simp only [h_none, h0, Nat.sub_zero]
    simpa only [Nat.add_assoc] using t
  · unfold owes payeeDeposit
    rcases hl : res.loser with _ | (_ | _) <;> simp only [h0, ite_true, reduceCtorEq, ite_false,
      Nat.sub_zero] <;> assumption

/-- **A ruling is an offer.** -/
@[headline "JL" "A jury's result is one of the two offers"]
theorem ruling_is_an_offer {d : Deal} {now : Nat} (h : d.Good now) {t : Turn} {res : Result}
    {l : Side} (hr : d.result t = some res) (hl : res.loser = some l) :
    d.offer l.other = some res.share := by
  have key : ∀ w, d.byPayer.isSome → d.byPayee.isSome → (d.rule w).loser = some l →
      d.offer l.other = some (d.rule w).share := by
    intro w h1 h2 h3
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h2
    cases w <;> cases l <;> simp_all [rule, offer, Side.other]
  unfold result at hr
  rcases hf : d.first with _ | r
  · rw [hf] at hr; dsimp only at hr
    split at hr <;> first | (split at hr <;> simp_all <;> grind) | grind
  · have ⟨_, h1, h2, _⟩ := h.first r hf
    rw [hf] at hr; dsimp only at hr
    split at hr
    · grind
    · split at hr
      · grind
      · split at hr
        · split at hr <;> grind
        · grind

/-- **A final result stays.** -/
@[headline "JL" "A final result stays"]
theorem result_final {d : Deal} {now later : Turn} {res : Result}
    (hr : d.result now = some res) (h_le : now ≤ later) : d.result later = some res := by
  have h_le : now.toNat ≤ later.toNat := UInt64.le_iff_toNat_le.mp h_le
  unfold result at hr ⊢
  rcases hf : d.first with _ | f <;> rw [hf] at hr <;> dsimp only at hr ⊢
  · split at hr <;> grind
  · rcases hd : f.decided with _ | ⟨x, w⟩ <;> rw [hd] at hr <;> dsimp only at hr ⊢
    · grind
    · split at hr
      · grind
      · split at hr <;> grind

/-- **The loser pays**: after a ruling the winner has its part and its whole
    deposit back. -/
@[headline "JL" "The loser pays the jury"]
theorem loser_pays {d : Deal} {res : Result} :
    (res.loser = some .payee →
      (d.split res).1 = d.terms.amount - res.share + d.terms.deposit) ∧
    (res.loser = some .payer → d.byPayee.isSome →
      (d.split res).2.1 = res.share + d.terms.deposit) := by
  constructor <;> intros <;> simp_all [split, owes, payeeDeposit]

/-- A result gives the payee a part of the amount. -/
theorem result_share_le {d : Deal} {now : Nat} (h : d.Good now) {t : Turn} {res : Result}
    (hr : d.result t = some res) : res.share ≤ d.terms.amount := by
  have hv : d.terms.fallback ≤ d.terms.amount := h.valid.2.2.2.2.2.2.1
  have := h.payer
  have := h.payee
  have key : ∀ w, (d.rule w).share ≤ d.terms.amount := by
    intro w
    cases w <;> simp only [rule, offer]
    · rcases hx : d.byPayer with _ | x <;> simp_all
    · rcases hx : d.byPayee with _ | x <;> simp_all
  unfold result at hr
  rcases hf : d.first with _ | f <;> rw [hf] at hr <;> dsimp only at hr
  · split at hr <;> grind
  · rcases hd : f.decided with _ | ⟨x, w⟩ <;> rw [hd] at hr <;> dsimp only at hr
    · grind
    · split at hr
      · grind
      · split at hr <;> grind

/-- So does what a side gives up. -/
theorem giveUp_share_le {d : Deal} {now : Nat} (h : d.Good now) (side : Side) :
    (d.giveUp side).share ≤ d.terms.amount := by
  have := h.payer
  have := h.payee
  cases side <;> simp only [giveUp]
  · split
    · rcases hx : d.byPayee with _ | x <;> simp_all
    · exact Nat.zero_le _
  · rcases hx : d.byPayer with _ | x <;> simp_all

/-- So does the end of a deal that no more turns come for. -/
theorem lastResult_share_le {d : Deal} {now : Nat} (h : d.Good now) (t : Turn) :
    (d.lastResult t).share ≤ d.terms.amount := by
  unfold lastResult
  cases hr : d.result t with
  | some res => exact result_share_le h hr
  | none =>
    show (if d.accepted then d.terms.fallback else 0) ≤ _
    split
    · exact h.valid.2.2.2.2.2.2.1
    · exact Nat.zero_le _

/-- So whatever a deal is closed with gives the payee a part of the amount. -/
theorem close_share_le {d : Deal} {now : Nat} (h : d.Good now) {t : Turn} {signer : ActorId}
    {res : Result} (hr : (d.result t).or
      (if d.first = none then (d.sideOf signer).map d.giveUp else none) = some res) :
    res.share ≤ d.terms.amount := by
  rcases Option.or_eq_some_iff.mp hr with hr | ⟨_, hr⟩
  · exact result_share_le h hr
  · split at hr
    · obtain ⟨side, _, rfl⟩ := Option.map_eq_some_iff.mp hr
      exact giveUp_share_le h side
    · cases hr

/-- **A deal always ends**, 24 days after its last turn at the latest. -/
theorem result_isSome {d : Deal} {now : Turn} (h : d.Good now.toNat)
    (ht : d.terms.last.toNat + answerTurns + 2 * juryTurns + dayTurns ≤ now.toNat) :
    (d.result now).isSome := by
  unfold answerTurns juryTurns dayTurns at ht
  have h1 := h.offered
  have h2 := h.first
  have h3 := h.appeal
  unfold result
  rcases hf : d.first with _ | f
  · rcases hb : d.byPayer with _ | b <;> rcases ha : d.byPayee with _ | a <;>
      simp only [hb, ha, Option.isSome_some, Option.isSome_none, true_or, or_true, true_implies]
        at h1 ⊢ <;>
      (rw [ite_eq_left (by first | omega | (unfold answerTurns dayTurns; omega))]; rfl)
  · have ⟨g, i1, i2, hs⟩ := h2 f hf
    have ho := h1 (.inl i1)
    unfold answerTurns dayTurns at hs
    dsimp only
    rcases hd : f.decided with _ | ⟨t, w⟩ <;> dsimp only
    · rw [ite_eq_left (by unfold juryTurns dayTurns; omega)]; rfl
    · have := g.timely t w hd
      unfold juryTurns dayTurns at this
      rcases hap : d.appeal with _ | ⟨r, a⟩ <;> dsimp only
      · rw [ite_eq_left (by unfold dayTurns; omega)]; rfl
      · have ⟨gr, _, f', t', w', e1, e2, e3⟩ := h3 r a hap
        unfold dayTurns at e3
        rw [hf] at e1; cases e1; rw [hd] at e2; cases e2
        rcases hr : r.decided with _ | ⟨t2, w2⟩ <;> dsimp only
        · rw [ite_eq_left (by unfold juryTurns dayTurns; omega)]; rfl
        · rw [ite_eq_left (.inr (.inr (by unfold juryTurns dayTurns; omega)))]; rfl

end Deal

/-! ## What an action does to a deal -/

/-- A new round is good. -/
theorem JuryRound.Good.begin (now : Turn) (appeal : Bool) :
    (JuryRound.begin now).Good appeal now.toNat := by
  constructor <;> simp [JuryRound.begin, JuryRound.cast]
  cases appeal <;> simp [jurySize]

/-- A vote counts once. -/
theorem JuryRound.cast_vote {r : JuryRound} {appeal : Bool} (now : Turn) (side : Side)
    (hc : r.cast < jurySize appeal) : (r.vote appeal now side).cast = r.cast + 1 := by
  have hsz : jurySize appeal = 3 ∨ jurySize appeal = 15 := by cases appeal <;> simp [jurySize]
  have hb : r.forPayer.toNat + r.forPayee.toNat < jurySize appeal := hc
  have e1 : (r.forPayer + 1).toNat = r.forPayer.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
  have e2 : (r.forPayee + 1).toNat = r.forPayee.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
  unfold JuryRound.vote
  cases side <;> dsimp only <;> split <;> simp only [JuryRound.cast, e1, e2] <;> omega

/-- A vote keeps a round good. -/
theorem JuryRound.Good.vote {r : JuryRound} {appeal : Bool} {now : Turn}
    (h : r.Good appeal now.toNat) (side : Side) (hc : r.cast < jurySize appeal)
    (ht : r.decided = none → now.toNat < r.start.toNat + juryTurns) :
    (r.vote appeal now side).Good appeal now.toNat ∧
      (r.vote appeal now side).start = r.start := by
  have h1 := h.started
  have h2 := h.undecided
  have h3 := h.timely
  have hsz : jurySize appeal = 3 ∨ jurySize appeal = 15 := by cases appeal <;> simp [jurySize]
  have hb : r.forPayer.toNat + r.forPayee.toNat < jurySize appeal := hc
  have e1 : (r.forPayer + 1).toNat = r.forPayer.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
  have e2 : (r.forPayee + 1).toNat = r.forPayee.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
  unfold JuryRound.vote
  cases side <;> dsimp only <;> split <;> refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp_all [JuryRound.cast, JuryRound.votes] <;> grind

/-- An offer keeps a deal good. -/
theorem Deal.Good.afterOffer {d : Deal} {now : Turn} {share : Amount}
    {side : Side} (h : d.Good now.toNat) (hres : d.result now = none) (hno : d.offer side = none)
    (hsh : share ≤ d.terms.amount) : (d.afterOffer side now share).Good now.toNat := by
  have hf : d.first = none := by
    rcases hf : d.first with _ | f
    · rfl
    · have := h.first f hf; cases side <;> simp_all [Deal.offer]
  have ha : d.appeal = none := by
    rcases ha : d.appeal with _ | ⟨r, a⟩
    · rfl
    · have ⟨_, _, f, _, _, e, _⟩ := h.appeal r a ha; simp_all
  have h1 := h.offered; have h2 := h.payer; have h3 := h.payee; have h4 := h.valid; have h7 := h.begun
  have h5 := JuryRound.Good.begin now false
  have h6 : (JuryRound.begin now).start = now := rfl
  unfold Deal.result at hres
  cases side <;> rcases hb : d.byPayer with _ | b <;> rcases hc : d.byPayee with _ | a <;>
    simp_all [Deal.offer] <;> unfold Deal.afterOffer <;>
    simp only [Deal.offer, Side.other, hb, hc, hf, ha, reduceCtorEq, ite_true, ite_false] <;>
    (try split) <;> constructor <;> simp_all <;> omega

/-- A ballot keeps a deal good. -/
theorem Deal.Good.afterBallot {d : Deal} {now : Turn} {appeal : Bool} {r : JuryRound}
    {choice : Side} (h : d.Good now.toNat) (hr : d.round appeal = some r)
    (hres : d.result now = none) (hap : appeal = true ∨ d.appeal = none)
    (hc : r.cast < jurySize appeal) :
    (d.afterBallot appeal (r.vote appeal now choice)).Good now.toNat := by
  cases appeal
  · simp only [Deal.round, Bool.false_eq_true, ite_false] at hr
    have hap : d.appeal = none := by simpa using hap
    have ⟨g, i1, i2, i3⟩ := h.first r hr
    have ht : r.decided = none → now.toNat < r.start.toNat + juryTurns := by
      intro e; unfold Deal.result at hres; simp only [hr, e] at hres; grind
    have ⟨v1, v2⟩ := g.vote choice hc ht
    simp only [Deal.afterBallot, Bool.false_eq_true, ite_false]
    refine ⟨h.valid, h.payer, h.payee, h.offered, ?_, ?_, h.begun⟩
    · intro x e; cases e; exact ⟨v1, i1, i2, v2 ▸ i3⟩
    · intro x a e; simp [hap] at e
  · simp only [Deal.round, ite_true, Option.map_eq_some_iff] at hr
    obtain ⟨⟨r', a⟩, hd, rfl⟩ := hr
    have ⟨g, hs, f, t, w, e1, e2, e3⟩ := h.appeal r' a hd
    have ht : r'.decided = none → now.toNat < r'.start.toNat + juryTurns := by
      intro e; unfold Deal.result at hres; simp only [e1, e2, hd, e] at hres; grind
    have ⟨v1, v2⟩ := g.vote choice hc ht
    simp only [Deal.afterBallot, ite_true, hd, Option.map_some]
    refine ⟨h.valid, h.payer, h.payee, h.offered, h.first, ?_, h.begun⟩
    intro x b e; cases e
    exact ⟨v1, hs, f, t, w, e1, e2, v2 ▸ e3⟩

/-- An appeal keeps a deal good. -/
theorem Deal.Good.afterAppeal {d : Deal} {now : Turn} {r : JuryRound} {t : Turn}
    {w : Side} {a : ActorId} (h : d.Good now.toNat) (hs : (d.sideOf a).isSome)
    (hr : d.first = some r) (hd : r.decided = some (t, w)) (hno : d.appeal = none)
    (hres : d.result now = none) :
    ({ d with appeal := some (.begin now, a) } : Deal).Good now.toNat := by
  refine ⟨h.valid, h.payer, h.payee, h.offered, h.first, ?_, h.begun⟩
  intro x b e; cases e
  refine ⟨JuryRound.Good.begin now true, hs, r, t, w, hr, hd, ?_⟩
  unfold Deal.result at hres; simp only [hr, hd, hno] at hres
  show now.toNat < _
  grind

/-! ## What an action does to the deals -/

/-- What the court owes of resource `r`. -/
def DealState.owed (s : DealState) (r : ResourceId) : Nat :=
  weigh (fun _ (d : Deal) => if d.terms.resource = r then d.held else 0) s.deals

/-- What an action pays into the court of resource `r`. -/
def DealAction.paysIn (signer : ActorId) (r : ResourceId) (a : DealAction) : Nat :=
  match a.payment? signer with
  | some (r', payer, credits) => if r' = r ∧ payer ≠ courtActor then credits.total else 0
  | none => 0

/-- What the court pays for an action of resource `r`. -/
def DealAction.paysOut (signer : ActorId) (r : ResourceId) (a : DealAction) : Nat :=
  match a.payment? signer with
  | some (r', payer, credits) => if r' = r ∧ payer = courtActor then credits.total else 0
  | none => 0

/-- A deal in the state after one was written is the new one, or an old
    one. -/
private theorem deal?_insert {m : TreeMap DealId Deal (pairCmp compare compare)} {n k : DealId}
    {v d : Deal} (h : (m.insert n v)[k]? = some d) : (k = n ∧ d = v) ∨ m[k]? = some d := by
  rw [TreeMap.getElem?_insert] at h
  split at h
  · next hk => exact .inl ⟨(LawfulEqCmp.eq_of_compare hk).symm, (Option.some.inj h).symm⟩
  · exact .inr h

/-- A deal may be written in the place of another. -/
private theorem Kept.write {s : DealState} {now : Nat} (h : Kept s now) {n : DealId} {d : Deal}
    (hd : d.Good now) (hp : d.terms.payer = n.1) {pools places counts ballots} :
    Kept ⟨pools, places, counts, s.deals.insert n d, ballots⟩ now := by
  intro k e he
  rcases deal?_insert he with ⟨rfl, rfl⟩ | he
  · exact ⟨hd, hp⟩
  · exact h k e he

/-- What the court owes after a deal is written. -/
private theorem owed_write {s : DealState} {n : DealId} {d d' : Deal} (hd : s.deals[n]? = some d)
    (r : ResourceId) {pools places counts ballots} :
    DealState.owed ⟨pools, places, counts, s.deals.insert n d', ballots⟩ r +
        (if d.terms.resource = r then d.held else 0) =
      s.owed r + if d'.terms.resource = r then d'.held else 0 := by
  have := weigh_insert (fun _ (d : Deal) => if d.terms.resource = r then d.held else 0) s.deals n d'
  rw [hd] at this
  exact this

/-- **Opening a deal** keeps the others, and the court owes its amount and
    its payer's deposit. -/
theorem Kept.openDeal {s s' : DealState} {now : Turn} {number : UInt64} {t : DealTerms}
    (h : Kept s now.toNat) (ho : s.openDeal now number t = some s') :
    Kept s' now.toNat ∧ ∀ r, s'.owed r = s.owed r +
      if t.resource = r then t.amount + t.deposit else 0 := by
  simp only [DealState.openDeal, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
    Option.pure_def, Option.some.injEq] at ho
  obtain ⟨p, _, _, ⟨h_valid, _, h_new, _⟩, rfl⟩ := ho
  refine ⟨h.write ?_ rfl, fun r => ?_⟩
  · constructor <;> simp [h_valid]
  · have := weigh_insert_absent (fun _ (d : Deal) => if d.terms.resource = r then d.held else 0)
      (m := s.deals) (k := (t.payer, number)) ⟨t, now, p.places, false, none, none, 0, none, none⟩ h_new
    exact this

/-- An offer changes no terms, and adds the payee's deposit to what the
    court holds. -/
private theorem held_afterOffer {d : Deal} {side : Side} {now : Turn}
    {share : Amount} {t : Nat} (h : d.Good t) (hno : d.offer side = none) :
    (d.afterOffer side now share).terms = d.terms ∧
      (d.afterOffer side now share).held =
        d.held + if side = .payee then d.terms.deposit else 0 := by
  have hf : d.first = none := by
    rcases hf : d.first with _ | f
    · rfl
    · have := h.first f hf; cases side <;> simp_all [Deal.offer]
  have ha : d.appeal = none := by
    rcases ha : d.appeal with _ | ⟨r, a⟩
    · rfl
    · have ⟨_, _, f, _, _, e, _⟩ := h.appeal r a ha; simp_all
  cases side <;> simp only [Deal.offer] at hno <;> unfold Deal.afterOffer <;> dsimp only <;>
    (repeat' split) <;> refine ⟨rfl, ?_⟩ <;>
    simp_all [Deal.held, Deal.payeeDeposit, Deal.firstFee, Deal.bondLeft,
      JuryRound.cast, JuryRound.begin]

/-- A ballot takes its juror's pay from what the court holds. -/
private theorem held_afterBallot {d : Deal} {appeal : Bool} {r r' : JuryRound} {now : Nat}
    (h : (d.afterBallot appeal r').Good now) (hr : d.round appeal = some r)
    (hap : appeal = true ∨ d.appeal = none) (hc : r.cast < jurySize appeal)
    (hc' : r'.cast = r.cast + 1) : (d.afterBallot appeal r').held + d.jurorPay appeal = d.held := by
  cases appeal
  · simp only [Deal.round, Bool.false_eq_true, ite_false] at hr
    have hap : d.appeal = none := by simpa using hap
    have h_fee : d.pay * (r.cast + 1) ≤ d.terms.deposit := by
      rw [← hc']; exact Deal.firstFee_le_deposit h
    rw [Nat.mul_add, Nat.mul_one] at h_fee
    have sums {held paid pay deposit : Nat} (h : paid + pay ≤ deposit) (h' : deposit ≤ held) :
        held - (paid + pay) + 0 + pay = held - paid + 0 := by omega
    have := sums (held := d.terms.amount + d.terms.deposit + d.payeeDeposit) h_fee
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    have e : (d.afterBallot false r').held =
        d.terms.amount + d.terms.deposit + d.payeeDeposit - d.pay * r'.cast + d.bondLeft := rfl
    have e₀ : d.bondLeft = 0 := by simp [Deal.bondLeft, hap]
    show _ + d.pay = _
    rw [e, e₀, hc', Nat.mul_add, Nat.mul_one, this, Deal.held, e₀, Deal.firstFee, hr]
    rfl
  · simp only [Deal.round, ite_true, Option.map_eq_some_iff] at hr
    obtain ⟨⟨r, a⟩, hr, rfl⟩ := hr
    have h_bond : d.jurorPay true * r.cast + d.jurorPay true ≤ d.bond := by
      rw [← Nat.mul_succ]
      exact Nat.le_trans (Nat.mul_le_mul_left _ hc) (Nat.div_mul_le_self _ _)
    have sums {held paid pay bond : Nat} (h : paid + pay ≤ bond) :
        held + (bond - (paid + pay)) + pay = held + (bond - paid) := by omega
    have := sums (held := d.terms.amount + d.terms.deposit + d.payeeDeposit - d.firstFee) h_bond
    have e : (d.afterBallot true r').held =
        d.terms.amount + d.terms.deposit + d.payeeDeposit - d.firstFee +
          (d.appeal.map fun (_, a) => (r', a)).elim 0 fun (r, _) => d.bond - d.jurorPay true * r.cast := rfl
    rw [e, hr]
    show _ + (d.bond - d.jurorPay true * r'.cast) + d.jurorPay true = _
    rw [hc', Nat.mul_add, Nat.mul_one, this, Deal.held, Deal.bondLeft, hr]
    rfl

/-- **An action keeps every deal, and the court owes what it owed, with what
    was paid in and without what was paid out.**  Strategy: each action
    writes one deal, whose `held` moves by its payment. -/
theorem owed_apply {s s' : DealState} {now : Turn} {signer : ActorId} {a : DealAction}
    (h_signer : signer ≠ courtActor) (h : Kept s now.toNat) (ha : a.apply now signer s = some s') :
    Kept s' now.toNat ∧
      ∀ r, s'.owed r + a.paysOut signer r = s.owed r + a.paysIn signer r := by
  cases a <;>
    simp only [DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
      Option.pure_def, Option.some.injEq] at ha
  case openPool => obtain ⟨_, _, rfl⟩ := ha; exact ⟨h, fun r => rfl⟩
  case setPlace =>
    obtain ⟨p, hp, ha⟩ := ha
    split at ha <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at ha
    · obtain ⟨_, _, ha⟩ := ha
      split at ha <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at ha
      · subst ha; exact ⟨h, fun r => rfl⟩
      · obtain ⟨_, _, rfl⟩ := ha; exact ⟨h, fun r => rfl⟩
    · obtain ⟨_, _, rfl⟩ := ha; exact ⟨h, fun r => rfl⟩
  case openDeal number t =>
    obtain ⟨_, _, s₁, h₁, rfl⟩ := ha
    obtain ⟨h_kept, h_owed⟩ := h.openDeal h₁
    refine ⟨h_kept, fun r => ?_⟩
    have := h_owed r
    simp only [DealAction.paysIn, DealAction.paysOut, DealAction.payment?, h_signer, ne_eq,
      not_false_eq_true, and_true, and_false, ite_false, Laws.Credits.total]
    exact this
  case accept deal =>
    obtain ⟨d, hd, _, _, rfl⟩ := ha
    obtain ⟨g, h_payer⟩ := h _ d hd
    refine ⟨h.write (d := { d with accepted := true })
      ⟨g.valid, g.payer, g.payee, g.offered, g.first, g.appeal, g.begun⟩ h_payer, fun r => ?_⟩
    have := owed_write (d' := { d with accepted := true }) hd r
      (pools := s.pools)
      (places := s.places) (counts := s.counts) (ballots := s.ballots)
    exact Nat.add_right_cancel this
  case offer deal share file resource deposit =>
    obtain ⟨d, hd, side, _, _, ⟨_, hres, hno, hsh, rfl, rfl⟩, rfl⟩ := ha
    obtain ⟨g, h_payer⟩ := h _ d hd
    obtain ⟨h_terms, h_held⟩ := held_afterOffer (now := now) (share := share) g hno
    refine ⟨h.write (g.afterOffer hres hno hsh) (h_terms ▸ h_payer), fun r => ?_⟩
    have := owed_write (d' := d.afterOffer side now share) hd r (pools := s.pools)
      (places := s.places) (counts := s.counts) (ballots := s.ballots)
    rw [h_terms, h_held] at this
    simp only [DealAction.paysIn, DealAction.paysOut, DealAction.payment?, h_signer,
      Laws.Credits.total]
    split at this <;> simp_all <;> omega
  case ballot deal pool onAppeal seat place period random choice resource pay =>
    obtain ⟨d, hd, r₀, hr, m, hm, _, ⟨rfl, hres, hap, rfl, rfl, _, _, _, hc, _⟩, rfl⟩ := ha
    obtain ⟨g, h_payer⟩ := h _ d hd
    have g' := g.afterBallot (choice := choice) hr hres hap hc
    have h_held := held_afterBallot g' hr hap hc (r₀.cast_vote now choice hc)
    have h_terms : (d.afterBallot onAppeal (r₀.vote onAppeal now choice)).terms = d.terms := by
      unfold Deal.afterBallot; split <;> rfl
    refine ⟨h.write g' (h_terms ▸ h_payer), fun r => ?_⟩
    have := owed_write (d' := d.afterBallot onAppeal (r₀.vote onAppeal now choice)) hd r
      (pools := s.pools) (places := s.places) (counts := s.counts)
      (ballots := s.ballots.insert (deal, signer) choice)
    rw [h_terms] at this
    simp only [DealAction.paysIn, DealAction.paysOut, DealAction.payment?, Laws.Credits.total,
      and_true, ne_eq, not_true_eq_false, and_false, ite_false]
    split at this
    · next h_r =>
      rw [ite_eq_left h_r]
      rw [← h_held] at this
      have sums {now before held pay : Nat} (h : now + (held + pay) = before + held) :
          now + (pay + 0) = before + 0 := by omega
      exact sums this
    · next h_r => rw [ite_eq_right h_r]; exact this
  case appeal deal resource bond =>
    obtain ⟨d, hd, side, hs, r₀, hr, ⟨t, w⟩, hdec, _, ⟨_, hno, hres, rfl, rfl⟩, rfl⟩ := ha
    obtain ⟨g, h_payer⟩ := h _ d hd
    refine ⟨h.write (d := { d with appeal := some (.begin now, signer) })
      (g.afterAppeal (by rw [hs]; rfl) hr hdec hno hres) h_payer, fun r => ?_⟩
    have := owed_write (d' := { d with appeal := some (.begin now, signer) }) hd r
      (pools := s.pools) (places := s.places) (counts := s.counts) (ballots := s.ballots)
    have h_held : ({ d with appeal := some (.begin now, signer) } : Deal).held =
        d.held + d.bond := by
      simp only [Deal.held, Deal.bondLeft, hno, Option.elim_none, Option.elim_some]
      show _ + (d.bond - d.jurorPay true * 0) = _
      rw [Nat.mul_zero]; rfl
    rw [h_held] at this
    simp only [DealAction.paysIn, DealAction.paysOut, DealAction.payment?, h_signer,
      Laws.Credits.total]
    split at this <;> simp_all <;> omega
  case close deal resource payee appellant toPayer toPayee toAppellant =>
    obtain ⟨d, hd, res, hres, _, ⟨rfl, rfl, rfl, h_split⟩, rfl⟩ := ha
    obtain ⟨g, h_payer⟩ := h _ d hd
    have h_sum := Deal.split_sum g res (Deal.close_share_le g hres)
    rw [← h_split] at h_sum
    have h_erase : Kept { s with deals := s.deals.erase deal } now.toNat := fun k e he =>
      h k e (by
        replace he : (s.deals.erase deal)[k]? = some e := he
        rw [TreeMap.getElem?_erase] at he
        split at he
        · cases he
        · exact he)
    have h_owed : ∀ r, DealState.owed { s with deals := s.deals.erase deal } r +
        (if d.terms.resource = r then d.held else 0) = s.owed r := fun r => by
      have := weigh_erase (fun _ (d : Deal) => if d.terms.resource = r then d.held else 0) s.deals deal
      rw [show s.deals[deal]? = some d from hd] at this
      exact this
    have h_paid : ∀ r, s.owed r = DealState.owed { s with deals := s.deals.erase deal } r +
        (if d.terms.resource = r then toPayer + (toPayee + (toAppellant + 0)) else 0) := fun r => by
      rw [← h_owed r, ← h_sum]; simp [Nat.add_assoc]
    refine ⟨h_erase, fun r => ?_⟩
    rw [h_paid r]
    simp [DealAction.paysIn, DealAction.paysOut, DealAction.payment?, Laws.Credits.total]

/-! ## The ballots -/

/-- The votes both juries of a deal have; none where there is no deal. -/
def DealState.cast (s : DealState) (n : DealId) : Nat :=
  (s.deal? n).elim 0 fun d => d.first.elim 0 (·.cast) + d.appeal.elim 0 (·.1.cast)

/-- The ballot an action casts: in which deal, and whose. -/
def DealAction.ballotKey (signer : ActorId) : DealAction → Option (DealId × ActorId)
  | .ballot deal .. => some (deal, signer)
  | _ => none

/-- One deal written, seen through the votes. -/
private theorem cast_write {s s' : DealState} {k : DealId} {d : Deal}
    (h : s'.deals = s.deals.insert k d) (n : DealId) :
    s'.cast n = if k = n then d.first.elim 0 (·.cast) + d.appeal.elim 0 (·.1.cast)
      else s.cast n := by
  unfold DealState.cast DealState.deal?
  rw [h, TreeMap.getElem?_insert]
  simp only [LawfulEqCmp.compare_eq_iff_eq]
  split <;> rfl

/-- A new deal has no votes. -/
theorem cast_openDeal {s s' : DealState} {now : Turn} {number : UInt64} {t : DealTerms}
    (hs : s.openDeal now number t = some s') (n : DealId) : s'.cast n = s.cast n := by
  simp only [DealState.openDeal, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
    Option.pure_def, Option.some.injEq] at hs
  obtain ⟨_, _, _, ⟨_, _, h_none, _⟩, rfl⟩ := hs
  rw [cast_write rfl]
  split
  · next h => subst h; simp [DealState.cast, h_none]
  · rfl

/-- **A step adds the ballot it casts to the votes of a deal**, unless it
    closes the deal. -/
theorem cast_apply {s s' : DealState} {now : Turn} {signer : ActorId} {a : DealAction}
    (h : Kept s now.toNat) (ha : a.apply now signer s = some s') (n : DealId)
    (h_stays : (s'.deal? n).isSome ∨ s.deal? n = none) :
    s'.cast n = s.cast n + if (a.ballotKey signer).any (·.1 = n) then 1 else 0 := by
  cases a <;>
    simp only [DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
      Option.pure_def, Option.some.injEq] at ha <;>
    simp only [DealAction.ballotKey, Option.any_none, Option.any_some, decide_eq_true_eq,
      Bool.false_eq_true, ite_false, Nat.add_zero]
  case openPool => obtain ⟨_, _, rfl⟩ := ha; rfl
  case setPlace =>
    obtain ⟨p, hp, ha⟩ := ha
    split at ha <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at ha
    · obtain ⟨_, _, ha⟩ := ha
      split at ha <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at ha
      · subst ha; rfl
      · obtain ⟨_, _, rfl⟩ := ha; rfl
    · obtain ⟨_, _, rfl⟩ := ha; rfl
  case openDeal number t =>
    obtain ⟨_, _, s₁, h₁, rfl⟩ := ha
    exact cast_openDeal h₁ n
  case accept deal =>
    obtain ⟨d, hd, _, _, rfl⟩ := ha
    rw [cast_write rfl]
    split
    · next h => subst h; simp [DealState.cast, hd]
    · rfl
  case offer deal share file resource deposit =>
    obtain ⟨d, hd, side, _, _, ⟨_, _, hno, _⟩, rfl⟩ := ha
    obtain ⟨g, _⟩ := h _ d hd
    rw [cast_write rfl]
    split
    · next h =>
      subst h
      have h_first : d.first = none := by
        cases hf : d.first with
        | none => rfl
        | some r =>
          obtain ⟨_, h₁, h₂, _⟩ := g.first r hf
          cases side <;> simp_all [Deal.offer]
      simp only [DealState.cast, hd, Option.elim_some]
      unfold Deal.afterOffer
      cases side <;> dsimp only <;> split <;> (try split) <;>
        simp [h_first, JuryRound.begin, JuryRound.cast]
    · rfl
  case ballot deal pool onAppeal seat place period random choice resource pay =>
    obtain ⟨d, hd, r₀, hr, m, hm, _, ⟨_, _, _, _, _, _, _, _, hc, _⟩, rfl⟩ := ha
    rw [cast_write rfl]
    split
    · next h =>
      subst h
      have h_one := r₀.cast_vote now choice hc
      simp only [DealState.cast, hd, Option.elim_some]
      cases onAppeal
      · simp only [Deal.round, Bool.false_eq_true, ite_false] at hr
        simp only [Deal.afterBallot, Bool.false_eq_true, ite_false, Option.elim_some, hr, h_one]
        omega
      · simp only [Deal.round, ite_true, Option.map_eq_some_iff] at hr
        obtain ⟨⟨r, b⟩, hr, rfl⟩ := hr
        simp only [Deal.afterBallot, ite_true, hr, Option.map_some, Option.elim_some, h_one,
          Nat.add_assoc]
    · rfl
  case appeal deal resource bond =>
    obtain ⟨d, hd, side, hs, r₀, hr, ⟨t, w⟩, hdec, _, ⟨_, hno, _⟩, rfl⟩ := ha
    rw [cast_write rfl]
    split
    · next h => subst h; simp [DealState.cast, hd, hno, JuryRound.begin, JuryRound.cast]
    · rfl
  case close deal resource payee appellant toPayer toPayee toAppellant =>
    obtain ⟨d, hd, res, hres, _, _, ha⟩ := ha
    have h_deals : s'.deals = s.deals.erase deal := by rw [← ha]
    unfold DealState.cast
    unfold DealState.deal? at h_stays ⊢
    rw [h_deals, TreeMap.getElem?_erase] at h_stays ⊢
    split at h_stays
    · next h_eq =>
      rw [ite_eq_left h_eq, h_stays.resolve_left nofun]
    · next h_ne => rw [ite_eq_right h_ne]

/-- A deal in the state was there before, or its number is the next one of
    the account that opens it. -/
theorem deal_from_apply {s s' : DealState} {now : Turn} {signer : ActorId} {a : DealAction}
    (ha : a.apply now signer s = some s') {n : DealId} (h_new : (s'.deal? n).isSome) :
    (s.deal? n).isSome ∨ (∃ t, a = .openDeal n.2 t ∧ t.payer = signer) ∧ n.1 = signer ∧
      n.2 = (s.count? signer).getD 0 ∧ s'.count? signer = some (n.2 + 1) ∧ n.2 < n.2 + 1 := by
  have h_write {k : DealId} {d d₀ : Deal} (hd : s.deals[k]? = some d₀)
      (h_eq : s'.deals = s.deals.insert k d) : (s.deal? n).isSome := by
    unfold DealState.deal? at h_new ⊢
    rw [h_eq, TreeMap.getElem?_insert] at h_new
    split at h_new
    · next h => rw [← LawfulEqCmp.compare_eq_iff_eq.mp h, hd]; rfl
    · exact h_new
  cases a <;>
    simp only [DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
      Option.pure_def, Option.some.injEq] at ha
  case openPool => obtain ⟨_, _, rfl⟩ := ha; exact .inl h_new
  case setPlace =>
    obtain ⟨p, hp, ha⟩ := ha
    split at ha <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at ha
    · obtain ⟨_, _, ha⟩ := ha
      split at ha <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at ha
      · subst ha; exact .inl h_new
      · obtain ⟨_, _, rfl⟩ := ha; exact .inl h_new
    · obtain ⟨_, _, rfl⟩ := ha; exact .inl h_new
  case openDeal number t =>
    obtain ⟨_, ⟨rfl, h_number, h_max⟩, s₁, h₁, rfl⟩ := ha
    simp only [DealState.openDeal, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
      Option.pure_def, Option.some.injEq] at h₁
    obtain ⟨_, _, _, _, rfl⟩ := h₁
    unfold DealState.deal? at h_new ⊢
    rw [TreeMap.getElem?_insert] at h_new
    split at h_new
    · next h =>
      cases LawfulEqCmp.compare_eq_iff_eq.mp h
      refine .inr ⟨⟨t, rfl, rfl⟩, rfl, h_number, by simp [DealState.count?], ?_⟩
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt h_max]
      exact Nat.lt_succ_self _
    · exact .inl h_new
  case accept => obtain ⟨d, hd, _, _, rfl⟩ := ha; exact .inl (h_write hd rfl)
  case offer => obtain ⟨d, hd, _, _, _, _, rfl⟩ := ha; exact .inl (h_write hd rfl)
  case ballot => obtain ⟨d, hd, _, _, _, _, _, _, rfl⟩ := ha; exact .inl (h_write hd rfl)
  case appeal =>
    obtain ⟨d, hd, _, _, _, _, _, _, _, _, rfl⟩ := ha; exact .inl (h_write hd rfl)
  case close deal _ _ _ _ _ _ =>
    obtain ⟨d, hd, res, hres, _, _, ha⟩ := ha
    have h_deals : s'.deals = s.deals.erase deal := by rw [← ha]
    unfold DealState.deal? at h_new ⊢
    rw [h_deals, TreeMap.getElem?_erase] at h_new
    split at h_new
    · cases h_new
    · exact .inl h_new

/-- No account's count of deals goes back. -/
theorem count_apply {s s' : DealState} {now : Turn} {signer : ActorId} {a : DealAction}
    (ha : a.apply now signer s = some s') {b : ActorId} {c : UInt64} (h : s.count? b = some c) :
    ∃ c', s'.count? b = some c' ∧ c ≤ c' := by
  cases a <;>
    simp only [DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
      Option.pure_def, Option.some.injEq] at ha
  case openPool => obtain ⟨_, _, rfl⟩ := ha; exact ⟨c, h, UInt64.le_refl c⟩
  case setPlace =>
    obtain ⟨p, hp, ha⟩ := ha
    split at ha <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at ha
    · obtain ⟨_, _, ha⟩ := ha
      split at ha <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at ha
      · subst ha; exact ⟨c, h, UInt64.le_refl c⟩
      · obtain ⟨_, _, rfl⟩ := ha; exact ⟨c, h, UInt64.le_refl c⟩
    · obtain ⟨_, _, rfl⟩ := ha; exact ⟨c, h, UInt64.le_refl c⟩
  case openDeal number t =>
    obtain ⟨_, ⟨rfl, h_number, h_max⟩, s₁, h₁, rfl⟩ := ha
    simp only [DealState.openDeal, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
      Option.pure_def, Option.some.injEq] at h₁
    obtain ⟨_, _, _, _, rfl⟩ := h₁
    unfold DealState.count? at h ⊢
    rw [TreeMap.getElem?_insert]
    split
    · next h_eq =>
      cases LawfulEqCmp.compare_eq_iff_eq.mp h_eq
      refine ⟨number + 1, rfl, ?_⟩
      rw [h_number, DealState.count?, h, Option.getD_some] at h_max ⊢
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt h_max]
      exact Nat.le_succ _
    · exact ⟨c, h, UInt64.le_refl c⟩
  case accept => obtain ⟨d, hd, _, _, rfl⟩ := ha; exact ⟨c, h, UInt64.le_refl c⟩
  case offer => obtain ⟨d, hd, _, _, _, _, rfl⟩ := ha; exact ⟨c, h, UInt64.le_refl c⟩
  case ballot => obtain ⟨d, hd, _, _, _, _, _, _, rfl⟩ := ha; exact ⟨c, h, UInt64.le_refl c⟩
  case appeal =>
    obtain ⟨d, hd, _, _, _, _, _, _, _, _, rfl⟩ := ha; exact ⟨c, h, UInt64.le_refl c⟩
  case close =>
    obtain ⟨d, hd, res, hres, _, _, rfl⟩ := ha; exact ⟨c, h, UInt64.le_refl c⟩

/-- A ballot is cast once, and stays. -/
theorem ballot_apply {s s' : DealState} {now : Turn} {signer : ActorId} {a : DealAction}
    (ha : a.apply now signer s = some s') :
    (∀ k, a.ballotKey signer = some k → s.ballot? k.1 k.2 = none ∧ (s'.ballot? k.1 k.2).isSome) ∧
      ∀ (n : DealId) (b : ActorId) (v : Side), s.ballot? n b = some v → s'.ballot? n b = some v := by
  cases a <;>
    simp only [DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
      Option.pure_def, Option.some.injEq] at ha
  case openPool => obtain ⟨_, _, rfl⟩ := ha; exact ⟨nofun, fun _ _ _ h => h⟩
  case setPlace =>
    obtain ⟨p, hp, ha⟩ := ha
    split at ha <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at ha
    · obtain ⟨_, _, ha⟩ := ha
      split at ha <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at ha
      · subst ha; exact ⟨nofun, fun _ _ _ h => h⟩
      · obtain ⟨_, _, rfl⟩ := ha; exact ⟨nofun, fun _ _ _ h => h⟩
    · obtain ⟨_, _, rfl⟩ := ha; exact ⟨nofun, fun _ _ _ h => h⟩
  case openDeal =>
    obtain ⟨_, _, s₁, h₁, rfl⟩ := ha
    simp only [DealState.openDeal, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
      Option.pure_def, Option.some.injEq] at h₁
    obtain ⟨_, _, _, _, rfl⟩ := h₁
    exact ⟨nofun, fun _ _ _ h => h⟩
  case accept => obtain ⟨d, hd, _, _, rfl⟩ := ha; exact ⟨nofun, fun _ _ _ h => h⟩
  case offer => obtain ⟨d, hd, _, _, _, _, rfl⟩ := ha; exact ⟨nofun, fun _ _ _ h => h⟩
  case ballot deal _ _ _ _ _ _ choice _ _ =>
    obtain ⟨d, hd, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_none⟩, rfl⟩ := ha
    refine ⟨fun k hk => ?_, fun n b v h => ?_⟩
    · cases hk; exact ⟨h_none, by simp [DealState.ballot?]⟩
    · unfold DealState.ballot? at h h_none ⊢
      rw [TreeMap.getElem?_insert]
      split
      · next h_eq => rw [← LawfulEqCmp.compare_eq_iff_eq.mp h_eq, h_none] at h; cases h
      · exact h
  case appeal =>
    obtain ⟨d, hd, _, _, _, _, _, _, _, _, rfl⟩ := ha; exact ⟨nofun, fun _ _ _ h => h⟩
  case close =>
    obtain ⟨d, hd, res, hres, _, _, rfl⟩ := ha; exact ⟨nofun, fun _ _ _ h => h⟩

/-! ## The jurors -/

/-- Every place that has a juror is one the pool counts. -/
def DealState.Numbered (s : DealState) : Prop :=
  ∀ q i, (s.place? q i).isSome → ∃ p, s.pool? q = some p ∧ i < p.places

/-- **An action makes nobody a juror of a deal that is open, and takes nobody
    from it but a juror who leaves.**  Strategy: only `setPlace` writes a
    place.  A new juror joins too late to sit, and one whom the keeper
    removes now is removed for later deals. -/
theorem sits_apply {s s' : DealState} {now : Turn} {signer : ActorId} {a : DealAction}
    (h : s.Numbered) (ha : a.apply now signer s = some s') :
    s'.Numbered ∧ ∀ q i,
      (∀ m', s'.place? q i = some m' → ∀ {opened start : Turn}, opened ≤ now →
        m'.sits opened start = true →
          ∃ m, s.place? q i = some m ∧ m.actor = m'.actor ∧ m.sits opened start = true) ∧
      ∀ m, s.place? q i = some m → ∃ m', s'.place? q i = some m' ∧ m'.actor = m.actor ∧
        ∀ {opened start : Turn}, opened ≤ now → m.sits opened start = true →
          m'.sits opened start = true ∨ signer = m.actor ∧ a = .setPlace q i 0 := by
  -- An action that writes no place.
  have h_other (h_places : s'.places = s.places)
      (h_pools : ∀ q p, s.pool? q = some p → s'.pool? q = some p) :
      s'.Numbered ∧ ∀ q i,
        (∀ m', s'.place? q i = some m' → ∀ {opened start : Turn}, opened ≤ now →
          m'.sits opened start = true →
            ∃ m, s.place? q i = some m ∧ m.actor = m'.actor ∧ m.sits opened start = true) ∧
        ∀ m, s.place? q i = some m → ∃ m', s'.place? q i = some m' ∧ m'.actor = m.actor ∧
          ∀ {opened start : Turn}, opened ≤ now → m.sits opened start = true →
            m'.sits opened start = true ∨ signer = m.actor ∧ a = .setPlace q i 0 := by
    unfold DealState.Numbered DealState.place? at *
    rw [h_places]
    exact ⟨fun q i hq => let ⟨p, hp, h_lt⟩ := h q i hq; ⟨p, h_pools q p hp, h_lt⟩,
      fun q i => ⟨fun m hm _ _ _ hs => ⟨m, hm, rfl, hs⟩, fun m hm => ⟨m, hm, rfl, fun _ hs => .inl hs⟩⟩⟩
  cases a <;>
    simp only [DealAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
      Option.pure_def, Option.some.injEq] at ha
  case openPool pool resource maxDeal =>
    obtain ⟨_, h_new, rfl⟩ := ha
    refine h_other rfl fun q p hp => ?_
    unfold DealState.pool? at h_new hp ⊢
    rw [TreeMap.getElem?_insert]
    split
    · next h_eq => rw [← LawfulEqCmp.compare_eq_iff_eq.mp h_eq, h_new] at hp; cases hp
    · exact hp
  case openDeal =>
    obtain ⟨_, _, s₁, h₁, rfl⟩ := ha
    simp only [DealState.openDeal, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_eq_some,
      Option.pure_def, Option.some.injEq] at h₁
    obtain ⟨_, _, _, _, rfl⟩ := h₁
    exact h_other rfl fun _ _ h => h
  case accept => obtain ⟨d, hd, _, _, rfl⟩ := ha; exact h_other rfl fun _ _ h => h
  case offer => obtain ⟨d, hd, _, _, _, _, rfl⟩ := ha; exact h_other rfl fun _ _ h => h
  case ballot => obtain ⟨d, hd, _, _, _, _, _, _, rfl⟩ := ha; exact h_other rfl fun _ _ h => h
  case appeal =>
    obtain ⟨d, hd, _, _, _, _, _, _, _, _, rfl⟩ := ha; exact h_other rfl fun _ _ h => h
  case close => obtain ⟨d, hd, res, hres, _, _, rfl⟩ := ha; exact h_other rfl fun _ _ h => h
  case setPlace pool place juror =>
    obtain ⟨p, hp, ha⟩ := ha
    split at ha <;> simp only [Option.bind_eq_some_iff, guard_eq_some, Option.some.injEq] at ha
    · next h_zero =>
      obtain ⟨m, hm, ha⟩ := ha
      -- The place keeps its juror, and is marked.
      have h_mark (m₁ : Place) (h_actor : m₁.actor = m.actor)
          (h_eq : s' = { s with places := s.places.insert (pool, place) m₁ })
          (h_back : ∀ {opened start : Turn}, opened ≤ now → m₁.sits opened start = true →
            m.sits opened start = true)
          (h_keep : ∀ {opened start : Turn}, opened ≤ now → m.sits opened start = true →
            m₁.sits opened start = true ∨ signer = m.actor) :
          s'.Numbered ∧ ∀ q i,
            (∀ m', s'.place? q i = some m' → ∀ {opened start : Turn}, opened ≤ now →
              m'.sits opened start = true →
                ∃ m, s.place? q i = some m ∧ m.actor = m'.actor ∧ m.sits opened start = true) ∧
            ∀ m, s.place? q i = some m → ∃ m', s'.place? q i = some m' ∧ m'.actor = m.actor ∧
              ∀ {opened start : Turn}, opened ≤ now → m.sits opened start = true →
                m'.sits opened start = true ∨
                  signer = m.actor ∧ DealAction.setPlace pool place juror = .setPlace q i 0 := by
        subst h_eq h_zero
        have h_read (q : PoolId) (i : UInt64) :
            DealState.place? { s with places := s.places.insert (pool, place) m₁ } q i =
              if (pool, place) = (q, i) then some m₁ else s.place? q i := by
          simp [DealState.place?, TreeMap.getElem?_insert, LawfulEqCmp.compare_eq_iff_eq]
        refine ⟨fun q i hq => h q i ?_, fun q i => ⟨fun m' hm' _ _ ho hs => ?_, fun m₀ hm₀ => ?_⟩⟩
        · rw [h_read] at hq
          split at hq
          · next e => cases e; rw [hm]; rfl
          · exact hq
        · rw [h_read] at hm'
          split at hm'
          · next e => cases e; cases hm'; exact ⟨m, hm, h_actor.symm, h_back ho hs⟩
          · exact ⟨m', hm', rfl, hs⟩
        · rw [h_read]
          split
          · next e =>
            cases e; cases hm.symm.trans hm₀
            exact ⟨m₁, rfl, h_actor, fun ho hs => (h_keep ho hs).imp_right fun e => ⟨e, rfl⟩⟩
          · exact ⟨m₀, hm₀, rfl, fun _ hs => .inl hs⟩
      split at ha <;> simp only [Option.bind_eq_some_iff, guard_eq_some, Option.some.injEq] at ha
      · next h_leaves =>
        refine h_mark { m with left := some now } rfl ha.symm (fun _ hs => ?_)
          fun _ _ => .inr h_leaves.1
        simp_all [Place.sits]
      · obtain ⟨_, ⟨_, h_there⟩, ha⟩ := ha
        refine h_mark { m with removed := some now } rfl ha.symm (fun _ hs => ?_) fun ho hs => .inl ?_
        · simp_all [Place.sits]
        · simp_all [Place.sits]
    · obtain ⟨_, ⟨_, rfl, h_max⟩, rfl⟩ := ha
      have h_next : p.places < p.places + 1 := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt h_max]
        exact Nat.lt_succ_self _
      have h_new : s.place? pool p.places = none := by
        refine Option.not_isSome_iff_eq_none.mp fun hs => ?_
        obtain ⟨p', hp', h_lt⟩ := h _ _ hs
        cases hp.symm.trans hp'
        exact UInt64.lt_irrefl _ h_lt
      have h_read (q : PoolId) (i : UInt64) :
          DealState.place? { s with
              pools := s.pools.insert pool { p with places := p.places + 1 }
              places := s.places.insert (pool, p.places) ⟨juror, now, none, none⟩ } q i =
            if (pool, p.places) = (q, i) then some ⟨juror, now, none, none⟩ else s.place? q i := by
        simp [DealState.place?, TreeMap.getElem?_insert, LawfulEqCmp.compare_eq_iff_eq]
      refine ⟨fun q i hq => ?_, fun q i => ⟨fun m' hm' _ _ ho hs => ?_, fun m₀ hm₀ => ?_⟩⟩
      · rw [h_read] at hq
        unfold DealState.pool?
        rw [TreeMap.getElem?_insert]
        split at hq
        · next e => cases e; exact ⟨{ p with places := p.places + 1 }, by simp, h_next⟩
        · obtain ⟨p', hp', h_lt⟩ := h q i hq
          split
          · next e =>
            cases LawfulEqCmp.compare_eq_iff_eq.mp e
            cases hp.symm.trans hp'
            exact ⟨_, rfl, UInt64.lt_trans h_lt h_next⟩
          · exact ⟨p', hp', h_lt⟩
      · rw [h_read] at hm'
        split at hm'
        · cases hm'
          simp only [Place.sits, Bool.and_eq_true, decide_eq_true_eq] at hs
          have := UInt64.le_iff_toNat_le.mp ho
          have := hs.1.1
          unfold standingTurns dayTurns at this
          omega
        · exact ⟨m', hm', rfl, hs⟩
      · rw [h_read]
        split
        · next e => cases e; rw [h_new] at hm₀; cases hm₀
        · exact ⟨m₀, hm₀, rfl, fun _ hs => .inl hs⟩

end Deals
end LegalKernel
