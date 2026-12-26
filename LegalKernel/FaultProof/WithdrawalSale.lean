-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Bridge.Accounting
import LegalKernel.FaultProof.ClaimChain
import LegalKernel.FaultProof.WithdrawalClaim

/-!
LegalKernel.FaultProof.WithdrawalSale: selling a withdrawal on L1 while the
bridge may not pay it yet (remediation plan §10.7, WD.1; Genesis Plan §15D.5).

The bridge pays a withdrawal once its period has settled, a week after it was
made.  Until then anybody may buy it: the buyer pays the recipient the amount
less a fee, and the bridge later pays the buyer.  The most a buyer may keep
follows L1's blocks (`saleFee`).  It rises from nothing to the highest fee that
the withdrawal names in the hour after its turn closed, and then falls back to
nothing at the first block in which the period could settle, because the
buyer's money is locked for that much less.

The bridge knows nothing of a withdrawal before its period has settled, so
whoever buys one that does not exist has paid for nothing.  A sale is recorded
under the whole record, so it says nothing of any other.  The buyer read the
withdrawal out of L1's blocks: a sale names one of them, after the turn closed,
and fails on a chain that does not have it.

`PayoutBook` is what the bridge keeps, and `KnomosisBridge` is tested against
it.  This module is **not** part of the trusted computing base.
-/

namespace LegalKernel
namespace FaultProof

open LegalKernel.Authority LegalKernel.Bridge
open ClaimChain (turnSlots periodCloses standBlocks)

/-! ## The fee -/

/-- Blocks in which the fee rises: an hour. -/
def saleRiseBlocks : Nat := 300

/-- The turn a withdrawal was made in. -/
def withdrawalTurn (wd : PendingWithdrawal) : Nat := wd.position / turnSlots

/-- The block from which a withdrawal is on sale: its turn has closed, so
    nothing can change it any more. -/
def saleOpens (wd : PendingWithdrawal) : Nat := turnCloses (withdrawalTurn wd)

/-- The first block in which the withdrawal's period could settle.  From there
    on it is not on sale. -/
def saleEnds (wd : PendingWithdrawal) : Nat :=
  periodCloses (withdrawalTurn wd / periodTurns) + standBlocks

/-- The highest fee: the one the withdrawal names, and never more than its
    amount. -/
def saleLimit (wd : PendingWithdrawal) : Nat := min wd.maxFee wd.amount

/-- **The highest fee a buyer may keep** in a block; none while the withdrawal
    is not on sale. -/
def saleFee (wd : PendingWithdrawal) (block : Nat) : Option Nat :=
  let top := saleOpens wd + saleRiseBlocks
  if block < saleOpens wd ∨ saleEnds wd ≤ block then none
  else if block < top then some (saleLimit wd * (block - saleOpens wd) / saleRiseBlocks)
  else some (saleLimit wd * (saleEnds wd - block) / (saleEnds wd - top))

/-- The top of the fee comes well before the end of the sale. -/
theorem saleTop_lt_saleEnds (wd : PendingWithdrawal) :
    saleOpens wd + saleRiseBlocks < saleEnds wd := by
  have h : withdrawalTurn wd + 1 ≤ (withdrawalTurn wd / periodTurns + 1) * periodTurns := by
    have := Nat.lt_div_mul_add (a := withdrawalTurn wd) (b := periodTurns) (by decide)
    rw [Nat.add_mul]
    omega
  simp only [saleOpens, saleEnds, saleRiseBlocks, periodCloses, ClaimChain.periodOpens, turnCloses,
    turnOpens, standBlocks]
  have := Nat.mul_le_mul_right turnBlocks h
  omega

/-- A fee is never above the limit. -/
theorem saleFee_le {wd : PendingWithdrawal} {block fee : Nat} (h : saleFee wd block = some fee) :
    fee ≤ saleLimit wd := by
  have h_top := saleTop_lt_saleEnds wd
  simp only [saleFee] at h
  split at h
  · cases h
  · rename_i h_open
    split at h <;> cases h
    · exact Nat.div_le_of_le_mul (by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
    · exact Nat.div_le_of_le_mul (by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega))

/-! ## The book -/

/-- A sale: who bought what, and what the recipient got for it. -/
structure Sale where
  /-- The withdrawal. -/
  wd : PendingWithdrawal
  /-- The buyer. -/
  buyer : EthAddress
  /-- What the buyer paid the recipient. -/
  price : Nat
  deriving Repr, DecidableEq

/-- What the bridge paid. -/
structure Payout where
  /-- The withdrawal. -/
  wd : PendingWithdrawal
  /-- Who got its amount. -/
  to : EthAddress
  deriving Repr, DecidableEq

/-- What the bridge keeps of the withdrawals, the newest first. -/
structure PayoutBook where
  /-- The sales. -/
  sold : List Sale := []
  /-- The payments. -/
  paid : List Payout := []
  deriving Repr, DecidableEq

namespace PayoutBook

/-- Who bought a withdrawal. -/
def buyerOf (b : PayoutBook) (wd : PendingWithdrawal) : Option EthAddress :=
  (b.sold.find? (·.wd = wd)).map (·.buyer)

/-- **Who the bridge pays a withdrawal to**: its buyer, and its recipient while
    there is none. -/
def ownerOf (b : PayoutBook) (wd : PendingWithdrawal) : EthAddress :=
  (b.buyerOf wd).getD wd.recipient

/-- Has a withdrawal with this number been paid? -/
def isPaid (b : PayoutBook) (id : WithdrawalId) : Bool := b.paid.any (·.wd.wdId = id)

/-- What the bridge has paid of a resource. -/
def paidOut (b : PayoutBook) (r : ResourceId) : Nat := (b.paid.map (·.wd.amountAt r)).sum

/-- What anybody may ask of the bridge. -/
inductive Call where
  /-- Buy a withdrawal in `block` and keep `fee`.  The buyer names the block
      `seen` by its hash, and `onChain` says whether this chain has it. -/
  | buy (wd : PendingWithdrawal) (buyer : EthAddress) (fee block seen : Nat) (onChain : Bool)
  /-- Have a withdrawal paid that a proof shows under a settled root. -/
  | collect (root : StateCommit) (wd : PendingWithdrawal) (proof : SmtMultiProof)
  deriving Repr

/-- **What a call does**; `none` if it is refused.  Nothing is sent to the zero
    address. -/
def act (H : ByteArray → ByteArray) (b : PayoutBook) : Call → Option PayoutBook
  | .buy wd buyer fee block seen onChain =>
    if wd.recipient ≠ EthAddress.zero ∧ b.buyerOf wd = none ∧ ¬ b.isPaid wd.wdId ∧
        onChain ∧ saleOpens wd ≤ seen + 1 ∧ (saleFee wd block).any (fee ≤ ·) then
      some { b with sold := ⟨wd, buyer, wd.amount - fee⟩ :: b.sold }
    else none
  | .collect root wd proof =>
    if wd.recipient ≠ EthAddress.zero ∧ ¬ b.isPaid wd.wdId ∧ withdrawalOpens H root wd proof then
      some { b with paid := ⟨wd, b.ownerOf wd⟩ :: b.paid }
    else none

/-- A run of calls.  One that is refused changes nothing. -/
def run (H : ByteArray → ByteArray) (b : PayoutBook) (calls : List Call) : PayoutBook :=
  calls.foldl (fun b c => (b.act H c).getD b) b

/-- What a call shows the bridge is a withdrawal of the ledger.  For a root the
    ledger has had, `withdrawal_claim_sound` says so. -/
def Call.OfLedger (H : ByteArray → ByteArray) (es : ExtendedState) : Call → Prop
  | .buy .. => True
  | .collect root wd proof => withdrawalOpens H root wd proof = true →
      es.bridge.pending[wd.wdId]? = some wd

/-! ## Each withdrawal is paid once -/

variable {H : ByteArray → ByteArray} {es : ExtendedState}

/-- What holds after every run. -/
private structure Good (es : ExtendedState) (b : PayoutBook) : Prop where
  once : (b.paid.map (·.wd.wdId)).Nodup
  real : ∀ p ∈ b.paid, es.bridge.pending[p.wd.wdId]? = some p.wd ∧ p.to = b.ownerOf p.wd

private theorem Good.act {b b' : PayoutBook} {c : Call} (g : Good es b) (h_c : c.OfLedger H es)
    (h : b.act H c = some b') : Good es b' := by
  cases c with
  | buy wd buyer fee block seen onChain =>
    simp only [PayoutBook.act, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨-, -, h_unpaid, -⟩, rfl⟩ := h
    refine ⟨g.once, fun p hp => ⟨(g.real p hp).1, ?_⟩⟩
    have h_ne : wd ≠ p.wd := fun e => h_unpaid <| by
      simp only [isPaid, List.any_eq_true, decide_eq_true_eq]
      exact ⟨p, hp, by rw [e]⟩
    rw [(g.real p hp).2]
    simp [ownerOf, buyerOf, h_ne]
  | collect root wd proof =>
    simp only [PayoutBook.act, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨-, h_unpaid, h_opens⟩, rfl⟩ := h
    refine ⟨?_, fun p hp => ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun h_mem => h_unpaid ?_, g.once⟩
      obtain ⟨p, hp, h_id⟩ := List.mem_map.mp h_mem
      simp only [isPaid, List.any_eq_true, decide_eq_true_eq]
      exact ⟨p, hp, h_id⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨h_c h_opens, rfl⟩
      · exact g.real p hp

private theorem Good.run {b : PayoutBook} (g : Good es b) (calls : List Call)
    (h : ∀ c ∈ calls, c.OfLedger H es) : Good es (b.run H calls) := by
  induction calls generalizing b with
  | nil => exact g
  | cons c rest ih =>
    refine ih (b := (b.act H c).getD b) ?_ fun c' hc => h c' (List.mem_cons_of_mem _ hc)
    cases h_act : b.act H c with
    | none => exact g
    | some b' => exact g.act (h c List.mem_cons_self) h_act

private theorem good_run (calls : List Call) (h : ∀ c ∈ calls, c.OfLedger H es) :
    Good es (run H {} calls) :=
  Good.run (b := {}) ⟨List.nodup_nil, fun _ hp => nomatch hp⟩ calls h

/-- **The bridge pays each withdrawal once.**  Whatever is bought and collected,
    in whatever order, no number is paid twice; every payment is for a
    withdrawal of the ledger, with the ledger's amount, and went to its buyer,
    or to its recipient if nobody bought it. -/
@[headline "WD" "Each withdrawal is paid once, to its owner"]
theorem withdrawal_paid_once (calls : List Call) (h : ∀ c ∈ calls, c.OfLedger H es) :
    ((run H {} calls).paid.map (·.wd.wdId)).Nodup ∧
      ∀ p ∈ (run H {} calls).paid,
        es.bridge.pending[p.wd.wdId]? = some p.wd ∧ p.to = (run H {} calls).ownerOf p.wd :=
  have g := good_run calls h
  ⟨g.once, g.real⟩

/-! ## What a seller gets -/

/-- The prices are fair after a run if they were before. -/
private theorem run_fair (calls : List Call) {b : PayoutBook}
    (h : ∀ s ∈ b.sold, s.wd.amount ≤ s.price + s.wd.maxFee) :
    ∀ s ∈ (b.run H calls).sold, s.wd.amount ≤ s.price + s.wd.maxFee := by
  induction calls generalizing b with
  | nil => exact h
  | cons c rest ih =>
    refine ih (b := (b.act H c).getD b) ?_
    cases h_act : b.act H c with
    | none => exact h
    | some b' =>
      cases c with
      | buy wd buyer fee block seen onChain =>
        simp only [PayoutBook.act, Option.ite_none_right_eq_some, Option.some.injEq] at h_act
        obtain ⟨⟨-, -, -, -, -, h_fee⟩, rfl⟩ := h_act
        obtain ⟨top, h_top, h_le⟩ := Option.any_eq_true _ _ |>.mp h_fee
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact Nat.le_trans (Nat.sub_le_iff_le_add.mp (Nat.le_refl _))
            (Nat.add_le_add_left (Nat.le_trans (Nat.le_trans (of_decide_eq_true h_le)
              (saleFee_le h_top)) (Nat.min_le_left _ _)) _)
        · exact h s hs
      | collect root wd proof =>
        simp only [PayoutBook.act, Option.ite_none_right_eq_some, Option.some.injEq] at h_act
        obtain ⟨-, rfl⟩ := h_act
        exact h

/-- **A seller gives up no more than it agreed to**: every buyer paid the
    recipient at least the amount less the highest fee the withdrawal names. -/
@[headline "WD" "A seller gives up no more than it agreed to"]
theorem sale_price_fair (H : ByteArray → ByteArray) (calls : List Call) :
    ∀ s ∈ (run H {} calls).sold, s.wd.amount ≤ s.price + s.wd.maxFee :=
  run_fair calls (b := {}) fun _ hs => nomatch hs

/-! ## A sale moves nothing of the bridge's -/

/-- Is the call a purchase? -/
def Call.isBuy : Call → Bool
  | .buy .. => true
  | .collect .. => false

/-- Whether a number is paid shows in the withdrawals that are. -/
private theorem isPaid_eq (b : PayoutBook) (id : WithdrawalId) :
    b.isPaid id = (b.paid.map (·.wd)).any (·.wdId = id) := by
  simp [isPaid, List.any_map, Function.comp_def]

/-- Two books that differ only in their sales pay the same withdrawals. -/
private theorem run_paid (calls : List Call) {b b' : PayoutBook}
    (h : b.paid.map (·.wd) = b'.paid.map (·.wd)) :
    (b.run H calls).paid.map (·.wd) =
      (b'.run H (calls.filter fun c => !c.isBuy)).paid.map (·.wd) := by
  induction calls generalizing b b' with
  | nil => exact h
  | cons c rest ih =>
    cases c with
    | buy wd buyer fee block seen onChain =>
      refine ih (b := (b.act H _).getD b) (b' := b') ?_
      simp only [PayoutBook.act]
      split <;> exact h
    | collect root wd proof =>
      refine ih (b := (b.act H _).getD b) (b' := (b'.act H _).getD b') ?_
      simp only [PayoutBook.act, isPaid_eq, h]
      split
      · simp only [Option.getD_some, List.map_cons, h]
      · exact h

/-- Different entries of a list add up to no more than all of it. -/
private theorem sum_le_of_subset {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) → (l.map f).sum ≤ (m.map f).sum
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, h_nodup, h_sub => by
    have ⟨h_a, h_l⟩ := List.nodup_cons.mp h_nodup
    have h_perm := List.perm_cons_erase (h_sub a List.mem_cons_self)
    have := sum_le_of_subset f h_l (m := m.erase a) fun x hx =>
      (List.mem_erase_of_ne fun (e : x = a) => h_a (e ▸ hx)).mpr (h_sub x (List.mem_cons_of_mem _ hx))
    rw [(h_perm.map f).sum_nat, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    omega

/-- **A sale moves nothing of the bridge's.**  The bridge pays the same
    withdrawals as if nobody had bought any, and no more of a resource than the
    ledger let go of, which `chain_solvent` bounds by what was deposited. -/
@[headline "WD" "A sale moves nothing of the bridge's"]
theorem sale_leaves_escrow (calls : List Call) (h : ∀ c ∈ calls, c.OfLedger H es) :
    (run H {} calls).paid.map (·.wd) =
        (run H {} (calls.filter fun c => !c.isBuy)).paid.map (·.wd) ∧
      ∀ r, (run H {} calls).paidOut r ≤ totalWithdrawn es r := by
  refine ⟨run_paid calls rfl, fun r => ?_⟩
  obtain ⟨h_once, h_real⟩ := withdrawal_paid_once calls h
  have h_sum := sum_le_of_subset (fun p : WithdrawalId × PendingWithdrawal => p.2.amountAt r)
    (l := (run H {} calls).paid.map fun p => (p.wd.wdId, p.wd)) (m := es.bridge.pending.toList)
    (List.Pairwise.of_map (S := (· ≠ ·)) Prod.fst (fun _ _ h e => h (congrArg _ e)) (by simpa [List.map_map, Function.comp_def, List.Nodup] using h_once))
    fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (h_real p hp).1
  rw [totalWithdrawn, ledgerSum_eq_listSum (fun wd => PendingWithdrawal.amountAt wd r)]
  simpa [paidOut, List.map_map, Function.comp_def] using h_sum

end PayoutBook
end FaultProof
end LegalKernel
