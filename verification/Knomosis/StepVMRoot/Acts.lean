-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Bundle

/-!
Knomosis.StepVMRoot.Acts: what the contract reads in the fields of an action of
the ledger, for every kind of action (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority LegalKernel.FaultProof.StepVMCoherence

variable {ctx : CallContext} {m : Memory} {f : Nat} {d nextWd : U256} {poster : Nat}

/-- An action's kind. -/
def kindOf (a : Action) : Nat := (actionKindByte a).toNat

/-- Its fields, as the call data holds them. -/
def fieldsOf (a : Action) : List UInt8 := (actionFieldsForL1 a).data.toList

/-- **Its numbers fit the words that carry them.**  A posted action's always do. -/
def InWords : Action → Prop
  | .depositWithFee _ user pool dep seed => user < 2 ^ 256 ∧ pool < 2 ^ 256 ∧ dep < 2 ^ 64 ∧ seed < 2 ^ 256
  | .declareLocalPolicy p =>
    p.clauses.length < 256 ^ 8 ∧ p.clauses.all (fun c => decide (LocalPolicyClause.fieldsBounded c)) = true
  | .replaceKey _ _ => True
  | a => Action.fieldsBounded a

/-! ### Bytes at a place -/

/-- A string stands at its own beginning. -/
theorem has_self (xs : List UInt8) : Has xs 0 xs := List.take_length ..

/-- What a string begins with. -/
theorem has_head (xs ys : List UInt8) : Has (xs ++ ys) 0 xs := List.take_left ..

/-- What follows. -/
theorem has_skip {xs ys mid : List UInt8} {o : Nat} (h : Has ys o mid) : Has (xs ++ ys) (o + xs.length) mid := by
  unfold Has; rw [Nat.add_comm, ← List.drop_drop, List.drop_left]; exact h

/-- It after a number of 8 bytes. -/
theorem has_skip8 {v : Nat} {ys mid : List UInt8} {o : Nat} (h : Has ys o mid) :
    Has ((uint64BE v).data.toList ++ ys) (o + 8) mid := has_skip h

/-- It after a number of 32 bytes. -/
theorem has_skip32 {v : Nat} {ys mid : List UInt8} {o : Nat} (h : Has ys o mid) :
    Has ((uint256BE v).data.toList ++ ys) (o + 32) mid := has_skip h

/-- It after an encoded number. -/
theorem has_skip9 {v : Nat} {ys mid : List UInt8} {o : Nat} (h : Has ys o mid) :
    Has (Encodable.encode (T := Nat) v ++ ys) (o + 9) mid := by
  have : (Encodable.encode (T := Nat) v).length = 9 := Encoding.cborHeadEncode_length ..
  exact this ▸ has_skip h

/-- The address of an L1 account has 20 bytes. -/
theorem has_skip20 {v : Bridge.EthAddress} {ys mid : List UInt8} {o : Nat} (h : Has ys o mid) :
    Has ((Bridge.EthAddress.toBytes v).data.toList ++ ys) (o + 20) mid := by
  have : (Bridge.EthAddress.toBytes v).data.toList.length = 20 := by
    rw [Array.length_toList]; exact Bridge.EthAddress.toBytes_size v
  exact this ▸ has_skip h

/-- A 64-bit number is encoded as the number it is. -/
theorem encode_u64 (r : UInt64) : Encodable.encode r = Encodable.encode r.toNat := rfl

/-- An effect that pays is encoded as its number, the resource, the account and the amount. -/
theorem encode_payout (q : ResourceId) (x : ActorId) (v : Nat) :
    Encodable.encode (Governance.Effect.payout q x v) = Encodable.encode (T := Nat) 2 ++
      (Encodable.encode q.toNat ++ (Encodable.encode x.toNat ++ Encoding.encodeAmount v)) := rfl

/-- Finds a field of an action. -/
macro "has" : tactic => `(tactic| (
  simp only [fieldsOf, actionFieldsForL1, ByteArray.data_append, Array.toList_append, List.append_assoc,
    Encoding.RoomAction.encodeFields, List.append_assoc, encode_u64, encode_payout]
  repeat first
    | with_reducible exact has_self _
    | with_reducible exact has_head _ _
    | with_reducible refine has_skip8 ?_
    | with_reducible refine has_skip32 ?_
    | with_reducible refine has_skip20 ?_
    | with_reducible refine has_skip9 ?_
    | exact has_self _
    | exact has_head _ _))

/-- Two halves of a word. -/
theorem halves {a b : Nat} (hb : b < 2 ^ 64) : a <<< 64 ||| b = a * 2 ^ 64 + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]

/-- The other resource. -/
theorem paidIn_nat (r : ResourceId) : (Swaps.paidIn r).toNat = if r.toNat = 0 then 1 else 0 := by
  unfold Swaps.paidIn
  by_cases h : r = 0
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ r.toNat = 0 from fun e => h (UInt64.toNat_inj.1 e))]; rfl

/-- A room's treasury. -/
theorem treasury_nat (r : Governance.RoomId) :
    (Governance.treasuryOf r).toNat = 0x8000000000000000 ||| r.toNat := by
  rw [Governance.treasuryOf, UInt64.toNat_or]; rfl

/-! ### The cells -/

/-- The cells an action writes, after its poster's budget. -/
def tailCells (a : Action) (signer : ActorId) (id : Nat) : List CellTag :=
  a.writeCells signer ++ (match a with | .withdraw _ _ _ _ _ => [.bridgePending id] | _ => [])

/-- The fields' lengths. -/
macro "long" : tactic => `(tactic| (
  simp only [fieldsOf, actionFieldsForL1, ByteArray.data_append, Array.toList_append, List.length_append,
    show ∀ v, (uint64BE v).data.toList.length = 8 from fun _ => rfl,
    show ∀ v, (uint256BE v).data.toList.length = 32 from fun _ => rfl,
    show ∀ v, (Bridge.EthAddress.toBytes v).data.toList.length = 20 from fun v => by
      rw [Array.length_toList]; exact Bridge.EthAddress.toBytes_size v]
  try omega))

/-- The same kind and cells. -/
theorem Writes.to {k k' len signer : Nat} {cs cs' : List (Option Raw)} (h : Writes ctx m f d len signer poster nextWd k cs)
    (hk : k = k') (hc : cs = cs') : Writes ctx m f d len signer poster nextWd k' cs' := by
  subst hk hc; exact h

/-- The same kind and cells. -/
theorem ReadsOnly.to {k k' len signer : Nat} {cs cs' : List Raw} (h : ReadsOnly ctx m f d len signer k cs)
    (hk : k = k') (hc : cs = cs') : ReadsOnly ctx m f d len signer k' cs' := by
  subst hk hc; exact h

attribute [local irreducible] Writes in
/-- **The contract writes the cells the action does.** -/
theorem writes_of {a : Action} {signer : ActorId} {id : Nat} (h : ReadyToWrite ctx m f d (fieldsOf a) signer.toNat)
    (ha : FaultProofAdjudicable a = true) (hw : InWords a) :
    Writes ctx m f d (fieldsOf a).length signer.toNat poster id.toU256 (kindOf a)
      (none :: (tailCells a signer id).map fun t => some (rawOf t)) := by
  have hs := signer.toNat_lt
  cases a with
  | transfer r x y v =>
    exact Writes.to (transfer_writes h (by has) (by has) (by has) (by long) r.toNat_lt x.toNat_lt y.toNat_lt) rfl rfl
  | mint r x v => exact Writes.to (mint_writes h (by has) r.toNat_lt (by has) x.toNat_lt (by long)) rfl rfl
  | burn r x v => exact Writes.to (burn_writes h (by has) r.toNat_lt (by has) x.toNat_lt (by long)) rfl rfl
  | freezeResource r => exact Writes.to (freeze_writes h) rfl rfl
  | replaceKey x k => exact Writes.to (replaceKey_writes h (by has) x.toNat_lt (by long)) rfl rfl
  | reward r x v => exact Writes.to (reward_writes h (by has) r.toNat_lt (by has) x.toNat_lt (by long)) rfl rfl
  | distributeOthers => exact nomatch ha
  | proportionalDilute => exact nomatch ha
  | deposit r x v dep => exact Writes.to (deposit_writes h (by has) r.toNat_lt (by has) x.toNat_lt (by has) hw.2.2.2 (by long)) rfl rfl
  | withdraw r x v rcp fee => exact Writes.to (withdraw_writes h (by has) r.toNat_lt (by has) x.toNat_lt (by long)) rfl rfl
  | declareLocalPolicy p => exact Writes.to (declarePolicy_writes h) rfl rfl
  | revokeLocalPolicy => exact Writes.to (revokePolicy_writes h) rfl rfl
  | depositWithFee x u p dep s => exact Writes.to (depositWithFee_writes h (by has) x.toNat_lt (by has) hw.2.2.1 (by long)) rfl rfl
  | topUpActionBudget x u => exact Writes.to (topUp_writes h (by has) x.toNat_lt (by long)) rfl rfl
  | sellBudget u => exact Writes.to (sellBudget_writes h (by long)) rfl rfl
  | swap a =>
    cases a with
    | order n r v o =>
      have := order_writes (poster := poster) (nextWd := id.toU256) h (rnd := n.toNat) (fr := r.toNat)
        (by has) n.toNat_lt (by has) r.toNat_lt (by long)
      rw [halves r.toNat_lt] at this
      exact this.to rfl rfl
    | settle n r x o =>
      have := settle_writes (poster := poster) (nextWd := id.toU256) h (rnd := n.toNat) (fr := r.toNat) (acc := x.toNat)
        (by has) n.toNat_lt (by has) r.toNat_lt (by has) x.toNat_lt (by long)
      rw [halves r.toNat_lt, ← paidIn_nat] at this
      exact this.to rfl rfl
  | room a =>
    cases a with
    | openRoom r => exact Writes.to (openRoom_writes h (room := r.toNat) (by has) r.toNat_lt) rfl rfl
    | setRole r x b => exact Writes.to (setRole_writes h (room := r.toNat) (acc := x.toNat) (by has) r.toNat_lt (by has) x.toNat_lt) rfl rfl
    | propose r n e =>
      have := propose_writes (poster := poster) (nextWd := id.toU256) h (room := r.toNat) (num := n.toNat)
        (by has) r.toNat_lt (by has) n.toNat_lt
      rw [halves n.toNat_lt] at this
      exact this.to rfl rfl
    | cancelProposal r n =>
      have := cancelProposal_writes (poster := poster) (nextWd := id.toU256) h (room := r.toNat) (num := n.toNat)
        (by has) r.toNat_lt (by has) n.toNat_lt
      rw [halves n.toNat_lt] at this
      exact this.to rfl rfl
    | castVote r n c =>
      have := castVote_writes (poster := poster) (nextWd := id.toU256) h (room := r.toNat) (num := n.toNat)
        (by has) r.toNat_lt (by has) n.toNat_lt
      rw [halves n.toNat_lt] at this
      exact this.to rfl rfl
    | enact r n e =>
      have hr := r.toNat_lt
      have hn := n.toNat_lt
      cases e with
      | charter =>
        have := enactRoom_writes (poster := poster) (nextWd := id.toU256) h (room := r.toNat) (num := n.toNat) (e := 0)
          (by has) hr (by has) hn (by has) (by omega)
        rw [halves n.toNat_lt] at this
        exact this.to rfl rfl
      | officers =>
        have := enactRoom_writes (poster := poster) (nextWd := id.toU256) h (room := r.toNat) (num := n.toNat) (e := 1)
          (by has) hr (by has) hn (by has) (by omega)
        rw [halves n.toNat_lt] at this
        exact this.to rfl rfl
      | payout q x v =>
        have := enactPayout_writes (poster := poster) (nextWd := id.toU256) h (room := r.toNat) (num := n.toNat)
          (r := q.toNat) (acc := x.toNat) (amt := v)
          (by has) hr (by has) hn (by has) (by has) q.toNat_lt (by has) x.toNat_lt (by has) hw
        rw [halves n.toNat_lt, ← treasury_nat] at this
        exact this.to rfl rfl

attribute [local irreducible] ReadsOnly in
/-- **It reads the cells the action does**, besides those. -/
theorem reads_of {a : Action} {signer : ActorId} (h : ReadyToWrite ctx m f d (fieldsOf a) signer.toNat)
    (ha : FaultProofAdjudicable a = true) :
    ReadsOnly ctx m f d (fieldsOf a).length signer.toNat (kindOf a) ((a.readCells signer).map rawOf) := by
  cases a with
  | distributeOthers => exact nomatch ha
  | proportionalDilute => exact nomatch ha
  | topUpActionBudget x u => exact (topUp_reads h (by has) x.toNat_lt (by long)).to rfl rfl
  | swap a =>
    cases a with
    | order n r v o =>
      have := order_reads h (fr := r.toNat) (by has) r.toNat_lt (by long)
      rw [← paidIn_nat] at this
      exact this.to rfl rfl
    | settle n r x o => exact (plain_reads h (k := 34) (by decide)).to rfl rfl
  | room a =>
    cases a with
    | openRoom r => exact (plain_reads h (k := 26) (by decide)).to rfl rfl
    | setRole r x b => exact (plain_reads h (k := 27) (by decide)).to rfl rfl
    | propose r n e => exact (propose_reads h (room := r.toNat) (by has) r.toNat_lt).to rfl rfl
    | cancelProposal r n => exact (cancel_reads h (room := r.toNat) (by has) r.toNat_lt).to rfl rfl
    | castVote r n c => exact (castVote_reads h (room := r.toNat) (by has) r.toNat_lt).to rfl rfl
    | enact r n e => exact (plain_reads h (k := 31) (by decide)).to rfl rfl
  | freezeResource => exact (plain_reads h (k := 3) (by decide)).to rfl rfl
  | transfer => exact (plain_reads h (k := 0) (by decide)).to rfl rfl
  | mint => exact (plain_reads h (k := 1) (by decide)).to rfl rfl
  | burn => exact (plain_reads h (k := 2) (by decide)).to rfl rfl
  | replaceKey => exact (plain_reads h (k := 4) (by decide)).to rfl rfl
  | reward => exact (plain_reads h (k := 5) (by decide)).to rfl rfl
  | deposit => exact (plain_reads h (k := 13) (by decide)).to rfl rfl
  | withdraw => exact (plain_reads h (k := 14) (by decide)).to rfl rfl
  | declareLocalPolicy => exact (plain_reads h (k := 15) (by decide)).to rfl rfl
  | revokeLocalPolicy => exact (plain_reads h (k := 16) (by decide)).to rfl rfl
  | depositWithFee => exact (plain_reads h (k := 19) (by decide)).to rfl rfl
  | sellBudget => exact (plain_reads h (k := 32) (by decide)).to rfl rfl

/-! ### Budgets -/

/-- Who an action buys budget for. -/
def buyerOf (a : Action) : ActorId := ((budgetCredit a).map Prod.fst).getD 0

/-- **The contract finds what the action buys.** -/
theorem buys_of {a : Action} (h : BytesIn ctx d (fieldsOf a)) (ha : FaultProofAdjudicable a = true) (hw : InWords a) :
    Buys ctx (kindOf a) d (fieldsOf a).length (buyerOf a).toNat (budgetCreditTotal a) := by
  intro Q M ret s
  cases a with
  | distributeOthers => exact nomatch ha
  | proportionalDilute => exact nomatch ha
  | depositWithFee x u p dep q =>
    exact credit_deposit h (by has) x.toNat_lt (by has) hw.2.1 (by has) hw.2.2.2
  | topUpActionBudget x u => exact credit_topUp h (by has) x.toNat_lt (by has) hw.2
  | room a => cases a <;> exact credit_none (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  | swap a => cases a <;> exact credit_none (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  | _ => exact credit_none (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- **And what it sells.** -/
theorem sells_of {a : Action} (h : BytesIn ctx d (fieldsOf a)) (ha : FaultProofAdjudicable a = true) (hw : InWords a) :
    Sells ctx (kindOf a) d (fieldsOf a).length (budgetSold a) := by
  cases a with
  | distributeOthers => exact nomatch ha
  | proportionalDilute => exact nomatch ha
  | sellBudget u => exact .inr ⟨rfl, hw, field8_0 h (by has) hw⟩
  | room a => cases a <;> exact .inl ⟨of_decide_eq_true rfl, rfl⟩
  | swap a => cases a <;> exact .inl ⟨of_decide_eq_true rfl, rfl⟩
  | _ => exact .inl ⟨of_decide_eq_true rfl, rfl⟩

end Knomosis.StepVMRoot
