-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Agents
import Knomosis.StepVMRoot.Bundle

/-!
Knomosis.StepVMRoot.Acts: what the contract reads in the fields of an action of
the ledger, for every kind of action (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority LegalKernel.FaultProof.StepVMCoherence

variable {ctx : Env} {m : Memory} {f : Nat} {d nextWd : U256} {poster : Nat}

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
  | .deal (.openPool _ _ v) => v < 2 ^ 256
  | .deal (.openDeal _ t) => t.text.size = 32 ∧ t.amount < 2 ^ 256 ∧ t.fallback < 2 ^ 256 ∧ t.minPay < 2 ^ 256
  | a => Action.fieldsBounded a

/-- **A pool or a deal can hold what it names.**  Any other action holds what its words do. -/
def Holdable : Action → Prop
  | .deal (.openPool _ _ v) => v < Swaps.sizeLimit
  | .deal (.openDeal _ t) => t.amount < Swaps.sizeLimit ∧ t.fallback < Swaps.sizeLimit ∧ t.minPay < Swaps.sizeLimit
  | _ => True

instance (a : Action) : Decidable (Holdable a) := by unfold Holdable; split <;> infer_instance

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

/-- It after an amount. -/
theorem has_skip33 {v : Nat} {ys mid : List UInt8} {o : Nat} (h : Has ys o mid) :
    Has (encodeAmount v ++ ys) (o + 33) mid := Encoding.encodeAmount_length v ▸ has_skip h

/-- It after a hash. -/
theorem has_skip41 {v : ByteArray} {ys mid : List UInt8} {o : Nat} (hv : v.size = 32) (h : Has ys o mid) :
    Has (Encodable.encode v ++ ys) (o + 41) mid := by
  have : (Encodable.encode v).length = 41 := by
    rw [show Encodable.encode v = cborHeadEncode Encoding.cbeTagBytes v.data.toList.length ++ v.data.toList from rfl,
      List.length_append, Encoding.cborHeadEncode_length, Array.length_toList, show v.data.size = 32 from hv]
  exact this ▸ has_skip h

/-- A yes or a no is encoded as a number. -/
theorem encode_bool (b : Bool) : Encodable.encode b = Encodable.encode (T := Nat) (if b then 1 else 0) := rfl

/-- So is a side. -/
theorem encode_side (c : Deals.Side) : Encodable.encode c = Encodable.encode (T := Nat) c.ctorIdx := rfl

/-- A deal is named by its payer and its number. -/
theorem encode_dealId (x : Deals.DealId) :
    Encodable.encode x = Encodable.encode x.1.toNat ++ Encodable.encode x.2.toNat := rfl

/-- A deal's terms, in order. -/
theorem encode_terms (t : Deals.DealTerms) : Encodable.encode t = Encodable.encode t.text ++
    (Encodable.encode t.resource.toNat ++ (Encodable.encode t.payer.toNat ++ (Encodable.encode t.agent.toNat ++
      (Encodable.encode t.payee.toNat ++ (Encodable.encode t.pool.toNat ++ (encodeAmount t.amount ++
        (encodeAmount t.fallback ++ (Encodable.encode t.last.toNat ++ encodeAmount t.minPay)))))))) := rfl

/-- An effect that opens a deal is encoded as its number and the deal's terms. -/
theorem encode_opening (t : Deals.DealTerms) :
    Encodable.encode (Governance.Effect.deal t) = Encodable.encode (T := Nat) 3 ++ Encodable.encode t := rfl

/-- What an enacted proposal's action holds, in order. -/
theorem encode_enact (room : Governance.RoomId) (n : Governance.ProposalId) (e : Governance.Effect) :
    Encoding.Codec.roomAction.encodeFields (.enact room n e) =
      Encodable.encode room ++ (Encodable.encode n ++ Encodable.encode e) := rfl

/-- What an agent's effect holds. -/
theorem encode_agent (x : ActorId) (l : Agents.TradeLimits) :
    Encodable.encode (Governance.Effect.agent x l) = Encodable.encode (T := Nat) 4 ++
      (Encodable.encode x.toNat ++ Layout.tradeLimits.long.encode l) := rfl

/-- What a budget's effect holds. -/
theorem encode_allowance (n : UInt64) (t : Agents.AllowanceTerms) :
    Encodable.encode (Governance.Effect.allowance n t) = Encodable.encode (T := Nat) 5 ++
      (Encodable.encode n.toNat ++ Layout.allowanceTerms.long.encode t) := rfl

/-- What a payment to all members holds. -/
theorem encode_shares (q : ResourceId) (v : Nat) (c w : UInt64) :
    Encodable.encode (Governance.Effect.shares q v c w) = Encodable.encode (T := Nat) 6 ++
      (Encodable.encode q.toNat ++ (encodeAmount v ++ (Encodable.encode c.toNat ++ Encodable.encode w.toNat))) := rfl

/-- What an action under a room's votes holds, in order. -/
theorem encode_agentAction (a : Agents.AgentAction) : Codec.agentAction.encodeFields a = match a with
  | .spend room n q x v => Encodable.encode room ++ (Encodable.encode n ++ (Encodable.encode q ++
      (Encodable.encode x ++ encodeAmount v)))
  | .trade room n q v o => Encodable.encode room ++ (Encodable.encode n ++ (Encodable.encode q ++
      (encodeAmount v ++ encodeAmount o)))
  | .pauseAgent room b => Encodable.encode room ++ Encodable.encode b
  | .payShare room x q v => Encodable.encode room ++ (Encodable.encode x ++ (Encodable.encode q ++ encodeAmount v))
  | .returnShares room q v => Encodable.encode room ++ (Encodable.encode q ++ encodeAmount v) := by
  cases a <;> rfl

/-- What a deal's action holds, in order. -/
theorem encode_deal (a : Deals.DealAction) : Codec.dealAction.encodeFields a = match a with
  | .openPool pool resource maxDeal =>
    Encodable.encode pool ++ (Encodable.encode resource ++ encodeAmount maxDeal)
  | .setPlace pool place juror =>
    Encodable.encode pool ++ (Encodable.encode place ++ Encodable.encode juror)
  | .openDeal number terms => Encodable.encode number ++ Encodable.encode terms
  | .accept deal => Encodable.encode deal
  | .offer deal share file resource deposit =>
    Encodable.encode deal ++ (encodeAmount share ++
      (Encodable.encode file ++ (Encodable.encode resource ++ encodeAmount deposit)))
  | .ballot deal pool onAppeal seat place period random choice resource pay =>
    Encodable.encode deal ++ (Encodable.encode pool ++ (Encodable.encode onAppeal ++ (Encodable.encode seat ++
      (Encodable.encode place ++ (Encodable.encode period ++ (Encodable.encode random ++
        (Encodable.encode choice ++ (Encodable.encode resource ++ encodeAmount pay))))))))
  | .appeal deal resource bond =>
    Encodable.encode deal ++ (Encodable.encode resource ++ encodeAmount bond)
  | .close deal resource payee appellant toPayer toPayee toAppellant =>
    Encodable.encode deal ++ (Encodable.encode resource ++ (Encodable.encode payee ++
      (Encodable.encode appellant ++ (encodeAmount toPayer ++ (encodeAmount toPayee ++ encodeAmount toAppellant))))) := by
  cases a <;> rfl

/-- Finds a field of an action. -/
macro "has" : tactic => `(tactic| (
  simp only [fieldsOf, actionFieldsForL1, ByteArray.data_append, Array.toList_append, List.append_assoc,
    encode_enact, encode_deal, encode_u64, encode_payout, encode_bool,
    encode_side, encode_dealId, encode_terms, encode_opening, encode_agent, encode_allowance, encode_shares,
    encode_agentAction]
  repeat first
    | with_reducible exact has_self _
    | with_reducible exact has_head _ _
    | with_reducible refine has_skip8 ?_
    | with_reducible refine has_skip32 ?_
    | with_reducible refine has_skip20 ?_
    | with_reducible refine has_skip9 ?_
    | with_reducible refine has_skip33 ?_
    | with_reducible refine has_skip41 (by assumption) ?_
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

/-- The account of a room that holds what was set aside. -/
theorem setAside_nat (r : Governance.RoomId) :
    (Governance.setAsideOf r).toNat = 0xC000000000000000 ||| r.toNat := by
  rw [Governance.setAsideOf, treasury_nat, UInt64.toNat_or, ← Nat.or_assoc]; rfl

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
    (hw : InWords a) :
    Writes ctx m f d (fieldsOf a).length signer.toNat poster id.toU256 (kindOf a)
      (none :: (tailCells a signer id).map fun t => some (rawOf t)) := by
  have hs := signer.toNat_lt
  cases a with
  | transfer r x y v =>
    exact Writes.to (transfer_writes h (by has) (by has) (by has) (by long) r.toNat_lt x.toNat_lt y.toNat_lt) rfl rfl
  | replaceKey x k => exact Writes.to (replaceKey_writes h (by has) x.toNat_lt (by long)) rfl rfl
  | deposit r x v dep => exact Writes.to (deposit_writes h (by has) r.toNat_lt (by has) x.toNat_lt (by long)) rfl rfl
  | withdraw r x v rcp fee => exact Writes.to (withdraw_writes h (by has) r.toNat_lt (by has) x.toNat_lt (by long)) rfl rfl
  | declareLocalPolicy p => exact Writes.to (declarePolicy_writes h) rfl rfl
  | revokeLocalPolicy => exact Writes.to (revokePolicy_writes h) rfl rfl
  | depositWithFee x u p dep s => exact Writes.to (depositWithFee_writes h (by has) x.toNat_lt (by long)) rfl rfl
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
          (r := q.toNat) (acc := x.toNat)
          (by has) hr (by has) hn (by has) (by has) q.toNat_lt (by has) x.toNat_lt
        rw [halves n.toNat_lt, ← treasury_nat] at this
        exact this.to rfl rfl
      | deal t =>
        obtain ⟨ht, h4, -, h5⟩ : Encoding.DealTerms.fieldsBounded t := hw
        have := enactDeal_writes (poster := poster) (nextWd := id.toU256) h (room := r.toNat) (num := n.toNat)
          (res := t.resource.toNat) (amount := t.amount) (minPay := t.minPay)
          (by has) hr (by has) hn (by has) (by has) t.resource.toNat_lt (by has) h4 (by has) h5
        rw [halves n.toNat_lt, halves n.toNat_lt, ← treasury_nat] at this
        exact this.to rfl rfl
      | agent x l =>
        have := enactAgent_writes (poster := poster) (nextWd := id.toU256) h (room := r.toNat) (num := n.toNat)
          (by has) hr (by has) hn (by has)
        rw [halves n.toNat_lt] at this
        exact this.to rfl rfl
      | allowance b t =>
        have := enactAllowance_writes (poster := poster) (nextWd := id.toU256) h (room := r.toNat) (num := n.toNat)
          (n := b.toNat) (by has) hr (by has) hn (by has) (by has) b.toNat_lt
        rw [halves n.toNat_lt, halves b.toNat_lt] at this
        exact this.to rfl rfl
      | shares q v c w =>
        have := enactShares_writes (poster := poster) (nextWd := id.toU256) h (room := r.toNat) (num := n.toNat)
          (r := q.toNat) (by has) hr (by has) hn (by has) (by has) q.toNat_lt
        rw [halves n.toNat_lt, ← treasury_nat, ← setAside_nat] at this
        exact this.to rfl rfl
  | deal a =>
    cases a with
    | openPool p x y => exact (openPool_writes h (by has) p.toNat_lt).to rfl rfl
    | setPlace p i x =>
      have := setPlace_writes (poster := poster) (nextWd := id.toU256) h (pool := p.toNat) (place := i.toNat)
        (by has) p.toNat_lt (by has) i.toNat_lt
      rw [halves i.toNat_lt] at this
      exact this.to rfl rfl
    | openDeal n t =>
      have ht := hw.1
      have := openDeal_writes (poster := poster) (nextWd := id.toU256) h (num := n.toNat) (res := t.resource.toNat)
        (payer := t.payer.toNat) (by has) n.toNat_lt (by has) t.resource.toNat_lt (by has) t.payer.toNat_lt
      rw [halves n.toNat_lt] at this
      exact this.to rfl rfl
    | accept x =>
      have := accept_writes (poster := poster) (nextWd := id.toU256) h (payer := x.1.toNat) (num := x.2.toNat)
        (by has) x.1.toNat_lt (by has) x.2.toNat_lt
      rw [halves x.2.toNat_lt] at this
      exact this.to rfl rfl
    | offer x v file r e =>
      obtain ⟨-, ht, -⟩ : v < 256 ^ 32 ∧ file.size = 32 ∧ e < 256 ^ 32 := hw
      have := offer_writes (poster := poster) (nextWd := id.toU256) h (payer := x.1.toNat) (num := x.2.toNat)
        (r := r.toNat) (by has) x.1.toNat_lt (by has) x.2.toNat_lt (by has) r.toNat_lt
      rw [halves x.2.toNat_lt] at this
      exact this.to rfl rfl
    | ballot x p b seat i u z c r v =>
      have := ballot_writes (poster := poster) (nextWd := id.toU256) h (payer := x.1.toNat) (num := x.2.toNat)
        (r := r.toNat) (by has) x.1.toNat_lt (by has) x.2.toNat_lt (by has) r.toNat_lt
      rw [halves x.2.toNat_lt] at this
      exact this.to rfl rfl
    | appeal x r v =>
      have := appeal_writes (poster := poster) (nextWd := id.toU256) h (payer := x.1.toNat) (num := x.2.toNat)
        (r := r.toNat) (by has) x.1.toNat_lt (by has) x.2.toNat_lt (by has) r.toNat_lt
      rw [halves x.2.toNat_lt] at this
      exact this.to rfl rfl
    | close x r y z u v w =>
      have := close_writes (poster := poster) (nextWd := id.toU256) h (payer := x.1.toNat) (num := x.2.toNat)
        (r := r.toNat) (payee := y.toNat) (appellant := z.toNat) (by has) x.1.toNat_lt (by has)
        x.2.toNat_lt (by has) r.toNat_lt (by has) y.toNat_lt (by has) z.toNat_lt
      rw [halves x.2.toNat_lt] at this
      exact this.to rfl rfl
  | agent a =>
    cases a with
    | spend r n q x v =>
      have := agentPay_writes (poster := poster) (nextWd := id.toU256) h (room := r.toNat) (n := n.toNat)
        (r := q.toNat) (acc := x.toNat) (by has) r.toNat_lt (by has) n.toNat_lt (by has) q.toNat_lt (by has) x.toNat_lt
      rw [halves n.toNat_lt, ← treasury_nat] at this
      exact this.to rfl rfl
    | trade r n q v o =>
      have := agentTrade_writes (poster := poster) (nextWd := id.toU256) h (room := r.toNat) (n := n.toNat)
        (r := q.toNat) (by has) r.toNat_lt (by has) n.toNat_lt (by has) q.toNat_lt
      rw [halves q.toNat_lt, ← treasury_nat] at this
      exact this.to rfl rfl
    | pauseAgent r b => exact (agentPause_writes h (room := r.toNat) (by has) r.toNat_lt).to rfl rfl
    | payShare r x q v =>
      have := claimShare_writes (poster := poster) (nextWd := id.toU256) h (room := r.toNat) (acc := x.toNat)
        (r := q.toNat) (by has) r.toNat_lt (by has) x.toNat_lt (by has) q.toNat_lt
      rw [← setAside_nat] at this
      exact this.to rfl rfl
    | returnShares r q v =>
      have := returnShares_writes (poster := poster) (nextWd := id.toU256) h (room := r.toNat) (r := q.toNat)
        (by has) r.toNat_lt (by has) q.toNat_lt
      rw [← setAside_nat, ← treasury_nat] at this
      exact this.to rfl rfl

attribute [local irreducible] ReadsOnly in
/-- **It reads the cells the action does**, besides those. -/
theorem reads_of {a : Action} {signer : ActorId} (h : ReadyToWrite ctx m f d (fieldsOf a) signer.toNat)
    (hw : InWords a) :
    ReadsOnly ctx m f d (fieldsOf a).length signer.toNat (kindOf a) ((a.readCells signer).map rawOf) := by
  cases a with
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
    | enact r n e =>
      cases e with
      | charter => exact (enact_reads h (e := 0) (by has) (by omega) (by omega)).to rfl rfl
      | officers => exact (enact_reads h (e := 1) (by has) (by omega) (by omega)).to rfl rfl
      | payout => exact (enact_reads h (e := 2) (by has) (by omega) (by omega)).to rfl rfl
      | deal t =>
        have ht := hw.1
        exact (enactDeal_reads h (pool := t.pool.toNat) (by has) (by has) t.pool.toNat_lt).to rfl rfl
      | agent => exact (enact_reads h (e := 4) (by has) (by omega) (by omega)).to rfl rfl
      | allowance => exact (enact_reads h (e := 5) (by has) (by omega) (by omega)).to rfl rfl
      | shares => exact (enact_reads h (e := 6) (by has) (by omega) (by omega)).to rfl rfl
  | deal a =>
    cases a with
    | openPool => exact (plain_reads h (k := 35) (by decide)).to rfl rfl
    | setPlace => exact (plain_reads h (k := 36) (by decide)).to rfl rfl
    | openDeal n t =>
      have ht := hw.1
      exact (openDeal_reads h (pool := t.pool.toNat) (by has) t.pool.toNat_lt).to rfl rfl
    | accept => exact (plain_reads h (k := 38) (by decide)).to rfl rfl
    | offer => exact (plain_reads h (k := 39) (by decide)).to rfl rfl
    | appeal => exact (plain_reads h (k := 41) (by decide)).to rfl rfl
    | ballot x p b seat i =>
      have := ballot_reads h (pool := p.toNat) (place := i.toNat) (by has) p.toNat_lt (by has) i.toNat_lt
      rw [halves i.toNat_lt] at this
      exact this.to rfl rfl
    | close => exact (plain_reads h (k := 42) (by decide)).to rfl rfl
  | agent a =>
    cases a with
    | spend r => exact (agentPay_reads h (room := r.toNat) (by has) r.toNat_lt).to rfl rfl
    | trade r n q =>
      have := agentTrade_reads h (fr := q.toNat) (by has) q.toNat_lt
      rw [← paidIn_nat] at this
      exact this.to rfl rfl
    | pauseAgent r => exact (agentPause_reads h (room := r.toNat) (by has) r.toNat_lt).to rfl rfl
    | payShare r x =>
      exact (share_reads h (room := r.toNat) (acc := x.toNat) (by has) r.toNat_lt (by has) x.toNat_lt).to rfl rfl
    | returnShares => exact (plain_reads h (k := 47) (by decide)).to rfl rfl
  | transfer => exact (plain_reads h (k := 0) (by decide)).to rfl rfl
  | replaceKey => exact (plain_reads h (k := 4) (by decide)).to rfl rfl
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
theorem buys_of {a : Action} (h : BytesIn ctx d (fieldsOf a)) (hw : InWords a) :
    Buys ctx (kindOf a) d (fieldsOf a).length (buyerOf a).toNat (budgetCreditTotal a) := by
  intro Q M ret s
  cases a with
  | depositWithFee x u p dep q =>
    exact credit_deposit h (by has) x.toNat_lt (by has) hw.2.1 (by has) hw.2.2.2
  | topUpActionBudget x u => exact credit_topUp h (by has) x.toNat_lt (by has) hw.2
  | room a => cases a <;> exact credit_none (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  | swap a => cases a <;> exact credit_none (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  | deal a => cases a <;> exact credit_none (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  | agent a => cases a <;> exact credit_none (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  | _ => exact credit_none (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- **And what it sells.** -/
theorem sells_of {a : Action} (h : BytesIn ctx d (fieldsOf a)) (hw : InWords a) :
    Sells ctx (kindOf a) d (fieldsOf a).length (budgetSold a) := by
  cases a with
  | sellBudget u => exact .inr ⟨rfl, hw, field8_0 h (by has) hw⟩
  | room a => cases a <;> exact .inl ⟨of_decide_eq_true rfl, rfl⟩
  | swap a => cases a <;> exact .inl ⟨of_decide_eq_true rfl, rfl⟩
  | deal a => cases a <;> exact .inl ⟨of_decide_eq_true rfl, rfl⟩
  | agent a => cases a <;> exact .inl ⟨of_decide_eq_true rfl, rfl⟩
  | _ => exact .inl ⟨of_decide_eq_true rfl, rfl⟩

end Knomosis.StepVMRoot
