-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.StepVMRoot.Acts

/-!
Knomosis.StepVMRoot.ActBalances: the balances that the contract makes, for every
kind of action (MV.1c).
-/

namespace Knomosis.StepVMRoot

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisStepVMRoot LegalKernel LegalKernel.FaultProof LegalKernel.Encoding
  LegalKernel.Authority LegalKernel.FaultProof.StepVMCoherence

variable {ctx : Env} {d : U256}

/-- Three balances, before what others there are. -/
def three (t : Nat × Nat × Nat) (b : Nat → Nat) : Nat → Nat
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2
  | i + 3 => b (i + 3)

/-- **The balances after an action that is no deal's**: whether its law of balances applies, and the
first three of the balances that it writes. -/
def movedBalances (a : Action) (signer : ActorId) (x y z : Nat) : Nat × Nat × Nat × Nat :=
  let two (t : Nat × Nat × Nat) := (t.1, t.2.1, t.2.2, z)
  let one (t : Nat × Nat) := (t.1, t.2, y, z)
  match a with
  | .transfer _ snd rcv v => two (moved (snd.toNat = rcv.toNat) x y v)
  | .withdraw _ _ v _ _ => one (debited x v)
  | .deposit _ _ v _ => one (deposited x v)
  | .depositWithFee acc user pool _ seed => shared acc.toNat x y z user pool seed
  | .topUpActionBudget _ units | .sellBudget units => two (moved (1 = signer.toNat) x y (1000000000 * units))
  | .swap (.order _ _ v _) => two (moved (3 = signer.toNat) x y v)
  | .swap (.settle _ _ acc v) => two (moved (3 = acc.toNat) x y v)
  | .room (.enact r _ (.payout _ acc v)) => two (moved ((Governance.treasuryOf r).toNat = acc.toNat) x y v)
  | .room (.enact r _ (.deal t)) => two (moved ((Governance.treasuryOf r).toNat = 2) x y (t.amount + t.deposit))
  | .room (.enact r _ (.shares _ each count _)) =>
    two (moved ((Governance.treasuryOf r).toNat = (Governance.setAsideOf r).toNat) x y (each * count.toNat))
  | .agent (.spend r _ _ acc v) => two (moved ((Governance.treasuryOf r).toNat = acc.toNat) x y v)
  | .agent (.trade r _ _ v _) => two (moved ((Governance.treasuryOf r).toNat = 3) x y v)
  | .agent (.payShare r acc _ v) => two (moved ((Governance.setAsideOf r).toNat = acc.toNat) x y v)
  | .agent (.returnShares r _ v) =>
    two (moved ((Governance.setAsideOf r).toNat = (Governance.treasuryOf r).toNat) x y v)
  | _ => (1, x, y, z)

/-- Who pays, and then who is paid. -/
def partyOf (payer : ActorId) (cs : Laws.Credits) (i : Nat) : Nat := (((payer :: cs.map Prod.fst)[i]?).getD 0).toNat

/-- **The balances after an action**: whether its law of balances applies, and the balances that it
writes, of which there are at most four. -/
def newBalances (a : Action) (signer : ActorId) (b : Nat → Nat) : Nat × (Nat → Nat) :=
  match a with
  | .deal a => match a.payment? signer with
    | none => (1, b)
    | some (_, payer, cs) => paidOut cs.length (partyOf payer cs) (credits (cs.map Prod.snd)) b
  | a => ((movedBalances a signer (b 0) (b 1) (b 2)).1, three (movedBalances a signer (b 0) (b 1) (b 2)).2 b)

/-- Whether it applies is a yes or a no. -/
theorem movedBalances_applies (a : Action) (signer : ActorId) (x y z : Nat) :
    (movedBalances a signer x y z).1 < 2 := by
  have h1 {p : Prop} [Decidable p] {x y v : Nat} : (moved p x y v).1 < 2 := by unfold moved; split <;> [split <;> [skip; split]; skip] <;> exact of_decide_eq_true rfl
  have h2 {x v : Nat} : (debited x v).1 < 2 ∧ (deposited x v).1 < 2 := by
    unfold debited deposited; refine ⟨?_, ?_⟩ <;> split <;> exact of_decide_eq_true rfl
  have h3 {a x y z u p s : Nat} : (shared a x y z u p s).1 < 2 := by unfold shared; extract_lets; split <;> exact of_decide_eq_true rfl
  unfold movedBalances
  split <;> first | exact h1 | exact h2.1 | exact h2.2 | exact h3 | exact Nat.lt_succ_self 1

/-- Whether it applies is a yes or a no. -/
theorem newBalances_applies (a : Action) (signer : ActorId) (b : Nat → Nat) : (newBalances a signer b).1 < 2 := by
  unfold newBalances
  split
  · split
    · exact Nat.lt_succ_self 1
    · unfold paidOut; split <;> exact of_decide_eq_true rfl
  · exact movedBalances_applies ..

/-- An action that is no deal's. -/
theorem balances_three {k len signer : Nat} {cells : List Raw} {F : (Nat → Nat) → Nat × (Nat → Nat)}
    (hk : ¬ IsDeal k) (h1 : ∀ b, (F b).1 < 2)
    (h : ∀ b, (∀ i < 4, b i < 2 ^ 256) → (F b).2 3 = b 3 ∧
      ∀ {Q : Res → Prop} {m : Memory} {ret : U256} {s : List U256},
        Enter prog ctx 188 ⟨k.toU256 :: d :: len.toU256 :: signer.toU256 :: (b 0).toU256 :: (b 1).toU256 ::
            (b 2).toU256 :: ret :: s, m⟩ Q ↔
          Q (.returned ⟨((F b).2 2).toU256 :: ((F b).2 1).toU256 :: ((F b).2 0).toU256 :: (F b).1.toU256 :: s, m⟩)) :
    BalancesAs ctx k d len signer cells F := ⟨h1, fun h => absurd h hk, fun _ => h⟩

/-- An action with at most two balances. -/
theorem balances_two {k signer : Nat} {xs : List UInt8} {cells : List Raw} {F : (Nat → Nat) → Nat × (Nat → Nat)}
    (hk : k < 256 ∧ k ≠ 19 ∧ ¬ IsDeal k) (h1 : ∀ b, (F b).1 < 2)
    (h : ∀ b, b 0 < 2 ^ 256 → b 1 < 2 ^ 256 → (F b).2 2 = b 2 ∧ (F b).2 3 = b 3 ∧
      ∀ {Q : Res → Prop} {m : Memory} {ret : U256} {s : List U256},
        Enter prog ctx 256 ⟨k.toU256 :: d :: xs.length.toU256 :: signer.toU256 :: (b 0).toU256 :: (b 1).toU256 :: ret :: s, m⟩ Q ↔
          Q (.returned ⟨((F b).2 1).toU256 :: ((F b).2 0).toU256 :: (F b).1.toU256 :: s, m⟩)) :
    BalancesAs ctx k d xs.length signer cells F := balances_three hk.2.2 h1 fun b hb => by
  obtain ⟨e, e', he⟩ := h b (hb 0 (by omega)) (hb 1 (by omega))
  exact ⟨e', fun {Q m ret s} => by rw [planned_two hk.1 hk.2.1, he, two_back, e]⟩

/-- **The payer and the receivers** among the cells that a step writes: the first is the poster's budget. -/
theorem payees_in {m : Memory} {g C f : Nat} {c : Raw} {cells cs' : List Raw} {r : ResourceId} {payer : ActorId}
    {cs : Laws.Credits} (h : CellsIn m g C cells) (hg : g ≤ f)
    (he : cells = c :: (payer :: cs.map Prod.fst).map (fun x => rawOf (.balance r x)) ++ cs') :
    Payees m f C cs.length (partyOf payer cs) := by
  obtain ⟨m₀, f₀, hl, hs, hf⟩ := h
  have ha := hl.array
  have h0 := ha.low
  have h1 := ha.high
  rw [List.length_map] at h1
  have hn : cells.length = 1 + (1 + cs.length) + cs'.length := by
    subst he; simp only [List.length_append, List.length_cons, List.length_map]; omega
  refine ⟨⟨cells.length, ?_, by omega, by omega⟩, h0, fun i hi => ?_, fun i _ => Nat.lt_trans (UInt64.toNat_lt _) (by decide)⟩
  · rw [hs.wordAt (by omega) (by omega), ha.len, List.length_map]
  have hx : (payer :: cs.map Prod.fst)[i]? = some ((payer :: cs.map Prod.fst)[i]'(by simp; omega)) := List.getElem?_eq_getElem _
  generalize (payer :: cs.map Prod.fst)[i]'(by simp; omega) = x at hx
  have hci : (cells.map some)[i + 1]? = some (some (rawOf (.balance r x))) := by
    subst he
    rw [List.getElem?_map, List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega),
      List.getElem?_map, hx]; rfl
  obtain ⟨q, a, b, e, e'⟩ := ha.cells (i + 1) (by rw [List.length_map]; omega) _ hci
  refine ⟨q, ?_, b.1, by omega, ?_⟩
  · rw [hs.wordAt (by omega) (by omega), ← a]; congr 1; omega
  · have := e'.2.2
    rw [hs.wordAt (by omega) (by omega), partyOf, hx]
    exact this

/-- **The contract makes these balances.** -/
theorem balances_of {a : Action} {signer : ActorId} {id : Nat} {c : Raw} {more : List Raw} (h : BytesIn ctx d (fieldsOf a))
    (hw : InWords a) (hh : Holdable a) (hcd : ctx.calldata.length < 2 ^ 32) :
    BalancesAs ctx (kindOf a) d (fieldsOf a).length signer.toNat (c :: ((tailCells a signer id).map rawOf ++ more))
      (newBalances a signer) := by
  have hs := signer.toNat_lt
  have h1 := newBalances_applies a signer
  have pay {k : Nat} {xs : List UInt8} {payer payee amt : Nat} {cells : List Raw} {F : (Nat → Nat) → Nat × (Nat → Nat)}
      (h1 : ∀ b, (F b).1 < 2) (hk : k ∈ [31, 43, 44, 46, 47]) (hp : PaysAs ctx k d xs.length payer payee amt)
      (hF : ∀ b : Nat → Nat, b 0 < 2 ^ 256 → ((F b).1, (F b).2 0, (F b).2 1) = moved (payer = payee) (b 0) (b 1) amt ∧
        (F b).2 2 = b 2 ∧ (F b).2 3 = b 3) : BalancesAs ctx k d xs.length signer.toNat cells F := by
    refine balances_two ?_ h1 fun b hx hy => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> exact of_decide_eq_true rfl
    · obtain ⟨e, e2, e3⟩ := hF b hx
      refine ⟨e2, e3, fun {Q m ret s} => ?_⟩
      rw [planned_payment hk hp hx hy, ← e]
  cases a with
  | transfer r x y v =>
    refine balances_two (of_decide_eq_true rfl) h1 fun b hx hy => ⟨rfl, rfl, ?_⟩
    exact planned_transfer h (by has) (by has) (by has) hx hy hw.2.2.2 x.toNat_lt y.toNat_lt
  | withdraw r x v =>
    refine balances_two (of_decide_eq_true rfl) h1 fun b hx hy => ⟨rfl, rfl, ?_⟩
    exact planned_debit h (by has) hx hw.2.2.1
  | deposit r x v =>
    refine balances_two (of_decide_eq_true rfl) h1 fun b hx hy => ⟨rfl, rfl, ?_⟩
    exact planned_deposit h (by has) hx hw.2.2.1
  | topUpActionBudget x u =>
    refine balances_two (of_decide_eq_true rfl) h1 fun b hx hy => ⟨rfl, rfl, ?_⟩
    exact planned_topUp h (by has) hw.2 hx hy hs
  | sellBudget u =>
    refine balances_two (of_decide_eq_true rfl) h1 fun b hx hy => ⟨rfl, rfl, ?_⟩
    exact planned_sell h (by has) hw hx hy hs
  | depositWithFee x u p dep q =>
    exact balances_three (of_decide_eq_true rfl) h1 fun b hb => ⟨rfl,
      planned_fee h (by has) x.toNat_lt (by has) hw.1 (by has) hw.2.1 (by has) hw.2.2.2
        (hb 0 (by omega)) (hb 1 (by omega)) (hb 2 (by omega))⟩
  | replaceKey | declareLocalPolicy | revokeLocalPolicy =>
    exact balances_two (of_decide_eq_true rfl) h1 fun b hx hy => ⟨rfl, rfl,
      planned_none (of_decide_eq_true rfl) (of_decide_eq_true rfl)⟩
  | swap a =>
    cases a with
    | order n r v o =>
      refine balances_two (of_decide_eq_true rfl) h1 fun b hx hy => ⟨rfl, rfl, ?_⟩
      exact planned_order h (by has) hx hy hw.1 hs
    | settle n r x o =>
      refine balances_two (of_decide_eq_true rfl) h1 fun b hx hy => ⟨rfl, rfl, ?_⟩
      exact planned_settle h (by has) (by has) hx hy hw x.toNat_lt
  | room a =>
    cases a with
    | enact r n e =>
      cases e with
      | charter =>
        refine balances_two (of_decide_eq_true rfl) h1 fun b hx hy => ⟨rfl, rfl, ?_⟩
        exact planned_enact (e := 0) h (by has) (by omega) (by omega)
      | officers =>
        refine balances_two (of_decide_eq_true rfl) h1 fun b hx hy => ⟨rfl, rfl, ?_⟩
        exact planned_enact (e := 1) h (by has) (by omega) (by omega)
      | agent =>
        refine balances_two (of_decide_eq_true rfl) h1 fun b hx hy => ⟨rfl, rfl, ?_⟩
        exact planned_enact (e := 4) h (by has) (by omega) (by omega)
      | allowance =>
        refine balances_two (of_decide_eq_true rfl) h1 fun b hx hy => ⟨rfl, rfl, ?_⟩
        exact planned_enact (e := 5) h (by has) (by omega) (by omega)
      | payout u x v =>
        refine pay h1 (of_decide_eq_true rfl) (treasury_nat r ▸ pays_payout h (by has) r.toNat_lt hw (by has) (by has) u.toNat_lt (by has)
          x.toNat_lt (by has)) fun b _ => ⟨rfl, rfl, rfl⟩
      | deal t =>
        obtain ⟨ht, h4, -, h5⟩ : Encoding.DealTerms.fieldsBounded t := hw
        refine pay h1 (of_decide_eq_true rfl) (treasury_nat r ▸ pays_deal h (by has) r.toNat_lt (amt := t.amount + t.deposit) ?_ (by has) (by has)
          t.resource.toNat_lt (by has) h4 (by has) h5 rfl) fun b _ => ⟨rfl, rfl, rfl⟩
        have key (a p : Nat) (ha : a < 2 ^ 112) (hp : p < 2 ^ 112) : a + 3 * max p (a / 30) < 2 ^ 256 := by omega
        exact key _ _ h4 h5
      | shares q v c w =>
        have hc := c.toNat_lt
        refine pay h1 (of_decide_eq_true rfl) (setAside_nat r ▸ treasury_nat r ▸ pays_shares h (by has) r.toNat_lt
          (amt := if v * c.toNat < 2 ^ 256 then v * c.toNat else 0) (by split <;> omega) (by has) (by has)
          q.toNat_lt (by has) hw (by has) hc rfl) fun b hx => ?_
        refine ⟨?_, rfl, rfl⟩
        show moved _ (b 0) (b 1) (v * c.toNat) = _
        split
        · rfl
        next hn => unfold moved; rw [ite_eq_right (fun h => hn (Nat.lt_of_le_of_lt h.2 hx)), ite_eq_right (fun h => absurd h.1 (Nat.lt_irrefl 0))]
    | _ =>
      exact balances_two (of_decide_eq_true rfl) h1 fun b hx hy => ⟨rfl, rfl,
        planned_none (of_decide_eq_true rfl) (of_decide_eq_true rfl)⟩
  | agent a =>
    cases a with
    | spend r n q x v =>
      exact pay h1 (of_decide_eq_true rfl) (treasury_nat r ▸ pays_agent h (by has) r.toNat_lt hw (by has) q.toNat_lt (by has)
        x.toNat_lt (by has)) fun b _ => ⟨rfl, rfl, rfl⟩
    | trade r n q v o =>
      exact pay h1 (of_decide_eq_true rfl) (treasury_nat r ▸ pays_trade h (by has) r.toNat_lt hw.1 (by has) q.toNat_lt (by has))
        fun b _ => ⟨rfl, rfl, rfl⟩
    | pauseAgent =>
      exact balances_two (of_decide_eq_true rfl) h1 fun b hx hy => ⟨rfl, rfl,
        planned_none (of_decide_eq_true rfl) (of_decide_eq_true rfl)⟩
    | payShare r x q v =>
      exact pay h1 (of_decide_eq_true rfl) (setAside_nat r ▸ pays_claim h (by has) r.toNat_lt hw (by has) q.toNat_lt (by has)
        x.toNat_lt (by has)) fun b _ => ⟨rfl, rfl, rfl⟩
    | returnShares r q v =>
      exact pay h1 (of_decide_eq_true rfl) (setAside_nat r ▸ treasury_nat r ▸ pays_back h (by has) r.toNat_lt hw (by has)
        q.toNat_lt (by has)) fun b _ => ⟨rfl, rfl, rfl⟩
  | deal a =>
    refine ⟨h1, fun _ b bb {Q m f g C ret s} hf hf' h160 hg hC hb hQ => ?_, fun hk => absurd ?_ hk⟩
    swap
    · cases a <;> exact of_decide_eq_true rfl
    have hl : ctx.calldata.length < 2 ^ 256 := by omega
    have one {r : ResourceId} {payer : ActorId} {cs : Laws.Credits} (e : a.payment? signer = some (r, payer, cs)) :
        Payees m f C cs.length (partyOf payer cs) ∧
        Paid m f g (paidOut cs.length (partyOf payer cs) (credits (cs.map Prod.snd)) b).2 Q
          (paidOut cs.length (partyOf payer cs) (credits (cs.map Prod.snd)) b).1 s := by
      refine ⟨payees_in (c := c) (r := r) (cs' := ((DealAction.writes signer a).map CellTag.record ++ [CellTag.nonce signer, CellTag.budget signer]).map rawOf ++ more) hC (by omega) ?_, ?_⟩
      · simp only [tailCells, Action.writeCells, DealAction.writeCells, e, paymentCells, List.map_append, List.map_map,
          List.append_nil, List.append_assoc, List.cons_append]
        rfl
      · simp only [newBalances, e] at hQ; exact hQ
    have none (e : a.payment? signer = none) (hk : a.tag = 35 ∨ a.tag = 36 ∨ a.tag = 38) :
        Enter prog ctx 187 ⟨a.tag.toU256 :: d :: (fieldsOf (.deal a)).length.toU256 :: C.toU256 :: g.toU256 :: ret :: s, m⟩ Q := by
      refine (payOut_none hk).2 ?_
      simp only [newBalances, e] at hQ
      exact hQ m f hf (by omega) (by omega) hb fun _ _ _ _ _ => .refl
    cases a with
    | openPool | setPlace | accept => exact none rfl (of_decide_eq_true rfl)
    | openDeal n t =>
      have ht := hw.1
      obtain ⟨h4, -, h5⟩ := hh
      obtain ⟨o1, o2⟩ := one rfl
      exact payOut_open h (by has) t.resource.toNat_lt (by has) h4 (by has) h5 hf hf' h160 hg o1 hb bb hl o2
    | offer x v file r e =>
      obtain ⟨-, ht, he⟩ : v < 256 ^ 32 ∧ file.size = 32 ∧ e < 256 ^ 32 := hw
      obtain ⟨o1, o2⟩ := one rfl
      exact payOut_one (.inl ⟨rfl, rfl⟩) h (by has) he hf hf' h160 hg o1 hb bb hl o2
    | ballot x p b seat i u z c r v =>
      obtain ⟨o1, o2⟩ := one rfl
      exact payOut_one (.inr (.inl ⟨rfl, rfl⟩)) h (by has) hw hf hf' h160 hg o1 hb bb hl o2
    | appeal x r v =>
      obtain ⟨o1, o2⟩ := one rfl
      exact payOut_one (.inr (.inr ⟨rfl, rfl⟩)) h (by has) hw hf hf' h160 hg o1 hb bb hl o2
    | close x r y z u v w =>
      obtain ⟨o1, o2⟩ := one rfl
      exact payOut_close h (by has) hw.1 (by has) hw.2.1 (by has) hw.2.2 hf hf' h160 hg o1 hb bb hl o2

end Knomosis.StepVMRoot
