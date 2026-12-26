-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import LegalKernel.Swaps.Action

/-!
# LegalKernel.Swaps.Book — the swap state against the log

Genesis Plan §8.12; design `docs/planning/swap_rounds_design.md` §5.

`SwapLog` is the swap actions a run accepted.  `Booked` says that a swap
state is what the log makes of it: every record is the round's own, every
unpaid order is what its account paid in, and the reserve holds what the
pool owes.  Each action keeps it (`Booked.order`, `Booked.settle`), and so
does closing a round (`Booked.close`) and starting one (`Booked.start`).
`Runtime/SwapReachable.lean` carries it over a run.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Swaps

open Std

/-! ## Sums over a map -/

section Weigh

/-- One of the numbers is no more than all of them. -/
private theorem le_sum_of_mem {n : Nat} : ∀ {l : List Nat}, n ∈ l → n ≤ l.sum
  | m :: l, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (le_sum_of_mem h) (Nat.le_add_left _ _)

variable {κ V : Type} {cmp : κ → κ → Ordering}

/-- The sum of `f` over the entries of a map. -/
def weigh (f : κ → V → Nat) (m : TreeMap κ V cmp) : Nat :=
  (m.toList.map fun p => f p.1 p.2).sum

/-- Two weights at once. -/
theorem weigh_add (f g : κ → V → Nat) (m : TreeMap κ V cmp) :
    weigh (fun k v => f k v + g k v) m = weigh f m + weigh g m := by
  unfold weigh
  induction m.toList with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

variable [TransCmp cmp] [LawfulEqCmp cmp]

/-- An entry weighs no more than the map. -/
theorem le_weigh (f : κ → V → Nat) {m : TreeMap κ V cmp} {k : κ} {v : V}
    (h : m[k]? = some v) : f k v ≤ weigh f m :=
  le_sum_of_mem (List.mem_map.mpr
    ⟨(k, v), TreeMap.mem_toList_iff_getElem?_eq_some.mpr h, rfl⟩)

/-- Weights that agree on the entries agree on the map. -/
theorem weigh_congr {f g : κ → V → Nat} {m : TreeMap κ V cmp}
    (h : ∀ k v, m[k]? = some v → f k v = g k v) : weigh f m = weigh g m := by
  unfold weigh
  exact congrArg List.sum (List.map_congr_left fun p hp =>
    h p.1 p.2 (TreeMap.mem_toList_iff_getElem?_eq_some.mp hp))

/-- Weights that are nothing on every entry. -/
theorem weigh_eq_zero {f : κ → V → Nat} {m : TreeMap κ V cmp}
    (h : ∀ k v, m[k]? = some v → f k v = 0) : weigh f m = 0 := by
  rw [weigh_congr (g := fun _ _ => 0) h]
  unfold weigh
  induction m.toList with
  | nil => rfl
  | cons p l ih => rw [List.map_cons, List.sum_cons, ih]

/-- Two maps with the same entries weigh the same. -/
theorem weigh_ext (f : κ → V → Nat) {m m' : TreeMap κ V cmp} (h : ∀ k : κ, m[k]? = m'[k]?) :
    weigh f m = weigh f m' := by
  unfold weigh
  rw [(TreeMap.Equiv.of_forall_constGet?_eq h).toList_eq]

variable [BEq κ] [LawfulBEq κ]

/-- A new entry adds its weight. -/
theorem weigh_insert_absent (f : κ → V → Nat) {m : TreeMap κ V cmp} {k : κ} (v : V)
    (h : m[k]? = none) : weigh f (m.insert k v) = weigh f m + f k v := by
  have h_perm : (m.insert k v).toList.Perm (⟨k, v⟩ :: m.toList.filter (¬k == ·.1)) :=
    TreeMap.toList_insert_perm
  have h_filter : m.toList.filter (¬k == ·.1) = m.toList :=
    List.filter_eq_self.mpr fun p hp => by
      have := TreeMap.mem_toList_iff_getElem?_eq_some.mp hp
      simp only [decide_eq_true_eq]
      intro hk
      rw [← eq_of_beq hk, h] at this
      cases this
  rw [h_filter] at h_perm
  unfold weigh
  rw [(h_perm.map _).sum_nat, List.map_cons, List.sum_cons, Nat.add_comm]

/-- An entry taken out takes its weight along. -/
theorem weigh_erase (f : κ → V → Nat) (m : TreeMap κ V cmp) (k : κ) :
    weigh f (m.erase k) + m[k]?.elim 0 (f k) = weigh f m := by
  cases h : m[k]? with
  | none =>
    refine Eq.trans (Nat.add_zero _) (weigh_ext f fun k' => ?_)
    rw [TreeMap.getElem?_erase]
    split
    · next hk => rw [← LawfulEqCmp.eq_of_compare hk, h]
    · rfl
  | some v =>
    refine Eq.trans (weigh_insert_absent f v TreeMap.getElem?_erase_self).symm
      (weigh_ext f fun k' => ?_)
    rw [TreeMap.getElem?_insert, TreeMap.getElem?_erase]
    split
    · next hk => rw [← LawfulEqCmp.eq_of_compare hk, h]
    · rfl

/-- An entry put in for another changes the weight by the difference. -/
theorem weigh_insert (f : κ → V → Nat) (m : TreeMap κ V cmp) (k : κ) (v : V) :
    weigh f (m.insert k v) + m[k]?.elim 0 (f k) = weigh f m + f k v := by
  have h : weigh f (m.insert k v) = weigh f ((m.erase k).insert k v) :=
    weigh_ext f fun k' => by
      rw [TreeMap.getElem?_insert, TreeMap.getElem?_insert, TreeMap.getElem?_erase]
      split <;> rfl
  rw [h, weigh_insert_absent f v TreeMap.getElem?_erase_self, ← weigh_erase f m k]
  omega

/-- Different keys weigh no more than the whole map. -/
theorem weigh_keys_le (f : κ → V → Nat) : ∀ {ks : List κ}, ks.Nodup → ∀ m : TreeMap κ V cmp,
    (ks.map fun k => m[k]?.elim 0 (f k)).sum ≤ weigh f m
  | [], _, _ => Nat.zero_le _
  | k :: ks, h, m => by
    obtain ⟨h_k, h⟩ := List.nodup_cons.mp h
    have h_rest : (ks.map fun k => m[k]?.elim 0 (f k)) =
        ks.map fun k' => (m.erase k)[k']?.elim 0 (f k') := by
      refine List.map_congr_left fun k' hk' => ?_
      rw [TreeMap.getElem?_erase, ite_eq_right fun h_eq => h_k ?_]
      rwa [LawfulEqCmp.eq_of_compare h_eq]
    rw [List.map_cons, List.sum_cons, h_rest, ← weigh_erase f m k, Nat.add_comm]
    exact Nat.add_le_add_right (weigh_keys_le f h _) _

end Weigh

/-! ## What a log says -/

/-- An order's round, the resource it pays in and its account. -/
abbrev OrderKey := (RoundId × ResourceId) × ActorId

/-- The swap actions a run accepted, each with its signer. -/
abbrev SwapLog := List (ActorId × SwapAction)

/-- What an entry orders under `k`: the amount paid in, and the least asked
    for it. -/
def orderedUnder (k : OrderKey) : ActorId × SwapAction → Amount × Amount
  | (signer, .order n r amount minOut) => if ((n, r), signer) = k then (amount, minOut) else (0, 0)
  | _ => (0, 0)

/-- What the log's orders under `k` paid in. -/
def SwapLog.paidInto (L : SwapLog) (k : OrderKey) : Amount := (L.map fun e => (orderedUnder k e).1).sum

/-- The least the log's orders under `k` asked for. -/
def SwapLog.asked (L : SwapLog) (k : OrderKey) : Amount := (L.map fun e => (orderedUnder k e).2).sum

/-- The log has an order under `k`. -/
def SwapLog.Ordered (L : SwapLog) (k : OrderKey) : Prop :=
  ∃ amount minOut, (k.2, SwapAction.order k.1.1 k.1.2 amount minOut) ∈ L

/-- What round `n` took of resource `r` from everybody. -/
def SwapLog.taken (L : SwapLog) (n : RoundId) (r : ResourceId) : Amount :=
  (L.map fun
    | (_, .order n' r' amount _) => if n' = n ∧ r' = r then amount else 0
    | _ => 0).sum

/-- The log's settlements: whose order, and what it was paid. -/
def SwapLog.settled (L : SwapLog) : List (OrderKey × Amount) :=
  L.filterMap fun
    | (_, .settle n r account out) => some (((n, r), account), out)
    | _ => none

/-- Nothing is paid in, or asked for, under a key without an order. -/
theorem SwapLog.not_ordered {L : SwapLog} {k : OrderKey} (h : ¬ L.Ordered k) :
    L.paidInto k = 0 ∧ L.asked k = 0 := by
  have h_all : ∀ e ∈ L, orderedUnder k e = (0, 0) := by
    rintro ⟨signer, ⟨n, r, q, m⟩ | _⟩ he
    · refine ite_eq_right fun hk => h ⟨q, m, ?_⟩
      subst hk
      exact he
    · rfl
  unfold SwapLog.paidInto SwapLog.asked
  clear h
  induction L with
  | nil => exact ⟨rfl, rfl⟩
  | cons e l ih =>
    have := ih fun e he => h_all e (List.mem_cons_of_mem _ he)
    simp only [List.map_cons, List.sum_cons, h_all e List.mem_cons_self, this, and_self]

/-- A round without an order took nothing. -/
theorem SwapLog.taken_eq_zero {L : SwapLog} {n : RoundId} (h : ∀ k : OrderKey, k.1.1 = n → ¬ L.Ordered k)
    (r : ResourceId) : L.taken n r = 0 := by
  unfold SwapLog.taken
  induction L with
  | nil => rfl
  | cons e l ih =>
    have h_l := ih fun k hk ⟨q, m, he⟩ => h k hk ⟨q, m, List.mem_cons_of_mem _ he⟩
    rw [List.map_cons, List.sum_cons, h_l]
    obtain ⟨signer, ⟨n', r', q, m⟩ | _⟩ := e
    · exact ite_eq_right fun hk => h ((n', r'), signer) hk.1 ⟨q, m, List.mem_cons_self⟩
    · rfl

/-- One more entry pays in what it orders. -/
theorem SwapLog.paidInto_append (L : SwapLog) (e : ActorId × SwapAction) (k : OrderKey) :
    SwapLog.paidInto (L ++ [e]) k = L.paidInto k + (orderedUnder k e).1 := by
  simp [SwapLog.paidInto]

/-- One more entry asks for what it orders. -/
theorem SwapLog.asked_append (L : SwapLog) (e : ActorId × SwapAction) (k : OrderKey) :
    SwapLog.asked (L ++ [e]) k = L.asked k + (orderedUnder k e).2 := by
  simp [SwapLog.asked]

/-- One more order: whose it is. -/
theorem SwapLog.ordered_append_order (L : SwapLog) (signer : ActorId) (n : RoundId) (r : ResourceId)
    (q m : Amount) (k : OrderKey) :
    SwapLog.Ordered (L ++ [(signer, .order n r q m)]) k ↔ L.Ordered k ∨ ((n, r), signer) = k := by
  obtain ⟨⟨n', r'⟩, a⟩ := k
  simp only [SwapLog.Ordered, List.mem_append, List.mem_singleton, Prod.mk.injEq,
    SwapAction.order.injEq]
  constructor
  · rintro ⟨q', m', h | h⟩
    · exact .inl ⟨q', m', h⟩
    · exact .inr ⟨⟨h.2.1.symm, h.2.2.1.symm⟩, h.1.symm⟩
  · rintro (⟨q', m', h⟩ | ⟨⟨rfl, rfl⟩, rfl⟩)
    · exact ⟨q', m', .inl h⟩
    · exact ⟨q, m, .inr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- A settlement orders nothing. -/
theorem SwapLog.ordered_append_settle (L : SwapLog) (signer : ActorId) (n : RoundId) (r : ResourceId)
    (a : ActorId) (out : Amount) (k : OrderKey) :
    SwapLog.Ordered (L ++ [(signer, .settle n r a out)]) k ↔ L.Ordered k := by
  simp [SwapLog.Ordered]

/-! ## The books -/

/-- What a round took of resource `r`. -/
def Round.taken (R : Round) (r : ResourceId) : Amount := if r = 0 then R.tx else R.ty

/-- What the pool owes the orders that paid in `r`. -/
def Pool.owed (p : Pool) (r : ResourceId) : Amount := if r = 0 then p.owedY else p.owedX

/-- Round `n` is running: the pool took orders in it and has not closed it. -/
def Pool.Runs (p : Pool) (n : RoundId) : Prop := p.number = n ∧ p.round ≠ .zero

/-- `Pool.Runs` is decidable. -/
instance (p : Pool) (n : RoundId) : Decidable (p.Runs n) := by unfold Pool.Runs; infer_instance

/-- The two resources a swap can pay in. -/
def Swappable (r : ResourceId) : Prop := r = 0 ∨ r = 1

/-- **The pool `p` and its records are what the log makes of them**, where
    `R` gives each round as it stands, `reserve` is what the reserve holds,
    and `floor` is a product of the reserves the pool has kept. -/
structure Booked (floor : Nat) (L : SwapLog) (rounds : TreeMap RoundId RoundRecord compare)
    (orders : TreeMap OrderKey Order (Governance.pairCmp (Governance.pairCmp compare compare) compare))
    (reserve : ResourceId → Amount) (R : RoundId → Round) (p : Pool) : Prop where
  /-- A round took what its orders paid in. -/
  totals : ∀ n, (R n).tx = L.taken n 0 ∧ (R n).ty = L.taken n 1
  /-- The pool's round is its last, or closed. -/
  running : p.round = R p.number ∨ p.round = .zero
  /-- Nobody asked for more than the band promises. -/
  minimum : ∀ k, L.asked k ≤ (R k.1.1).least k.1.2 (L.paidInto k)
  /-- The reserve orders nothing. -/
  accounts : ∀ k, L.Ordered k → k.2 ≠ Bridge.ammReserveActor
  /-- An order stands or is settled, and its round was fit to take it. -/
  ordered : ∀ k, L.Ordered k → (R k.1.1).sound ∧ k.1.1 ≤ p.number ∧
    (orders[k]?.isSome ∨ ∃ out, (k, out) ∈ L.settled)
  /-- An unpaid order is what its account paid in. -/
  order : ∀ k o, orders[k]? = some o → o.amount = L.paidInto k ∧ Swappable k.1.2 ∧
    1 ≤ (R k.1.1).least k.1.2 o.amount ∧ L.Ordered k ∧ rounds[k.1.1]?.isSome ∧
    ∀ out, (k, out) ∉ L.settled
  /-- A record is its round's, and counts the unpaid orders. -/
  record : ∀ n rec, rounds[n]? = some rec → rec.round = R n ∧ n ≤ p.number ∧
    rec.orders.toNat = weigh (fun k _ => if k.1.1 = n then 1 else 0) orders
  /-- A settlement paid what its round gives, once the round was over. -/
  paid : ∀ k out, (k, out) ∈ L.settled → L.Ordered k ∧ out = (R k.1.1).out k.1.2 (L.paidInto k) ∧
    k.1.1 ≤ p.number ∧ ¬ p.Runs k.1.1
  /-- No order is settled twice. -/
  once : (L.settled.map Prod.fst).Nodup
  /-- The running round holds what its unpaid orders paid in. -/
  live : ∀ r, Swappable r →
    weigh (fun k o => if k.1.2 = r ∧ p.Runs k.1.1 then o.amount else 0) orders ≤ p.round.taken r
  /-- The pool owes what the unpaid orders of earlier rounds get. -/
  debt : ∀ r, Swappable r →
    weigh (fun k o => if k.1.2 = r ∧ ¬ p.Runs k.1.1 then (R k.1.1).out r o.amount else 0) orders ≤
      p.owed r
  /-- The reserve holds all of it, and what is left over is worth no less
      than `floor`. -/
  reserve : (p.round = .zero ∧ p.owedX ≤ reserve 0 ∧ p.owedY ≤ reserve 1 ∧
      floor ≤ (reserve 0 - p.owedX) * (reserve 1 - p.owedY)) ∨
    (p.round.x + p.round.tx + p.owedX ≤ reserve 0 ∧ p.round.y + p.round.ty + p.owedY ≤ reserve 1 ∧
      floor ≤ p.round.x * p.round.y)

variable {floor : Nat} {L : SwapLog} {rounds : TreeMap RoundId RoundRecord compare}
  {orders : TreeMap OrderKey Order (Governance.pairCmp (Governance.pairCmp compare compare) compare)}
  {reserve : ResourceId → Amount} {R : RoundId → Round} {p : Pool}

/-- Money paid into the reserve keeps the books. -/
theorem Booked.gift (h : Booked floor L rounds orders reserve R p) {reserve' : ResourceId → Amount}
    (h_le : ∀ r, reserve r ≤ reserve' r) : Booked floor L rounds orders reserve' R p := by
  refine { h with reserve := ?_ }
  rcases h.reserve with ⟨hz, hx, hy, hf⟩ | ⟨hx, hy, hf⟩
  · exact .inl ⟨hz, Nat.le_trans hx (h_le 0), Nat.le_trans hy (h_le 1), Nat.le_trans hf
      (Nat.mul_le_mul (Nat.sub_le_sub_right (h_le 0) _) (Nat.sub_le_sub_right (h_le 1) _))⟩
  · exact .inr ⟨Nat.le_trans hx (h_le 0), Nat.le_trans hy (h_le 1), hf⟩

/-! ## Closing a round -/

/-- A closed pool is closed. -/
theorem Pool.close_of_closed (h : p.round = .zero) : p.close = p := by
  obtain ⟨n, round, x, y⟩ := p
  cases h
  simp [Pool.close, Round.outX, Round.outY, Round.zero]

/-- Nothing runs in a closed pool. -/
theorem Pool.not_runs_close (p : Pool) (n : RoundId) : ¬ p.close.Runs n := fun h => h.2 rfl

/-- What a pool owes once its round is closed. -/
theorem Pool.owed_close (p : Pool) (r : ResourceId) :
    p.close.owed r = p.owed r + p.round.out r (p.round.taken r) := by
  unfold Pool.owed Round.out Round.taken Pool.close
  split <;> rfl

/-- Paying orders one by one costs no more than paying them as one. -/
private theorem sum_out_le {α : Type} (R : Round) (r : ResourceId) (c : α → Prop) [DecidablePred c]
    (a : α → Amount) : ∀ l : List α, (l.map fun k => if c k then R.out r (a k) else 0).sum ≤
      R.out r (l.map fun k => if c k then a k else 0).sum
  | [] => Nat.zero_le _
  | k :: l => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    split
    · exact Nat.le_trans (Nat.add_le_add_left (sum_out_le R r c a l) _) (R.out_add_le r _ _)
    · rw [Nat.zero_add, Nat.zero_add]; exact sum_out_le R r c a l

/-- The arithmetic of `Booked.close`: what the reserve holds beyond its
    debts. -/
private theorem close_reserve (x y tx ty dx dy u v a b : Nat) (hu : u ≤ x + tx) (hv : v ≤ y + ty)
    (hx : x + tx + dx ≤ a) (hy : y + ty + dy ≤ b) {floor : Nat}
    (hf : floor ≤ (x + tx - u) * (y + ty - v)) :
    dx + u ≤ a ∧ dy + v ≤ b ∧ floor ≤ (a - (dx + u)) * (b - (dy + v)) := by
  refine ⟨by omega, by omega, Nat.le_trans hf (Nat.mul_le_mul ?_ ?_)⟩ <;> omega

/-- The arithmetic of `Booked.start`. -/
private theorem start_reserve (dx dy a b : Nat) (hx : dx ≤ a) (hy : dy ≤ b) {floor : Nat}
    (hf : floor ≤ (a - dx) * (b - dy)) :
    a - dx + 0 + dx ≤ a ∧ b - dy + 0 + dy ≤ b ∧ floor ≤ (a - dx) * (b - dy) :=
  ⟨by omega, by omega, hf⟩

/-- **Closing the running round keeps the books.**  What it owes is at least
    what its orders get, paid one by one, and at most what the pool has. -/
theorem Booked.close (h : Booked floor L rounds orders reserve R p) :
    Booked floor L rounds orders reserve R p.close := by
  rcases h.running with h_run | h_zero
  case inr => rwa [Pool.close_of_closed h_zero]
  refine { h with
    running := .inr rfl
    paid := fun k out hk => ⟨(h.paid k out hk).1, (h.paid k out hk).2.1, (h.paid k out hk).2.2.1, p.not_runs_close _⟩
    live := fun r _ => ?_, debt := fun r hr => ?_, reserve := .inl ⟨rfl, ?_⟩ }
  · exact Nat.le_trans (Nat.le_of_eq (weigh_eq_zero fun k o _ =>
      ite_eq_right fun hk => p.not_runs_close _ hk.2)) (Nat.zero_le _)
  · rw [p.owed_close r, show weigh _ orders = weigh (fun k o =>
        (if k.1.2 = r ∧ ¬ p.Runs k.1.1 then (R k.1.1).out r o.amount else 0) +
          if k.1.2 = r ∧ p.Runs k.1.1 then p.round.out r o.amount else 0) orders from
      weigh_congr fun k o _ => ?_, weigh_add]
    · exact Nat.add_le_add (h.debt r hr) (Nat.le_trans
        (sum_out_le p.round r (fun e : OrderKey × Order => e.1.1.2 = r ∧ p.Runs e.1.1.1)
          (fun e => e.2.amount) orders.toList)
        (p.round.out_mono r (h.live r hr)))
    · by_cases hk : k.1.2 = r <;> by_cases hrun : p.Runs k.1.1 <;>
        simp [hk, hrun, p.not_runs_close]
      rw [h_run, hrun.1]
  · have hX := p.round.outX_le
    have hY := p.round.outY_le
    rcases h.reserve with ⟨hz, hx, hy, hf⟩ | ⟨hx, hy, hf⟩
    · rw [Pool.close_of_closed hz]; exact ⟨hx, hy, hf⟩
    · have hc := p.round.product_le
      exact close_reserve _ _ _ _ _ _ _ _ _ _ hX hY hx hy (Nat.le_trans hf hc)

/-! ## Starting one -/

/-- **Starting a round keeps the books.**  It trades against what the pool
    does not owe. -/
theorem Booked.start (h : Booked floor L rounds orders reserve R p) (h_zero : p.round = .zero)
    {n : RoundId} (h_le : p.number ≤ n) (h_new : ∀ k : OrderKey, k.1.1 = n → ¬ L.Ordered k)
    (h_none : rounds[n]? = none) :
    Booked floor L rounds orders reserve
      (fun m => if m = n then ⟨reserve 0 - p.owedX, reserve 1 - p.owedY, 0, 0⟩ else R m)
      (p.start n reserve) := by
  have h_closed (m) : ¬ p.Runs m := fun hr => hr.2 h_zero
  have h_ne {k : OrderKey} (hk : L.Ordered k) : k.1.1 ≠ n := fun he => h_new k he hk
  have h_idle {k : OrderKey} (hk : L.Ordered k) : ¬ (p.start n reserve).Runs k.1.1 :=
    fun hr => h_ne hk hr.1.symm
  refine
    { totals := fun m => ?_, running := .inl (ite_eq_left rfl).symm, minimum := fun k => ?_
      accounts := h.accounts
      ordered := fun k hk => ?_, order := fun k o hk => ?_, record := fun m rec hm => ?_
      paid := fun k out hk => ?_, once := h.once, live := fun r _ => ?_, debt := fun r hr => ?_
      reserve := .inr ?_ }
  · split
    · next he => subst he; exact ⟨(L.taken_eq_zero h_new 0).symm, (L.taken_eq_zero h_new 1).symm⟩
    · exact h.totals m
  · by_cases hk : L.Ordered k
    · rw [ite_eq_right (h_ne hk)]; exact h.minimum k
    · rw [(L.not_ordered hk).2]; exact Nat.zero_le _
  · have := h.ordered k hk
    rw [ite_eq_right (h_ne hk)]
    exact ⟨this.1, Nat.le_trans this.2.1 h_le, this.2.2⟩
  · have := h.order k o hk
    rw [ite_eq_right (h_ne this.2.2.2.1)]
    exact this
  · have := h.record m rec hm
    have hne : m ≠ n := fun he => by rw [he, h_none] at hm; cases hm
    rw [ite_eq_right hne]
    exact ⟨this.1, Nat.le_trans this.2.1 h_le, this.2.2⟩
  · obtain ⟨hk, ho, hn, _⟩ := h.paid k out hk
    rw [ite_eq_right (h_ne hk)]
    exact ⟨hk, ho, Nat.le_trans hn h_le, h_idle hk⟩
  · exact Nat.le_trans (Nat.le_of_eq (weigh_eq_zero fun k o hk =>
      ite_eq_right fun hr => h_idle (h.order k o hk).2.2.2.1 hr.2)) (Nat.zero_le _)
  · refine Nat.le_trans (Nat.le_of_eq (weigh_congr fun k o hk => ?_)) (h.debt r hr)
    have hk := (h.order k o hk).2.2.2.1
    simp only [h_closed, h_idle hk, h_ne hk, ite_false]
  · rcases h.reserve with ⟨_, hx, hy, hf⟩ | ⟨hx, hy, hf⟩
    · exact start_reserve _ _ _ _ hx hy hf
    · rw [h_zero] at hx hy hf
      have hf : floor = 0 := Nat.le_zero.mp hf
      exact start_reserve _ _ _ _ (Nat.le_trans (Nat.le_add_left _ _) hx)
        (Nat.le_trans (Nat.le_add_left _ _) hy) (hf ▸ Nat.zero_le _)

/-! ## Taking an order -/

/-- What an order adds to what its round took. -/
theorem Round.taken_payIn (Q : Round) {r r' : ResourceId} (hr : Swappable r) (hr' : Swappable r')
    (q : Amount) : (Q.payIn r q).taken r' = Q.taken r' + if r' = r then q else 0 := by
  rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;> rfl

/-- What an order adds to what a round of the log took. -/
theorem SwapLog.taken_append_order (L : SwapLog) (signer : ActorId) (n m : RoundId)
    (r r' : ResourceId) (q minOut : Amount) :
    SwapLog.taken (L ++ [(signer, .order n r q minOut)]) m r' =
      L.taken m r' + if n = m ∧ r = r' then q else 0 := by
  simp [SwapLog.taken]

/-- An order settles nothing. -/
theorem SwapLog.settled_append_order (L : SwapLog) (signer : ActorId) (n : RoundId) (r : ResourceId)
    (q minOut : Amount) : SwapLog.settled (L ++ [(signer, .order n r q minOut)]) = L.settled := by
  simp [SwapLog.settled]

/-- The arithmetic of a payment into the reserve. -/
private theorem add_paid {x t d a q : Nat} (h : x + t + d ≤ a) : x + (t + q) + d ≤ a + q := by omega

/-- **Taking an order into the running round keeps the books.** -/
theorem Booked.order_step (h : Booked floor L rounds orders reserve R p) {signer : ActorId}
    (h_signer : signer ≠ Bridge.ammReserveActor) {r : ResourceId} (hr : Swappable r) {q m : Amount} (h_run : p.round = R p.number)
    (h_sound : (p.round.payIn r q).sound) (h_min : max 1 m ≤ (p.round.payIn r q).least r q)
    (h_count : (rounds[p.number]?.elim 0 (·.orders)).toNat + 1 < 2 ^ 64)
    {reserve' : ResourceId → Amount} (h_paid : reserve' r = reserve r + q)
    (h_other : ∀ r', r' ≠ r → reserve' r' = reserve r') :
    Booked floor (L ++ [(signer, .order p.number r q m)])
      (rounds.insert p.number ⟨p.round.payIn r q,
        if orders[((p.number, r), signer)]?.isSome then rounds[p.number]?.elim 0 (·.orders)
        else rounds[p.number]?.elim 0 (·.orders) + 1⟩)
      (orders.insert ((p.number, r), signer)
        ⟨orders[((p.number, r), signer)]?.elim 0 (·.amount) + q⟩)
      reserve' (fun n => if n = p.number then p.round.payIn r q else R n)
      { p with round := p.round.payIn r q } := by
  have h_ne : p.round ≠ .zero := by
    intro hz
    have := h_sound.1
    rw [hz] at this
    revert this
    unfold Round.payIn
    split <;> exact fun h => absurd h (by decide : ¬ minimumLiquidity ≤ Round.zero.x)
  have h_ne' : p.round.payIn r q ≠ .zero := fun hz => by
    have := h_sound.1
    rw [hz] at this
    exact absurd this (by decide)
  have h_runs (n) : ({ p with round := p.round.payIn r q } : Pool).Runs n ↔ p.Runs n :=
    ⟨fun h => ⟨h.1, h_ne⟩, fun h => ⟨h.1, h_ne'⟩⟩
  have h_now : p.Runs p.number := ⟨rfl, h_ne⟩
  have h_new : orders[((p.number, r), signer)]? = none → ¬ L.Ordered ((p.number, r), signer) := by
    intro h_none h_ord
    rcases (h.ordered _ h_ord).2.2 with h_some | ⟨out, h_out⟩
    · rw [h_none] at h_some; cases h_some
    · exact (h.paid _ out h_out).2.2.2 h_now
  have h_prev : orders[((p.number, r), signer)]?.elim 0 (·.amount) =
      L.paidInto ((p.number, r), signer) := by
    cases h_k : orders[((p.number, r), signer)]? with
    | none => exact (L.not_ordered (h_new h_k)).1.symm
    | some o => exact (h.order _ o h_k).1
  have h_least (n : RoundId) (r' : ResourceId) (q' : Amount) :
      (if n = p.number then p.round.payIn r q else R n).least r' q' = (R n).least r' q' := by
    split
    · next hn => rw [Round.least_payIn, h_run, hn]
    · rfl
  rw [Round.least_payIn, h_run] at h_min
  have h_one : 1 ≤ (R p.number).least r q := Nat.le_trans (Nat.le_max_left 1 m) h_min
  have h_asked : m ≤ (R p.number).least r q := Nat.le_trans (Nat.le_max_right 1 m) h_min
  refine
    { totals := fun n => ?_, running := .inl (ite_eq_left rfl).symm, minimum := fun k => ?_
      accounts := fun k hk => ((L.ordered_append_order ..).mp hk).elim (h.accounts k)
        fun he => he ▸ h_signer
      ordered := fun k hk => ?_, order := fun k o hk => ?_, record := fun n rec hn => ?_
      paid := fun k out hk => ?_, once := ?_, live := fun r' hr' => ?_, debt := fun r' hr' => ?_
      reserve := .inr ?_ }
  · rw [L.taken_append_order, L.taken_append_order, ← (h.totals n).1, ← (h.totals n).2]
    split
    · next hn =>
      subst hn
      rw [← h_run]
      rcases hr with rfl | rfl <;> simp [Round.payIn]
    · next hn => simp [Ne.symm hn]
  · rw [h_least, L.asked_append, L.paidInto_append]
    dsimp only [orderedUnder]
    split
    · next hk =>
      subst hk
      exact Nat.le_trans (Nat.add_le_add (h.minimum _) h_asked) (Round.least_add_le _ _ _ _)
    · exact h.minimum k
  · rw [L.settled_append_order, TreeMap.getElem?_insert]
    rcases (L.ordered_append_order ..).mp hk with hk | rfl
    · obtain ⟨h_s, h_n, h_or⟩ := h.ordered k hk
      refine ⟨?_, h_n, ?_⟩
      · split
        · exact h_sound
        · exact h_s
      · split
        · exact .inl rfl
        · exact h_or
    · rw [ite_eq_left rfl, ite_eq_left ReflCmp.compare_self]
      exact ⟨h_sound, Nat.le_refl _, .inl rfl⟩
  · rw [TreeMap.getElem?_insert] at hk
    rw [h_least, L.settled_append_order, L.paidInto_append, L.ordered_append_order,
      TreeMap.getElem?_insert]
    split at hk
    · next h_eq =>
      obtain rfl := LawfulEqCmp.eq_of_compare h_eq
      cases hk
      refine ⟨by rw [← h_prev]; simp [orderedUnder], hr, ?_, .inr rfl, ?_, fun out h_out => ?_⟩
      · exact Nat.le_trans h_one (Round.least_mono _ _ (Nat.le_add_left _ _))
      · rw [ite_eq_left ReflCmp.compare_self]; rfl
      · exact (h.paid _ out h_out).2.2.2 h_now
    · next h_eq =>
      have h_key : ((p.number, r), signer) ≠ k := fun he => h_eq (he ▸ ReflCmp.compare_self)
      obtain ⟨h_a, h_r, h_l, h_o, h_s, h_n⟩ := h.order k o hk
      refine ⟨by rw [h_a]; simp [orderedUnder, h_key], h_r, h_l, .inl h_o, ?_, h_n⟩
      split
      · rfl
      · exact h_s
  · have h_w := weigh_insert (fun (k : OrderKey) (_ : Order) => if k.1.1 = n then 1 else 0) orders
      ((p.number, r), signer) ⟨orders[((p.number, r), signer)]?.elim 0 (·.amount) + q⟩
    rw [TreeMap.getElem?_insert] at hn
    split at hn
    · next h_eq =>
      obtain rfl := LawfulEqCmp.eq_of_compare h_eq
      cases hn
      refine ⟨(ite_eq_left rfl).symm, Nat.le_refl _, ?_⟩
      have h_old : (rounds[p.number]?.elim 0 (·.orders)).toNat =
          weigh (fun (k : OrderKey) (_ : Order) => if k.1.1 = p.number then 1 else 0) orders := by
        cases h_r : rounds[p.number]? with
        | some rec => exact (h.record _ rec h_r).2.2
        | none =>
          refine (weigh_eq_zero fun k o hk => ite_eq_right fun he => ?_).symm
          have := (h.order k o hk).2.2.2.2.1
          rw [he, h_r] at this
          cases this
      cases h_k : orders[((p.number, r), signer)]? with
      | some o => simp [h_k] at h_w ⊢; rw [h_old]; exact h_w.symm
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        rw [UInt64.toNat_add, show UInt64.toNat 1 = 1 from rfl, Nat.mod_eq_of_lt h_count, h_old]
        simp [h_k] at h_w ⊢
        exact h_w.symm
    · next h_eq =>
      have hne : p.number ≠ n := fun he => h_eq (he ▸ ReflCmp.compare_self)
      obtain ⟨h_a, h_n, h_c⟩ := h.record n rec hn
      refine ⟨by rw [h_a, ite_eq_right (Ne.symm hne)], h_n, h_c.trans ?_⟩
      cases h_k : orders[((p.number, r), signer)]? <;> simp [h_k, hne] at h_w ⊢ <;> exact h_w.symm
  · rw [L.settled_append_order] at hk
    obtain ⟨h_o, h_out, h_n, h_c⟩ := h.paid k out hk
    have hn : k.1.1 ≠ p.number := fun he => h_c (he ▸ h_now)
    have h_key : ((p.number, r), signer) ≠ k := fun he => hn (he ▸ rfl)
    rw [L.ordered_append_order, L.paidInto_append, ite_eq_right hn, h_runs]
    refine ⟨.inl h_o, by rw [h_out]; simp [orderedUnder, h_key], h_n, h_c⟩
  · rw [L.settled_append_order]; exact h.once
  · have h_w := weigh_insert (fun (k : OrderKey) (o : Order) =>
      if k.1.2 = r' ∧ p.Runs k.1.1 then o.amount else 0) orders ((p.number, r), signer)
      ⟨orders[((p.number, r), signer)]?.elim 0 (·.amount) + q⟩
    simp only [h_runs]
    have := h.live r' hr'
    rw [Round.taken_payIn _ hr hr']
    by_cases h_r : r = r'
    · subst h_r
      cases h_k : orders[((p.number, r), signer)]? <;>
        simp [h_k, h_now] at h_w ⊢ <;> omega
    · cases h_k : orders[((p.number, r), signer)]? <;>
        simp [h_k, h_now, h_r, Ne.symm h_r] at h_w ⊢ <;> omega
  · have h_w := weigh_insert (fun (k : OrderKey) (o : Order) =>
      if k.1.2 = r' ∧ ¬ p.Runs k.1.1 then (R k.1.1).out r' o.amount else 0) orders
      ((p.number, r), signer) ⟨orders[((p.number, r), signer)]?.elim 0 (·.amount) + q⟩
    refine Nat.le_trans (Nat.le_of_eq ?_) (h.debt r' hr')
    simp only [h_runs]
    refine Eq.trans (weigh_congr (g := fun k o =>
      if k.1.2 = r' ∧ ¬ p.Runs k.1.1 then (R k.1.1).out r' o.amount else 0) fun k o _ => ?_)
      (Eq.trans ?_ (h_w.trans ?_))
    · by_cases hc : p.Runs k.1.1
      · simp [hc]
      · rw [ite_eq_right fun he : k.1.1 = p.number => hc (he ▸ h_now)]
    · cases orders[((p.number, r), signer)]? <;> simp [h_now]
    · simp [h_now]
  · rcases h.reserve with ⟨hz, _⟩ | ⟨hx, hy, hf⟩
    · exact absurd hz h_ne
    · have h0 := h_other 0
      have h1 := h_other 1
      rcases hr with rfl | rfl
      · rw [h_paid, h1 (by decide)]
        exact ⟨add_paid hx, hy, hf⟩
      · rw [h_paid, h0 (by decide)]
        exact ⟨hx, add_paid hy, hf⟩

/-! ## Paying one -/

/-- A pool that pays has less to pay. -/
theorem Pool.pay_spec {r : ResourceId} (hr : Swappable r) {out : Amount} {p' : Pool}
    (h : p.pay r out = some p') : p'.number = p.number ∧ p'.round = p.round ∧
      ∀ r', Swappable r' → p'.owed r' + (if r' = r then out else 0) = p.owed r' := by
  unfold Pool.pay at h
  rcases hr with rfl | rfl
  all_goals
    simp only [ite_true, ite_false, (by decide : ¬ (1 : ResourceId) = 0),
      Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨h_le, rfl⟩ := h
    refine ⟨rfl, rfl, fun r' hr' => ?_⟩
    rcases hr' with rfl | rfl <;>
      simp [Pool.owed, Nat.sub_add_cancel h_le]

/-- A settlement takes nothing in. -/
theorem SwapLog.taken_append_settle (L : SwapLog) (e : ActorId) (n m : RoundId)
    (r r' : ResourceId) (a : ActorId) (out : Amount) :
    SwapLog.taken (L ++ [(e, .settle n r a out)]) m r' = L.taken m r' := by
  simp [SwapLog.taken]

/-- A settlement is one more. -/
theorem SwapLog.settled_append_settle (L : SwapLog) (e : ActorId) (n : RoundId) (r : ResourceId)
    (a : ActorId) (out : Amount) :
    SwapLog.settled (L ++ [(e, .settle n r a out)]) = L.settled ++ [(((n, r), a), out)] := by
  simp [SwapLog.settled]

/-- The arithmetic of a payment out of the reserve. -/
private theorem pay_reserve {x y dx dy dx' dy' a b a' b' u v floor : Nat} (hx : dx' + u = dx)
    (hy : dy' + v = dy) (ha : a' + u = a) (hb : b' + v = b) :
    (dx ≤ a ∧ dy ≤ b ∧ floor ≤ (a - dx) * (b - dy) →
      dx' ≤ a' ∧ dy' ≤ b' ∧ floor ≤ (a' - dx') * (b' - dy')) ∧
    (x + dx ≤ a ∧ y + dy ≤ b → x + dx' ≤ a' ∧ y + dy' ≤ b') := by
  subst hx hy ha hb
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨by omega, by omega, ?_⟩, fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩⟩
  rwa [Nat.add_sub_add_right, Nat.add_sub_add_right] at h3

/-- **Paying an order of a round that is over keeps the books.** -/
theorem Booked.settle_step (h : Booked floor L rounds orders reserve R p) (signer : ActorId)
    {k : OrderKey} (h_over : ¬ p.Runs k.1.1) {rec : RoundRecord} (h_rec : rounds[k.1.1]? = some rec)
    {o : Order} (h_order : orders[k]? = some o) {p' : Pool}
    (h_pay : p.pay k.1.2 (rec.round.out k.1.2 o.amount) = some p')
    {reserve' : ResourceId → Amount}
    (h_paid : reserve' (paidIn k.1.2) + rec.round.out k.1.2 o.amount = reserve (paidIn k.1.2))
    (h_other : ∀ r', r' ≠ paidIn k.1.2 → reserve' r' = reserve r') :
    Booked floor (L ++ [(signer, .settle k.1.1 k.1.2 k.2 (rec.round.out k.1.2 o.amount))])
      (if rec.orders = 1 then rounds.erase k.1.1
        else rounds.insert k.1.1 { rec with orders := rec.orders - 1 })
      (orders.erase k) reserve' R p' := by
  obtain ⟨⟨n, r⟩, a⟩ := k
  dsimp only at *
  obtain ⟨h_amount, hr, _, h_ord, _, h_unpaid⟩ := h.order _ o h_order
  obtain ⟨h_round, h_le, h_count⟩ := h.record n rec h_rec
  obtain ⟨h_number, h_same, h_owed⟩ := Pool.pay_spec hr h_pay
  generalize h_out : rec.round.out r o.amount = out at *
  have h_runs (m) : p'.Runs m ↔ p.Runs m := by unfold Pool.Runs; rw [h_number, h_same]
  have h_cell := weigh_erase (fun (k : OrderKey) (_ : Order) => if k.1.1 = n then 1 else 0) orders
    ((n, r), a)
  rw [h_order] at h_cell
  simp only [Option.elim_some, ite_true] at h_cell
  have h_old {k' : OrderKey} {o' : Order} (hk : (orders.erase ((n, r), a))[k']? = some o') :
      k' ≠ ((n, r), a) ∧ orders[k']? = some o' := by
    rw [TreeMap.getElem?_erase] at hk
    split at hk
    · cases hk
    · next hc => exact ⟨fun he => hc (he ▸ ReflCmp.compare_self), hk⟩
  have h_one : rec.orders = 1 ↔ rec.orders.toNat = 1 := UInt64.toNat_inj.symm
  refine
    { totals := fun m => ?_, running := by rw [h_same, h_number]; exact h.running
      accounts := fun k hk => h.accounts k ((L.ordered_append_settle ..).mp hk)
      minimum := fun k => ?_, ordered := fun k hk => ?_, order := fun k o' hk => ?_
      record := fun m rec' hm => ?_, paid := fun k out' hk => ?_, once := ?_
      live := fun r' hr' => ?_, debt := fun r' hr' => ?_, reserve := ?_ }
  · rw [L.taken_append_settle, L.taken_append_settle]; exact h.totals m
  · rw [L.asked_append, L.paidInto_append]; exact h.minimum k
  · rw [L.ordered_append_settle] at hk
    obtain ⟨h_s, h_n, h_or⟩ := h.ordered k hk
    rw [L.settled_append_settle, h_number, TreeMap.getElem?_erase]
    refine ⟨h_s, h_n, ?_⟩
    split
    · next hc =>
      exact .inr ⟨out, List.mem_append_right _ (List.mem_singleton.mpr
        (Prod.ext (LawfulEqCmp.eq_of_compare hc).symm rfl))⟩
    · exact h_or.imp_right fun ⟨out', h'⟩ => ⟨out', List.mem_append_left _ h'⟩
  · obtain ⟨h_ne, hk'⟩ := h_old hk
    obtain ⟨h_a, h_r, h_l, h_o, h_s, h_n⟩ := h.order k o' hk'
    rw [L.paidInto_append, L.ordered_append_settle, L.settled_append_settle]
    refine ⟨h_a, h_r, h_l, h_o, ?_, fun out' h' => ?_⟩
    · split
      · next h1 =>
        rw [TreeMap.getElem?_erase]
        split
        · next hc =>
          have h_n := LawfulEqCmp.eq_of_compare hc
          have := le_weigh (fun (k : OrderKey) (_ : Order) => if k.1.1 = n then 1 else 0) hk
          rw [ite_eq_left h_n.symm] at this
          have := h_one.mp h1
          omega
        · exact h_s
      · rw [TreeMap.getElem?_insert]
        split
        · rfl
        · exact h_s
    · rcases List.mem_append.mp h' with h' | h'
      · exact h_n out' h'
      · exact h_ne (Prod.mk.inj (List.mem_singleton.mp h')).1
  · have h_other_round (hne : n ≠ m) (hm : rounds[m]? = some rec') : rec'.round = R m ∧
        m ≤ p'.number ∧ rec'.orders.toNat =
          weigh (fun (k : OrderKey) (_ : Order) => if k.1.1 = m then 1 else 0)
            (orders.erase ((n, r), a)) := by
      obtain ⟨h_a, h_n, h_c⟩ := h.record m rec' hm
      have := weigh_erase (fun (k : OrderKey) (_ : Order) => if k.1.1 = m then 1 else 0) orders
        ((n, r), a)
      rw [h_order] at this
      simp only [Option.elim_some, ite_eq_right hne, Nat.add_zero] at this
      exact ⟨h_a, h_number ▸ h_n, h_c.trans this.symm⟩
    split at hm
    · rw [TreeMap.getElem?_erase] at hm
      split at hm
      · cases hm
      · next hc => exact h_other_round (fun he => hc (he ▸ ReflCmp.compare_self)) hm
    · rw [TreeMap.getElem?_insert] at hm
      split at hm
      · next hc =>
        obtain rfl := LawfulEqCmp.eq_of_compare hc
        cases hm
        refine ⟨h_round, h_number ▸ h_le, ?_⟩
        dsimp only
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
          rw [show UInt64.toNat 1 = 1 from rfl]; omega)), show UInt64.toNat 1 = 1 from rfl]
        omega
      · next hc => exact h_other_round (fun he => hc (he ▸ ReflCmp.compare_self)) hm
  · rw [L.settled_append_settle] at hk
    rw [L.ordered_append_settle, L.paidInto_append, h_runs, h_number]
    rcases List.mem_append.mp hk with hk | hk
    · exact h.paid k out' hk
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hk)
      exact ⟨h_ord, by rw [← h_out, h_round, h_amount]; rfl, h_le, h_over⟩
  · rw [L.settled_append_settle, List.map_append, List.nodup_append]
    refine ⟨h.once, by simp, fun k hk k' hk' he => ?_⟩
    obtain ⟨⟨k, out'⟩, h_mem, rfl⟩ := List.mem_map.mp hk
    rw [List.map_singleton, List.mem_singleton] at hk'
    have h_k : k = ((n, r), a) := he.trans hk'
    exact h_unpaid out' (h_k ▸ h_mem)
  · have h_w := weigh_erase (fun (k : OrderKey) (o : Order) =>
      if k.1.2 = r' ∧ p.Runs k.1.1 then o.amount else 0) orders ((n, r), a)
    rw [h_order] at h_w
    simp only [Option.elim_some, h_over, and_false, ite_false, Nat.add_zero] at h_w
    simp only [h_runs, h_same]
    rw [h_w]
    exact h.live r' hr'
  · have h_w := weigh_erase (fun (k : OrderKey) (o : Order) =>
      if k.1.2 = r' ∧ ¬ p.Runs k.1.1 then (R k.1.1).out r' o.amount else 0) orders ((n, r), a)
    have h_d := h.debt r' hr'
    have h_o := h_owed r' hr'
    rw [h_order] at h_w
    simp only [Option.elim_some, h_over, not_false_eq_true, and_true] at h_w
    simp only [h_runs]
    refine Nat.le_of_add_le_add_right (b := if r' = r then out else 0) ?_
    rw [h_o]
    refine Nat.le_trans (Nat.le_of_eq ?_) (h_w ▸ h_d)
    congr 1
    by_cases h_r : r = r'
    · subst h_r; rw [ite_eq_left rfl, ite_eq_left rfl, ← h_out, h_round]
    · rw [ite_eq_right h_r, ite_eq_right (Ne.symm h_r)]
  · have hX := h_owed 1 (.inr rfl)
    have hY := h_owed 0 (.inl rfl)
    have h_res (r' : ResourceId) :
        reserve' r' + (if r' = paidIn r then out else 0) = reserve r' := by
      split
      · next he => rw [he]; exact h_paid
      · next he => exact h_other r' he
    have h0 := h_res 0
    have h1 := h_res 1
    have e0 : ((0 : ResourceId) = paidIn r) = ((1 : ResourceId) = r) := by
      rcases hr with rfl | rfl <;> simp [paidIn]
    have e1 : ((1 : ResourceId) = paidIn r) = ((0 : ResourceId) = r) := by
      rcases hr with rfl | rfl <;> simp [paidIn]
    simp only [e0] at h0
    simp only [e1] at h1
    rw [h_same]
    exact h.reserve.imp
      (fun ⟨hz, h'⟩ => ⟨hz, (pay_reserve (x := 0) (y := 0) hX hY h0 h1).1 h'⟩)
      (fun ⟨hx, hy, hf⟩ => by
        have := (pay_reserve (floor := 0) hX hY h0 h1).2 ⟨hx, hy⟩
        exact ⟨this.1, this.2, hf⟩)

/-- **An unpaid order of a round that is over can be paid**: the pool owes at
    least what the order gets, and that is not nothing. -/
theorem Booked.can_pay (h : Booked floor L rounds orders reserve R p) {k : OrderKey}
    (h_over : ¬ p.Runs k.1.1) {o : Order} (h_order : orders[k]? = some o) :
    ∃ rec, rounds[k.1.1]? = some rec ∧ 0 < rec.round.out k.1.2 o.amount ∧
      rec.round.out k.1.2 o.amount ≤ p.owed k.1.2 := by
  obtain ⟨_, hr, h_least, h_ord, h_some, _⟩ := h.order k o h_order
  obtain ⟨rec, h_rec⟩ := Option.isSome_iff_exists.mp h_some
  refine ⟨rec, h_rec, ?_, ?_⟩ <;> rw [(h.record _ rec h_rec).1]
  · exact Nat.le_trans h_least ((R k.1.1).least_le_out (h.ordered k h_ord).1 _ _)
  · have h_w := le_weigh (fun (k' : OrderKey) (o : Order) =>
      if k'.1.2 = k.1.2 ∧ ¬ p.Runs k'.1.1 then (R k'.1.1).out k.1.2 o.amount else 0) h_order
    rw [ite_eq_left ⟨rfl, h_over⟩] at h_w
    exact Nat.le_trans h_w (h.debt _ hr)

/-- The reserve holds what a closed pool owes. -/
theorem Booked.owed_le (h : Booked floor L rounds orders reserve R p) :
    p.owedX ≤ reserve 0 ∧ p.owedY ≤ reserve 1 := by
  rcases h.reserve with ⟨_, hx, hy, _⟩ | ⟨hx, hy, _⟩
  · exact ⟨hx, hy⟩
  · exact ⟨Nat.le_trans (Nat.le_add_left _ _) hx, Nat.le_trans (Nat.le_add_left _ _) hy⟩

/-! ## Along a log -/

/-- The swap state is what the log makes of it: nothing yet, or a pool with
    its books in order. -/
def Tracked (floor : Nat) (L : SwapLog) (s : SwapState) (reserve : ResourceId → Amount) : Prop :=
  (L = [] ∧ s = .empty ∧ floor ≤ reserve 0 * reserve 1) ∨
    ∃ R p, s.pool = some p ∧ Booked floor L s.rounds s.orders reserve R p

/-- Money paid into the reserve keeps the books. -/
theorem Tracked.gift {s : SwapState} (h : Tracked floor L s reserve) {reserve' : ResourceId → Amount}
    (h_le : ∀ r, reserve r ≤ reserve' r) : Tracked floor L s reserve' :=
  h.imp (fun ⟨hL, hs, hf⟩ => ⟨hL, hs, Nat.le_trans hf (Nat.mul_le_mul (h_le 0) (h_le 1))⟩)
    fun ⟨R, p, hp, hb⟩ => ⟨R, p, hp, hb.gift h_le⟩

/-- An empty pool keeps the books of an empty log. -/
private theorem Booked.empty (n : RoundId) (hf : floor ≤ reserve 0 * reserve 1) :
    Booked floor [] ∅ ∅ reserve (fun _ => .zero) ⟨n, .zero, 0, 0⟩ where
  totals _ := ⟨rfl, rfl⟩
  running := .inl rfl
  minimum _ := Nat.zero_le _
  accounts := fun _ ⟨_, _, hk⟩ => nomatch hk
  ordered := fun k ⟨_, _, hk⟩ => nomatch hk
  order k o hk := by simp at hk
  record n rec hn := by simp at hn
  paid k out hk := nomatch hk
  once := List.nodup_nil
  live _ _ := Nat.le_trans (Nat.le_of_eq (weigh_eq_zero fun k o hk => by simp at hk)) (Nat.zero_le _)
  debt _ _ := Nat.le_trans (Nat.le_of_eq (weigh_eq_zero fun k o hk => by simp at hk)) (Nat.zero_le _)
  reserve := .inl ⟨rfl, Nat.zero_le _, Nat.zero_le _, hf⟩

/-- The round an order goes into has its books in order. -/
private theorem Tracked.run {s : SwapState} (h : Tracked floor L s reserve) {n : RoundId}
    (h_run : s.runRound n reserve = some p) {r : ResourceId} {q : Amount}
    (h_sound : (p.round.payIn r q).sound) :
    p.number = n ∧ ∃ R, Booked floor L s.rounds s.orders reserve R p ∧ p.round = R p.number := by
  rcases h with ⟨rfl, rfl, hf⟩ | ⟨R, p₀, hp, hb⟩
  · cases h_run
    have := (Booked.empty (floor := floor) (reserve := reserve) n hf).start rfl (UInt64.le_refl n)
      (fun k _ ⟨_, _, hk⟩ => nomatch hk) (by simp)
    exact ⟨rfl, _, this, (ite_eq_left rfl).symm⟩
  · unfold SwapState.runRound at h_run
    rw [hp] at h_run
    dsimp only at h_run
    split at h_run
    · next hn =>
      cases h_run
      refine ⟨hn, R, hb, hb.running.resolve_right fun hz => ?_⟩
      have := h_sound.1
      rw [hz] at this
      revert this
      unfold Round.payIn
      split <;> exact fun h => absurd h (by decide : ¬ minimumLiquidity ≤ Round.zero.x)
    · split at h_run
      · next hn hlt =>
        cases h_run
        have := hb.close.start (n := n) rfl (UInt64.le_of_lt hlt)
          (fun k hk h_ord => UInt64.not_le.mpr hlt (hk ▸ (hb.ordered k h_ord).2.1))
          (by
            cases hr : s.rounds[n]? with
            | none => rfl
            | some rec => exact absurd (hb.record n rec hr).2.1 (UInt64.not_le.mpr hlt))
        exact ⟨rfl, _, this, (ite_eq_left rfl).symm⟩
      · cases h_run

/-- How an action moves what the reserve holds. -/
def SwapAction.Moves (reserve reserve' : ResourceId → Amount) : SwapAction → Prop
  | .order _ r amount _ => reserve' r = reserve r + amount ∧ ∀ r', r' ≠ r → reserve' r' = reserve r'
  | .settle _ r _ out =>
    reserve' (paidIn r) + out = reserve (paidIn r) ∧ ∀ r', r' ≠ paidIn r → reserve' r' = reserve r'

/-- **Every swap action keeps the books.** -/
theorem Tracked.step {s s' : SwapState} (h : Tracked floor L s reserve) {now : Governance.Turn}
    {signer : ActorId} {a : SwapAction} (h_apply : a.apply now signer reserve s = some s')
    {reserve' : ResourceId → Amount} (h_moves : a.Moves reserve reserve') :
    Tracked floor (L ++ [(signer, a)]) s' reserve' := by
  refine .inr ?_
  cases a with
  | order n r q m =>
    simp only [SwapAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
      guard_eq_some, Option.pure_def, Option.some.injEq] at h_apply
    obtain ⟨_, ⟨_, hr, h_signer⟩, p, h_run, _, ⟨_, h_sound, h_min⟩, _, ⟨h_count, _⟩, rfl⟩ := h_apply
    obtain ⟨rfl, R, hb, h_same⟩ := h.run h_run h_sound
    exact ⟨_, _, rfl, hb.order_step h_signer hr h_same h_sound h_min h_count h_moves.1 h_moves.2⟩
  | settle n r a out =>
    simp only [SwapAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
      guard_eq_some, Option.pure_def, Option.some.injEq] at h_apply
    obtain ⟨_, _, rec, h_rec, o, h_order, p, hp, _, ⟨_, rfl⟩, p', h_pay, rfl⟩ := h_apply
    rcases h with ⟨_, rfl, _⟩ | ⟨R, p₀, hp₀, hb⟩
    · cases hp
    · obtain rfl := Option.some.inj (hp.symm.trans hp₀)
      have hb' : Booked floor L s.rounds s.orders reserve R (if p.number = n then p.close else p) := by
        split
        · exact hb.close
        · exact hb
      have h_over : ¬ (if p.number = n then p.close else p).Runs n := by
        split
        · exact p.not_runs_close n
        · next hn => exact fun hr => hn hr.1
      exact ⟨R, p', rfl, hb'.settle_step (k := ((n, r), a)) signer h_over h_rec h_order h_pay
        h_moves.1 h_moves.2⟩

/-- **A finished round's unpaid order can be settled**, in any later turn and
    by anybody: there is an amount for which the settlement applies, it is
    not nothing, and the reserve holds it. -/
theorem Tracked.can_settle {s : SwapState} (h : Tracked floor L s reserve)
    (h_fits : ∀ r, reserve r < Laws.maxAmount) {k : OrderKey} (h_ord : L.Ordered k)
    (h_unpaid : ∀ out, (k, out) ∉ L.settled) {now : Governance.Turn} (h_over : k.1.1 < roundOf now)
    (signer : ActorId) :
    ∃ out s', (SwapAction.settle k.1.1 k.1.2 k.2 out).apply now signer reserve s = some s' ∧
      0 < out ∧ out ≤ reserve (paidIn k.1.2) := by
  rcases h with ⟨rfl, _, _⟩ | ⟨R, p, hp, hb⟩
  · obtain ⟨_, _, hk⟩ := h_ord; cases hk
  obtain ⟨o, h_order⟩ := Option.isSome_iff_exists.mp
    ((hb.ordered k h_ord).2.2.resolve_right fun ⟨out, h_out⟩ => h_unpaid out h_out)
  have hb' : Booked floor L s.rounds s.orders reserve R
      (if p.number = k.1.1 then p.close else p) := by
    split
    · exact hb.close
    · exact hb
  have h_idle : ¬ (if p.number = k.1.1 then p.close else p).Runs k.1.1 := by
    split
    · exact p.not_runs_close _
    · next hn => exact fun hr => hn hr.1
  obtain ⟨rec, h_rec, h_pos, h_owed⟩ := hb'.can_pay h_idle h_order
  obtain ⟨hX, hY⟩ := hb'.owed_le
  have hr := (hb.order k o h_order).2.1
  have hf : (if p.number = k.1.1 then p.close else p).fits :=
    ⟨Nat.lt_of_le_of_lt hX (h_fits 0), Nat.lt_of_le_of_lt hY (h_fits 1)⟩
  obtain ⟨p', h_pay⟩ : ∃ p', (if p.number = k.1.1 then p.close else p).pay k.1.2
      (rec.round.out k.1.2 o.amount) = some p' := by
    unfold Pool.pay
    unfold Pool.owed at h_owed
    split
    · next h0 => rw [ite_eq_left h0] at h_owed; exact ⟨_, ite_eq_left h_owed⟩
    · next h0 => rw [ite_eq_right h0] at h_owed; exact ⟨_, ite_eq_left h_owed⟩
  obtain ⟨s', h_apply⟩ : ∃ s', (SwapAction.settle k.1.1 k.1.2 k.2
      (rec.round.out k.1.2 o.amount)).apply now signer reserve s = some s' := by
    simp only [SwapAction.apply, Option.bind_eq_bind, Option.bind_eq_some_iff,
      guard_eq_some, Option.pure_def, Option.some.injEq]
    exact ⟨_, (), ⟨h_over, hb.accounts k h_ord⟩, rec, h_rec, o, h_order, p, hp, (), ⟨hf, rfl⟩,
      p', h_pay, rfl⟩
  refine ⟨_, s', h_apply, h_pos, Nat.le_trans h_owed ?_⟩
  rcases hr with hr | hr <;> rw [hr]
  · exact hY
  · exact hX

/-- **The reserve holds what every open order gets.** -/
theorem Tracked.orders_covered {s : SwapState} (h : Tracked floor L s reserve) (r : ResourceId) :
    weigh (fun k o => if paidIn k.1.2 = r then
        (s.round? k.1.1).elim 0 (·.round.out k.1.2 o.amount) else 0) s.orders ≤ reserve r := by
  rcases h with ⟨_, rfl, _⟩ | ⟨R, p, -, hb⟩
  · exact Nat.zero_le _
  -- The orders paid in `r` are those that paid in one other resource.
  have side {r' : ResourceId} (h_r : Swappable r')
      (h_side : ∀ (k : OrderKey) (o : Order), s.orders[k]? = some o → (paidIn k.1.2 = r ↔ k.1.2 = r')) :
      weigh (fun k o => if paidIn k.1.2 = r then
        (s.round? k.1.1).elim 0 (·.round.out k.1.2 o.amount) else 0) s.orders ≤
        p.close.owed r' := by
    refine Nat.le_trans (Nat.le_of_eq (weigh_congr fun k o h_o => ?_)) (hb.close.debt r' h_r)
    obtain ⟨rec, h_rec⟩ := Option.isSome_iff_exists.mp (hb.order k o h_o).2.2.2.2.1
    have h_round : s.round? k.1.1 = some rec := h_rec
    simp only [h_side k o h_o, p.not_runs_close, not_false_eq_true, and_true, h_round,
      Option.elim_some, (hb.record _ _ h_rec).1]
    split
    · next h => rw [h]
    · rfl
  have swappable {k : OrderKey} {o : Order} (h : s.orders[k]? = some o) : Swappable k.1.2 :=
    (hb.order k o h).2.1
  obtain ⟨h_x, h_y⟩ := hb.close.owed_le
  by_cases h₀ : r = 0
  · subst h₀
    refine Nat.le_trans (side (.inr rfl) fun k o h_o => ?_) h_x
    rcases swappable h_o with h | h <;> simp [h, paidIn]
  · by_cases h₁ : r = 1
    · subst h₁
      refine Nat.le_trans (side (.inl rfl) fun k o h_o => ?_) h_y
      rcases swappable h_o with h | h <;> simp [h, paidIn]
    · refine Nat.le_trans (Nat.le_of_eq (weigh_eq_zero fun k o h_o => ite_eq_right ?_)) (Nat.zero_le _)
      rcases swappable h_o with h | h <;> simp only [h, paidIn] <;> exact fun h => by simp_all

/-- What the pool owes of resource `r` once its last round is closed. -/
def SwapState.owes (s : SwapState) (r : ResourceId) : Amount :=
  s.pool.elim 0 fun p => if r = 0 then p.close.owedX else p.close.owedY

/-- **The reserve holds what the pool owes**, and the rest is worth no less
    than `floor`. -/
theorem Tracked.solvent {s : SwapState} (h : Tracked floor L s reserve) :
    s.owes 0 ≤ reserve 0 ∧ s.owes 1 ≤ reserve 1 ∧
      floor ≤ (reserve 0 - s.owes 0) * (reserve 1 - s.owes 1) := by
  rcases h with ⟨_, rfl, hf⟩ | ⟨R, p, hp, hb⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _, hf⟩
  · unfold SwapState.owes
    rw [hp]
    rcases hb.close.reserve with ⟨_, h'⟩ | ⟨hx, hy, hf⟩
    · exact h'
    · have hf : floor = 0 := Nat.le_zero.mp hf
      exact ⟨hb.close.owed_le.1, hb.close.owed_le.2, by rw [hf]; exact Nat.zero_le _⟩

end Swaps
end LegalKernel
