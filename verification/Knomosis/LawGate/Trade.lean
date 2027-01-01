-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.LawGate.Spend
import Knomosis.LawGate.Loop
import Knomosis.StepLaws.Reading
import Knomosis.StepLaws.RoomDeal

/-!
Knomosis.LawGate.Trade: an order by a room's agent within what its members allow, in `KnomosisLawGate` (MV.1e).
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisLawGate LegalKernel LegalKernel.Encoding LegalKernel.Authority LegalKernel.Agents LegalKernel.Governance LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {ret d : U256} {f W q k signer pos n : Nat}
  {P R : Nat → Nat} {v : Nat → Bytes} {gs : Nat → List Field} {xs : Bytes} {cs : Nat → Raw × Bytes} {fit : Prop} [Decidable fit]

/-- The first cell of a question that is the one asked for. -/
def FirstCell (cs : Nat → Raw × Bytes) (n : Nat) (c : Raw) (i : Nat) : Prop := i < n ∧ (cs i).1 = c ∧ ∀ j < i, (cs j).1 ≠ c

/-- Two words compared. -/
theorem word_eq {a b : U256} : a.eqCheck b = yes (a = b) := by
  by_cases e : a = b
  · subst e; rw [yes_is rfl]; unfold U256.eqCheck; exact ite_eq_left rfl
  · rw [yes_isnt e]; exact U256.eqCheck_eq_zero_iff.2 e

set_option maxRecDepth 8000 in
/-- **The search for a cell**, from cell `i` on. -/
theorem search_enter {x y : Nat} (h : Question ctx k xs signer pos cs n fit) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hk : ∀ i < n, ∃ j < 256, (cs i).1.1 = j.toU256)
    (none_ : (∀ i < n, (cs i).1 ≠ (Nat.toU256 0, x.toU256, y.toU256)) → Q (.returned ⟨(~~~ Nat.toU256 0) :: s, m⟩))
    (some_ : ∀ i, FirstCell cs n (Nat.toU256 0, x.toU256, y.toU256) i → Q (.returned ⟨i.toU256 :: s, m⟩)) :
    ∀ r i, r + i = n → (∀ j < i, (cs j).1 ≠ (Nat.toU256 0, x.toU256, y.toU256)) →
      Enter prog ctx 95 ⟨i.toU256 :: y.toU256 :: x.toU256 :: (cellsAt xs.length).toU256 :: n.toU256 :: ret :: s, m⟩ Q := by
  have hs := h.short
  have hp := h.places
  intro r
  induction r with
  | zero =>
    intro i hi before
    obtain rfl : i = n := by omega
    answer [code 95, yes_lt (show i < 2 ^ 256 by omega) (show i < 2 ^ 256 by omega), Nat.lt_irrefl]
    exact none_ before
  | succ r ih =>
    intro i hi before
    have hin : i < n := by omega
    have := h.high i hin
    obtain ⟨j, hj, e⟩ := hk i hin
    have next (ne : (cs i).1 ≠ (Nat.toU256 0, x.toU256, y.toU256)) := Nat.add_comm i 1 ▸ ih (i + 1) (by omega) fun l hl => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · exact before l hl
      · exact ne
    have hO : cellsAt xs.length ≤ cellPlace xs.length cs n i := by unfold cellPlace; omega
    have kind {M : Memory} {r : U256} {s' : List U256} {Q' : Res → Prop} := byte_enter (ctx := ctx) (m := M) (ret := r) (s := s') (Q := Q') ((h.cellKind i hin).trans e) (by omega) hj
    have at52 {s' : St} : Ends prog ctx t_1f6c_c51 s' Q ↔ Enter prog ctx 51 s' Q := (code 51).symm
    have at53 {s' : St} : Ends prog ctx t_1f72_c52 s' Q ↔ Enter prog ctx 52 s' Q := (code 52).symm
    have a := h.keyA i hin
    have b := h.keyB i hin
    answer [code 95, hin, cell_opened h hin, kind, kind_byte' hj, ↓at52]
    by_cases h0 : j = 0
    swap
    · answer [h0, code 51, code 52, Nat.toU256_add_toU256]
      exact next fun e' => h0 (by rw [e'] at e; have := congrArg U256.toNat e; rw [toNat_word (by omega), toNat_word (by omega)] at this; exact this.symm)
    subst h0
    answer [code 51, cell_opened h hin, a, ↓at53]
    by_cases h1 : (cs i).1.2.1 = x.toU256
    swap
    · answer [word_eq, h1, code 52, Nat.toU256_add_toU256]
      exact next fun e' => h1 (by rw [e'])
    answer [word_eq, h1, code 52, cell_opened h hin, b]
    by_cases h2 : (cs i).1.2.2 = y.toU256
    swap
    · answer [word_eq, h2, Nat.toU256_add_toU256]
      exact next fun e' => h2 (by rw [e'])
    answer [word_eq, h2]
    exact some_ i ⟨hin, Prod.ext e (Prod.ext h1 h2), before⟩

/-- **`StepWrites.findOpened`** of a balance. -/
theorem find_enter {x y : Nat} (h : Question ctx k xs signer pos cs n fit) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hk : ∀ i < n, ∃ j < 256, (cs i).1.1 = j.toU256)
    (none_ : (∀ i < n, (cs i).1 ≠ (Nat.toU256 0, x.toU256, y.toU256)) → Q (.returned ⟨(~~~ Nat.toU256 0) :: s, m⟩))
    (some_ : ∀ i, FirstCell cs n (Nat.toU256 0, x.toU256, y.toU256) i → Q (.returned ⟨i.toU256 :: s, m⟩)) :
    Enter prog ctx 87 ⟨(cellsAt xs.length).toU256 :: n.toU256 :: x.toU256 :: y.toU256 :: ret :: s, m⟩ Q := by
  have at96 {s' : St} : Ends prog ctx t_1f43_c87 s' Q ↔ Enter prog ctx 95 s' Q := (code 95).symm
  steps [code 87, ↓at96]
  exact search_enter h hx hy hk none_ some_ n 0 (by omega) fun j hj => absurd hj (Nat.not_lt_zero _)

/-- What a trade may do. -/
def MayTrade (g : Agent) (most keep amount held : Nat) (now : Turn) : Prop :=
  amount ≤ most ∧ keep + amount ≤ held ∧ g.traded.toNat + g.trades.interval.toNat ≤ now.toNat

set_option maxRecDepth 8000 in
/-- What is left to check once the treasury's balance is known, and the turn that is written. -/
theorem order_enter {room : RoomId} {now : UInt64} {g : Agent} {most keep amount held r : Nat} (T : Table m f 128 P v) (hf : f ≤ 2 ^ 34)
    (w : Words m (W + 512) f r (agentFields g)) (v12 : v 12 = recordBytes (k := .law (.agent room)) (some g)) (hW : W ≤ f) (hW' : 640 ≤ W)
    (ha : amount < 2 ^ 256) (hh : held < 2 ^ 256) (hm : most < 2 ^ 256) (hp : keep < 2 ^ 256) {c : Prop} [Decidable c] {z : U256} (hz : z = yes c)
    (hc : c ↔ most < amount ∨ held < keep)
    (no : ¬ MayTrade g most keep amount held now → ∀ M, Table M f 128 P v → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes_ : MayTrade g most keep amount held now → ∀ M, Table M f 128 P (upd v 12 (recordBytes (k := .law (.agent room)) (some { g with traded := now }))) →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 34 ⟨held.toU256 :: keep.toU256 :: amount.toU256 :: r.toU256 :: z :: Nat.toU256 128 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  subst hz
  have er := w.end_ (by omega)
  have hP := (T.held 12 (by decide)).high
  have t12 : m.wordAt 512 = (P 12).toU256 := T.ptr 12 (by decide)
  have cr : m.wordAt r = Nat.toU256 8 := w.count
  have er : r + 32 + 32 * 8 ≤ f := er
  have g6 : m.wordAt (224 + r) = _ := w.word (k := 6) rfl rfl (by omega)
  have g7 : m.wordAt (256 + r) = _ := w.word (k := 7) rfl rfl (by omega)
  have l1 := g.traded.toNat_lt
  have l2 := g.trades.interval.toNat_lt
  have l3 := now.toNat_lt
  have end_ {M : Memory} (T : Table M f 128 P v) (h : ¬ MayTrade g most keep amount held now) :
      Enter prog ctx 15 ⟨Nat.toU256 128 :: now.toNat.toU256 :: ret :: s, M⟩ Q := by
    steps [code 15]; exact no h _ T
  have at36 {s' : St} : Ends prog ctx t_15c6_c35 s' Q ↔ Enter prog ctx 35 s' Q := (code 35).symm
  have at37 {s' : St} : Ends prog ctx t_15d0_c36 s' Q ↔ Enter prog ctx 36 s' Q := (code 36).symm
  by_cases h1 : c
  · answer [code 34, h1, ↓at36, code 35, ↓at37, code 36]
    refine end_ (by simpa only [table_extend] using T) fun h => ?_
    have := hc.1 h1; have := h.1; have := h.2.1; omega
  have hk : keep ≤ held := Nat.not_lt.1 fun h => h1 (hc.2 (.inr h))
  have ha' : amount ≤ most := Nat.not_lt.1 fun h => h1 (hc.2 (.inl h))
  answer [code 34, h1, ↓at36, minus_enter, code 35, ↓at37]
  by_cases h2 : held - keep < amount
  · answer [h2, code 36]
    refine end_ (by simpa only [table_extend] using T) fun h => ?_
    have := h.2.1; omega
  answer [h2, code 89, code 90, cr, g6, g7, sum_enter, low64 l3, low64' l3, code 36]
  by_cases h3 : now.toNat < g.traded.toNat + g.trades.interval.toNat
  · answer [h3]
    exact end_ (by simpa only [table_extend] using T) fun h => absurd h.2.2 (Nat.not_le.2 h3)
  answer [h3, t12, reverse_bytes]
  have hl : (((agentFields g).take 7).flatMap Field.bytes).length = 159 := rfl
  have e (g' : Agent) (h1 : g'.account = g.account) (h2 : g'.paused = g.paused) (h3 : g'.trades = g.trades) : recordBytes (k := .law (.agent room)) (some g') =
      ((agentFields g).take 7).flatMap Field.bytes ++ (num g'.traded.toNat ++ []) := by
    rw [agent_bytes]
    unfold agentFields
    rw [h1, h2, h3]
    simp only [List.take, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rfl
  refine yes_ ⟨by omega, by omega, by omega⟩ _ ?_
  rw [e { g with traded := now } rfl rfl rfl]
  exact number_stored (by simpa only [table_extend] using T) (by decide) l3 (v12.trans (e g rfl rfl rfl)) (by rw [hl]) (by simp only [wordAt_extend])

set_option maxRecDepth 8000 in
/-- **The treasury's balance read**, from the cell found. -/
theorem value_enter {room : RoomId} {c : Raw} {now : UInt64} {g : Agent} {most keep amount r sells i : Nat} (h : Question ctx k xs signer pos cs n fit)
    (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25) (hi : FirstCell cs n c i)
    (T : Table m f 128 P v) (hf : f ≤ 2 ^ 33)
    (w : Words m (W + 512) f r (agentFields g)) (v12 : v 12 = recordBytes (k := .law (.agent room)) (some g)) (hW : W ≤ f) (hW' : 640 ≤ W)
    (ha : amount < 2 ^ 256) (hm : most < 2 ^ 256) (hp : keep < 2 ^ 256) (hs : sells < 6) (w1 : (agentFields g)[sells]? = some (.amount most))
    (bad : (∀ held, amountOf (cs i).2 ≠ some held) → ∀ z, Q (.reverted z))
    (no : ∀ held, amountOf (cs i).2 = some held →
      ¬ MayTrade g most keep amount held now → ∀ M f', f' ≤ 2 ^ 34 → Table M f' 128 P v → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes_ : ∀ held, amountOf (cs i).2 = some held →
      MayTrade g most keep amount held now → ∀ M f', f' ≤ 2 ^ 34 → Table M f' 128 P (upd v 12 (recordBytes (k := .law (.agent room)) (some { g with traded := now }))) →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Ends prog ctx t_155d_c33 ⟨i.toU256 :: n.toU256 :: (cellsAt xs.length).toU256 :: keep.toU256 :: amount.toU256 :: r.toU256 :: sells.toU256 :: Nat.toU256 128 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have er := w.end_ (by omega)
  have cr : m.wordAt r = Nat.toU256 8 := w.count
  have er : r + 32 + 32 * 8 ≤ f := er
  have g1 : m.wordAt (r + 32 + 32 * sells) = most.toU256 := w.word w1 rfl rfl
  have hc := h.places
  have bad38 {st : St} (b : ∀ held, amountOf (cs i).2 ≠ some held) : Enter prog ctx 37 st Q := by
    obtain ⟨_, _⟩ := st
    steps [code 37]
    exact bad b _
  have hi1 := hi.1
  have hin := h.high i hi.1
  have hlen := hlen i hi.1
  have hs := h.short
  have hw : ¬ i.toU256 = ~~~ Nat.toU256 0 := fun e => by
    have := congrArg U256.toNat e
    rw [toNat_word (by omega), show (~~~ Nat.toU256 0).toNat = 2 ^ 256 - 1 by decide +kernel] at this
    omega
  answer [word_eq, hw, cell_opened h hi.1, cell_string h hi.1]
  refine copy_enter (a := cellPlace xs.length cs n i + 160) T.free (by omega) (by omega) (e := ctx.calldata.length) (by omega) (by omega) fun M g hl => ?_
  rw [slice_bytes (h.held i hi.1) (by omega)] at hl
  generalize hf' : f + 32 + ((cs i).2.length + 31) / 32 * 32 = f' at g hl
  generalize (cs i).2 = ys at *
  have wM := w.grown (b' := f') g.same g.le (by omega) (by omega)
  steps_mem [hl.str.1]
  refine check (StepLaws.sub_zero (by omega) (by omega)) (fun hc => bad38 fun held e => hc ?_) fun h33 => ?_
  · by_contra e'; rw [amountOf_none fun e => e' e.1] at e; cases e
  have hb (i : Nat) (hi : i < 33) := hl.str.2 i (by omega)
  have top : M.wordAt (f + 32) >>> 248 = (ys.getD 0 0).toNat.toU256 := eq_word (by
    rw [U256.toNat_shiftRight, word_top, wordAt_getD _ _ (by omega), hb 0 (by omega)])
  rw [h33, ite_eq_left (by decide +kernel), top]
  refine check (tag_sub (t := 6)) (fun hc => bad38 fun held e => hc ?_) fun h6 => ?_
  · by_contra e'; rw [amountOf_none fun e => e' e.2] at e; cases e
  have hamt := amountOf_some (w := M.wordAt (f + 33)) ⟨h33, h6⟩ fun i hi => by
    rw [wordAt_getD _ _ hi, show f + 33 + i = f + 32 + (i + 1) by omega, hb _ (by omega)]
  generalize hh : (reverse (M.wordAt (f + 33))).toNat = held at hamt
  have hh' : reverse (M.wordAt (f + 33)) = held.toU256 := by rw [← hh]; exact eq_word rfl
  answer [reverse_bytes, hh']
  have cM : M.wordAt r = Nat.toU256 8 := wM.count
  have gM : M.wordAt (r + 32 + 32 * sells) = most.toU256 := wM.word w1 rfl rfl
  have hhl : held < 2 ^ 256 := by rw [← hh]; exact U256.toNat_lt _
  have TM := T.grown g
  have hg := g.le
  have at35 {s' : St} : Ends prog ctx t_15bf_c34 s' Q ↔ Enter prog ctx 34 s' Q := (code 34).symm
  rw [index_at (show sells < 8 by omega) (by omega) (by simpa only [wordAt_extend] using cM)]
  answer [gM, ↓at35]
  by_cases h1 : most < amount
  · answer [h1]
    exact order_enter (c := True) (by simpa only [table_extend] using TM) (by omega) (by simpa only [words_extend] using wM) v12 (by omega) hW' ha hhl hm hp yes_true.symm
      ⟨fun _ => .inl h1, fun _ => trivial⟩ (fun e M hM => no held hamt e M f' (by omega) hM) fun e M hM => yes_ held hamt e M f' (by omega) hM
  · answer [h1]
    exact order_enter (c := held < keep) (by simpa only [table_extend] using TM) (by omega) (by simpa only [words_extend] using wM) v12 (by omega) hW' ha hhl hm hp rfl
      ⟨.inr, fun e => e.resolve_left h1⟩ (fun e M hM => no held hamt e M f' (by omega) hM) fun e M hM => yes_ held hamt e M f' (by omega) hM

set_option maxRecDepth 8000 in
/-- **The treasury's balance**, and what it allows. -/
theorem sell_enter {room : RoomId} {source : ResourceId} {round least : Nat} {now : UInt64} {g : Agent} {most keep amount r sells : Nat} (h : Question ctx k xs signer pos cs n fit)
    (hk : ∀ i < n, ∃ j < 256, (cs i).1.1 = j.toU256) (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (T : Table m f 128 P v) (hf : f ≤ 2 ^ 33) (D : Words m 640 W q [.num room.toNat, .num round, .num source.toNat, .amount amount, .amount least])
    (w : Words m (W + 512) f r (agentFields g)) (v12 : v 12 = recordBytes (k := .law (.agent room)) (some g)) (hW : W ≤ f) (hW' : 640 ≤ W)
    (ha : amount < 2 ^ 256) (hm : most < 2 ^ 256) (hp : keep < 2 ^ 256) (hs : sells < 6) (w1 : (agentFields g)[sells]? = some (.amount most))
    (w2 : (agentFields g)[sells + 2]? = some (.amount keep))
    (bad : (∀ i held, FirstCell cs n (Nat.toU256 0, source.toNat.toU256, (treasuryOf room).toNat.toU256) i → amountOf (cs i).2 ≠ some held) → ∀ z, Q (.reverted z))
    (no : ∀ i held, FirstCell cs n (Nat.toU256 0, source.toNat.toU256, (treasuryOf room).toNat.toU256) i → amountOf (cs i).2 = some held →
      ¬ MayTrade g most keep amount held now → ∀ M f', f' ≤ 2 ^ 34 → Table M f' 128 P v → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes_ : ∀ i held, FirstCell cs n (Nat.toU256 0, source.toNat.toU256, (treasuryOf room).toNat.toU256) i → amountOf (cs i).2 = some held →
      MayTrade g most keep amount held now → ∀ M f', f' ≤ 2 ^ 34 → Table M f' 128 P (upd v 12 (recordBytes (k := .law (.agent room)) (some { g with traded := now }))) →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 33 ⟨sells.toU256 :: Nat.toU256 255 :: q.toU256 :: n.toU256 :: r.toU256 :: (cellsAt xs.length).toU256 :: Nat.toU256 128 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have er := w.end_ (by omega)
  have ed := D.end_ (by omega)
  have cq : m.wordAt q = Nat.toU256 5 := D.count
  have cr : m.wordAt r = Nat.toU256 8 := w.count
  have er : r + 32 + 32 * 8 ≤ f := er
  have ed : q + 32 + 32 * 5 ≤ W := ed
  have f0 : m.wordAt (32 + q) = _ := D.word (k := 0) rfl rfl (by omega)
  have f2 : m.wordAt (96 + q) = _ := D.word (k := 2) rfl rfl (by omega)
  have f3 : m.wordAt (128 + q) = _ := D.word (k := 3) rfl rfl (by omega)
  have g1 : m.wordAt (r + 32 + 32 * sells) = most.toU256 := w.word w1 rfl rfl
  have g2 : m.wordAt (r + 32 + 32 * (sells + 2)) = keep.toU256 := w.word w2 rfl rfl
  have l1 := room.toNat_lt
  have l2 := source.toNat_lt
  have l3 := (treasuryOf room).toNat_lt
  have tr : room.toNat.toU256.or (Nat.toU256 9223372036854775808) = (treasuryOf room).toNat.toU256 := 
    (U256.toNat_inj _ _ (by rw [U256.toNat_or, U256.toNat_or, Nat.or_comm]; rfl)).trans (treasury_word room)
  have hc := h.places
  have hn : n < 2 ^ 32 := by have := h.short; omega
  answer [code 33, code 86, code 83, code 84, cq, f0, f2, f3, kind_byte' (show sells < 256 by omega), show ¬ sells + 2 < sells by omega]
  rw [index_at (show sells + 2 < 8 by omega) (by omega) (by simpa only [wordAt_extend] using cr)]
  answer [code 83, code 84, cq, f0, f2, g2, tr, low64 l1]
  refine find_enter h (by omega) l3 hk (fun e => ?_) fun i hi => ?_
  · steps []
    exact bad (fun i held hi _ => absurd hi.2.1 (e i hi.1)) _
  refine value_enter h hlen hi (by simpa only [table_extend] using T) hf (by simpa only [words_extend] using w) v12 hW hW' ha hm hp hs w1 (fun b => bad fun i' held hi' e => ?_)
    (fun held e => no i held hi e) fun held e => yes_ i held hi e
  have : i' = i := by
    rcases Nat.lt_trichotomy i' i with l | l | l
    · exact absurd hi'.2.1 (hi.2.2 _ l)
    · exact l
    · exact absurd hi.2.1 (hi'.2.2 _ l)
  exact b held (this ▸ e)

set_option maxRecDepth 8000 in
/-- **`AgentSteps._trade`.** -/
theorem trade_enter {room : RoomId} {source : ResourceId} {round least : Nat} {now : UInt64} {g : Agent} {amount r : Nat} (h : Question ctx k xs signer pos cs n fit)
    (hk : ∀ i < n, ∃ j < 256, (cs i).1.1 = j.toU256) (hlen : ∀ i < n, (cs i).2.length < 2 ^ 25)
    (T : Table m f 128 P v) (hf : f ≤ 2 ^ 33) (D : Words m 640 W q [.num room.toNat, .num round, .num source.toNat, .amount amount, .amount least])
    (w : Words m (W + 512) f r (agentFields g)) (v12 : v 12 = recordBytes (k := .law (.agent room)) (some g)) (hW : W ≤ f) (hW' : 640 ≤ W)
    (ha : amount < 2 ^ 256) (hg : TradeLimits.fieldsBounded g.trades)
    (bad : (∀ i held, FirstCell cs n (Nat.toU256 0, source.toNat.toU256, (treasuryOf room).toNat.toU256) i → amountOf (cs i).2 ≠ some held) → ∀ z, Q (.reverted z))
    (no : ∀ i held, FirstCell cs n (Nat.toU256 0, source.toNat.toU256, (treasuryOf room).toNat.toU256) i → amountOf (cs i).2 = some held →
      ¬ MayTrade g (g.trades.of source).1 (g.trades.of source).2 amount held now → ∀ M f', f' ≤ 2 ^ 34 → Table M f' 128 P v → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes_ : ∀ i held, FirstCell cs n (Nat.toU256 0, source.toNat.toU256, (treasuryOf room).toNat.toU256) i → amountOf (cs i).2 = some held →
      MayTrade g (g.trades.of source).1 (g.trades.of source).2 amount held now → ∀ M f', f' ≤ 2 ^ 34 →
      Table M f' 128 P (upd v 12 (recordBytes (k := .law (.agent room)) (some { g with traded := now }))) → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 75 ⟨Nat.toU256 128 :: r.toU256 :: q.toU256 :: now.toNat.toU256 :: (cellsAt xs.length).toU256 :: n.toU256 :: ret :: s, m⟩ Q := by
  have ed := D.end_ (by omega)
  have cq : m.wordAt q = Nat.toU256 5 := D.count
  have ed : q + 32 + 32 * 5 ≤ W := ed
  have f2 : m.wordAt (96 + q) = _ := D.word (k := 2) rfl rfl (by omega)
  have l2 := source.toNat_lt
  obtain ⟨b1, b2, b3, b4⟩ := hg
  have at34 {s' : St} : Ends prog ctx t_1507_c33 s' Q ↔ Enter prog ctx 33 s' Q := (code 33).symm
  answer [code 75, code 83, cq, f2, ↓at34]
  by_cases h0 : source.toNat = 0
  · have e0 : source = 0 := UInt64.toNat_inj.1 h0
    have e : g.trades.of source = (g.trades.mostEth, g.trades.keepEth) := ite_eq_left e0
    rw [e] at no yes_
    answer [h0]
    exact sell_enter (sells := 2) h hk hlen (by simpa only [table_extend] using T) hf (by simpa only [words_extend] using D) (by simpa only [words_extend] using w) v12 hW hW' ha
      b1 b3 (by decide) rfl rfl bad no yes_
  · have e0 : ¬ source = 0 := fun e => h0 (congrArg UInt64.toNat e)
    have e : g.trades.of source = (g.trades.mostBold, g.trades.keepBold) := ite_eq_right e0
    rw [e] at no yes_
    rw [ite_eq_right fun e => h0 (by rw [← toNat_word (show source.toNat < 2 ^ 256 by omega), e]; rfl)]
    exact sell_enter (sells := 3) h hk hlen (by simpa only [table_extend] using T) hf (by simpa only [words_extend] using D) (by simpa only [words_extend] using w) v12 hW hW' ha
      b2 b4 (by decide) rfl rfl bad no yes_

end Knomosis.LawGate
