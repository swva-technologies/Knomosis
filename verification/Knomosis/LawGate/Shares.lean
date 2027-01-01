-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/
import Knomosis.LawGate.Pause

/-!
Knomosis.LawGate.Shares: a payment to all members of a room, one share at a time, in `KnomosisLawGate` (MV.1e).
-/

namespace Knomosis.LawGate

open Jaune Blanc.Lift Knomosis.Evm Lift.KnomosisLawGate LegalKernel LegalKernel.Encoding LegalKernel.Authority LegalKernel.Agents LegalKernel.Governance LegalKernel.FaultProof
open Knomosis.StepVMRoot hiding prog code
open Knomosis.StepLaws hiding prog code

variable {ctx : Env} {Q : Res → Prop} {m : Memory} {s : List U256} {ret d n : U256} {f W q : Nat}
  {P R : Nat → Nat} {v : Nat → Bytes} {gs : Nat → List Field}

/-- When a member may be paid a share. -/
def MayShare (p : Shares) (joined : Turn) (got : Option ProposalId) (resource : ResourceId) (amount : Amount) (now : Turn) : Prop :=
  joined < p.opened ∧ got ≠ some p.number ∧ now ≤ p.last ∧ resource = p.resource ∧ amount = p.each

/-- What the payment is after one share. -/
def paidShare (p : Shares) : Option Shares := if p.left = 1 then none else some { p with left := p.left - 1 }

set_option maxRecDepth 8000 in
/-- **A share paid**, where nothing stands against it. -/
theorem paid_enter {room : RoomId} {member : ActorId} {p : Shares} {r : Nat} (T : Table m f 128 P v) (w : Words m (W + 512) f r (sharesFields p))
    (v14 : v 14 = recordBytes (k := .law (.shares room)) (some p)) (hf : f ≤ 2 ^ 34) (hW : 640 ≤ W)
    (yes_ : ∀ M f' P', f' ≤ f + 128 → Table M f' 128 P' (upd (upd v 15 (recordBytes (k := .law (.lastShare room member)) (some p.number))) 14
      (recordBytes (k := .law (.shares room)) (paidShare p))) → Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 31 ⟨d :: Nat.toU256 0 :: r.toU256 :: Nat.toU256 128 :: ret :: s, m⟩ Q := by
  have hlow := T.high
  have er := w.end_ (by omega)
  have cr : m.wordAt r = Nat.toU256 6 := w.count
  have er : r + 32 + 32 * 6 ≤ f := er
  have g0 : m.wordAt (32 + r) = _ := w.word (k := 0) rfl rfl (by omega)
  have g4 : m.wordAt (160 + r) = _ := w.word (k := 4) rfl rfl (by omega)
  have l0 := p.number.toNat_lt
  have l4 := p.left.toNat_lt
  answer [code 31, code 84, cr, g0]
  refine made_enter (T.extend (a := r) (n := 32)).extend.free (by omega) l0 fun M g hM => ?_
  have TM := (T.extend (a := r) (n := 32)).extend (a := 32 + r) (n := 32) |>.set (i := 15) (by decide) g hM (.inl (Nat.le_refl _))
  have wM := (w.extend (c := r) (n := 32)).extend (c := 32 + r) (n := 32) |>.grown (b' := f + 64) g.same g.le (by omega) (by omega)
  have cM : M.wordAt r = Nat.toU256 6 := wM.count
  have gM : M.wordAt (160 + r) = _ := wM.word (k := 4) rfl rfl (by omega)
  have hr : W + 512 ≤ r := (w.place.resolve_left fun h => by cases h.2).1
  have keep {x : U256} {a : Nat} (h : 640 ≤ a) : (M.write 608 x.toBytes).wordAt a = M.wordAt a := by simp (disch := omega) only [wordAt_other]
  have cM := (keep (x := f.toU256) (show 640 ≤ r by omega)).trans cM
  have gM := (keep (x := f.toU256) (show 640 ≤ 160 + r by omega)).trans gM
  have p64 : M.wordAt 64 = (f + 64).toU256 := g.free.ptr
  have p14 : M.wordAt 576 = (P 14).toU256 := by
    have := T.ptr 14 (by decide)
    rw [g.same.wordAt (by decide) (by omega)]; simpa only [wordAt_extend] using this
  have bytes (g : Shares) : recordBytes (k := .law (.shares room)) (some g) = num g.number.toNat ++ (num g.resource.toNat ++ (encodeAmount g.each ++ (num g.opened.toNat ++ (num g.left.toNat ++ num g.last.toNat)))) := by
    rw [shares_bytes]; simp only [sharesFields, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
  answer [code 82, cM, gM, p64, p14]
  refine check (StepLaws.sub_zero (by omega) (by omega)) (fun hc => ?_) fun h1 => ?_
  · have hne : ¬ p.left = 1 := fun e => hc (by rw [e]; rfl)
    have e1 : (p.left.toNat.toU256 + ~~~ Nat.toU256 0).and (Nat.toU256 1 <<< 64 - Nat.toU256 1) = (p.left - 1).toNat.toU256 := eq_word (by
      rw [word_and_comm, and_mask', toNat_word (by omega), U256.toNat_add, toNat_word (by omega), show (~~~ Nat.toU256 0).toNat = 2 ^ 256 - 1 by decide +kernel, Nat.lowBits_eq, UInt64.toNat_sub]
      show _ = (2 ^ 64 - 1 + p.left.toNat) % 2 ^ 64
      omega)
    have hP := T.high
    have hP14 := (T.held 14 (by decide)).high
    answer [cM, gM, low64 l4, e1, reverse_bytes, toNat_word (show P 14 + 93 < 2 ^ 256 by omega)]
    refine yes_ _ (f + 64) (fun j => if j = 15 then f else P j) (by omega) ?_
    rw [paidShare, ite_eq_right hne, bytes]
    have e2 : v 14 = (num p.number.toNat ++ (num p.resource.toNat ++ (encodeAmount p.each ++ num p.opened.toNat))) ++ (num p.left.toNat ++ num p.last.toNat) := by
      rw [v14, bytes]; simp only [List.append_assoc]
    have e3 : num p.number.toNat ++ (num p.resource.toNat ++ (encodeAmount p.each ++ (num p.opened.toNat ++ (num (p.left - 1).toNat ++ num p.last.toNat)))) =
        (num p.number.toNat ++ (num p.resource.toNat ++ (encodeAmount p.each ++ num p.opened.toNat))) ++ (num (p.left - 1).toNat ++ num p.last.toNat) := by
      simp only [List.append_assoc]
    dsimp only
    rw [e3]
    refine number_stored (i := 14) (v := upd v 15 (num p.number.toNat)) (P := fun j => if j = 15 then f else P j) ?_ (by decide) (UInt64.toNat_lt _) e2
      (by simp only [List.length_append, num_length, encodeAmount_length]; rfl) (by simp only [wordAt_extend])
    simpa only [table_extend] using TM
  · have h1 : p.left = 1 := UInt64.toNat_inj.1 h1
    answer [room_enter]
    refine yes_ _ (f + 96) (fun j => if j = 14 then f + 64 else if j = 15 then f else P j) (by omega) ?_
    rw [paidShare, ite_eq_left h1]
    exact Table.clear (i := 14) (v := upd v 15 (num p.number.toNat)) (P := fun j => if j = 15 then f else P j) (TM.extend.extend) (by decide) (by omega)

set_option maxRecDepth 8000 in
/-- **`AgentSteps._payShare`.** -/
theorem share_enter {room : RoomId} {member : ActorId} {resource : ResourceId} {amount : Amount} {now : UInt64} {p : Shares} {o : Option Turn} {got : Option ProposalId}
    (T : Table m f 128 P v) (Rw : Rows m f W R gs)
    (D : Words m 640 W q [.num room.toNat, .num member.toNat, .num resource.toNat, .amount amount]) (hf : f ≤ 2 ^ 34) (ha : amount < 256 ^ 32) (hp : p.each < 256 ^ 32)
    (h1 : gs 1 = o.elim [] fun t : Turn => [.num t.toNat]) (h14 : gs 14 = sharesFields p) (h15 : gs 15 = got.elim [] fun n : ProposalId => [.num n.toNat])
    (v14 : v 14 = recordBytes (k := .law (.shares room)) (some p))
    (no : (∀ t, o = some t → ¬ MayShare p t got resource amount now) → ∀ M, Table M f 128 P v → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes_ : ∀ t, o = some t → MayShare p t got resource amount now → ∀ M f' P', f' ≤ f + 128 →
      Table M f' 128 P' (upd (upd v 15 (recordBytes (k := .law (.lastShare room member)) (some p.number))) 14 (recordBytes (k := .law (.shares room)) (paidShare p))) →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 105 ⟨Nat.toU256 128 :: W.toU256 :: q.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have w14 := Rw.words 14 (by decide)
  have w1 := Rw.words 1 (by decide)
  have w15 := Rw.words 15 (by decide)
  rw [h14] at w14
  have p14 := Rw.ptr 14 (by decide)
  have p15 := Rw.ptr 15 (by decide)
  have p1 := Rw.ptr 1 (by decide)
  have hW := Rw.low
  have hW' := Rw.high
  have e14 : R 14 + 32 + 32 * 6 ≤ f := w14.end_ (by omega)
  have e15 := w15.end_ (by omega)
  have e1 := w1.end_ (by omega)
  have ed : q + 32 + 32 * 4 ≤ W := D.end_ (by omega)
  have cq : m.wordAt q = Nat.toU256 4 := D.count
  have cr : m.wordAt (R 14) = Nat.toU256 6 := w14.count
  have f2 : m.wordAt (96 + q) = _ := D.word (k := 2) rfl rfl (by omega)
  have f3 : m.wordAt (128 + q) = _ := D.word (k := 3) rfl rfl (by omega)
  have g0 : m.wordAt (32 + R 14) = _ := w14.word (k := 0) rfl rfl (by omega)
  have g1 : m.wordAt (64 + R 14) = _ := w14.word (k := 1) rfl rfl (by omega)
  have g2 : m.wordAt (96 + R 14) = _ := w14.word (k := 2) rfl rfl (by omega)
  have g3 : m.wordAt (128 + R 14) = _ := w14.word (k := 3) rfl rfl (by omega)
  have g5 : m.wordAt (192 + R 14) = _ := w14.word (k := 5) rfl rfl (by omega)
  have l0 := p.number.toNat_lt
  have l1 := p.resource.toNat_lt
  have l3 := p.opened.toNat_lt
  have l5 := p.last.toNat_lt
  have l6 := resource.toNat_lt
  have l7 := now.toNat_lt
  have at28 {s' : St} : Ends prog ctx t_13b9_c27 s' Q ↔ Enter prog ctx 27 s' Q := (code 27).symm
  have at29 {s' : St} : Ends prog ctx t_13c1_c28 s' Q ↔ Enter prog ctx 28 s' Q := (code 28).symm
  have at30 {s' : St} : Ends prog ctx t_13c9_c29 s' Q ↔ Enter prog ctx 29 s' Q := (code 29).symm
  have at31 {s' : St} : Ends prog ctx t_13d1_c30 s' Q ↔ Enter prog ctx 30 s' Q := (code 30).symm
  have at32 {s' : St} : Ends prog ctx t_13d8_c31 s' Q ↔ Enter prog ctx 31 s' Q := (code 31).symm
  have stop (none_ : ∀ t, o = some t → ¬ MayShare p t got resource amount now) {M : Memory} {d : U256} {r : Nat} (T : Table M f 128 P v) :
      Enter prog ctx 31 ⟨d :: Nat.toU256 1 :: r.toU256 :: Nat.toU256 128 :: ret :: s, M⟩ Q := by
    answer [code 31, code 15]
    exact no none_ _ T
  cases o with
  | none =>
    have c1 : m.wordAt (R 1) = Nat.toU256 0 := by rw [w1.count, h1]; rfl
    answer [code 105, p1, p14, c1, toNat_word (show R 1 < 2 ^ 256 by omega), ↓at28, code 27, ↓at29, code 28, ↓at30, code 29, ↓at31, code 30, ↓at32]
    exact stop nofun (by simpa only [table_extend] using T)
  | some t =>
  have l8 := t.toNat_lt
  have w1 : Words m (W + 512) f (R 1) [.num t.toNat] := by rw [h1] at w1; exact w1
  have e1 : R 1 + 32 + 32 * 1 ≤ f := w1.end_ (by omega)
  have c1 : m.wordAt (R 1) = Nat.toU256 1 := w1.count
  have a1 : m.wordAt (32 + R 1) = _ := w1.word (k := 0) rfl rfl (by omega)
  have stop (h : ¬ MayShare p t got resource amount now) {M : Memory} {d : U256} {r : Nat} (T : Table M f 128 P v) :
      Enter prog ctx 31 ⟨d :: Nat.toU256 1 :: r.toU256 :: Nat.toU256 128 :: ret :: s, M⟩ Q := stop (fun _ e => Option.some.inj e ▸ h) T
  answer [code 105, p1, p14, c1, toNat_word (show R 1 < 2 ^ 256 by omega), code 84, a1, code 86, cr, g3, ↓at28]
  by_cases k1 : t.toNat < p.opened.toNat
  swap
  · answer [k1, code 27, ↓at29, code 28, ↓at30, code 29, ↓at31, code 30, ↓at32]
    exact stop (fun h => k1 (UInt64.lt_iff_toNat_lt.1 h.1)) (by simpa only [table_extend] using T)
  answer [k1, code 27]
  have next (k2 : got ≠ some p.number) {M : Memory} {d : U256} (e : ∀ a, M.wordAt a = m.wordAt a) (TM : Table M f 128 P v) (wM : Words M (W + 512) f (R 14) (sharesFields p)) :
      Enter prog ctx 28 ⟨d :: now.toNat.toU256 :: q.toU256 :: Nat.toU256 0 :: (R 14).toU256 :: Nat.toU256 128 :: ret :: s, M⟩ Q := by
    replace cq := (e _).trans cq
    replace cr := (e _).trans cr
    replace f2 := (e _).trans f2
    replace f3 := (e _).trans f3
    replace g1 := (e _).trans g1
    replace g2 := (e _).trans g2
    replace g5 := (e _).trans g5
    answer [code 28, code 85, cr, g5, low64 l7, low64' l7]
    by_cases k3 : p.last.toNat < now.toNat
    · answer [k3, code 29, ↓at31, code 30, ↓at32]
      exact stop (fun h => absurd (UInt64.le_iff_toNat_le.1 h.2.2.1) (by omega)) (by simpa only [table_extend] using TM)
    answer [k3, code 29, code 83, code 76, cq, cr, f2, g1]
    by_cases k4 : p.resource.toNat = resource.toNat
    swap
    · answer [k4, code 30, ↓at32]
      exact stop (fun h => k4 (by rw [h.2.2.2.1])) (by simpa only [table_extend] using TM)
    answer [k4, code 30, code 83, code 86, cq, cr, f3, g2]
    by_cases k5 : p.each = amount
    swap
    · answer [k5]
      exact stop (fun h => k5 h.2.2.2.2.symm) (by simpa only [table_extend] using TM)
    answer [k5]
    exact paid_enter (by simpa only [table_extend] using TM) (by simpa only [words_extend] using wM) v14 hf hW
      (yes_ t rfl ⟨UInt64.lt_iff_toNat_lt.2 k1, k2, UInt64.le_iff_toNat_le.2 (by omega), (UInt64.toNat_inj.1 k4).symm, k5.symm⟩)
  cases got with
  | none =>
    have c2 : m.wordAt (R 15) = Nat.toU256 0 := by rw [w15.count, h15]; rfl
    answer [p15, c2, toNat_word (show R 15 < 2 ^ 256 by omega), code 32]
    exact next nofun (fun _ => by simp only [wordAt_extend]) (by simpa only [table_extend] using T) (by simpa only [words_extend] using w14)
  | some k =>
  have l9 := k.toNat_lt
  have w15 : Words m (W + 512) f (R 15) [.num k.toNat] := by rw [h15] at w15; exact w15
  have e1 : R 15 + 32 + 32 * 1 ≤ f := w15.end_ (by omega)
  have c2 : m.wordAt (R 15) = Nat.toU256 1 := w15.count
  have a2 : m.wordAt (32 + R 15) = _ := w15.word (k := 0) rfl rfl (by omega)
  answer [p15, c2, toNat_word (show R 15 < 2 ^ 256 by omega), code 84, a2, cr, g0, code 32]
  by_cases k2 : p.number.toNat = k.toNat
  · answer [k2, code 28, ↓at30, code 29, ↓at31, code 30, ↓at32]
    exact stop (fun h => h.2.1 (congrArg some (UInt64.toNat_inj.1 k2.symm))) (by simpa only [table_extend] using T)
  · answer [k2]
    exact next (fun e => k2 (by rw [Option.some.inj e])) (fun _ => by simp only [wordAt_extend]) (by simpa only [table_extend] using T) (by simpa only [words_extend] using w14)


set_option maxRecDepth 8000 in
/-- **`AgentSteps._returnShares`.** -/
theorem return_enter {room : RoomId} {resource : ResourceId} {amount : Amount} {now : UInt64} {p : Shares}
    (T : Table m f 128 P v) (Rw : Rows m f W R gs)
    (D : Words m 640 W q [.num room.toNat, .num resource.toNat, .amount amount]) (hf : f ≤ 2 ^ 34) (ha : amount < 256 ^ 32) (hp : p.each < 256 ^ 32)
    (h14 : gs 14 = sharesFields p)
    (no : ¬ (p.last < now ∧ resource = p.resource ∧ amount = p.each * p.left.toNat) → ∀ M, Table M f 128 P v → Q (.returned ⟨Nat.toU256 0 :: s, M⟩))
    (yes_ : p.last < now ∧ resource = p.resource ∧ amount = p.each * p.left.toNat → ∀ M f' P', f' ≤ f + 128 → Table M f' 128 P' (upd v 14 []) →
      Q (.returned ⟨Nat.toU256 1 :: s, M⟩)) :
    Enter prog ctx 106 ⟨Nat.toU256 128 :: (R 14).toU256 :: q.toU256 :: now.toNat.toU256 :: ret :: s, m⟩ Q := by
  have w14 := Rw.words 14 (by decide)
  rw [h14] at w14
  have hW := Rw.low
  have hW' := Rw.high
  have e14 : R 14 + 32 + 32 * 6 ≤ f := w14.end_ (by omega)
  have ed : q + 32 + 32 * 3 ≤ W := D.end_ (by omega)
  have cq : m.wordAt q = Nat.toU256 3 := D.count
  have cr : m.wordAt (R 14) = Nat.toU256 6 := w14.count
  have f1 : m.wordAt (64 + q) = _ := D.word (k := 1) rfl rfl (by omega)
  have f2 : m.wordAt (96 + q) = _ := D.word (k := 2) rfl rfl (by omega)
  have g1 : m.wordAt (64 + R 14) = _ := w14.word (k := 1) rfl rfl (by omega)
  have g2 : m.wordAt (96 + R 14) = _ := w14.word (k := 2) rfl rfl (by omega)
  have g4 : m.wordAt (160 + R 14) = _ := w14.word (k := 4) rfl rfl (by omega)
  have g5 : m.wordAt (192 + R 14) = _ := w14.word (k := 5) rfl rfl (by omega)
  have l1 := p.resource.toNat_lt
  have l4 := p.left.toNat_lt
  have l5 := p.last.toNat_lt
  have l6 := resource.toNat_lt
  have l7 := now.toNat_lt
  have at24 {s' : St} : Ends prog ctx t_12d2_c24 s' Q ↔ Enter prog ctx 24 s' Q := (code 24).symm
  have at25 {s' : St} : Ends prog ctx t_1304_c25 s' Q ↔ Enter prog ctx 25 s' Q := (code 25).symm
  have at26 {s' : St} : Ends prog ctx t_133c_c26 s' Q ↔ Enter prog ctx 26 s' Q := (code 26).symm
  answer [code 106, code 85, cr, g5, low64 l7, low64' l7]
  by_cases k1 : p.last.toNat < now.toNat
  swap
  · answer [k1, ↓at24, code 24]
    exact no (fun h => k1 (UInt64.lt_iff_toNat_lt.1 h.1)) _ (by simpa only [table_extend] using T)
  answer [k1, code 76, cq, cr, f1, g1]
  by_cases k2 : p.resource.toNat = resource.toNat
  swap
  · answer [k2, code 24]
    exact no (fun h => k2 (by rw [h.2.1])) _ (by simpa only [table_extend] using T)
  have hm : (p.each * p.left.toNat) % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by decide)
  have em : p.each.toU256 * p.left.toNat.toU256 = (p.each * p.left.toNat % 2 ^ 256).toU256 := eq_word (by
    rw [U256.toNat_mul, toNat_word (by omega), toNat_word (by omega), Nat.lowBits_eq])
  answer [k2, code 24, code 82, code 83, cq, cr, f2, g2, g4, em, ↓at25]
  by_cases k3 : amount = p.each * p.left.toNat % 2 ^ 256
  swap
  · answer [k3, code 25]
    exact no (fun h => k3 (by rw [Nat.mod_eq_of_lt (h.2.2 ▸ ha)]; exact h.2.2)) _ (by simpa only [table_extend] using T)
  have hP := T.high
  have paid (h : p.each * p.left.toNat < 2 ^ 256) {M : Memory} {a b c : U256} (TM : Table M f 128 P v) : Enter prog ctx 25 ⟨a :: b :: c :: Nat.toU256 0 :: Nat.toU256 128 :: ret :: s, M⟩ Q := by
    answer [code 25, show M.wordAt 64 = f.toU256 from TM.free.ptr, room_enter]
    refine yes_ ⟨UInt64.lt_iff_toNat_lt.2 k1, (UInt64.toNat_inj.1 k2).symm, k3.trans (Nat.mod_eq_of_lt h)⟩ _ (f + 32) (fun j => if j = 14 then f else P j) (by omega) ?_
    exact TM.clear (i := 14) (by decide) (by omega)
  by_cases k4 : p.left.toNat = 0
  · have k3 : p.each * 0 % 2 ^ 256 = amount := by rw [k3, k4]
    answer [k4, k3]
    exact paid (by rw [k4, Nat.mul_zero]; decide) (by simpa only [table_extend] using T)
  have hd := Nat.lt_of_le_of_lt (Nat.div_le_self amount p.left.toNat) ha
  answer [← k3, k4, word_div ha (show p.left.toNat < 2 ^ 256 by omega) k4, code 83, cr, g2, ↓at26, code 26]
  by_cases k5 : p.each = amount / p.left.toNat
  · answer [k5]
    refine paid ?_ (by simpa only [table_extend] using T)
    rw [k5]
    exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) ha
  · answer [k5, code 25]
    exact no (fun h => k5 (by rw [h.2.2, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero k4)])) _ (by simpa only [table_extend] using T)

end Knomosis.LawGate
