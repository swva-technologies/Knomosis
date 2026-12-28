-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  Knomosis  - A Societal Kernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/Knomosis/blob/main/LICENSE
-/

import Std.Data.TreeMap.Lemmas

/-!
LegalKernel.Lex.Tables: laws that name the records they touch
(Genesis Plan §8.11).

A part of the ledger's state is a few tables.  A `Law` names the records it
writes, and those it only reads, and says what the written ones become as a
function of the named ones, and of nothing else.  So two facts hold for
every law, here and once: it leaves every other record alone (`get_run`),
and two states that agree on the records it names take it alike
(`run_congr`).  The fault proof rests on both: they are why the cells that a
step opens decide it.

This module is not part of the trusted computing base.
-/

namespace LegalKernel
namespace Lex

/-- The tables of a state `S`, one for each `I`, and the records a law can
    hold at once: at most one of each table, in the fields of `Row`. -/
structure Tables (S I Row : Type) where
  /-- What a table is indexed by. -/
  Key : I → Type
  /-- What it holds. -/
  Val : I → Type
  /-- Look a record up. -/
  get : S → (i : I) → Key i → Option (Val i)
  /-- Write a record, or remove it. -/
  put : S → (i : I) → Key i → Option (Val i) → S
  /-- A row's record of a table. -/
  col : Row → (i : I) → Option (Val i)
  /-- The row with these records. -/
  row : ((i : I) → Option (Val i)) → Row
  /-- What was written is there. -/
  get_put : ∀ s i k v, get (put s i k v) i k = v
  /-- And everything else is as it was. -/
  get_put_ne : ∀ s i k v j k', (⟨j, k'⟩ : Sigma Key) ≠ ⟨i, k⟩ → get (put s i k v) j k' = get s j k'

variable {S I Row : Type}

/-- A law over such tables. -/
structure Law (T : Tables S I Row) where
  /-- The records it writes. -/
  writes : List (Sigma T.Key)
  /-- Those it reads and does not write. -/
  reads : List (Sigma T.Key)
  /-- The records after it, or `none` where it does not apply. -/
  rule : Row → Option Row

namespace Law

variable {T : Tables S I Row}

/-- The first record of a table among the named ones. -/
def find [DecidableEq I] (s : S) (i : I) : List (Sigma T.Key) → Option (T.Val i)
  | [] => none
  | ⟨j, k⟩ :: ks => if h : j = i then h ▸ T.get s j k else find s i ks

/-- The named records of a state. -/
def load [DecidableEq I] (l : Law T) (s : S) : Row := T.row fun i => find s i (l.writes ++ l.reads)

/-- The state with these records in the places the law writes. -/
def store (s : S) (c : Row) (ks : List (Sigma T.Key)) : S :=
  ks.foldl (fun s k => T.put s k.1 k.2 (T.col c k.1)) s

/-- **The state after a law**, or `none` where it does not apply. -/
def run [DecidableEq I] (l : Law T) (s : S) : Option S :=
  (l.rule (l.load s)).map (store s · l.writes)

/-- What a record holds after a law. -/
theorem get_store (s : S) (c : Row) (ks : List (Sigma T.Key)) (i : I) (k : T.Key i) :
    (⟨i, k⟩ ∈ ks → T.get (store s c ks) i k = T.col c i) ∧
      (⟨i, k⟩ ∉ ks → T.get (store s c ks) i k = T.get s i k) := by
  induction ks generalizing s with
  | nil => exact ⟨nofun, fun _ => rfl⟩
  | cons j ks ih =>
    rw [store, List.foldl_cons]
    obtain ⟨h_in, h_out⟩ := ih (T.put s j.1 j.2 (T.col c j.1))
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases hk : ⟨i, k⟩ ∈ ks
      · exact h_in hk
      · cases (List.mem_cons.mp h).resolve_right hk
        exact (h_out hk).trans (T.get_put ..)
    · obtain ⟨h₁, h₂⟩ := not_or.mp (mt List.mem_cons.mpr h)
      exact (h_out h₂).trans (T.get_put_ne _ _ _ _ _ _ h₁)

variable [DecidableEq I]

/-- **A law leaves the records it does not name alone.** -/
theorem get_run {l : Law T} {s s' : S} (h : l.run s = some s') {i : I} {k : T.Key i}
    (hk : ⟨i, k⟩ ∉ l.writes) : T.get s' i k = T.get s i k := by
  obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (get_store s c l.writes i k).2 hk

/-- States that agree on the named records have the same row. -/
theorem load_congr (l : Law T) {s s' : S}
    (h : ∀ k ∈ l.writes ++ l.reads, T.get s k.1 k.2 = T.get s' k.1 k.2) : l.load s = l.load s' := by
  refine congrArg T.row (funext fun i => ?_)
  generalize l.writes ++ l.reads = ks at h
  induction ks with
  | nil => rfl
  | cons j ks ih =>
    rw [find, find, h j List.mem_cons_self, ih fun k hk => h k (List.mem_cons_of_mem _ hk)]

/-- **A law is a function of the records it names**: two states that agree
    on them take it or refuse it together, and still agree on every record
    that they agreed on. -/
theorem run_congr (l : Law T) {s s' : S}
    (h : ∀ k ∈ l.writes ++ l.reads, T.get s k.1 k.2 = T.get s' k.1 k.2) :
    (l.run s).isSome = (l.run s').isSome ∧ ∀ i k, T.get s i k = T.get s' i k →
      T.get ((l.run s).getD s) i k = T.get ((l.run s').getD s') i k := by
  simp only [run, load_congr l h]
  cases l.rule (l.load s') with
  | none => exact ⟨rfl, fun _ _ hk => hk⟩
  | some c =>
    refine ⟨rfl, fun i k hk => ?_⟩
    by_cases hw : ⟨i, k⟩ ∈ l.writes
    · exact ((get_store s c _ i k).1 hw).trans ((get_store s' c _ i k).1 hw).symm
    · exact ((get_store s c _ i k).2 hw).trans (hk.trans ((get_store s' c _ i k).2 hw).symm)

end Law

/-- What a map holds after one key is written or removed. -/
theorem getElem?_put {κ α : Type} {cmp : κ → κ → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.TreeMap κ α cmp) (k k' : κ) (v : Option α) :
    (v.elim (m.erase k) (m.insert k))[k']? = if cmp k k' = .eq then v else m[k']? := by
  cases v <;> simp [Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase]

end Lex
end LegalKernel
