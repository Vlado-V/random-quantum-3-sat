/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PeelClock

/-! # Exchangeability of the remaining slots

Swapping two entries of the original table preserves the loads of any pool
containing both slots. If the two slots survive a given number of rounds then
every earlier deletion is also preserved. Even after fixing the selected
singleton this symmetry holds among all the remaining partner candidates.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

namespace Peeling
variable {n m : ℕ}

variable {w : Toss n m} {S : Rows m} {a b u : Slot m} {A : Finset (Slot m)}

def swap (a b : Slot m) (w : Toss n m) : Toss n m :=
  fun i k => Function.uncurry w (Equiv.swap a b (i, k))

theorem swap_apply (a b x : Slot m) (w : Toss n m) :
    swap a b w x.1 x.2 = Function.uncurry w (Equiv.swap a b x) := rfl

@[simp] theorem swap_swap (a b : Slot m) (w : Toss n m) : swap a b (swap a b w) = w := by
  funext i k
  change swap a b w (Equiv.swap a b (i,k)).1 (Equiv.swap a b (i,k)).2 = w i k
  rw [swap_apply, Equiv.swap_apply_self]
  rfl

theorem swap_mem (ha : a ∈ A) (hb : b ∈ A) {x : Slot m}
    (hx : x ∈ A) : Equiv.swap a b x ∈ A := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

theorem counts_swap (w : Toss n m) (ha : a ∈ A) (hb : b ∈ A) :
    counts (swap a b w) A = counts w A := by
  funext v
  unfold counts
  apply card_nbij' (Equiv.swap a b) (Equiv.swap a b)
  · intro x hx
    obtain ⟨hA,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨swap_mem ha hb hA, e⟩
  · intro x hx
    obtain ⟨hA,e⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨swap_mem ha hb hA, ?_⟩
    rw [swap_apply, Equiv.swap_apply_self]
    exact e
  · exact fun x _ => Equiv.swap_apply_self a b x
  · exact fun x _ => Equiv.swap_apply_self a b x

theorem tossLoad_swap (w : Toss n m) (ha : a ∈ slots S) (hb : b ∈ slots S) :
    tossLoad (swap a b w) S = tossLoad w S :=
  counts_swap w ha hb

private theorem chosen_congr {s s' : Loads n} {h : ∃ v, s v = 1} {h' : ∃ v, s' v = 1}
    (hs : s = s') : PeelState.chosen s h = PeelState.chosen s' h' := by
  cases hs
  rfl

theorem pick_eq_of_load {w' : Toss n m} (hp : pick w S = some u)
    (hl : tossLoad w' S = tossLoad w S) (he : w' u.1 u.2 = w u.1 u.2) :
    pick w' S = some u := by
  obtain ⟨hu,h,e⟩ := pick_spec hp
  have h' : ∃ v, tossLoad w' S v = 1 := hl.symm ▸ h
  have e' : w' u.1 u.2 = PeelState.chosen (tossLoad w' S) h' :=
    he.trans (e.trans (chosen_congr hl.symm))
  have ho : tossLoad w' S (PeelState.chosen (tossLoad w' S) h') = 1 := Classical.choose_spec h'
  let z := Classical.choose (has_slot w' S h')
  have hz : z ∈ tossSlots w' S (PeelState.chosen (tossLoad w' S) h') :=
    mem_filter.mpr (Classical.choose_spec (has_slot w' S h'))
  have hu' : u ∈ tossSlots w' S (PeelState.chosen (tossLoad w' S) h') :=
    mem_filter.mpr ⟨hu,e'⟩
  obtain ⟨r,hr⟩ := card_eq_one.mp ho
  rw [hr, mem_singleton] at hz hu'
  rw [pick, dite_eq_left h']
  exact congrArg some (hz.trans hu'.symm)

theorem pick_swap (hp : pick w S = some u)
    (ha : a ∈ poolOne S u) (hb : b ∈ poolOne S u) :
    pick (swap a b w) S = some u := by
  obtain ⟨ha',haS⟩ := mem_erase.mp ha
  obtain ⟨hb',hbS⟩ := mem_erase.mp hb
  apply pick_eq_of_load hp (tossLoad_swap w haS hbS)
  rw [swap_apply, Equiv.swap_apply_of_ne_of_ne ha'.symm hb'.symm]
  rfl

theorem live_swap (w : Toss n m) {t : ℕ} (ha : a ∈ slots (live w t))
    (hb : b ∈ slots (live w t)) : live (swap a b w) t = live w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases hp : pick w (live w t) with
    | none =>
      rw [live_succ_none hp] at ha hb ⊢
      have h' : pick (swap a b w) (live (swap a b w) t) = none := by
        rw [ih ha hb, pick_none, IsStable, tossLoad_swap w ha hb]
        exact pick_none.mp hp
      exact (live_succ_none h').trans (ih ha hb)
    | some u =>
      rw [live_succ_some hp] at ha hb ⊢
      have ha' := mem_erase.mp (mem_slots.mp ha)
      have hb' := mem_erase.mp (mem_slots.mp hb)
      have haS : a ∈ slots (live w t) := mem_slots.mpr ha'.2
      have hbS : b ∈ slots (live w t) := mem_slots.mpr hb'.2
      have h' : pick (swap a b w) (live (swap a b w) t) = some u := by
        rw [ih haS hbS]
        apply pick_swap hp
        · exact mem_erase.mpr ⟨fun e => ha'.1 (congrArg Prod.fst e), haS⟩
        · exact mem_erase.mpr ⟨fun e => hb'.1 (congrArg Prod.fst e), hbS⟩
      rw [live_succ_some h', ih haS hbS]

/-- The fibre of tables with fixed surviving rows and fixed singleton slot. -/
def fibre (n : ℕ) (t : ℕ) (S : Rows m) (o : Option (Slot m)) : Finset (Toss n m) :=
  univ.filter fun w => live w t = S ∧ pick w S = o

theorem mem_fibre {t : ℕ} {o : Option (Slot m)} :
    w ∈ fibre n t S o ↔ live w t = S ∧ pick w S = o := by
  simp [fibre]

theorem swap_mem_fibre {t : ℕ} (hw : w ∈ fibre n t S (some u))
    (ha : a ∈ poolOne S u) (hb : b ∈ poolOne S u) :
    swap a b w ∈ fibre n t S (some u) := by
  obtain ⟨hS,hp⟩ := mem_fibre.mp hw
  refine mem_fibre.mpr ⟨?_, pick_swap hp ha hb⟩
  subst S
  exact live_swap w (mem_of_mem_erase ha) (mem_of_mem_erase hb)

end Peeling
end
end Quantum3SAT
