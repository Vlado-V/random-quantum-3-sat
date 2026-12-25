/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherChainDefs

/-! # Incidence loads and the obstruction degree -/

@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim

variable {I V : Type} [DecidableEq V] {D L : Finset (I × V)} {t : I × V}

@[simp] theorem load_empty (v : V) : load (∅ : Finset (I × V)) v = 0 := by simp [load]

theorem load_pos_of_mem (ht : t ∈ L) : 0 < load L t.2 :=
  card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, rfl⟩⟩

theorem load_mono (h : D ⊆ L) (v : V) : load D v ≤ load L v :=
  card_le_card (filter_subset_filter _ h)

variable [DecidableEq I]

theorem load_erase (ht : t ∈ L) (v : V) :
    load (L.erase t) v = load L v - (if t.2 = v then 1 else 0) := by
  unfold load
  rw [filter_erase]
  by_cases h : t.2 = v
  · rw [ite_eq_left h, card_erase_of_mem (mem_filter.mpr ⟨ht, h⟩)]
  · rw [ite_eq_right h, erase_eq_of_notMem (by simp [h]), Nat.sub_zero]

theorem load_insert (ht : t ∉ L) (v : V) :
    load (insert t L) v = load L v + (if t.2 = v then 1 else 0) := by
  unfold load
  rw [filter_insert]
  by_cases h : t.2 = v
  · rw [ite_eq_left h, ite_eq_left h, card_insert_of_notMem (by simp [ht])]
  · rw [ite_eq_right h, ite_eq_right h, Nat.add_zero]

theorem load_union (h : Disjoint D L) (v : V) : load (D ∪ L) v = load D v + load L v := by
  unfold load
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

variable [Fintype I]

theorem load_eq_card_filter (L : Finset (I × V)) (v : V) :
    load L v = (univ.filter fun i => (i,v) ∈ L).card := by
  unfold load
  refine card_bij (fun t _ => t.1) ?_ ?_ ?_
  · rintro ⟨i,w⟩ hw
    obtain ⟨hi, h⟩ := mem_filter.mp hw
    change w = v at h
    subst w
    exact mem_filter.mpr ⟨mem_univ _, hi⟩
  · intro x hx y hy hxy
    exact Prod.ext hxy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  · intro i hi
    exact ⟨(i,v), mem_filter.mpr ⟨(mem_filter.mp hi).2, rfl⟩, rfl⟩

variable [Fintype V] {q : V → ℕ} {e : I → Finset V} {F : Finset I}

@[simp] theorem load_flags (e : I → Finset V) (F : Finset I) (v : V) :
    load (flags e F) v = deg e F v := by
  rw [load_eq_card_filter, deg]
  apply congrArg Finset.card
  ext i
  simp [flags]

/-- A clause family satisfying the obstruction criterion has no local
resonance in the degree in which its boundary needs to be filled. -/
theorem NoObstruction.not_resonant (h : NoObstruction q e) (hF : 2 ≤ F.card) :
    ¬ Resonant q ∅ (flags e F) (F.card-1) := by
  intro hr
  have had : admissible q e F := by simpa [admissible] using hr.1
  have hsum : heavySum q e F = F.card - 1 := by simpa [heavySum] using hr.2
  exact h F hF had (by omega)

end Quantum3SAT.LocalDim
