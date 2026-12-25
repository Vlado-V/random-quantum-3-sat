/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherResidualDefs

/-!
# Inheritance and strict descent for residual clause families

In a surviving subfamily, only the split site can have a changed degree.
Its old degree was at most one and its new degree is zero. Consequently
neither admissibility nor the sum of heavy-site capacities changes.
-/

@[expose] public section

open Finset
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {q : V → ℕ} {e : I → Finset V} {f : I → Factors q}

omit [Fintype V] [DecidableEq I] in
/-- Incident clauses can be assigned distinct basis coordinates precisely in
the low-degree case. -/
theorem exists_incident_embedding (q : V → ℕ) (e : I → Finset V) (v : V)
    (hle : deg e univ v ≤ q v) : Nonempty ({i : I // v ∈ e i} ↪ Fin (q v)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_subtype, Fintype.card_fin]
  exact hle

omit [Fintype V] [DecidableEq I] in
/-- Erasing the chosen site already decreases the number of incidences.
Discarding additional clauses cannot increase it. -/
theorem incidenceTotal_residual_lt (q : V → ℕ) (e : I → Finset V) (v : V)
    (ℓ : {i : I // v ∈ e i} ↪ Fin (q v)) (j : Fin (q v)) (hv : 0 < deg e univ v) :
    incidenceTotal (residual q e v ℓ j) < incidenceTotal e := by
  obtain ⟨i, hi⟩ := card_pos.mp hv
  have hvi : v ∈ e i := (mem_filter.mp hi).2
  unfold incidenceTotal residual
  rw [sum_coe_sort (retained q e v ℓ j) (fun i => ((e i).erase v).card)]
  refine lt_of_le_of_lt (sum_le_sum_of_subset (subset_univ _)) ?_
  exact sum_lt_sum (fun _ _ => card_erase_le) ⟨i, mem_univ _, card_erase_lt_of_mem hvi⟩

omit [Fintype V] [DecidableEq I] in
/-- The admissibility test is unchanged on surviving subfamilies. -/
theorem admissible_residual_iff (q : V → ℕ) (e : I → Finset V) (v : V)
    (ℓ : {i : I // v ∈ e i} ↪ Fin (q v)) (j : Fin (q v))
    (S : Finset ↥(retained q e v ℓ j)) :
    admissible q (residual q e v ℓ j) S ↔
    admissible q e (S.map (Function.Embedding.subtype (· ∈ retained q e v ℓ j))) := by
  unfold admissible
  apply forall_congr'
  intro w
  by_cases hw : w = v
  · subst w
    exact iff_of_true (Or.inl (by rw [deg_residual_self]; decide))
      (Or.inl (deg_map_retained_le_one q e v ℓ j S))
  · rw [deg_residual_of_ne q e v ℓ j S hw]

omit [DecidableEq I] in
/-- The erased site is light before and after taking a residual. -/
theorem heavySum_residual (q : V → ℕ) (e : I → Finset V) (v : V)
    (ℓ : {i : I // v ∈ e i} ↪ Fin (q v)) (j : Fin (q v))
    (S : Finset ↥(retained q e v ℓ j)) :
    heavySum q (residual q e v ℓ j) S =
    heavySum q e (S.map (Function.Embedding.subtype (· ∈ retained q e v ℓ j))) := by
  apply sum_congr rfl
  intro w _
  by_cases hw : w = v
  · subst w
    have hpos : 1 ≤ q v := Nat.zero_lt_of_lt j.isLt
    have hle := (deg_map_retained_le_one q e v ℓ j S).trans hpos
    simp [deg_residual_self, hle.not_gt]
  · rw [deg_residual_of_ne q e v ℓ j S hw]

omit [DecidableEq I] in
theorem Strong.residual (hs : Strong q e) (v : V)
    (ℓ : {i : I // v ∈ e i} ↪ Fin (q v)) (j : Fin (q v)) :
    Strong q (LocalDim.residual q e v ℓ j) := by
  intro S hS ha
  have h := hs _ (by rw [card_map]; exact hS) ((admissible_residual_iff q e v ℓ j S).mp ha)
  rw [heavySum_residual]
  simpa only [card_map] using h

omit [DecidableEq I] in
theorem NoObstruction.residual (hs : NoObstruction q e) (v : V)
    (ℓ : {i : I // v ∈ e i} ↪ Fin (q v)) (j : Fin (q v)) :
    NoObstruction q (LocalDim.residual q e v ℓ j) := by
  intro S hS ha
  have h := hs _ (by rw [card_map]; exact hS) ((admissible_residual_iff q e v ℓ j S).mp ha)
  rw [heavySum_residual]
  simpa only [card_map] using h

omit [Fintype V] [DecidableEq I] in
/-- The covectors tested at a residual site are a subfamily of the original
ones, up to the inclusion of retained clause indices. -/
theorem GeneralPosition.residual (hf : GeneralPosition e f) (v : V)
    (ℓ : {i : I // v ∈ e i} ↪ Fin (q v)) (j : Fin (q v)) :
    GeneralPosition (LocalDim.residual q e v ℓ j) (residualFactors q e v ℓ j f) := by
  intro w S hw hsize
  let ι := Function.Embedding.subtype (· ∈ retained q e v ℓ j)
  have hinc : ∀ i ∈ S.map ι, w ∈ e i := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hi
    exact (mem_erase.mp (hw k hk)).2
  let lift : S → ↥(S.map ι) := fun i => ⟨ι i.val, mem_map.mpr ⟨i.val, i.property, rfl⟩⟩
  have hinj : Function.Injective lift := by
    intro i k heq
    exact Subtype.ext (ι.injective (congrArg (fun a : ↥(S.map ι) => a.val) heq))
  exact (hf w _ hinc (by rwa [card_map])).comp lift hinj

end
end Quantum3SAT.LocalDim
