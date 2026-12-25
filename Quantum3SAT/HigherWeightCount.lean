/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherWeightBasic
public import Quantum3SAT.HigherResidualDefs

/-! # Counting branches in which a clause subset survives -/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq V] {q : V → ℕ}
  (e : I → Finset V) (v : V) (ℓ : {i : I // v ∈ e i} ↪ Fin (q v))

include ℓ in
/-- Distinct incident labels place an upper bound on every subset degree. -/
private theorem deg_le_of_labels (S : Finset I) : deg e S v ≤ q v := by
  have h := Fintype.card_le_of_embedding ℓ
  rw [Fintype.card_fin, Fintype.card_subtype] at h
  exact (card_le_card (filter_subset_filter (fun i => v ∈ e i) (subset_univ S))).trans h

theorem map_subtype_retained (j : Fin (q v)) {S : Finset I}
    (hS : S ⊆ retained q e v ℓ j) :
    (S.subtype (· ∈ retained q e v ℓ j)).map
      (Function.Embedding.subtype (· ∈ retained q e v ℓ j)) = S := by
  rw [subtype_map]
  exact filter_true_of_mem fun _ hi => hS hi

/-- The signed polynomial factor at low degree is exactly the number of
branches retaining every clause of the subset. -/
theorem siteWeight_eq_branches (hq : Good q) (S : Finset I) :
    siteWeight (q v) (deg e S v) =
      ∑ j : Fin (q v), if S ⊆ retained q e v ℓ j then (1 : ℚ) else 0 := by
  by_cases h₀ : deg e S v = 0
  · have hs (j) : S ⊆ retained q e v ℓ j := by
      intro i hi
      refine (mem_retained q e v ℓ j).mpr fun hv => ?_
      have hpos : 0 < deg e S v := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hv⟩⟩
      exact (hpos.ne' h₀).elim
    rw [h₀, siteWeight_zero (hq v)]
    simp [hs]
  by_cases h₁ : deg e S v = 1
  · obtain ⟨i, hi⟩ := card_eq_one.mp h₁
    have hi' : i ∈ S.filter (fun i => v ∈ e i) := hi.symm ▸ mem_singleton_self i
    obtain ⟨hiS, hv⟩ := mem_filter.mp hi'
    have hs (j) : S ⊆ retained q e v ℓ j ↔ ℓ ⟨i, hv⟩ = j := by
      refine ⟨fun h => (mem_retained q e v ℓ j).mp (h hiS) hv, fun he k hk => ?_⟩
      refine (mem_retained q e v ℓ j).mpr fun hvk => ?_
      have hk' : k ∈ S.filter (fun i => v ∈ e i) := mem_filter.mpr ⟨hk, hvk⟩
      rw [hi, mem_singleton] at hk'
      subst k
      exact he
    rw [h₁, siteWeight_one (hq v)]
    simp [hs]
  have hn (j) : ¬ S ⊆ retained q e v ℓ j := by
    intro hs
    have h := deg_map_retained_le_one q e v ℓ j (S.subtype (· ∈ retained q e v ℓ j))
    rw [map_subtype_retained e v ℓ j hs] at h
    omega
  rw [siteWeight_vanish (by omega) (deg_le_of_labels e v ℓ S)]
  simp [hn]

end
end Quantum3SAT.LocalDim
