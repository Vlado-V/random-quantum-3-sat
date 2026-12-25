/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model

/-! # Restrictions and the excluded size of a dense set -/

@[expose] public section
open Finset
namespace Quantum3SAT

variable {I J V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem deg_comp (e : J → Finset V) (u : I ↪ J) (S : Finset I) (v : V) :
    deg (e ∘ u) S v = deg e (S.map u) v := by
  rw [deg, deg, filter_map, card_map]
  rfl

theorem heavy_comp (e : J → Finset V) (u : I ↪ J) (S : Finset I) :
    heavy (e ∘ u) S = heavy e (S.map u) := by
  simp only [heavy, deg_comp]

/-- Relabelling a subfamily preserves the uniform exclusion condition. -/
theorem Sparse.comp {e : J → Finset V} (h : Sparse e) (u : I ↪ J) : Sparse (e ∘ u) := by
  intro S hS
  rw [heavy_comp]
  simpa only [card_map] using h (S.map u) (by simpa only [card_map] using hS)

/-- The exclusion still holds if supports are shortened. -/
theorem Sparse.shrink {e e' : I → Finset V} (h : Sparse e) (h' : ∀ i, e' i ⊆ e i) :
    Sparse e' := by
  intro S hS
  refine (Nat.add_le_add_right (card_le_card ?_) 2).trans (h S hS)
  intro v hv
  obtain ⟨hv, hv'⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨hv, hv'.trans (card_le_card ?_)⟩
  intro i hi
  obtain ⟨hi, hvi⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, h' i hvi⟩

/-- Failure requires a set of at least three clauses and one fewer heavy sites. -/
theorem exists_sparse_obstruction {e : I → Finset V} (h : ¬ Sparse e) :
    ∃ S : Finset I, 3 ≤ S.card ∧ S.card ≤ Fintype.card V + 1 ∧
      ∃ T : Finset V, T.card = S.card - 1 ∧ T ⊆ heavy e S := by
  unfold Sparse at h
  push Not at h
  obtain ⟨S, hS, h⟩ := h
  have hle : S.card - 1 ≤ (heavy e S).card := by omega
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq hle
  have hsize := hle.trans (card_le_univ _)
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (heavy e S).card from by omega)
  have h3 := (mem_filter.mp hv).2.trans (card_filter_le _ _)
  exact ⟨S, h3, by omega, T, ht, hT⟩

end Quantum3SAT
