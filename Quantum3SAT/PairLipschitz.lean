/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairLipschitzDefs
public import Quantum3SAT.PairPartMax

/-!
# Bounded differences for tree component counts

A change on a set of rows can introduce at most that many extra rows
touching any given site set. Apply this to a maximizing set for the
site deficiency and then exchange the two graphs.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

variable {I V : Type} [Fintype I] [DecidableEq V] {e f : I → Finset V}

theorem touching_card_le_of_agree (A : Finset I) (he : ∀ i ∉ A, e i = f i) (S : Finset V) :
    (touching f S).card ≤ (touching e S).card + A.card := by
  classical
  have h : touching f S ⊆ touching e S ∪ A := by
    intro i hi
    by_cases hiA : i ∈ A
    · exact mem_union_right _ hiA
    obtain ⟨hu, h⟩ := mem_filter.mp hi
    exact mem_union_left _ (mem_filter.mpr ⟨hu, by rw [he i hiA]; exact h⟩)
  exact (card_le_card h).trans (card_union_le _ _)

/-- Changing only rows of `A` can remove at most `A.card` tree components. -/
theorem treeParts_card_le_of_agree [Fintype V]
    (he : ∀ i, (e i).card ≤ 2) (hf : ∀ i, (f i).card ≤ 2)
    (A : Finset I) (ha : ∀ i ∉ A, e i = f i) :
    (treeParts e).card ≤ (treeParts f).card + A.card := by
  obtain ⟨S, hS⟩ := exists_treeParts_max e he
  have h₁ := card_le_touching_add_treeParts f hf S
  have h₂ := touching_card_le_of_agree A ha S
  omega

variable {n m : ℕ}

theorem partCount_diff_le (x y : PairDraw n m) (A : Finset (Fin m))
    (he : ∀ j ∉ A, x j = y j) : |partCount x - partCount y| ≤ A.card := by
  have hp (j) (hj : j ∉ A) : pairEnds x j = pairEnds y j := by
    rw [pairEnds, pairEnds, he j hj]
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add', partCount, partCount]
  constructor
  · exact_mod_cast treeParts_card_le_of_agree (card_pairEnds_le x) (card_pairEnds_le y) A hp
  · exact_mod_cast treeParts_card_le_of_agree (card_pairEnds_le y) (card_pairEnds_le x) A
      (fun j hj => (hp j hj).symm)

/-- Resampling one row changes the number of tree components by at most one. -/
theorem partCount_lipschitz (x y : PairDraw n m) (i : Fin m)
    (he : ∀ j, j ≠ i → x j = y j) : |partCount x - partCount y| ≤ 1 := by
  simpa only [card_singleton, Nat.cast_one] using
    partCount_diff_le x y {i} (fun j hj => he j (by simpa using hj))

end Quantum3SAT
