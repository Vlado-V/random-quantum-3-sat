/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherDeletion

/-! # Local induction step for chains

At a site with remaining dimension `k` and `r` optional flags, use
projections when the flag forms are independent. Otherwise, combine
the deletion with the link, unless every coefficient using the chosen
flag vanishes.
-/

@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim

variable {J A : Type} [Fintype J] [LinearOrder J] [dec : DecidableEq J]
  [AddCommGroup A] [Module ℂ A] {S : Finset J → Submodule ℂ A}
  {D L : Finset J} {d k r : ℕ} {i : J}

/-- The two local counts determine precisely which smaller complexes
are needed. This statement allows the decidable equality on a product of
flag types to be given independently of the orientation order. -/
theorem fills_local_step (hS : Antitone S) (hi : i ∈ L)
    (hdel : r ≤ 1 ∨ k < r → Fills S D (L.erase i) d)
    (hlink : k < r → 2 ≤ k → 0 < d → Fills S (insert i D) (L.erase i) (d-1))
    (hzero : k ≤ 1 → S (insert i D) = ⊥)
    (hproject : r ≤ k → ∃ P : A →ₗ[ℂ] A,
      (∀ T ⊆ L, ∀ x ∈ S (D ∪ T), P x ∈ S (insert i (D ∪ T))) ∧
      (∀ T ⊆ L, i ∈ T → ∀ x ∈ S (D ∪ T), P x = x) ∧
      (1 < r → ∃ j ∈ L, ∀ T ⊆ L, ∀ x ∈ S (D ∪ T),
        x - P x ∈ S (insert j (D ∪ T)))) :
    Fills S D L d := by
  have he : dec = (LinearOrder.toDecidableEq : DecidableEq J) := Subsingleton.elim _ _
  subst dec
  rcases le_or_gt r k with h | h
  · obtain ⟨P, hP, hfix, hQ⟩ := hproject h
    rcases le_or_gt r 1 with hr | hr
    · exact fills_of_projection hS hi P hP hfix (hdel (.inl hr))
    · obtain ⟨j, hj, hQ⟩ := hQ hr
      exact fills_of_projections hS hi hj P hP hQ
  · have hd := hdel (.inr h)
    rcases le_or_gt k 1 with hk | hk
    · exact fills_of_zero hS hi (hzero hk) hd
    · exact fills_of_link hS hi hd (hlink h hk)

end Quantum3SAT.LocalDim
