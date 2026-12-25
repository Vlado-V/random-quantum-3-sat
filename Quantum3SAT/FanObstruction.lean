/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanDefs
public import Quantum3SAT.ProductProofCubicDefs

/-!
# The smallest possible obstruction

Three clauses can violate the exact criterion only when they share a pair
and their third sites are all distinct. Every larger witness is controlled
by the tail of the sparse-subfamily bound.
-/

@[expose] public section
open Finset
namespace Quantum3SAT
variable {n m : ℕ} {w : Fin m → Triple n}

/-- In a three-clause witness, a repeated support would make every one of
its three sites heavy, since a site of degree two is forbidden. -/
theorem fanOn_of_obstruction_three {S : Finset (Fin m)} (hS : S.card = 3)
    (hd : ∀ v, deg (supports w) S v ≠ 2)
    (hh : (heavy (supports w) S).card = 2) : FanOn w S := by
  refine ⟨heavy (supports w) S, hh, ?_, ?_⟩
  · intro i hi v hv
    have heq : S.filter (fun i => v ∈ supports w i) = S :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [hS]; exact (mem_filter.mp hv).2)
    exact (mem_filter.mp (show i ∈ S.filter (fun i => v ∈ supports w i) by rwa [heq])).2
  · intro i hi j hj hij
    by_contra hne
    have hsub : supports w i ⊆ heavy (supports w) S := by
      intro v hv
      have hv' : v ∈ supports w j := by simpa only [supports, hij] using hv
      have h2 : 1 < deg (supports w) S v :=
        one_lt_card.mpr ⟨i, mem_filter.mpr ⟨hi, hv⟩, j, mem_filter.mpr ⟨hj, hv'⟩, hne⟩
      have := hd v
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    have hcard := card_le_card hsub
    rw [hh, show (supports w i).card = 3 from (w i).property] at hcard
    omega

/-- Every admissible obstruction is a fan or is already detected by the
heavy-site bound for at least four clauses. -/
theorem fan_or_bad_of_obstruction (h : ¬ NoObstruction (supports w)) : Fan w ∨ HeavyFour w := by
  unfold NoObstruction at h
  push Not at h
  obtain ⟨S, hS, hd, hh⟩ := h
  by_cases h4 : 4 ≤ S.card
  · exact Or.inr ⟨S, h4, hS, by omega⟩
  have hp : 0 < (heavy (supports w) S).card := by omega
  obtain ⟨v, hv⟩ := card_pos.mp hp
  have h3 : 3 ≤ S.card := (mem_filter.mp hv).2.trans (card_filter_le _ _)
  have he : S.card = 3 := by omega
  exact Or.inl ⟨S, mem_powersetCard.mpr ⟨subset_univ _, he⟩,
    fanOn_of_obstruction_three he hd (by omega)⟩

end Quantum3SAT
