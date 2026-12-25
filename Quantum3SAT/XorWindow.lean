/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorWindowBounds
public import Quantum3SAT.XorLinear
public import Quantum3SAT.XorCore
public import Quantum3SAT.XorEstimate

/-! # Agreement of full binary row rank, consistency and matching

All three events are compared on the same ordered allocation, with one
independent uniform right-hand side. The errors come from a dependence in
a core with more bins than rows, a near-balanced core, or a consistent
right-hand side in a core with more rows than bins.
-/

@[expose] public section
open Finset Filter Topology ProbabilityTheory MeasureTheory
open scoped Classical
namespace Quantum3SAT

namespace XorWindow

private theorem disagreement_le (n m : ℕ) :
    pr (fun z : Toss n m × (Fin m → ZMod 2) =>
      ¬ ((¬ xorBad z.1 ↔ SDR (ends z.1)) ∧
         (xorSolvable z.1 z.2 ↔ SDR (ends z.1)))) ≤
    pr (fun w : Toss n m => coreM w + fourthCut n ≤ coreN w ∧ xorBad w) +
    pr (fun w : Toss n m =>
      coreM w ≤ coreN w + fourthCut n ∧ ¬ coreM w + fourthCut n ≤ coreN w) +
    (1 / 2 : ℝ) ^ fourthCut n := by
  let A := fun w : Toss n m => coreM w + fourthCut n ≤ coreN w ∧ xorBad w
  let B := fun w : Toss n m =>
    coreM w ≤ coreN w + fourthCut n ∧ ¬ coreM w + fourthCut n ≤ coreN w
  let C := fun z : Toss n m × (Fin m → ZMod 2) =>
    ¬ coreM z.1 ≤ coreN z.1 + fourthCut n ∧ xorSolvable z.1 z.2
  refine le_trans (pr_mono ?_) ((pr_or_le (fun z => A z.1 ∨ B z.1) C).trans ?_)
  · rintro ⟨w,b⟩ hw
    by_cases hb : xorBad w
    · by_cases h₁ : coreM w + fourthCut n ≤ coreN w
      · exact Or.inl (Or.inl ⟨h₁, hb⟩)
      by_cases h₂ : coreM w ≤ coreN w + fourthCut n
      · exact Or.inl (Or.inr ⟨h₂, h₁⟩)
      have hns : ¬ SDR (ends w) := fun h => h₂ ((sdr_core_le w h).trans (Nat.le_add_right _ _))
      refine Or.inr ⟨h₂, ?_⟩
      by_contra hno
      exact hw ⟨iff_of_false (not_not.mpr hb) hns, iff_of_false hno hns⟩
    · have hs : SDR (ends w) := sdr_of_not_xorBad hb
      exact (hw ⟨iff_of_true hb hs, iff_of_true (xorSolvable_of_not_xorBad hb b) hs⟩).elim
  · rw [pr_left (fun w => A w ∨ B w)]
    exact add_le_add (pr_or_le A B) (above_prob_le (fun w => pr_xorSolvable_le w _))

private theorem dependence_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ n m : ℕ, pr (fun w : Toss n m =>
      belowRange L (coreM w) (coreN w) ∧ xorBad w) ≤ ε := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp (alloc_xor hε)
  refine ⟨L, fun n m => xor_core_bad_prob_le n m (belowRange L) hε.le ?_⟩
  rintro M N ⟨⟨hm, hr⟩, hmn, hgap⟩
  exact hL M hm N hr hmn hgap

end XorWindow

open XorWindow in
/-- The disagreement probability vanishes in the entire critical window of
the endpoint model, allowing repeated endpoints within each row. -/
theorem Critical.xor_window {ξ x : ℝ} {m : ℕ → ℕ} (hc : Critical ξ)
    (hx : Tendsto (fun n => centeredCount (alpha ξ) n (m n)) atTop (𝓝 x)) :
    Tendsto (fun n => pr (fun z : Toss n (m n) × (Fin (m n) → ZMod 2) =>
      ¬ ((¬ xorBad z.1 ↔ SDR (ends z.1)) ∧
         (xorSolvable z.1 z.2 ↔ SDR (ends z.1))))) atTop (𝓝 0) := by
  have hp : Tendsto (fun n => (1 / 2 : ℝ) ^ fourthCut n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      fourthCut_tendsto_atTop
  have ht := ((below_limit hc hx dependence_bound).add (gap_limit hc hx)).add hp
  rw [zero_add, zero_add] at ht
  exact pr_tendsto_zero (Eventually.of_forall fun _ => disagreement_le _ _) ht

end Quantum3SAT
